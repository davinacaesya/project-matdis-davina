"""Bebek Prioritas - to-do list berbasis graf berarah asiklik (DAG).
Versi SATU FILE: cukup simpan file ini lalu jalankan (Python 3.9+, tanpa install apa pun).

    python bebek_prioritas.py              tampilan web di laptop (http://127.0.0.1:8000)
    python bebek_prioritas.py --lan        sekaligus bisa dibuka dari HP di Wi-Fi yang sama
    python bebek_prioritas.py cli          tampilan terminal
    python bebek_prioritas.py cek          periksa deadline sekali (untuk Task Scheduler / cron)

Matematika diskritnya:
  - simpul = kegiatan, sisi berarah u -> v = "u harus selesai sebelum v"
  - relasi yang membentuk siklus ditolak (DFS), jadi graf selalu asiklik (DAG)
  - urutan = pengurutan topologis (algoritma Kahn) dengan prioritas Deadline / Skor / Penting
  - analisis: konflik deadline, reduksi transitif (sisi berlebih), lintasan kritis, derajat

Opsional: pip install plyer  (supaya pengingat muncul sebagai notifikasi pop-up)
Data tersimpan di data/kegiatan.json di samping file ini.
"""
import argparse
import copy
import heapq
import html
import ipaddress
import json
import os
import secrets
import shutil
import socket
import sys
import threading
import webbrowser
from dataclasses import dataclass, field
from datetime import date, datetime
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlencode, urlparse


# ========================================================================
# 1. MODEL: bentuk data kegiatan dan validasi isian
# ========================================================================
JAM_DEFAULT = "23:59"
KATEGORI_DEFAULT = "Umum"
SARAN_KATEGORI = ["Kuliah", "Organisasi", "Kerja", "Pribadi", "Umum"]
LABEL_KEPENTINGAN = {1: "biasa", 2: "penting", 3: "sangat penting"}


class KesalahanInput(ValueError):
    """Isian ditolak. Pesannya aman ditampilkan ke pengguna."""


def cek_nama(nama):
    nama = " ".join(str(nama or "").split())
    if not nama:
        raise KesalahanInput("Nama kegiatan tidak boleh kosong.")
    if len(nama) > 80:
        raise KesalahanInput("Nama kegiatan maksimal 80 karakter.")
    return nama


def cek_tanggal(teks):
    """Terima 'dd-mm-yyyy' (terminal) atau 'yyyy-mm-dd' (isian tanggal di browser)."""
    teks = str(teks or "").strip().replace("/", "-")
    if not teks:
        raise KesalahanInput("Deadline wajib diisi.")
    for pola in ("%d-%m-%Y", "%Y-%m-%d"):
        try:
            return datetime.strptime(teks, pola).date().isoformat()
        except ValueError:
            pass
    raise KesalahanInput(f"Tanggal '{teks}' tidak valid. Contoh yang benar: 20-12-2026.")


def cek_jam(teks):
    teks = str(teks or "").strip() or JAM_DEFAULT
    try:
        return datetime.strptime(teks, "%H:%M").strftime("%H:%M")
    except ValueError:
        raise KesalahanInput(f"Jam '{teks}' tidak valid. Contoh yang benar: 23:59.")


def cek_kepentingan(nilai):
    try:
        k = int(nilai)
    except (TypeError, ValueError):
        raise KesalahanInput("Kepentingan harus 1, 2, atau 3.")
    if k not in LABEL_KEPENTINGAN:
        raise KesalahanInput("Kepentingan harus 1, 2, atau 3.")
    return k


def cek_kategori(teks):
    teks = " ".join(str(teks or "").split())[:30]
    return teks[:1].upper() + teks[1:] if teks else KATEGORI_DEFAULT


def waktu_deadline(t):
    """datetime dari deadline + jam sebuah kegiatan."""
    return datetime.fromisoformat(f"{t['deadline']}T{t.get('jam') or JAM_DEFAULT}")


def tanggal_indo(iso):
    d = date.fromisoformat(iso)
    bulan = ["Jan", "Feb", "Mar", "Apr", "Mei", "Jun", "Jul", "Agu", "Sep", "Okt", "Nov", "Des"]
    return f"{d.day} {bulan[d.month - 1]} {d.year}"


# ========================================================================
# 2. GRAF (inti Matematika Diskrit): DFS cari siklus, Kahn, skor, konflik, reduksi transitif, lintasan kritis
# ========================================================================
MODE = {"deadline": "Deadline", "skor": "Skor", "kepentingan": "Penting"}


def hitung_skor(t, sisa_jam, ditunggu):
    """Skor prioritas 0-100: gabungan kepentingan, mepetnya deadline, dan banyaknya kegiatan yang menunggu.

    kepentingan : 1/2/3 bintang  -> 10/20/30 poin
    mendesak    : 50 poin kalau sudah lewat, makin kecil kalau deadline masih jauh (50 / (1 + sisa_hari))
    ditunggu    : 5 poin untuk tiap kegiatan yang menjadikan kegiatan ini prasyarat (maks. 20)
    """
    mendesak = 50 if sisa_jam <= 0 else 50 / (1 + sisa_jam / 24)
    return round(min(100, 10 * t["kepentingan"] + mendesak + min(20, 5 * ditunggu)))


def cari_siklus(adj):
    """adj: {simpul: [penerus, ...]}. Kembalikan siklus [a, b, ..., a] atau None.

    DFS dengan tiga warna (putih = belum, abu = sedang di jalur, hitam = selesai).
    Menemukan sisi ke simpul abu berarti ada siklus. Pakai tumpukan sendiri supaya
    graf yang sangat panjang tidak membuat Python kehabisan batas rekursi.
    """
    PUTIH, ABU, HITAM = 0, 1, 2
    warna = {u: PUTIH for u in adj}
    for vs in adj.values():
        for v in vs:
            warna.setdefault(v, PUTIH)
    for awal in list(warna):
        if warna[awal] != PUTIH:
            continue
        jalur = [awal]
        tumpukan = [iter(adj.get(awal, ()))]
        warna[awal] = ABU
        while tumpukan:
            maju = False
            for v in tumpukan[-1]:
                if warna[v] == ABU:
                    return jalur[jalur.index(v):] + [v]
                if warna[v] == PUTIH:
                    warna[v] = ABU
                    jalur.append(v)
                    tumpukan.append(iter(adj.get(v, ())))
                    maju = True
                    break
            if not maju:
                warna[jalur.pop()] = HITAM
                tumpukan.pop()
    return None


def adjacency(tugas):
    adj = {t["id"]: [] for t in tugas}
    for t in tugas:
        for p in t["prasyarat"]:
            if p in adj:
                adj[p].append(t["id"])
    return adj


def _topologis(simpul, adj):
    """Kahn biasa: dipakai untuk level dan lintasan terpanjang."""
    masuk = {u: 0 for u in simpul}
    for u in simpul:
        for v in adj[u]:
            if v in masuk:
                masuk[v] += 1
    antre = [u for u in simpul if masuk[u] == 0]
    hasil = []
    while antre:
        u = antre.pop(0)
        hasil.append(u)
        for v in adj[u]:
            if v in masuk:
                masuk[v] -= 1
                if masuk[v] == 0:
                    antre.append(v)
    return hasil


@dataclass
class Analisis:
    byid: dict
    mode: str
    urutan: list = field(default_factory=list)      # kegiatan aktif, urutan pengerjaan
    selesai: list = field(default_factory=list)
    siap: set = field(default_factory=set)          # aktif & semua prasyarat sudah selesai
    konflik: list = field(default_factory=list)     # [(prasyarat, kegiatan)]
    berlebih: list = field(default_factory=list)    # [(u, v)] sisi transitif
    kritis: list = field(default_factory=list)      # lintasan terpanjang (aktif)
    level: dict = field(default_factory=dict)
    masuk: dict = field(default_factory=dict)       # derajat masuk
    keluar: dict = field(default_factory=dict)      # derajat keluar
    sisi: list = field(default_factory=list)
    sisa_jam: dict = field(default_factory=dict)
    skor: dict = field(default_factory=dict)


def analisis(tugas, mode="deadline", sekarang=None):
    sekarang = sekarang or datetime.now()
    if mode not in MODE:
        mode = "deadline"
    byid = {t["id"]: t for t in tugas}
    adj = adjacency(tugas)
    an = Analisis(byid=byid, mode=mode)
    an.sisi = [(u, v) for u in adj for v in adj[u]]
    an.masuk = {u: 0 for u in byid}
    for _, v in an.sisi:
        an.masuk[v] += 1
    an.keluar = {u: len(adj[u]) for u in byid}

    aktif = [t["id"] for t in tugas if not t.get("selesai")]
    an.selesai = [t["id"] for t in tugas if t.get("selesai")]
    set_aktif = set(aktif)
    an.siap = {u for u in aktif if all(byid[p].get("selesai") for p in byid[u]["prasyarat"] if p in byid)}
    for u in aktif:
        an.sisa_jam[u] = (waktu_deadline(byid[u]) - sekarang).total_seconds() / 3600
        an.skor[u] = hitung_skor(byid[u], an.sisa_jam[u], sum(1 for v in adj[u] if v in set_aktif))

    # --- Pengurutan topologis berprioritas (Kahn + heap) ---
    def kunci(u):
        t = byid[u]
        if mode == "kepentingan":
            return (-t["kepentingan"], waktu_deadline(t), u)
        if mode == "skor":
            return (-an.skor[u], waktu_deadline(t), u)
        return (waktu_deadline(t), -t["kepentingan"], u)

    masuk = {u: 0 for u in aktif}
    for u, v in an.sisi:
        if u in set_aktif and v in set_aktif:
            masuk[v] += 1
    heap = [kunci(u) for u in aktif if masuk[u] == 0]
    heapq.heapify(heap)
    while heap:
        u = heapq.heappop(heap)[-1]
        an.urutan.append(u)
        for v in adj[u]:
            if v in masuk:
                masuk[v] -= 1
                if masuk[v] == 0:
                    heapq.heappush(heap, kunci(v))

    # --- Konflik deadline: prasyarat harus beres lebih lambat dari kegiatan yang menunggunya ---
    an.konflik = sorted((u, v) for u, v in an.sisi if u in set_aktif and v in set_aktif
                        and waktu_deadline(byid[u]) > waktu_deadline(byid[v]))

    # --- Reduksi transitif: sisi u -> v berlebih bila v tetap bisa dicapai lewat jalur lain ---
    for u, v in an.sisi:
        tumpukan = [w for w in adj[u] if w != v]
        dilihat = set(tumpukan)
        while tumpukan:
            w = tumpukan.pop()
            if w == v:
                an.berlebih.append((u, v))
                break
            for x in adj[w]:
                if x not in dilihat:
                    dilihat.add(x)
                    tumpukan.append(x)
    an.berlebih.sort()

    # --- Level (untuk gambar) dan lintasan kritis (rantai terpanjang di antara kegiatan aktif) ---
    topo_semua = _topologis(list(byid), adj)
    for u in topo_semua:
        an.level[u] = 1 + max((an.level[p] for p in byid[u]["prasyarat"] if p in an.level), default=-1)
    panjang, asal = {}, {}
    for u in _topologis(aktif, adj):
        panjang.setdefault(u, 1)
        for v in adj[u]:
            if v in set_aktif and panjang[u] + 1 > panjang.get(v, 1):
                panjang[v], asal[v] = panjang[u] + 1, u
    if panjang:
        ujung = max(panjang, key=lambda u: (panjang[u], -an.urutan.index(u) if u in an.urutan else 0))
        while ujung is not None:
            an.kritis.append(ujung)
            ujung = asal.get(ujung)
        an.kritis.reverse()
        if len(an.kritis) < 2:
            an.kritis = []
    return an


# ========================================================================
# 3. PENYIMPANAN: baca / tulis data/kegiatan.json
# ========================================================================
FOLDER_PROYEK = os.path.dirname(os.path.abspath(__file__))


def lokasi_default():
    if os.environ.get("BEBEK_DATA"):
        return os.environ["BEBEK_DATA"]
    if os.environ.get("ANDROID_PRIVATE"):
        return os.path.join(os.environ["ANDROID_PRIVATE"], "kegiatan.json")
    return os.path.join(FOLDER_PROYEK, "data", "kegiatan.json")


def data_kosong():
    return {"id_berikut": 1, "kegiatan": []}


class Penyimpanan:
    def __init__(self, path=None):
        self.path = path or lokasi_default()
        self._kunci = threading.Lock()

    def muat(self):
        with self._kunci:
            try:
                with open(self.path, encoding="utf-8") as f:
                    data = json.load(f)
                if not isinstance(data, dict) or not isinstance(data.get("kegiatan"), list):
                    raise ValueError("format tidak dikenal")
                data.setdefault("id_berikut", 1 + max((k["id"] for k in data["kegiatan"]), default=0))
                return data
            except FileNotFoundError:
                return data_kosong()
            except (ValueError, KeyError, TypeError):
                cadangan = f"{self.path}.rusak-{datetime.now():%Y%m%d-%H%M%S}"
                shutil.copyfile(self.path, cadangan)
                os.remove(self.path)
                print(f"File data rusak, sudah disalin ke {cadangan}")
                return data_kosong()

    def simpan(self, data):
        with self._kunci:
            folder = os.path.dirname(self.path)
            if folder:
                os.makedirs(folder, exist_ok=True)
            sementara = self.path + ".tmp"
            with open(sementara, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, indent=2)
            os.replace(sementara, self.path)    # tulis atomik


# ========================================================================
# 4. NOTIFIKASI: pengingat deadline
# ========================================================================
ANDROID = "ANDROID_ARGUMENT" in os.environ or "ANDROID_PRIVATE" in os.environ


def minta_izin():
    """Android 13+ butuh izin POST_NOTIFICATIONS. Di laptop tidak melakukan apa-apa."""
    if not ANDROID:
        return
    try:
        from android.permissions import Permission, request_permissions  # type: ignore
        request_permissions([Permission.POST_NOTIFICATIONS])
    except Exception:
        pass


def bunyi():
    try:
        if sys.platform == "win32":
            import winsound
            winsound.MessageBeep()
        else:
            sys.stdout.write("\a")
            sys.stdout.flush()
    except Exception:
        pass


def kirim(judul, isi):
    """Tampilkan notifikasi. Mengembalikan 'plyer' atau 'terminal' (cara yang berhasil)."""
    try:
        from plyer import notification
        notification.notify(title=judul, message=isi, app_name="Bebek Prioritas", timeout=10)
        cara = "plyer"
    except Exception:          # plyer tidak terpasang / tidak didukung di sistem ini
        print(f"🔔 {judul}: {isi}", flush=True)
        cara = "terminal"
    bunyi()
    return cara


def teks_sisa(jam):
    if jam < 0:
        jam = -jam
        return "baru saja lewat" if jam < 1 else (f"lewat {jam:.0f} jam" if jam < 48 else f"lewat {jam / 24:.0f} hari")
    if jam < 1:
        return f"{max(jam * 60, 1):.0f} menit lagi"
    return f"{jam:.0f} jam lagi" if jam < 48 else f"{jam / 24:.0f} hari lagi"


class Pengingat:
    """Memeriksa deadline secara berkala di thread terpisah.

    ambil_tugas : fungsi yang mengembalikan daftar kegiatan (misalnya layanan.tugas)
    selang      : jeda antarpemeriksaan, detik
    batas_jam   : ingatkan bila sisa waktu <= batas_jam
    pengirim    : fungsi(judul, isi) untuk mengirim notifikasi (default: kirim)
    """

    def __init__(self, ambil_tugas, selang=60, batas_jam=24, pengirim=None):
        self.ambil_tugas = ambil_tugas
        self.selang = selang
        self.batas_jam = batas_jam
        self.pengirim = pengirim or kirim
        self._terkirim = {}         # id -> (deadline, jam, status) terakhir yang sudah diingatkan
        self._berhenti = threading.Event()
        self._thread = None

    def mendesak(self, sekarang=None):
        """[(kegiatan, sisa_jam)] yang belum selesai dan sisa waktunya <= batas_jam."""
        sekarang = sekarang or datetime.now()
        hasil = []
        for t in self.ambil_tugas():
            if t.get("selesai"):
                continue
            sisa = (waktu_deadline(t) - sekarang).total_seconds() / 3600
            if sisa <= self.batas_jam:
                hasil.append((t, sisa))
        return sorted(hasil, key=lambda x: x[1])

    def periksa(self, sekarang=None):
        """Kirim notifikasi yang belum pernah dikirim. Mengembalikan jumlah notifikasi."""
        jumlah = 0
        for t, sisa in self.mendesak(sekarang):
            status = "lewat" if sisa < 0 else "dekat"
            tanda = (t["deadline"], t.get("jam"), status)
            if self._terkirim.get(t["id"]) == tanda:
                continue             # sudah diingatkan, dan deadline/statusnya tidak berubah
            self._terkirim[t["id"]] = tanda
            judul = "Deadline terlewat!" if status == "lewat" else "Deadline sudah dekat"
            self.pengirim(judul, f"{t['nama']} ({teks_sisa(sisa)})")
            jumlah += 1
        return jumlah

    def mulai(self):
        if self._thread and self._thread.is_alive():
            return
        self._berhenti.clear()
        self._thread = threading.Thread(target=self._putar, daemon=True)
        self._thread.start()

    def berhenti(self):
        self._berhenti.set()

    def _putar(self):
        while not self._berhenti.is_set():
            try:
                self.periksa()
            except Exception as e:   # pengingat tidak boleh mematikan program
                print("Pengingat error:", e)
            self._berhenti.wait(self.selang)


# ========================================================================
# 5. LAYANAN: tambah, ubah, hapus, relasi, urungkan
# ========================================================================
BATAS_URUNGKAN = 50


class Layanan:
    def __init__(self, penyimpanan):
        self.penyimpanan = penyimpanan
        self._kunci = threading.RLock()
        self._riwayat = []          # salinan data sebelum tiap perubahan

    # ---------- membaca ----------
    def tugas(self):
        """Daftar kegiatan (salinan), urut menurut id."""
        with self._kunci:
            return copy.deepcopy(sorted(self.penyimpanan.muat()["kegiatan"], key=lambda t: t["id"]))

    def ambil(self, id_):
        for t in self.tugas():
            if t["id"] == self._id(id_):
                return t
        raise KesalahanInput("Kegiatan tidak ditemukan.")

    def bisa_urungkan(self):
        return bool(self._riwayat)

    # ---------- mengubah ----------
    def tambah(self, nama, deadline, jam=None, kepentingan=2, prasyarat=None, kategori=None):
        """Tambah kegiatan baru, kembalikan id-nya."""
        baru = {"id": None, "nama": cek_nama(nama), "deadline": cek_tanggal(deadline),
                "jam": cek_jam(jam), "kepentingan": cek_kepentingan(kepentingan),
                "kategori": cek_kategori(kategori), "prasyarat": [], "selesai": False}
        with self._kunci:
            data = self.penyimpanan.muat()
            baru["id"] = data["id_berikut"]
            baru["prasyarat"] = self._cek_prasyarat(data, baru["id"], prasyarat or [])
            self._ubah_data(data, lambda d: (d["kegiatan"].append(baru), d.update(id_berikut=baru["id"] + 1)))
            return baru["id"]

    def ubah(self, id_, nama=None, deadline=None, jam=None, kepentingan=None, prasyarat=None, selesai=None,
             kategori=None):
        with self._kunci:
            data = self.penyimpanan.muat()
            t = self._cari(data, id_)
            isian = {}
            if nama is not None:
                isian["nama"] = cek_nama(nama)
            if deadline is not None:
                isian["deadline"] = cek_tanggal(deadline)
            if jam is not None:
                isian["jam"] = cek_jam(jam)
            if kepentingan is not None:
                isian["kepentingan"] = cek_kepentingan(kepentingan)
            if kategori is not None:
                isian["kategori"] = cek_kategori(kategori)
            if prasyarat is not None:
                isian["prasyarat"] = self._cek_prasyarat(data, t["id"], prasyarat)
            if selesai is not None:
                if selesai:
                    belum = [self._cari(data, p)["nama"] for p in t["prasyarat"] if not self._cari(data, p)["selesai"]]
                    if belum:
                        raise KesalahanInput(f"'{t['nama']}' masih menunggu: {', '.join(belum)}.")
                isian["selesai"] = bool(selesai)
            self._ubah_data(data, lambda d: self._cari(d, id_).update(isian))

    def tandai_selesai(self, id_, selesai=True):
        self.ubah(id_, selesai=selesai)

    def hapus(self, id_):
        with self._kunci:
            data = self.penyimpanan.muat()
            target = self._cari(data, id_)["id"]

            def ubah(d):
                d["kegiatan"] = [t for t in d["kegiatan"] if t["id"] != target]
                for t in d["kegiatan"]:
                    t["prasyarat"] = [p for p in t["prasyarat"] if p != target]
            self._ubah_data(data, ubah)

    def hapus_semua(self):
        with self._kunci:
            data = self.penyimpanan.muat()
            self._ubah_data(data, lambda d: d.update(kegiatan=[]))

    def tambah_relasi(self, dari, ke):
        """Sisi dari -> ke: 'dari' harus selesai sebelum 'ke'."""
        with self._kunci:
            data = self.penyimpanan.muat()
            a, b = self._cari(data, dari), self._cari(data, ke)
            if a["id"] in b["prasyarat"]:
                raise KesalahanInput(f"'{a['nama']}' sudah menjadi prasyarat '{b['nama']}'.")
            prasyarat = self._cek_prasyarat(data, b["id"], b["prasyarat"] + [a["id"]])
            self._ubah_data(data, lambda d: self._cari(d, b["id"]).update(prasyarat=prasyarat))

    def hapus_relasi(self, dari, ke):
        with self._kunci:
            data = self.penyimpanan.muat()
            a, b = self._cari(data, dari), self._cari(data, ke)
            if a["id"] not in b["prasyarat"]:
                raise KesalahanInput("Relasi itu tidak ada.")
            self._ubah_data(data, lambda d: self._cari(d, b["id"])["prasyarat"].remove(a["id"]))

    def urungkan(self):
        with self._kunci:
            if not self._riwayat:
                raise KesalahanInput("Tidak ada perubahan yang bisa diurungkan.")
            self.penyimpanan.simpan(self._riwayat.pop())

    # ---------- bantu ----------
    def _ubah_data(self, data, fungsi):
        sebelum = copy.deepcopy(data)
        fungsi(data)
        self.penyimpanan.simpan(data)
        self._riwayat.append(sebelum)
        del self._riwayat[:-BATAS_URUNGKAN]

    @staticmethod
    def _id(id_):
        try:
            return int(id_)
        except (TypeError, ValueError):
            raise KesalahanInput("Id kegiatan harus berupa angka.")

    def _cari(self, data, id_):
        id_ = self._id(id_)
        for t in data["kegiatan"]:
            if t["id"] == id_:
                return t
        raise KesalahanInput(f"Kegiatan nomor {id_} tidak ditemukan.")

    def _cek_prasyarat(self, data, id_, prasyarat):
        """Validasi daftar prasyarat untuk kegiatan id_, tolak bila membentuk siklus."""
        hasil = []
        for p in prasyarat:
            p = self._id(p)
            if not any(t["id"] == p for t in data["kegiatan"]):
                raise KesalahanInput("Prasyarat yang dipilih tidak ditemukan.")
            if p == id_:
                raise KesalahanInput("Kegiatan tidak bisa menjadi prasyarat dirinya sendiri (siklus).")
            if p not in hasil:
                hasil.append(p)
        uji = [dict(t) for t in data["kegiatan"] if t["id"] != id_] + [{"id": id_, "prasyarat": hasil}]
        siklus = cari_siklus(adjacency(uji))
        if siklus:
            nama = {t["id"]: t.get("nama", "kegiatan ini") for t in data["kegiatan"]}
            jalur = " → ".join(nama.get(i, "kegiatan baru") for i in siklus)
            raise KesalahanInput(f"Ditolak karena membentuk siklus: {jalur}. Graf prasyarat harus asiklik.")
        return hasil


# ========================================================================
# 6. TAMPILAN TERMINAL (mode cli)
# ========================================================================
MENU = """
================== 🐥 BEBEK PRIORITAS ==================
 1. Lihat urutan pengerjaan       6. Tandai selesai / batal
 2. Tambah kegiatan               7. Hapus kegiatan
 3. Ubah kegiatan                 8. Analisis graf
 4. Tambah relasi prasyarat       9. Urungkan perubahan terakhir
 5. Hapus relasi prasyarat        0. Keluar
========================================================"""


def tampilkan_urutan(layanan, mode):
    an = analisis(layanan.tugas(), mode)
    if not an.byid:
        print("\nBelum ada kegiatan. Pilih menu 2 untuk menambah.")
        return
    nama = {i: t["nama"] for i, t in an.byid.items()}
    print(f"\nURUTAN PENGERJAAN (prioritas: {MODE[an.mode]})")
    print("-" * 70)
    for n, i in enumerate(an.urutan, 1):
        t = an.byid[i]
        menunggu = [nama[p] for p in t["prasyarat"] if not an.byid[p]["selesai"]]
        status = "SIAP" if i in an.siap else "menunggu: " + ", ".join(menunggu)
        skor = f"  skor {an.skor[i]}" if an.mode == "skor" else ""
        print(f"{n:>2}. [id {i}] {t['nama']}  {'★' * t['kepentingan']}  ({t.get('kategori', 'Umum')}){skor}")
        print(f"      deadline {tanggal_indo(t['deadline'])} {t['jam']} "
              f"({teks_sisa(an.sisa_jam[i])}) · {status}")
    if an.selesai:
        print("\nSUDAH SELESAI: " + ", ".join(f"{nama[i]} [id {i}]" for i in an.selesai))
    for u, v in an.konflik:
        print(f"⚠ Konflik: '{nama[u]}' deadline-nya lebih lambat dari '{nama[v]}' yang menunggunya.")


def tampilkan_analisis(layanan):
    an = analisis(layanan.tugas())
    nama = {i: t["nama"] for i, t in an.byid.items()}
    print(f"\nSimpul: {len(an.byid)}   Sisi: {len(an.sisi)}   Siap dikerjakan: {len(an.siap)}")
    print("Lintasan kritis :", " → ".join(nama[i] for i in an.kritis) or "-")
    print("Sisi berlebih   :", ", ".join(f"{nama[u]} → {nama[v]}" for u, v in an.berlebih) or "-")
    print("Konflik deadline:", ", ".join(f"{nama[u]} → {nama[v]}" for u, v in an.konflik) or "-")
    print("\nDerajat (masuk / keluar):")
    for i in sorted(an.byid):
        print(f"  [id {i}] {nama[i]}: {an.masuk[i]} / {an.keluar[i]}")


def isi_kegiatan(lama=None):
    """Tanya isian; kalau mengubah, Enter = pakai nilai lama."""
    def tanya(teks, bawaan=""):
        jawab = input(f"{teks}{f' [{bawaan}]' if bawaan else ''}: ").strip()
        return jawab or bawaan
    lama = lama or {}
    dl = lama.get("deadline")
    return dict(
        nama=tanya("Nama kegiatan", lama.get("nama", "")),
        deadline=tanya("Deadline (dd-mm-yyyy)", f"{dl[8:]}-{dl[5:7]}-{dl[:4]}" if dl else ""),
        jam=tanya("Jam (hh:mm)", lama.get("jam", "23:59")),
        kepentingan=tanya("Kepentingan 1=biasa 2=penting 3=sangat penting", str(lama.get("kepentingan", 2))),
        kategori=tanya("Kategori (Kuliah/Organisasi/Kerja/Pribadi/...)", lama.get("kategori", "Umum")),
    )


def jalankan_cli(layanan, pengingat):
    pengingat.mulai()
    mode = "deadline"
    while True:
        print(MENU)
        try:
            pilihan = input("Pilih menu: ").strip()
            if pilihan == "1":
                jawab = input("Prioritas: 1=deadline, 2=skor, 3=paling penting [1]: ").strip()
                mode = {"2": "skor", "3": "kepentingan"}.get(jawab, "deadline")
                tampilkan_urutan(layanan, mode)
            elif pilihan == "2":
                isian = isi_kegiatan()
                pra = input("Id prasyarat, pisahkan koma (kosongkan bila tidak ada): ").strip()
                id_ = layanan.tambah(**isian, prasyarat=[p for p in pra.replace(" ", "").split(",") if p])
                print(f"✓ Ditambahkan dengan id {id_}.")
            elif pilihan == "3":
                tampilkan_urutan(layanan, mode)
                id_ = input("Id kegiatan yang diubah: ")
                layanan.ubah(id_, **isi_kegiatan(layanan.ambil(id_)))
                print("✓ Diperbarui.")
            elif pilihan in ("4", "5"):
                tampilkan_urutan(layanan, mode)
                a = input("Id kegiatan yang harus SELESAI DULU : ")
                b = input("Id kegiatan yang dikerjakan SESUDAHNYA: ")
                (layanan.tambah_relasi if pilihan == "4" else layanan.hapus_relasi)(a, b)
                print("✓ Relasi diperbarui.")
            elif pilihan == "6":
                tampilkan_urutan(layanan, mode)
                t = layanan.ambil(input("Id kegiatan: "))
                layanan.ubah(t["id"], selesai=not t["selesai"])
                print("✓ Ditandai " + ("belum selesai." if t["selesai"] else "selesai."))
            elif pilihan == "7":
                tampilkan_urutan(layanan, mode)
                t = layanan.ambil(input("Id kegiatan yang dihapus: "))
                if input(f"Hapus '{t['nama']}'? (y/n): ").strip().lower().startswith("y"):
                    layanan.hapus(t["id"])
                    print("✓ Dihapus.")
            elif pilihan == "8":
                tampilkan_analisis(layanan)
            elif pilihan == "9":
                layanan.urungkan()
                print("✓ Perubahan terakhir diurungkan.")
            elif pilihan == "0":
                break
            else:
                print("Pilihan tidak dikenal.")
        except KesalahanInput as e:
            print("✗", e)
        except (KeyboardInterrupt, EOFError):
            print()
            break
    print("Sampai jumpa! 🐥")
    pengingat.berhenti()


# ========================================================================
# 7. TAMPILAN WEB: isi halaman (tab Urutan, Graf, Analisis, Cara, form)
# ========================================================================
E = html.escape
TAB = {"urutan": "Urutan", "graf": "Graf", "analisis": "Analisis", "cara": "Cara"}
STATUS = {"aktif": "Aktif", "selesai": "Selesai", "semua": "Semua"}
HARI = ["Senin", "Selasa", "Rabu", "Kamis", "Jumat", "Sabtu", "Minggu"]
BULAN = ["Januari", "Februari", "Maret", "April", "Mei", "Juni", "Juli", "Agustus", "September", "Oktober",
         "November", "Desember"]
PESAN_OK = {"tambah": "Kegiatan ditambahkan. Kwek!", "ubah": "Kegiatan diperbarui.", "hapus": "Kegiatan dihapus.",
            "selesai": "Status kegiatan diperbarui.", "relasi": "Relasi prasyarat ditambahkan.",
            "relasi_hapus": "Relasi prasyarat dihapus.", "urungkan": "Perubahan terakhir diurungkan.",
            "hapus_semua": "Semua kegiatan dihapus. Masih bisa diurungkan."}

FONT = ('<link rel="preconnect" href="https://fonts.googleapis.com">'
        '<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Baloo+2:wght@600;700;800&amp;'
        'family=Nunito:wght@400;600;700;800&amp;display=swap">')

CSS = """
:root{--latar:#fff7e3;--kartu:#ffffff;--kartu2:#fff0c7;--isian:#fffdf6;--teks:#3b3022;--redup:#7f7360;--garis:#f1e2b8;
--kuning:#ffd451;--kuning2:#ffc83a;--coklat:#3a2a10;--coklat2:#8a4f0c;--oranye:#ff8a4c;--air:#d6efff;--hijau:#2f9a5e;--hijau2:#e2f6ea;
--merah:#d9473a;--merah2:#fde4e0;--angka:#c27400;--bayang:0 10px 24px -16px rgba(90,60,10,.45)}
[data-tema=gelap]{--latar:#131a2e;--kartu:#1e2643;--kartu2:#2b3456;--isian:#1c2440;--teks:#f2f4fb;--redup:#a3abc6;--garis:#2e3961;
--hijau:#6fd39a;--hijau2:#1f3b37;--merah:#ff8277;--merah2:#45273a;--angka:#ffc83a;--bayang:0 10px 24px -16px rgba(0,0,0,.7)}
*{box-sizing:border-box}
html{background:var(--latar)}
body{margin:0;background:var(--latar);color:var(--teks);font-family:Nunito,"Segoe UI",system-ui,sans-serif;line-height:1.5;
padding:16px 16px 120px}
.app{max-width:720px;margin:auto}
a{color:inherit}
.judul-baloo,h1,h2{font-family:"Baloo 2",Nunito,sans-serif}
/* ---------- kartu kuning di atas ---------- */
.hero{position:relative;background:var(--kuning);color:var(--coklat);border-radius:28px;padding:20px 22px 18px;box-shadow:var(--bayang)}
.hero-atas{display:flex;gap:16px;align-items:center;padding-right:58px}.hero .bebek{width:104px;flex:none}
.salam{font-family:"Baloo 2",sans-serif;font-weight:700;color:var(--coklat2);font-size:1rem;line-height:1.2}
.hero h1{margin:0;font-size:1.9rem;line-height:1.15;font-weight:800}
.ringkas{font-weight:600;font-size:1.02rem}
.tema{position:absolute;top:18px;right:18px;width:52px;height:52px;border-radius:50%;background:#fff8dd;display:grid;place-items:center;
text-decoration:none;font-size:1.35rem;color:var(--coklat)}
.progres{display:flex;align-items:center;gap:10px;margin-top:10px;font-weight:800}
.jalur{position:relative;flex:1;height:16px;background:var(--air);border-radius:99px}
.jalur .isi{position:absolute;left:0;top:0;bottom:0;background:#9ad7ff;border-radius:99px}
.jalur .bebek-kecil{position:absolute;top:-24px;width:52px;transform:translateX(-26px)}
.bintang{font-size:1.1rem}
/* ---------- pilihan berbentuk pil ---------- */
.seg{display:flex;background:var(--kartu2);border-radius:99px;padding:5px;margin-top:14px;gap:4px}
.seg a{flex:1;text-align:center;padding:9px 6px;border-radius:99px;text-decoration:none;font-weight:800;color:var(--teks)}
.seg a.aktif{background:var(--kuning2);color:var(--coklat)}
.cari{display:flex;gap:10px;margin-top:12px}
.cari input{flex:1;min-width:0}.cari select{width:190px}
input[type=text],input[type=search],input[type=date],input[type=time],select{font:inherit;font-size:16px;color:var(--teks);background:var(--isian);
border:1px solid var(--garis);border-radius:16px;padding:12px 16px;width:100%}
input::placeholder{color:var(--redup)}
input:focus,select:focus{outline:2px solid var(--kuning2);outline-offset:1px}
[data-tema=gelap] input[type=date],[data-tema=gelap] input[type=time]{color-scheme:dark}
button,.tombol{font:inherit;font-weight:800;border:0;border-radius:99px;padding:11px 20px;cursor:pointer;background:var(--kuning2);
color:var(--coklat);text-decoration:none;display:inline-block;text-align:center}
.tombol.abu,button.abu{background:var(--kartu2);color:var(--teks)}
button.merah{background:var(--merah);color:#fff}
/* ---------- pesan ---------- */
.ok,.galat,.awas{border-radius:18px;padding:12px 16px;margin-top:14px;font-weight:700}
.ok{background:var(--hijau2);color:var(--hijau)}.galat{background:var(--merah2);color:var(--merah)}
.awas{background:var(--kartu);border:2px solid var(--oranye);font-weight:600}.awas b{color:var(--oranye)}
/* ---------- daftar kegiatan ---------- */
ol.daftar{list-style:none;padding:0;margin:14px 0 0}
.tugas{display:grid;grid-template-columns:44px 1fr auto;gap:12px;align-items:center;background:var(--kartu);border-radius:22px;
padding:14px 14px 14px 12px;margin-bottom:12px;box-shadow:var(--bayang);border-left:6px solid transparent}
.tugas.siap{border-left-color:var(--kuning2)}.tugas.telat{border-left-color:var(--merah)}.tugas.beres{opacity:.7}
.no{width:40px;height:40px;border-radius:50%;background:var(--kartu2);display:grid;place-items:center;font-weight:800;font-family:"Baloo 2",sans-serif;font-size:1.15rem}
.siap .no{background:var(--kuning2);color:var(--coklat)}.telat .no{background:var(--merah);color:#fff}
.nama{font-weight:800;font-size:1.08rem}.beres .nama{text-decoration:line-through}
.chips{display:flex;flex-wrap:wrap;gap:6px;margin-top:4px}
.chip{font-size:.8rem;font-weight:700;border-radius:99px;padding:2px 10px;background:var(--kartu2);color:var(--teks)}
.chip.kuning{background:var(--kuning2);color:var(--coklat)}.chip.hijau{background:var(--hijau2);color:var(--hijau)}
.chip.merah{background:var(--merah2);color:var(--merah)}.chip.oranye{background:rgba(255,138,76,.18);color:var(--oranye)}
.info{font-size:.88rem;color:var(--redup);margin-top:4px}
.aksi{display:flex;gap:8px}.aksi form{margin:0}
.bulat{width:42px;height:42px;padding:0;border-radius:50%;display:grid;place-items:center;font-size:1.05rem;background:var(--kartu2);color:var(--teks);text-decoration:none}
.bulat.ya{background:var(--hijau);color:#fff}
.kosong{text-align:center;color:var(--redup);padding:30px 10px 10px;font-size:1.08rem}.kosong .bebek{width:190px;display:block;margin:0 auto 10px}
.bawah{display:flex;flex-wrap:wrap;gap:10px;align-items:center;justify-content:center;margin-top:16px}.bawah form{display:flex;gap:10px;align-items:center;margin:0}
.cek{display:inline-flex;gap:6px;align-items:center;font-weight:600;margin:4px 14px 4px 0}
/* ---------- kartu umum ---------- */
.kartu{background:var(--kartu);border-radius:24px;padding:18px 20px;margin-top:16px;box-shadow:var(--bayang)}
.kartu h2{margin:0 0 8px;font-size:1.35rem;line-height:1.2}.kartu h3{margin:16px 0 6px}
.meta{color:var(--redup);font-size:.9rem}
label.isian{display:block;font-weight:800;margin:14px 0 6px}
.grid{display:grid;grid-template-columns:1fr 1fr;gap:12px}
.angka{display:grid;grid-template-columns:repeat(4,1fr);gap:10px}.angka div{background:var(--kartu2);border-radius:18px;padding:12px;font-size:.88rem;font-weight:700}
.angka b{display:block;font-family:"Baloo 2",sans-serif;font-size:2rem;line-height:1.1;color:var(--angka)}
.rantai{display:flex;flex-wrap:wrap;gap:6px;align-items:center}.rantai span.chip{font-size:.9rem;padding:4px 12px}
table{border-collapse:collapse;width:100%}td,th{padding:9px 8px;border-bottom:1px solid var(--garis);text-align:left}th{color:var(--redup);font-size:.85rem}
.rumus{background:var(--kartu2);border-radius:16px;padding:12px 16px;margin-top:10px}
.svg{overflow-x:auto;margin:4px -6px}.svg svg{display:block;max-width:100%;height:auto}
.g-sisi{fill:none;stroke:var(--redup);stroke-width:2}.g-kritis{fill:none;stroke:var(--oranye);stroke-width:3.5}
.g-lebih{fill:none;stroke:var(--redup);stroke-width:1.6;stroke-dasharray:6 5;opacity:.7}
.g-simpul{fill:var(--kartu2);stroke:var(--garis);stroke-width:2}.g-siap{fill:var(--kuning2);stroke:var(--kuning2)}
.g-beres{fill:var(--kartu);stroke:var(--garis);opacity:.6}.g-telat{stroke:var(--merah);stroke-width:3}
.g-teks{fill:var(--teks);font-weight:800;font-size:13px;font-family:Nunito,sans-serif}.g-siap-teks{fill:var(--coklat)}
.g-sub{fill:var(--redup);font-size:11px;font-family:Nunito,sans-serif}.g-siap-sub{fill:var(--coklat2)}
.g-panah{fill:var(--redup)}.g-panah-k{fill:var(--oranye)}
/* ---------- navigasi bawah ---------- */
.nav{position:fixed;left:0;right:0;bottom:0;background:var(--kartu);border-top:1px solid var(--garis);z-index:5}
.nav .dalam{max-width:720px;margin:auto;display:grid;grid-template-columns:repeat(5,1fr);align-items:end;padding:8px 6px 10px}
.nav a{display:flex;flex-direction:column;align-items:center;gap:2px;text-decoration:none;font-weight:800;font-size:.9rem;color:var(--redup)}
.nav a.aktif{color:var(--oranye)}.nav svg{width:26px;height:26px}
.nav a.fab{width:76px;height:76px;margin:-40px auto 0;border-radius:50%;background:var(--kuning2);color:var(--coklat);justify-content:center;
box-shadow:0 10px 20px -8px rgba(0,0,0,.45);border:6px solid var(--latar)}
.nav a.fab svg{width:30px;height:30px}
@media(max-width:560px){body{padding:12px 12px 120px}.hero{padding:16px 16px 14px}.hero-atas{gap:10px;padding-right:40px}.hero .bebek{width:70px}.hero h1{font-size:1.35rem}.ringkas{font-size:.9rem}.salam{font-size:.9rem}.tema{width:44px;height:44px;top:14px;right:14px}
.cari select{width:120px}.tugas{grid-template-columns:40px 1fr}.aksi{grid-column:1/-1;justify-content:flex-end}.grid{grid-template-columns:1fr}
.angka{grid-template-columns:1fr 1fr}.seg a{font-size:.92rem}}
"""


def bebek(kelas="bebek", air=True):
    """Ilustrasi bebek kecil (SVG buatan sendiri)."""
    genangan = '<ellipse cx="62" cy="96" rx="58" ry="8" fill="#d6efff"/>' if air else ""
    return (f'<svg class="{kelas}" viewBox="0 0 130 104" aria-hidden="true">{genangan}'
            '<path d="M18 64 L6 56 L14 70 Z" fill="#f2b41e" stroke="#d99a0f" stroke-width="2" stroke-linejoin="round"/>'
            '<ellipse cx="54" cy="70" rx="42" ry="24" fill="#ffd34d" stroke="#d99a0f" stroke-width="3"/>'
            '<path d="M38 66 Q56 88 76 66 Z" fill="#f5b82e"/>'
            '<ellipse cx="46" cy="92" rx="9" ry="4" fill="#ff8a4c"/><ellipse cx="66" cy="92" rx="9" ry="4" fill="#ff8a4c"/>'
            '<circle cx="84" cy="38" r="24" fill="#ffd34d" stroke="#d99a0f" stroke-width="3"/>'
            '<path d="M80 15 Q78 6 86 8" fill="none" stroke="#d99a0f" stroke-width="3" stroke-linecap="round"/>'
            '<ellipse cx="114" cy="42" rx="15" ry="8" fill="#ff8a4c"/>'
            '<circle cx="93" cy="34" r="5" fill="#222"/><circle cx="94.5" cy="32.5" r="1.6" fill="#fff"/>'
            '<ellipse cx="80" cy="46" rx="6" ry="4" fill="#ffb3c1" opacity=".8"/></svg>')


IKON = {
    "urutan": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round"><path d="M4 6h16M4 12h16M4 18h16"/></svg>',
    "graf": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"><circle cx="6" cy="6" r="2.5"/><circle cx="18" cy="6" r="2.5"/><circle cx="12" cy="18" r="2.5"/><path d="M7.5 8l3.5 7.5M16.5 8L13 15.5"/></svg>',
    "tambah": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="3.2" stroke-linecap="round"><path d="M12 5v14M5 12h14"/></svg>',
    "analisis": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4"><rect x="3.5" y="4" width="17" height="16" rx="2"/><path d="M8 8v8M12 8v8M16 8v8"/></svg>',
    "cara": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"><circle cx="12" cy="12" r="9.5"/><path d="M12 11v6"/><circle cx="12" cy="7.5" r=".6" fill="currentColor"/></svg>',
}


def salam(jam):
    if 4 <= jam < 10:
        return "pagi"
    if 10 <= jam < 15:
        return "siang"
    if 15 <= jam < 18:
        return "sore"
    return "malam"


class Tampilan:
    def __init__(self, layanan, pengingat, token):
        self.layanan, self.pengingat, self.token = layanan, pengingat, token

    def _token(self):
        return f'<input type="hidden" name="token" value="{self.token}">'

    def _form(self, rute, isi_tombol, kelas="bulat", judul="", **isian):
        tersembunyi = "".join(f'<input type="hidden" name="{E(k)}" value="{E(str(v))}">' for k, v in isian.items())
        return (f'<form method="post" action="{rute}">{self._token()}{tersembunyi}'
                f'<button class="{kelas}" title="{E(judul)}" aria-label="{E(judul)}">{isi_tombol}</button></form>')

    # ---------- kerangka halaman ----------
    def kerangka(self, tab, isi, tema="gelap", kembali="/", ok=None, galat=None):
        sekarang = datetime.now()
        tugas = self.layanan.tugas()
        aktif = [t for t in tugas if not t["selesai"]]
        selesai = len(tugas) - len(aktif)
        mendesak = len(self.pengingat.mendesak())
        persen = (selesai / len(tugas) * 100) if tugas else 0
        ke = "terang" if tema == "gelap" else "gelap"
        nav = []
        for k in ("urutan", "graf", "tambah", "analisis", "cara"):
            if k == "tambah":
                nav.append(f'<a class="fab" href="/form" aria-label="Tambah kegiatan">{IKON[k]}</a>')
            else:
                nav.append(f'<a href="/?tab={k}" class="{"aktif" if k == tab else ""}">{IKON[k]}{TAB[k]}</a>')
        return f"""<!DOCTYPE html><html lang="id" data-tema="{tema}"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1"><title>Bebek Prioritas</title>{FONT}<style>{CSS}</style></head><body><div class="app">
<section class="hero">
<a class="tema" href="/tema?ke={ke}&amp;kembali={E(kembali)}" title="Ganti tema" aria-label="Ganti tema">{'☾' if tema == 'gelap' else '☀'}</a>
<div class="hero-atas">{bebek()}<div><div class="salam">Kwek! Selamat {salam(sekarang.hour)}</div>
<h1>{HARI[sekarang.weekday()]}, {sekarang.day} {BULAN[sekarang.month - 1]}</h1>
<div class="ringkas">{len(aktif)} aktif · {mendesak} mendesak · {selesai} selesai</div></div></div>
<div class="progres"><span>{selesai}/{len(tugas)}</span><div class="jalur"><div class="isi" style="width:{persen:.0f}%"></div>
<div class="bebek-kecil" style="left:max(26px, {persen:.0f}%)">{bebek("", False)}</div></div><span class="bintang">★</span></div>
</section>
{f'<div class="ok">✓ {E(ok)}</div>' if ok else ''}{f'<div class="galat">✗ {E(galat)}</div>' if galat else ''}
{isi}</div>
<nav class="nav"><div class="dalam">{"".join(nav)}</div></nav></body></html>"""

    # ---------- tab Urutan ----------
    def urutan(self, mode="deadline", status="aktif", q="", kat=""):
        tugas = self.layanan.tugas()
        an = analisis(tugas, mode)
        status = status if status in STATUS else "aktif"
        nama = {t["id"]: t["nama"] for t in tugas}
        kategori = sorted({t.get("kategori", "Umum") for t in tugas})

        def tautan(**ubah):
            p = {"tab": "urutan", "mode": an.mode, "status": status, "q": q, "kat": kat, **ubah}
            return "/?" + "&amp;".join(f"{k}={E(str(v))}" for k, v in p.items() if v)

        isi = ['<div class="seg">' + "".join(f'<a href="{tautan(mode=k)}" class="{"aktif" if k == an.mode else ""}">{v}</a>'
                                              for k, v in MODE.items()) + "</div>"]
        opsi = '<option value="">Semua kategori</option>' + "".join(
            f'<option{" selected" if k == kat else ""}>{E(k)}</option>' for k in kategori)
        isi.append(f"""<form class="cari" method="get" action="/"><input type="hidden" name="tab" value="urutan">
<input type="hidden" name="mode" value="{an.mode}"><input type="hidden" name="status" value="{status}">
<input type="search" name="q" value="{E(q)}" placeholder="Cari kegiatan..." aria-label="Cari kegiatan">
<select name="kat" aria-label="Kategori">{opsi}</select><button class="abu">Cari</button></form>""")
        isi.append('<div class="seg">' + "".join(f'<a href="{tautan(status=k)}" class="{"aktif" if k == status else ""}">{v}</a>'
                                                 for k, v in STATUS.items()) + "</div>")
        mendesak = self.pengingat.mendesak()
        if mendesak and status != "selesai":
            isi.append('<div class="awas">⏰ ' + "<br>⏰ ".join(
                f"<b>{E(t['nama'])}</b>: {E(teks_sisa(s))}" for t, s in mendesak) + "</div>")

        ids = (an.urutan if status == "aktif" else an.selesai if status == "selesai" else an.urutan + an.selesai)
        cocok = [i for i in ids if q.lower() in an.byid[i]["nama"].lower() and (not kat or an.byid[i].get("kategori", "Umum") == kat)]
        if not cocok:
            teks = ("Kolamnya masih sepi. Tekan tombol + untuk mulai." if not tugas else
                    "Tidak ada kegiatan yang cocok." if (q or kat) else
                    "Belum ada yang selesai. Semangat!" if status == "selesai" else "Semua beres! Waktunya berenang santai. 🎉")
            isi.append(f'<div class="kosong">{bebek()}{teks}</div>')
        else:
            isi.append('<ol class="daftar">')
            for i in cocok:
                isi.append(self._kartu_kegiatan(an, i, nama))
            isi.append("</ol>")
        if an.konflik and status != "selesai":
            isi.append('<div class="awas">⚠️ <b>Konflik deadline</b>: prasyarat ini deadline-nya lebih lambat dari kegiatan '
                       'yang menunggunya.<br>' + "<br>".join(
                           f"• {E(nama[u])} ({tanggal_indo(an.byid[u]['deadline'])}) → {E(nama[v])} "
                           f"({tanggal_indo(an.byid[v]['deadline'])})" for u, v in an.konflik) + "</div>")
        bawah = []
        if self.layanan.bisa_urungkan():
            bawah.append(self._form("/urungkan", "↶ Urungkan", "abu", "Urungkan perubahan terakhir"))
        if tugas:
            bawah.append(f'<form method="post" action="/hapus-semua">{self._token()}<label class="cek">'
                         '<input type="checkbox" name="yakin" value="ya"> yakin</label><button class="merah">Hapus semua</button></form>')
        if bawah:
            isi.append(f'<div class="bawah">{"".join(bawah)}</div>')
        return "".join(isi)

    def _kartu_kegiatan(self, an, i, nama):
        t = an.byid[i]
        if t["selesai"]:
            kelas, nomor = "beres", "✓"
            chips = f'<span class="chip">{E(t.get("kategori", "Umum"))}</span><span class="chip">{"★" * t["kepentingan"]}</span>'
            info = f"{tanggal_indo(t['deadline'])}, {E(t['jam'])} · selesai"
            aksi = (self._form("/selesai", "↶", "bulat", "Batalkan selesai", id=i, nilai=0)
                    + self._form("/hapus", "🗑", "bulat", "Hapus", id=i))
        else:
            sisa = an.sisa_jam[i]
            telat = sisa < 0
            kelas = "telat" if telat else "siap" if i in an.siap else "tunggu"
            nomor = an.urutan.index(i) + 1
            warna = "merah" if telat else "oranye" if sisa <= self.pengingat.batas_jam else ""
            chips = (f'<span class="chip">{E(t.get("kategori", "Umum"))}</span>'
                     f'<span class="chip" title="{LABEL_KEPENTINGAN[t["kepentingan"]]}">{"★" * t["kepentingan"]}</span>'
                     f'<span class="chip {warna}">{E(teks_sisa(sisa))}</span>')
            if an.mode == "skor":
                chips += f'<span class="chip kuning">skor {an.skor[i]}</span>'
            menunggu = [nama[p] for p in t["prasyarat"] if p in nama and not an.byid[p]["selesai"]]
            keadaan = "siap dikerjakan" if i in an.siap else "menunggu " + ", ".join(menunggu)
            info = f"{tanggal_indo(t['deadline'])}, {E(t['jam'])} · {E(keadaan)}"
            aksi = (self._form("/selesai", "✓", "bulat ya", "Tandai selesai", id=i, nilai=1) if i in an.siap else "")
            aksi += (f'<a class="bulat" href="/form?id={i}" title="Ubah" aria-label="Ubah">✎</a>'
                     + self._form("/hapus", "🗑", "bulat", "Hapus", id=i))
        return (f'<li class="tugas {kelas}"><div class="no">{nomor}</div><div><div class="nama">{E(t["nama"])}</div>'
                f'<div class="chips">{chips}</div><div class="info">{info}</div></div><div class="aksi">{aksi}</div></li>')

    # ---------- tab Graf ----------
    def graf(self):
        tugas = self.layanan.tugas()
        an = analisis(tugas)
        nama = {t["id"]: t["nama"] for t in tugas}
        opsi = "".join(f'<option value="{t["id"]}">{E(t["nama"])}</option>' for t in tugas)
        isi = [f'<div class="kartu"><h2>Graf prasyarat</h2><div class="svg">{self._svg(an)}</div>'
               '<p class="meta">Kuning = siap dikerjakan · garis oranye tebal = lintasan kritis · '
               'garis putus-putus = sisi berlebih (transitif) · tepi merah = terlambat</p></div>']
        isi.append(f"""<div class="kartu"><h2>Tambah relasi</h2>
<form method="post" action="/relasi/tambah">{self._token()}<div class="grid">
<div><label class="isian" for="a">Harus selesai dulu</label><select id="a" name="a">{opsi}</select></div>
<div><label class="isian" for="b">sebelum</label><select id="b" name="b">{opsi}</select></div></div>
<div class="bawah" style="justify-content:flex-start"><button>Tambah relasi</button></div></form>""")
        if an.sisi:
            isi.append('<h3>Daftar relasi (sisi)</h3><table>')
            for u, v in sorted(an.sisi):
                catatan = ('<span class="chip">berlebih</span>' if (u, v) in an.berlebih else
                           '<span class="chip merah">konflik</span>' if (u, v) in an.konflik else "")
                isi.append(f"<tr><td>{E(nama[u])} → {E(nama[v])} {catatan}</td>"
                           f"<td style='width:56px'>{self._form('/relasi/hapus', '🗑', 'bulat', 'Hapus relasi', a=u, b=v)}</td></tr>")
            isi.append("</table>")
        else:
            isi.append('<p class="meta">Belum ada relasi.</p>')
        isi.append("</div>")
        return "".join(isi)

    def _svg(self, an):
        if not an.byid:
            return f'<div class="kosong">{bebek()}Graf muncul setelah ada kegiatan.</div>'
        kolom = {}
        for i in sorted(an.byid):
            kolom.setdefault(an.level.get(i, 0), []).append(i)
        for lv in kolom:
            kolom[lv].sort(key=lambda i: (an.byid[i]["deadline"], i))
        lebar, tinggi, jx, jy = 160, 54, 210, 76
        maks = max(len(v) for v in kolom.values())
        W, H = 20 + len(kolom) * jx - (jx - lebar) + 20, 24 + maks * jy
        pos = {}
        for c, lv in enumerate(sorted(kolom)):
            geser = (maks - len(kolom[lv])) * jy / 2
            for r, i in enumerate(kolom[lv]):
                pos[i] = (20 + c * jx, 14 + geser + r * jy)
        kritis = set(zip(an.kritis, an.kritis[1:]))

        def sebar(kunci):
            titik = {}
            for simpul in {s[kunci] for s in an.sisi}:
                grup = sorted((s for s in an.sisi if s[kunci] == simpul), key=lambda s: pos[s[1 - kunci]][1])
                for n, s in enumerate(grup, 1):
                    titik[s] = tinggi * n / (len(grup) + 1)
            return titik
        yk, ym = sebar(0), sebar(1)
        s = [f'<svg viewBox="0 0 {W} {H}" width="{W}" role="img" aria-label="Graf prasyarat kegiatan"><defs>'
             '<marker id="p" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path class="g-panah" d="M0 0L10 5L0 10z"/></marker>'
             '<marker id="pk" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path class="g-panah-k" d="M0 0L10 5L0 10z"/></marker></defs>']
        for u, v in an.sisi:
            (x1, y1), (x2, y2) = pos[u], pos[v]
            x1, y1, x2, y2 = x1 + lebar, y1 + yk[(u, v)], x2 - 2, y2 + ym[(u, v)]
            kelas, panah = ("g-kritis", "pk") if (u, v) in kritis else ("g-lebih", "p") if (u, v) in an.berlebih else ("g-sisi", "p")
            s.append(f'<path class="{kelas}" d="M{x1} {y1} C{x1 + 40} {y1} {x2 - 40} {y2} {x2} {y2}" marker-end="url(#{panah})"/>')
        for i, (x, y) in pos.items():
            t = an.byid[i]
            siap = i in an.siap
            kelas = "g-simpul" + (" g-beres" if t["selesai"] else " g-siap" if siap else "")
            if not t["selesai"] and an.sisa_jam.get(i, 1) < 0:
                kelas += " g-telat"
            label = t["nama"] if len(t["nama"]) <= 20 else t["nama"][:19] + "…"
            sub = "selesai" if t["selesai"] else f"#{an.urutan.index(i) + 1} · {tanggal_indo(t['deadline'])}"
            s.append(f'<rect class="{kelas}" x="{x}" y="{y}" width="{lebar}" height="{tinggi}" rx="16"/>'
                     f'<text class="g-teks{" g-siap-teks" if siap else ""}" x="{x + lebar / 2}" y="{y + 22}" text-anchor="middle">{E(label)}</text>'
                     f'<text class="g-sub{" g-siap-sub" if siap else ""}" x="{x + lebar / 2}" y="{y + 40}" text-anchor="middle">{E(sub)}</text>')
        s.append("</svg>")
        return "".join(s)

    # ---------- tab Analisis ----------
    def analisis(self):
        tugas = self.layanan.tugas()
        an = analisis(tugas)
        nama = {t["id"]: t["nama"] for t in tugas}
        sumber = [i for i in an.byid if an.masuk[i] == 0]
        isi = [f"""<div class="kartu"><h2>Ringkasan graf</h2><div class="angka">
<div><b>{len(an.byid)}</b>simpul</div><div><b>{len(an.sisi)}</b>sisi</div><div><b>{len(sumber)}</b>sumber</div><div><b>{len(an.siap)}</b>siap</div></div>
<h3>Lintasan kritis</h3>"""]
        isi.append('<div class="rantai">' + ' <span>→</span> '.join(f'<span class="chip kuning">{E(nama[i])}</span>' for i in an.kritis)
                   + f'</div><p class="meta">Rantai prasyarat terpanjang ({len(an.kritis)} kegiatan). Kalau satu molor, semua sesudahnya ikut molor.</p>'
                   if an.kritis else '<p class="meta">Belum ada rantai prasyarat.</p>')
        isi.append("<h3>Konflik deadline</h3>")
        isi.append("<br>".join(f"• {E(nama[u])} → {E(nama[v])}: prasyarat deadline-nya {tanggal_indo(an.byid[u]['deadline'])}, "
                               f"padahal {E(nama[v])} deadline-nya {tanggal_indo(an.byid[v]['deadline'])}" for u, v in an.konflik)
                   or '<p class="meta">Tidak ada. Semua prasyarat deadline-nya lebih awal. 👍</p>')
        isi.append("<h3>Sisi berlebih (reduksi transitif)</h3>")
        isi.append("<br>".join(f"• {E(nama[u])} → {E(nama[v])} (sudah tercapai lewat jalur lain)" for u, v in an.berlebih)
                   or '<p class="meta">Tidak ada sisi berlebih.</p>')
        isi.append("</div>")
        if tugas:
            isi.append('<div class="kartu"><h2>Derajat tiap simpul</h2><table><tr><th>Kegiatan</th><th>Masuk</th><th>Keluar</th><th>Level</th></tr>')
            for i in sorted(an.byid, key=lambda i: (an.level.get(i, 0), i)):
                isi.append(f"<tr><td>{E(nama[i])}</td><td>{an.masuk[i]}</td><td>{an.keluar[i]}</td><td>{an.level.get(i, 0)}</td></tr>")
            isi.append(f"</table><p class='meta'>Derajat masuk = jumlah prasyarat, derajat keluar = jumlah kegiatan yang menunggu. "
                       f"Total derajat masuk = total derajat keluar = jumlah sisi = {len(an.sisi)}.</p></div>")
        return "".join(isi)

    # ---------- tab Cara ----------
    def cara(self):
        return """<div class="kartu"><h2>Cara pakai</h2><ol>
<li>Tekan tombol <b>+</b> di bawah, isi nama, deadline, jam, kategori, dan tingkat kepentingan.</li>
<li>Kalau kegiatan itu baru bisa dikerjakan setelah kegiatan lain, centang kegiatan tersebut di bagian <b>Prasyarat</b>
(atau tambahkan lewat tab <b>Graf</b>).</li>
<li>Buka <b>Urutan</b> dan kerjakan dari nomor 1. Pilih prioritas <b>Deadline</b>, <b>Skor</b>, atau <b>Penting</b>.</li>
<li>Tekan <b>✓</b> kalau sudah selesai. Salah tekan? Pakai <b>↶ Urungkan</b>.</li>
<li>Kegiatan yang deadline-nya tinggal 24 jam atau sudah lewat dihitung <b>mendesak</b> dan diingatkan.</li></ol>
<div class="rumus"><b>Skor</b> (0-100) = 10 × bintang + mendesaknya deadline (maks. 50) + 5 × jumlah kegiatan yang menunggu (maks. 20)</div></div>
<div class="kartu"><h2>Matematika diskritnya</h2>
<p><b>Graf berarah:</b> setiap kegiatan adalah <b>simpul</b>, prasyarat adalah <b>sisi berarah</b> u → v ("u harus selesai sebelum v").</p>
<p><b>Asiklik (DAG):</b> prasyarat tidak boleh melingkar. Setiap relasi baru diperiksa dengan <b>DFS</b>; kalau ada siklus, ditolak.</p>
<p><b>Pengurutan topologis (algoritma Kahn):</b> ambil kegiatan yang derajat masuknya 0, kerjakan, lalu kurangi derajat masuk
penerusnya. Di antara yang siap, dipilih sesuai prioritas.</p>
<p><b>Konflik deadline:</b> sisi u → v dengan deadline u lebih lambat dari v.</p>
<p><b>Reduksi transitif:</b> sisi u → v berlebih kalau v tetap tercapai dari u lewat jalur lain.</p>
<p><b>Lintasan kritis:</b> lintasan terpanjang di DAG (rantai prasyarat paling panjang).</p></div>
<div class="kartu"><h2>Menjalankan program</h2><div class="rumus"><code>python bebek_prioritas.py</code> web di laptop<br>
<code>python bebek_prioritas.py --lan</code> bisa dibuka dari HP di Wi-Fi yang sama<br><code>python bebek_prioritas.py cli</code> tampilan terminal<br>
<code>python bebek_prioritas.py cek</code> cek deadline sekali</div></div>"""

    # ---------- form tambah / ubah ----------
    def form(self, id_=None, isian=None):
        tugas = self.layanan.tugas()
        t = next((x for x in tugas if x["id"] == id_), None) if id_ else None
        isian = isian or (t and {"nama": t["nama"], "deadline": t["deadline"], "jam": t["jam"],
                                 "kepentingan": str(t["kepentingan"]), "kategori": t.get("kategori", "Umum"),
                                 "prasyarat": [str(p) for p in t["prasyarat"]]}) or {}
        pilih = [x for x in tugas if not t or x["id"] != t["id"]]
        cek = "".join(f'<label class="cek"><input type="checkbox" name="prasyarat" value="{x["id"]}"'
                      f'{" checked" if str(x["id"]) in isian.get("prasyarat", []) else ""}> {E(x["nama"])}</label>' for x in pilih)
        kp = isian.get("kepentingan", "2")
        opsi = "".join(f'<option value="{k}"{" selected" if str(k) == kp else ""}>{"★" * k} {v}</option>'
                       for k, v in LABEL_KEPENTINGAN.items())
        saran = sorted(set(SARAN_KATEGORI) | {x.get("kategori", "Umum") for x in tugas})
        return f"""<form class="kartu" method="post" action="/simpan">{self._token()}
<input type="hidden" name="id" value="{t['id'] if t else ''}">
<h2>{'Ubah kegiatan' if t else 'Kegiatan baru'}</h2>
<label class="isian" for="nama">Nama kegiatan</label><input type="text" id="nama" name="nama" maxlength="80" value="{E(isian.get('nama', ''))}" placeholder="contoh: Laporan basis data" required>
<div class="grid"><div><label class="isian" for="deadline">Deadline</label><input type="date" id="deadline" name="deadline" value="{E(isian.get('deadline', ''))}" required></div>
<div><label class="isian" for="jam">Jam</label><input type="time" id="jam" name="jam" value="{E(isian.get('jam', '23:59'))}"></div>
<div><label class="isian" for="kategori">Kategori</label><input type="text" id="kategori" name="kategori" list="saran" maxlength="30" value="{E(isian.get('kategori', 'Umum'))}">
<datalist id="saran">{"".join(f'<option value="{E(k)}">' for k in saran)}</datalist></div>
<div><label class="isian" for="kepentingan">Kepentingan</label><select id="kepentingan" name="kepentingan">{opsi}</select></div></div>
<label class="isian">Prasyarat (harus selesai sebelum kegiatan ini)</label><div>{cek or '<span class="meta">Belum ada kegiatan lain.</span>'}</div>
<div class="bawah" style="justify-content:flex-start"><button>Simpan</button><a class="tombol abu" href="/?tab=urutan">Batal</a></div></form>"""


# ========================================================================
# 8. SERVER WEB
# ========================================================================
def ip_lan():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("10.255.255.255", 1))        # tidak benar-benar mengirim data
        return s.getsockname()[0]
    except OSError:
        return "127.0.0.1"
    finally:
        s.close()


def buat_handler(layanan, pengingat, token, lan):
    tampil = Tampilan(layanan, pengingat, token)
    host_boleh = {"127.0.0.1", "localhost", "::1"}

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        # ---------- bantu ----------
        def _tema(self):
            kue = SimpleCookie(self.headers.get("Cookie") or "")
            return "terang" if kue.get("tema") and kue["tema"].value == "terang" else "gelap"

        def _halaman(self, kode, tab, isi, ok=None, galat=None):
            self._kirim(kode, tampil.kerangka(tab, isi, self._tema(), self.path, ok, galat))

        def _kirim(self, kode, isi, lokasi=None, kue=None):
            data = isi.encode("utf-8")
            self.send_response(kode)
            if lokasi:
                self.send_header("Location", lokasi)
            if kue:
                self.send_header("Set-Cookie", kue)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Frame-Options", "DENY")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("Content-Security-Policy",
                             "default-src 'none'; style-src 'unsafe-inline' https://fonts.googleapis.com; "
                             "font-src https://fonts.gstatic.com; img-src data:; form-action 'self'")
            self.end_headers()
            self.wfile.write(data)

        def _host_aman(self):
            host = (self.headers.get("Host") or "").strip().lower()
            if host.startswith("["):
                host = host[1:host.find("]")]
            elif host.count(":") == 1:
                host = host.split(":")[0]
            if host in host_boleh:
                return True
            if lan:
                try:
                    return ipaddress.ip_address(host).is_private
                except ValueError:
                    return False
            return False

        def _alihkan(self, tab, ok):
            self._kirim(303, "", "/?" + urlencode({"tab": tab, "ok": ok}))

        # ---------- GET ----------
        def do_GET(self):
            if not self._host_aman():
                return self._kirim(403, "Akses ditolak.")
            url = urlparse(self.path)
            q = {k: v[0] for k, v in parse_qs(url.query).items()}
            if url.path == "/tema":
                tema = "terang" if q.get("ke") == "terang" else "gelap"
                kembali = q.get("kembali", "/")
                if not kembali.startswith("/") or kembali.startswith("//"):
                    kembali = "/"
                return self._kirim(303, "", kembali, f"tema={tema}; Path=/; Max-Age=31536000; SameSite=Lax")
            if url.path == "/form":
                id_ = int(q["id"]) if q.get("id", "").isdigit() else None
                return self._halaman(200, "form", tampil.form(id_))
            if url.path != "/":
                return self._halaman(404, "", '<div class="kartu">Halaman tidak ditemukan.</div>')
            tab = q.get("tab") if q.get("tab") in TAB else "urutan"
            if tab == "urutan":
                isi = tampil.urutan(q.get("mode", "deadline"), q.get("status", "aktif"), q.get("q", "")[:80], q.get("kat", "")[:30])
            else:
                isi = getattr(tampil, tab)()
            self._halaman(200, tab, isi, ok=PESAN_OK.get(q.get("ok")))

        # ---------- POST ----------
        def do_POST(self):
            if not self._host_aman():
                return self._kirim(403, "Akses ditolak.")
            panjang = int(self.headers.get("Content-Length") or 0)
            if panjang > 20_000:
                return self._kirim(413, "Data terlalu besar.")
            form = parse_qs(self.rfile.read(panjang).decode("utf-8", "replace"), keep_blank_values=True)
            satu = {k: v[0] for k, v in form.items()}
            if not secrets.compare_digest(satu.get("token", ""), token):
                return self._halaman(403, "urutan", "", galat="Sesi kedaluwarsa. Muat ulang halaman lalu coba lagi.")
            rute = urlparse(self.path).path
            try:
                if rute == "/simpan":
                    prasyarat = form.get("prasyarat", [])
                    isian = dict(nama=satu.get("nama", ""), deadline=satu.get("deadline", ""), jam=satu.get("jam", ""),
                                 kepentingan=satu.get("kepentingan", 2), prasyarat=prasyarat, kategori=satu.get("kategori", ""))
                    try:
                        if satu.get("id"):
                            layanan.ubah(satu["id"], **isian)
                            return self._alihkan("urutan", "ubah")
                        layanan.tambah(**isian)
                        return self._alihkan("urutan", "tambah")
                    except KesalahanInput as e:
                        id_ = int(satu["id"]) if satu.get("id", "").isdigit() else None
                        return self._halaman(400, "form", tampil.form(id_, {**satu, "prasyarat": prasyarat}), galat=str(e))
                if rute == "/hapus":
                    layanan.hapus(satu.get("id"))
                    return self._alihkan("urutan", "hapus")
                if rute == "/selesai":
                    layanan.ubah(satu.get("id"), selesai=satu.get("nilai") == "1")
                    return self._alihkan("urutan", "selesai")
                if rute == "/relasi/tambah":
                    try:
                        layanan.tambah_relasi(satu.get("a"), satu.get("b"))
                    except KesalahanInput as e:
                        return self._halaman(400, "graf", tampil.graf(), galat=str(e))
                    return self._alihkan("graf", "relasi")
                if rute == "/relasi/hapus":
                    layanan.hapus_relasi(satu.get("a"), satu.get("b"))
                    return self._alihkan("graf", "relasi_hapus")
                if rute == "/urungkan":
                    layanan.urungkan()
                    return self._alihkan("urutan", "urungkan")
                if rute == "/hapus-semua":
                    if satu.get("yakin") != "ya":
                        raise KesalahanInput("Centang 'yakin' dulu sebelum menghapus semua kegiatan.")
                    layanan.hapus_semua()
                    return self._alihkan("urutan", "hapus_semua")
                return self._halaman(404, "", '<div class="kartu">Halaman tidak ditemukan.</div>')
            except KesalahanInput as e:
                return self._halaman(400, "urutan", tampil.urutan(), galat=str(e))

    return Handler


def buat_server(layanan, pengingat, port=8000, lan=False):
    """Siapkan server (belum dijalankan). port=0 berarti pilih port kosong otomatis."""
    host = "0.0.0.0" if lan else "127.0.0.1"
    server = ThreadingHTTPServer((host, port), buat_handler(layanan, pengingat, secrets.token_hex(16), lan))
    server.daemon_threads = True
    return server


def jalankan_web(layanan, pengingat, port=8000, lan=False, buka_browser=True):
    try:
        server = buat_server(layanan, pengingat, port, lan)
    except OSError:
        print(f"Port {port} sedang dipakai. Coba: python bebek_prioritas.py --port {port + 1}")
        return
    pengingat.mulai()
    alamat = f"http://127.0.0.1:{port}"
    print("🐥 Bebek Prioritas berjalan")
    print(f"   Laptop : {alamat}")
    if lan:
        print(f"   HP     : http://{ip_lan()}:{port}   (HP harus di Wi-Fi yang sama)")
    print("   Tekan Ctrl+C untuk berhenti.")
    if buka_browser:
        threading.Timer(0.8, lambda: webbrowser.open(alamat)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nServer dihentikan. Sampai jumpa! 🐥")
    finally:
        pengingat.berhenti()
        server.server_close()


# ========================================================================
# 9. PROGRAM UTAMA
# ========================================================================
PORT = 8000                       # port server web


def main():
    p = argparse.ArgumentParser(description="To-do list berbasis graf berarah asiklik (DAG).")
    p.add_argument("mode", nargs="?", default="web", choices=["web", "cli", "cek"])
    p.add_argument("--lan", action="store_true", help="izinkan perangkat lain di Wi-Fi yang sama")
    p.add_argument("--port", type=int, default=PORT)
    p.add_argument("--batas-jam", type=float, default=24, help="ingatkan bila sisa waktu <= jam ini")
    p.add_argument("--selang", type=int, default=60, help="jeda pemeriksaan, dalam detik")
    p.add_argument("--tanpa-browser", action="store_true")
    # Di dalam APK tidak ada argumen baris perintah
    a = p.parse_args([] if ANDROID else None)

    layanan = Layanan(Penyimpanan())
    pengingat = Pengingat(layanan.tugas, selang=max(a.selang, 5), batas_jam=a.batas_jam)

    if a.mode == "cek":
        if not pengingat.periksa():
            print("Tidak ada deadline yang mendesak.")
    elif a.mode == "cli":
        jalankan_cli(layanan, pengingat)
    else:
        minta_izin()
        jalankan_web(layanan, pengingat, port=a.port, lan=a.lan,
                     buka_browser=not (a.tanpa_browser or ANDROID))


if __name__ == "__main__":
    main()
