# Galois Groups — Parametrik Polinom Ailelerinin Galois Grupları

TÜBİTAK 2204-A ve Regeneron ISEF Matematik projesi için araştırma, hesaplamalı deney ve formal ispat deposu.

## Araştırma Odağı
Belirli parametrik polinom ailelerinin (ör. $x^n + ax^k + b$ tipi üçterimliler, kesilmiş üstel/hipergeometrik polinomlar veya özel ortogonal polinomlar) $\mathbb{Q}$ üzerinde indirgenemezliği ve Galois gruplarının ($S_n$, $A_n$ veya alt grupları) karakterizasyonu.

## Yazılım Kurulumu ve Yapılacaklar

### 1. Lean 4 ve Mathlib4 (Formal İspat Doğrulama)
- `elan` aracılığıyla güncel Lean 4 sürümünü kur.
- `lake new formal math` veya `lakefile.toml` üzerinden `mathlib4` bağımlılığını ekle.
- Ön derlenmiş önbelleği indir: `lake exe cache get`
- Derlemeyi doğrula: `lake build`
- `Mathlib.FieldTheory.Galois` ve `Mathlib.RingTheory.Polynomial` modüllerini tarayarak mevcut yardımcı teoremleri listele.
- Diskriminant, Eisenstein/Newton çokgeni kriterleri ve temel indirgenemezlik lemmalarını formal olarak kanıtla.

### 2. SageMath ve PARI/GP (Hesaplamalı Keşif)
- Küçük derecelerde ($n \le 20$) `galois_group()`, `newton_polygon()` ve mod $p$ çarpanlara ayrılma betikleri yaz.
- Karşı örnekleri ve örüntüleri otomatik tarayıp sonuçları `notes/` klasörüne kaydet.

### 3. LaTeX (TÜBİTAK 2204 & ISEF Raporu)
- İspatı tamamlanan teoremleri ve deney tablolarını `paper/` klasöründe derle.

## Klasör Yapısı
- `formal/` — Lean 4 / Mathlib4 formal ispat dosyaları
- `scripts/` — SageMath / Python / PARI-GP deney betikleri
- `paper/` — LaTeX makale ve sunum dosyaları
- `notes/` — Literatür notları ve varsayımlar (conjectures)
