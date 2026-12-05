# Galois Groups — Parametric Polynomial Families

Research, computational exploration, and formal verification repository for a TÜBİTAK 2204-A and Regeneron ISEF Mathematics project.

## Research Focus
Investigating irreducibility over $\mathbb{Q}$ and the structure of Galois groups ($S_n$, $A_n$, or proper transitive subgroups) for parametric families of polynomials (e.g., trinomials $x^n + ax^k + b$, truncated exponential/hypergeometric polynomials, or orthogonal polynomial families) using Newton polygons, $p$-adic valuations, discriminant analysis, Dedekind's theorem, and Jordan's theorem on primitive permutation groups.

## Toolchain Setup & Roadmap

### 1. Lean 4 & Mathlib4 (Formal Verification)
- Install the latest Lean 4 toolchain via `elan`.
- Initialize a Mathlib4 project in `formal/` (`lake new galois_groups math` or configure `lakefile.toml`).
- Fetch precompiled cache: `lake exe cache get`
- Verify the build: `lake build`
- Audit existing theorems in `Mathlib.FieldTheory.Galois`, `Mathlib.RingTheory.Polynomial`, and `Mathlib.NumberTheory`.
- Formalize discriminant criteria, Eisenstein / Newton polygon lemmas, and core irreducibility results for the target polynomial family.

### 2. SageMath & PARI/GP (Computational Discovery)
- Write scripts under `scripts/` to compute `galois_group()`, `newton_polygon()`, discriminants, and mod-$p$ factorizations for small degrees ($n \le 20$).
- Systematically search for patterns, exceptional parameters, and counterexamples, logging results in `notes/`.

### 3. LaTeX (TÜBİTAK 2204 & ISEF Paper)
- Compile proofs, experimental tables, and literature comparisons under `paper/`.

## Repository Structure
- `formal/` — Lean 4 / Mathlib4 formal proofs
- `scripts/` — SageMath / Python / PARI-GP exploration scripts
- `paper/` — LaTeX manuscript, report, and poster files
- `notes/` — Literature notes, counterexamples, and conjectures
- `AGENTS.md` — Technical and Git workflow rules for AI agents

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
