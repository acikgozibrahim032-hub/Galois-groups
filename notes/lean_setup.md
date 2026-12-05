# Lean 4 & Mathlib4 Setup Guide (`formal/`)

During the initial environment audit, `elan` and `lake` were **not installed** on `PATH` in this Windows environment. Follow the steps below to install Lean 4, initialize Mathlib4 inside `formal/`, and verify the build.

---

## Option A — WSL / Linux / macOS / Git Bash (Recommended)

Run the automated setup script from the repository root:

```bash
bash scripts/setup_lean.sh
```

This script will:
1. Install `elan` (the official Lean 4 version manager) with `leanprover/lean4:stable`.
2. Initialize a Mathlib4-enabled Lake project inside `formal/` (`lake init GaloisGroups math`).
3. Fetch precompiled Mathlib4 `.olean` binaries via `lake exe cache get` (avoids compiling Mathlib from scratch).
4. Run `lake build` and confirm exit code 0.

---

## Option B — Native Windows (PowerShell)

1. **Install `elan`** (requires Git for Windows and internet access):
   ```powershell
   Invoke-WebRequest -Uri "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1" -OutFile "$env:TEMP\elan-init.ps1"
   powershell -ExecutionPolicy Bypass -File "$env:TEMP\elan-init.ps1" -y
   ```
   Restart your terminal (or add `$env:USERPROFILE\.elan\bin` to `PATH`) and verify:
   ```powershell
   elan --version
   lake --version
   ```

2. **Initialize the Mathlib4 project inside `formal/`:**
   ```powershell
   cd formal
   lake init GaloisGroups math
   lake exe cache get
   lake build
   ```

3. **Create the starter module `formal/GaloisGroups/Basic.lean`** defining:
   - `trinomial (n k : ℕ) (a b : ℤ) : Polynomial ℤ := X ^ n + C a * X ^ k + C b`
   - Structural lemmas: `trinomial_natDegree`, `trinomial_monic`, `trinomial_derivative`, and separability hypotheses (with zero `sorry`s).
   - Verify with `lake build` before committing (`feat:` / `proof:`).

---

## Troubleshooting
- **Slow build / compiling Mathlib from source:** Always run `lake exe cache get` inside `formal/` before `lake build` so precompiled `.olean` artifacts are downloaded.
- **Toolchain mismatch:** Ensure `formal/lean-toolchain` matches the Mathlib4 commit pinned in `formal/lake-manifest.json`.
- **Git hygiene:** `formal/.lake/` and `formal/build/` are ignored via `.gitignore` and must never be committed.
