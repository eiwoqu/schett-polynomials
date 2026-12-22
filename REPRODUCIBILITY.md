# Reproducing the staged Schett sources

The historical original theorem acceptance and a new release-package build are different checks. This package contains the authored mathematical sources. It does not include a compiler or the third-party libraries. No dependency acquisition or Lean build was executed during staging.

## Source integrity

From this directory run the following command before downloading anything.

```sh
python3 companion/check_integrity.py
```

It checks the selected source hashes in SHA256SUMS.json. It does not check the proof.

## Standalone manuscript

manuscript.tex embeds all four sections and its bibliography. There are no input files to locate. A standard pdfLaTeX installation should use two passes for references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
```

This standalone source was typeset locally using pdfLaTeX from TeX Live 2026 on 22 December 2026.

## Lean source acquisition and build

Install the official Lean 4.35.0 toolchain separately using your preferred Lean distribution. lean-toolchain fixes the expected version. RealRooted is fixed at de6b1631607c75d9bd1bde01591886938b8d0daf. Mathlib is fixed at 56a005855ea17e0b0958f73ec801ae140b0a1679. All eleven library revisions are listed in companion/formal/pinned-dependencies.json. Git URLs for inherited dependencies are in the root lake-manifest.json.

The acquisition script uses Git fetch by exact commit. It writes only within companion/formal. It refuses an existing dirty checkout or a checkout at the wrong revision. It is supplied for review and has not been executed in this staging task.

```sh
python3 companion/prepare_dependencies.py
cd companion/formal/project
lake env lean --version
lake exe cache get
lake build Schett
```

The cache command obtains standard upstream binary dependencies. Omit it to compile dependencies from source at greater cost. The project manifest is retained and should not be regenerated with an unconstrained update. If Lake attempts to replace pinned revisions, stop and inspect the dependency graph. Cross-platform availability and clean-machine completion have not been validated.

After the build, inspect the actual theorem in Schett/Final.lean. A minimal audit file can import Schett.Final and issue `#check Schett.twoLabel_nonpositiveRealZeros` and `#print axioms Schett.twoLabel_nonpositiveRealZeros`. Reject sorryAx or unexpected axioms. Where the installed distribution supplies leanchecker, repeat scoped kernel replay after the pinned build with `LEAN_NUM_THREADS=1 lake env leanchecker --verbose Schett`. The worker cap controls resource usage without changing the module scope. This package does not claim the historical verifier's machine-specific restoration scripts are portable.

## Finite exact checks

The Python checker uses SymPy. requirements.txt fixes a proposed reproducibility version at 1.14.0. A local test with SymPy 1.14.0 checked 4,990 trees, 82 slice cases and four symbolic identities.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r companion/python/requirements.txt
.venv/bin/python companion/python/math_checks.py
```

The original checker enumerates trees with 1 ≤ a,b ≤ 5 and a+b ≤ 7 and checks four symbolic kernel identities. This copy removes the machine-specific import path and sends results to stdout. These adaptations do not change the mathematical check formulas. Without SymPy, only syntax can be checked. Finite computations do not replace the universal proof.

## Trust and release boundary

The Lean theorem relies on the standard kernel and imported pinned environments. Historical kernel replay used the same kernel implementation rather than an independent prover. Rewritten paper steps are not individually exported Lean proofs. Xuchen Zhang leads this release; substantive AI assistance is disclosed in CONTRIBUTIONS.md. Original paper/documentation are CC BY 4.0 and original code MIT, with third-party rights separate (LICENSE.md and THIRD_PARTY.md). A fresh direct-Lean rebuild of all 131 supplement sources, 316 named axiom queries, exact final-type check and scoped kernel replay of 127 proof modules passed on 22 December 2026 using pinned cached upstream environments. See VERIFICATION.md and verification-summary.json. Cold public acquisition and an end-to-end Lake bootstrap remain unvalidated.
