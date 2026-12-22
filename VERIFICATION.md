# Local verification, 22 December 2026

**PASS within the following scope.** All 131 supplement Lean sources were freshly compiled into an isolated object directory initially containing zero Schett objects. This includes the aggregate and three audit-only files. 316 named axiom queries and an explicit exact-type check of the original combinatorial theorem passed. The only permitted axioms were propext, Classical.choice and Quot.sound. The pinned Lean 4.35.0 kernel replayed exactly 127 rebuilt Schett proof modules and the declaration-free Schett aggregate (128 targets total). Input sources and output objects remained unchanged across the replay. The source scan found no sorry/admit/axiom/unsafe/native_decide tokens outside comments.

The compiler and cached imported third-party environments were reused; missing fixed-version upstream modules were compiled locally into isolated caches. This is a zero-Schett-cache supplement rebuild, with direct Lean compilation and explicit search roots. Public dependency acquisition, a cold end-to-end Lake bootstrap, compiler reconstruction, and whole-Mathlib kernel replay remain unvalidated. The replay uses Lean's own kernel implementation.

The final type is:

```lean
theorem Schett.twoLabel_nonpositiveRealZeros (a b i : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hq : Schett.Q a b i ≠ 0) :
    Schett.HasNonpositiveRealZeros (Schett.Q a b i)
```

The local process directly compiled each module with `lean -DautoImplicit=false -DmaxRecDepth=2000 -o <isolated-output> <module-source>`, using pinned upstream search roots and previously rebuilt supplement predecessors, then evaluated all queries in `Audit.lean`, checked the exact final type, and ran `LEAN_NUM_THREADS=1 leanchecker --verbose Schett` with the isolated object root and upstream environments. The verification summary records source digests and exact dependency revisions without machine-specific paths. REPRODUCIBILITY.md supplies the public dependency/build instructions; those acquisition instructions have not themselves been tested from an empty machine.

Fresh SymPy 1.14.0 checks passed 4,990 trees, 82 slices and four symbolic identities; see finite-check-results.json. Finite checks support the proof but do not establish its universal quantifiers. Local formal verification is separate from a line-by-line verification of the rewritten manuscript, peer review and historical priority.
