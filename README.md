# Real-rootedness of two-label multiset Schett polynomials

A mathematical research project led by **Xuchen Zhang**, with substantial generative AI assistance in proof development, code, verification and writing. This is a public-release candidate. It has **not undergone peer review** and does not claim to be the first proof worldwide.

For arbitrary positive integers a,b, take weakly increasing plane trees with root 0, a vertices labelled 1 and b vertices labelled 2. Let ee and oe count even-outdegree vertices on even and odd levels. For every index i, sum t^floor(oe/2) over trees with floor(ee/2)=i. The theorem asserts that every nonzero resulting polynomial has only nonpositive real zeros. Constants, repeated roots and roots at zero are included. The general conjecture for arbitrarily many distinct labels is not solved here.

Read [the preserved manuscript PDF](manuscript.pdf), [LaTeX source](manuscript.tex), [prior-work comparison](PRIOR.md), [contributions and AI disclosure](CONTRIBUTIONS.md), [reproduction instructions](REPRODUCIBILITY.md), [formal theorem](companion/formal/project/Schett/Final.lean), [license](LICENSE.md), and [third-party notices](THIRD_PARTY.md). The PDF and TeX preserve the original unsigned typesetting; Xuchen Zhang's project role and release attribution are stated here and in CONTRIBUTIONS.md.

## Evidence and limits

The original Lean formalization was checked locally with Lean 4.35.0. Its historical acceptance covered 128 local modules, 316 named axiom queries and 127 scoped module replays, with only propext, Classical.choice and Quot.sound. These are local verification records, not external referee endorsements. A fresh zero-Schett-cache rebuild compiled all 131 supplement sources, checked 316 named axiom queries and the exact final type, and replayed 127 Schett proof modules with the pinned kernel. See [verification scope](VERIFICATION.md) and [source digests](verification-summary.json). Cached upstream environments were reused; cold public acquisition and a full Lake bootstrap remain unvalidated. The rewritten analytic exposition is not a line-by-line export of the formal proof.

Fresh exact finite checks on 22 December 2026 passed 4,990 trees, 82 slice cases and four symbolic identities with SymPy 1.14.0. Finite checks do not establish the universal theorem. No compiler, dependency library, cache, internal log or private conversation is bundled.

## Closest public work

Lin and Ma posed the general conjecture in [arXiv:2104.10539v2](https://arxiv.org/abs/2104.10539v2). [Schubr, edition 3](https://research.luminaryoddities.org/LO-2026-0231/v/3), the [six-prefix project](https://github.com/therealamitp/lin-ma-schett-search/blob/ceefa79ff64a265396afac47e656c7e2cf585244/docs/six-prefix-proof.md), and the [plane-and-singleton project](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/lin-ma-schett/PLANE_AND_SINGLETON.md) already cover overlapping special cases. The bounded public comparison did not locate a complete same-range proof for both multiplicities arbitrary and every nonzero slice. It neither establishes historical priority nor excludes equivalent results elsewhere. See PRIOR.md for exact coverage and limitations.

## Reproduction

```sh
python3 companion/check_integrity.py
python3 companion/prepare_dependencies.py
cd companion/formal/project
lake env lean --version
lake exe cache get
lake build Schett
lake env lean Audit.lean
```

Use the exact Lean toolchain and revisions in the guide. The dependency-acquisition and cache commands access third-party services when a reader chooses to execute them; no such requests are needed merely to inspect this package. Clean-machine acquisition has not been validated. Use the final theorem and axiom audit described in REPRODUCIBILITY.md. Run the finite checker using an environment with sympy==1.14.0:

```sh
python3 companion/python/math_checks.py
```

Paper and original documentation: CC BY 4.0. Original code: MIT. Third-party materials retain their own licenses; see LICENSE.md and THIRD_PARTY.md.
