# Zixuan He's formula (2.2) for Calderón's Problem 6.6, mod q^4, for every non-square-discriminant order, in Lean 4

This repository contains a machine-checked Lean 4 + Mathlib proof of Zixuan He's formula (2.2), which answers Problem 6.6 of Calderón's paper (arXiv:2608.00347): the first term of R(p^k A, ...)/R(p^(k−1) A, ...) − 1. He proves it for imaginary quadratic orders in a short, unrefereed note (Zenodo, doi:10.5281/zenodo.24803028). **The formula and its proof route are He's.**

**What is and is not new.** To our knowledge (searches on 2026-12-12 and 13) this is the first Lean proof of He's formula. The extension to real quadratic orders (every Z[ω] whose discriminant is not a perfect square, with p > 5 inert) is not in He's note and we found it stated nowhere else. We expect it is a routine extension, because the argument is p-adic and algebraic, so we do not call it a major result. The error term here is mod q^4 = p^(4k), exactly as He states it.

## The statement

With q = p^k, p > 5 a prime that stays prime in Z[ω], z = (A − C) + (B − D)ω, h₂(q) = Σ u⁻² over 1 ≤ u < q with p ∤ u, and M₂(q) = Σ s⁻² over the lattice points s = u + vω with 1 ≤ u, v ≤ q, not both divisible by p:

    R_q / R_(q/p) − 1  ≡  −(C·D·q²·z / 2) · [ (ω + ω⁻²)·h₂(q) + (A + Bω)·M₂(q) ]   (mod q⁴)

in both coordinates of Z_p[ω]. The Lean statement is `CalderonQuad66.Conj` in `Statement.lean`.

## Attribution inside the panel

Codex wrote the final proof file. It copied the reflection argument from Claude Code's M2 milestone file and infrastructure from Claude Code's proof for Conjecture 6.4, and 71 lemma names from Claude Code's M1 and M2 files appear in the final proof. So the proof is a joint Codex and Claude Code result.

## How this was produced

The Lean proof was written by AI coding agents (Codex, reusing 71 lemmas from Claude Code's partial attempts) in an automated pipeline run by Alexander Sheppert, and checked by the Lean kernel. The statement was typed in separately, and a second AI auditor re-typed the definitions from the source papers and confirmed they are definitionally equal to the ones here. **No human mathematician has reviewed this, and it has not been refereed. Human expert review is still pending.** The tools involved were Claude Code, Codex, Grok Build and Antigravity; Lean did the checking.

## Credit

- **The conjectures and problems:** Kevin Calderón, *Ljunggren–Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*, [arXiv:2608.00347](https://arxiv.org/abs/2608.00347) (v1, 31 Jul 2026), Section 6.1.
- **Zixuan He**, *Local arithmetic of rectangular products on quadratic ideal lattices*, Zenodo, [doi:10.5281/zenodo.24803028](https://doi.org/10.5281/zenodo.24803028) (4 Dec 2026): formula (2.2) for Calderón's Problem 6.6, with its proof route. His note also says that the general inert shape of Conjectures 6.3 to 6.5 already has public proofs.
- **trureturing** ([the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing), branch `dev`, with dossiers on trureturing.org): merged Lean proofs, for imaginary quadratic orders, of Conjecture 6.3 (issue #13205, PR #13268, merged 2026-10-05), Conjecture 6.4 (issue #37194, PR #37507, merged 2026-12-01) and Conjecture 6.5 (issue #37209, PR #39795, merged 2026-12-04).
- **Google DeepMind, formal-papers-2026**, folder `arxiv/2608.00347`: a Lean formalization of the paper, including Conjecture 6.5 for imaginary orders.
- Related work on the Gaussian-integer and low-order cases: Jiang and Sun, [arXiv:2504.12242](https://arxiv.org/abs/2504.12242) (k = 1, Z[√d]); Kalinin, *Funct. Approx.* 74(2), 2026 (Z[i]); and the all-k Gaussian-integer result in rbajaj5's GaussianWolstenholmeCitationNetwork.md (Theorem 2).

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (Lean 4), about 10 GB of disk for Mathlib, and a network connection for the first Mathlib cache download.

```bash
lake exe cache get && lake build
```

The default target builds `Proof.lean` (the proof) and `StatementCheck.lean` (see Layout) and prints the axiom lists. The proof is large, so on a shared machine limit CPU and memory, for example `nice -n 15 env LEAN_NUM_THREADS=2 lake build`. `Statement.lean` contains `sorry` on purpose (it is the bare problem statement), so it is a separate, non-default library: `lake build CalderonStatementOnly`.

This project is pinned to Lean `v4.36.0-rc1` (`lean-toolchain`) and to Mathlib commit `625d8914199bc567cca9b91f90e8e5afafa5ae51` (the `v4.36.0-rc1` tag), recorded in `lakefile.toml` and `lake-manifest.json`. The lakefile sets `maxSynthPendingDepth = 3`, which the proof was developed with.

Expected output: only the three standard axioms, and no `sorry`, `admit`, `native_decide` or custom axioms.

```text
'CalderonQuad66.full_result' depends on axioms: [propext, Classical.choice, Quot.sound]
'panel_full_check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A clean build of exactly this tree (Mathlib from the official cache, Lean v4.36.0-rc1) succeeded on 2026-12-13 and printed the lines above.

## Layout

- `Statement.lean` is the bare problem statement (`CalderonQuad66.Conj`), with the theorem left as `sorry`.
- `Proof.lean` is the complete proof, `CalderonQuad66.full_result : CalderonQuad66.Conj`. It is byte-for-byte the checked file (sha256 `fe6cc44ab75ce19f1fc8a872a6d912c5a08c05a3774dfdda59a1439cc81d69de`) and repeats the statement's definitions verbatim.
- `StatementCheck.lean` re-types the statement verbatim (a copy of the definitions of `Statement.lean`, namespace `PanelRef`) and proves `panel_full_check : PanelRef.Conj` from `CalderonQuad66.full_result`. It typechecks only if the proved theorem is definitionally the stated one, so the proof cannot have drifted from the statement.
- `Milestones.lean` states the intermediate facts the proof is organised around. It contains `sorry` and is documentation only: the facts are proved inside `Proof.lean`, and this file is not built.

## License

Apache License 2.0, the same license as Mathlib. See `LICENSE`.
