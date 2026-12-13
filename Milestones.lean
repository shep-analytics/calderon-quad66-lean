import Mathlib
/-! [MILESTONES FILE] Zixuan He's first-scale formula (2.2) for Calderón's Problem 6.6, extended to ALL quadratic orders
(imaginary and real: every order whose discriminant is not a perfect square), inert primes p > 5, scale q = p^k.

MATH CREDIT. The formula, its proof route and the moments h₂, M₂ are due to Zixuan He (Univ. of Glasgow),
"Local arithmetic of rectangular products on quadratic ideal lattices", Zenodo 10.5281/zenodo.24803028
(2026-12-04), eq. (2.2), stated there for imaginary quadratic orders. The problem it answers is Problem 6.6 of
K. Calderón, arXiv:2608.00347v1 (31 Jul 2026), Section 6.1. This target drops the sign condition Δ < 0 and asks
for it over every order ℤ[ω], ω² − Tω + N = 0, Δ = T² − 4N not a perfect square (the panel's extension, as in
calderon-quad64 / calderon-quad65). Target valuation is 4k (He's statement); the panel's numerics see 5k but 5k
is NOT claimed.

Setting. T N : ℤ, ¬ IsSquare (T² − 4N) in ℤ, p prime, p > 5, T² − 4N a non-residue mod p (inert), k ≥ 1, q = p^k,
A ≥ C ≥ 1, B ≥ D ≥ 1.  R = rectangular coefficient (definitions below, byte-identical to calderon-quad65).
  R_q  = R(qA, qB; qC, qD),   R_{q/p} = R((q/p)A, (q/p)B; (q/p)C, (q/p)D)      (R_{q/p} = R(A,B;C,D) when k = 1)
  z    = (A − C) + (B − D) ω
  h₂(q) = Σ_{1 ≤ u < q, p ∤ u} u⁻²                                   (in ℚ)
  M₂(q) = Σ_{1 ≤ u,v ≤ q, ¬(p ∣ u ∧ p ∣ v)} (u + vω)⁻²              (in ℚ(ω))
Claim (He (2.2)):  R_q / R_{q/p} − 1 + (C·D·q²/2)·z·[ (ω + ω⁻²)·h₂(q) + (A + Bω)·M₂(q) ]  ≡ 0  (mod q⁴ O_{ω,p}),
i.e. both coordinates have p-adic valuation ≥ 4k (or are 0).
Why Δ not a square: otherwise some n + mω has norm 0 and R is undefined. If Δ is a non-residue mod p then Δ is not a
square in ℤ. N is automatically a unit mod p (else Δ ≡ T² would be a square mod p), so ω⁻¹ = (T − ω)/N exists.
The quotient R_q / R_{q/p} is formed with the same coordinate-pair inverse as in the definition of R (R_{q/p} ≠ 0 as
a product of nonzero elements u + vω with u ≥ 1).
-/

open Finset

namespace CalderonQuad66

/-- Product in ℚ(ω) on coordinate pairs, ω² = T ω − N. -/
def mul (T N : ℤ) (u v : ℚ × ℚ) : ℚ × ℚ :=
  (u.1 * v.1 - N * (u.2 * v.2), u.1 * v.2 + u.2 * v.1 + T * (u.2 * v.2))

/-- Inverse in ℚ(ω): ((a + T b) − b ω) / (a² + T a b + N b²). -/
def inv (T N : ℤ) (u : ℚ × ℚ) : ℚ × ℚ :=
  ((u.1 + T * u.2) / (u.1 ^ 2 + T * u.1 * u.2 + N * u.2 ^ 2), (-u.2) / (u.1 ^ 2 + T * u.1 * u.2 + N * u.2 ^ 2))

/-- Left-to-right product of a list in ℚ(ω). -/
def prodList (T N : ℤ) (l : List (ℚ × ℚ)) : ℚ × ℚ := l.foldl (mul T N) (1, 0)

/-- Numerator ∏_{n<C} ∏_{m<D} (A + Bω − (n + mω)). -/
def numR (T N : ℤ) (A B C D : ℕ) : ℚ × ℚ :=
  prodList T N ((List.range C).flatMap fun n => (List.range D).map fun m =>
    (((A : ℤ) - n : ℤ), ((B : ℤ) - m : ℤ)))

/-- Denominator ∏_{n=1}^{C} ∏_{m=1}^{D} (n + mω). -/
def denR (T N : ℤ) (C D : ℕ) : ℚ × ℚ :=
  prodList T N ((List.range C).flatMap fun n => (List.range D).map fun m =>
    (((n + 1 : ℕ) : ℚ), ((m + 1 : ℕ) : ℚ)))

/-- The rectangular coefficient R_ω(A,B;C,D). -/
def R (T N : ℤ) (A B C D : ℕ) : ℚ × ℚ := mul T N (numR T N A B C D) (inv T N (denR T N C D))

/-- q ∈ p^m ℤ_(p) for a rational q: zero or p-adic valuation at least m. -/
def PDvd (p m : ℕ) (q : ℚ) : Prop := q = 0 ∨ (m : ℤ) ≤ padicValRat p q

/-- ω as a coordinate pair (0, 1). -/
def omega : ℚ × ℚ := (0, 1)

/-- h₂(q) = Σ_{1 ≤ u < q, p ∤ u} u⁻² (a rational number). -/
def h2 (p q : ℕ) : ℚ := ∑ u ∈ (Finset.Ico 1 q).filter (fun u => ¬ p ∣ u), ((u : ℚ) ^ 2)⁻¹

/-- The index set U_q = {(u,v) : 1 ≤ u,v ≤ q, p ∤ gcd-style (not both divisible by p)}. -/
def Uq (p q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 q) ×ˢ (Finset.Icc 1 q)).filter (fun x => ¬ (p ∣ x.1 ∧ p ∣ x.2))

/-- M₂(q) = Σ_{(u,v) ∈ U_q} (u + vω)⁻² in ℚ(ω). -/
def M2 (T N : ℤ) (p q : ℕ) : ℚ × ℚ :=
  ∑ x ∈ Uq p q, mul T N (inv T N ((x.1 : ℚ), (x.2 : ℚ))) (inv T N ((x.1 : ℚ), (x.2 : ℚ)))

/-- The adjacent-scale quotient R_q / R_{q/p}, q = p^k (k ≥ 1). -/
def Rratio (T N : ℤ) (p k A B C D : ℕ) : ℚ × ℚ :=
  mul T N (R T N (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D))
    (inv T N (R T N (p ^ (k - 1) * A) (p ^ (k - 1) * B) (p ^ (k - 1) * C) (p ^ (k - 1) * D)))

/-- He's first-scale term (C·D·q²/2)·z·[(ω + ω⁻²)·h₂(q) + (A + Bω)·M₂(q)], q = p^k, z = (A − C) + (B − D)ω. -/
def firstTerm (T N : ℤ) (p k A B C D : ℕ) : ℚ × ℚ :=
  mul T N ((((C : ℚ) * D * ((p ^ k : ℕ) : ℚ) ^ 2) / 2), 0)
    (mul T N (((A : ℚ) - C), ((B : ℚ) - D))
      (mul T N (omega + mul T N (inv T N omega) (inv T N omega)) (h2 p (p ^ k), 0)
        + mul T N ((A : ℚ), (B : ℚ)) (M2 T N p (p ^ k))))

/-- R_q / R_{q/p} − 1 + firstTerm: He's (2.2) says both coordinates are divisible by p^(4k). -/
def errTerm (T N : ℤ) (p k A B C D : ℕ) : ℚ × ℚ :=
  Rratio T N p k A B C D - (1, 0) + firstTerm T N p k A B C D

/-- He's formula (2.2) for Calderón Problem 6.6 over every quadratic order with non-square discriminant (inert p > 5). -/
def Conj : Prop :=
  ∀ (T N : ℤ) (p k : ℕ), p.Prime → 5 < p → 1 ≤ k → ¬ IsSquare (T ^ 2 - 4 * N) →
    ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p) →
    ∀ A B C D : ℕ, 1 ≤ C → C ≤ A → 1 ≤ D → D ≤ B →
      PDvd p (4 * k) (errTerm T N p k A B C D).1 ∧ PDvd p (4 * k) (errTerm T N p k A B C D).2

/-! ## Milestones (statements shared by all seats; each is a separate target lemma, prove with the SAME definitions)
Plan (He §2.1-2.2): block decomposition (2.1) of 1 + Δ_q as ∏_{a<C,b<D} ∏_{s ∈ U_q} (1 + q(a+ωb+z)/s)/(1 + q(a+ωb)/s),
p-adic log / symmetric-function expansion to order q⁴ in the moments M_j, h_j, then reduce M_1, h_1 to M_2, h_2 via
the reflection relations M1 and M2 below. -/

/-- h₁(q) = Σ_{1 ≤ u < q, p ∤ u} u⁻¹. -/
def h1 (p q : ℕ) : ℚ := ∑ u ∈ (Finset.Ico 1 q).filter (fun u => ¬ p ∣ u), ((u : ℚ))⁻¹

/-- M₁(q) = Σ_{(u,v) ∈ U_q} (u + vω)⁻¹ in ℚ(ω). -/
def M1 (T N : ℤ) (p q : ℕ) : ℚ × ℚ := ∑ x ∈ Uq p q, inv T N ((x.1 : ℚ), (x.2 : ℚ))

/-- M1: h₁(q) ≡ −(q/2)·h₂(q)  (mod q³), q = p^k, p > 5 prime (no hypotheses on the order are needed: all rational). -/
def MilestoneM1 : Prop :=
  ∀ (p k : ℕ), p.Prime → 5 < p → 1 ≤ k →
    PDvd p (3 * k) (h1 p (p ^ k) + (((p ^ k : ℕ) : ℚ) / 2) * h2 p (p ^ k))

/-- M2: M₁(q) ≡ −(q/2)·[(1 + ω)·M₂(q) + (ω + ω⁻²)·h₂(q)]  (mod q³), He (2.5). -/
def MilestoneM2 : Prop :=
  ∀ (T N : ℤ) (p k : ℕ), p.Prime → 5 < p → 1 ≤ k → ¬ IsSquare (T ^ 2 - 4 * N) →
    ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p) →
    PDvd p (3 * k) (M1 T N p (p ^ k) + mul T N ((((p ^ k : ℕ) : ℚ) / 2), 0)
        (mul T N ((1 : ℚ), (1 : ℚ)) (M2 T N p (p ^ k))
          + mul T N (omega + mul T N (inv T N omega) (inv T N omega)) (h2 p (p ^ k), 0))).1 ∧
    PDvd p (3 * k) (M1 T N p (p ^ k) + mul T N ((((p ^ k : ℕ) : ℚ) / 2), 0)
        (mul T N ((1 : ℚ), (1 : ℚ)) (M2 T N p (p ^ k))
          + mul T N (omega + mul T N (inv T N omega) (inv T N omega)) (h2 p (p ^ k), 0))).2

/-- M3 (the full formula) from M1 and M2: the expansion/assembly step, conditional on the two reflection relations. -/
theorem M3_of_M1_M2 : MilestoneM1 → MilestoneM2 → Conj := by
  sorry

/-- M3: the full formula (= Statement.lean's main). -/
theorem M3_full : Conj := by
  sorry

end CalderonQuad66

