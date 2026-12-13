import Mathlib
import Proof

/-! Statement check. Everything from the namespace PanelRef on is the verbatim problem statement plus a theorem
    deriving it from the proof in Proof.lean. It typechecks only if the proved theorem is definitionally the statement. -/

/-! REFERENCE STATEMENT (appended by the checking pipeline). Verbatim copy of Statement.lean (definitions and Conj). -/
namespace PanelRef

open Finset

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

end PanelRef


theorem panel_full_check : PanelRef.Conj := by unfold PanelRef.Conj; exact @CalderonQuad66.full_result

#print axioms CalderonQuad66.full_result
#print axioms panel_full_check
