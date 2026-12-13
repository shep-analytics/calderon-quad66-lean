import Mathlib
/-! Zixuan He's first-scale formula (2.2) for Calderón's Problem 6.6, extended to ALL quadratic orders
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


/- Local algebra, residue permutations and tiling adapted from the panel proof of 6.4. -/
/-- Q(w) as a commutative ring: Mathlib's QuadraticAlgebra with w^2 = -N + T w. -/
abbrev K (T N : ℤ) := QuadraticAlgebra ℚ (-(N : ℚ)) (T : ℚ)
def toK (T N : ℤ) (u : ℚ × ℚ) : K T N := ⟨u.1, u.2⟩
def ofK {T N : ℤ} (x : K T N) : ℚ × ℚ := (x.re, x.im)
def zK (T N : ℤ) (z : ℤ × ℤ) : K T N := ⟨(z.1 : ℚ), (z.2 : ℚ)⟩
def nrm (T N : ℤ) (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + T * z.1 * z.2 + N * z.2 ^ 2
def PI (p m : ℕ) (q : ℚ) : Prop := ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (p : ℚ) ^ m * a / b      -- q ∈ p^m Z_(p)
def PIK (p m : ℕ) {T N : ℤ} (x : K T N) : Prop := PI p m x.re ∧ PI p m x.im                -- x ∈ p^m Z_(p)[w]
def block (p k : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) ((p : ℤ) ^ k)) ×ˢ (Icc (1 : ℤ) ((p : ℤ) ^ k))).filter
    (fun z => ¬ ((p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2))
def box (X0 X1 Y0 Y1 : ℤ) : Finset (ℤ × ℤ) := Ioc X0 X1 ×ˢ Ioc Y0 Y1
def Pbox (T N : ℤ) (S : Finset (ℤ × ℤ)) : K T N := ∏ z ∈ S, zK T N z
/-- Product over the unit block translated by p^k * t. -/
def blockProd (T N : ℤ) (p k : ℕ) (t : ℤ × ℤ) : K T N :=
  ∏ z ∈ block p k, zK T N (z.1 + (p : ℤ) ^ k * t.1, z.2 + (p : ℤ) ^ k * t.2)

end CalderonQuad66
namespace CalderonQuad66.C63

def normZ (T N x y : ℤ) : ℤ := x ^ 2 + T * x * y + N * y ^ 2
def block (p k : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) ((p : ℤ) ^ k)) ×ˢ (Icc (1 : ℤ) ((p : ℤ) ^ k))).filter
    (fun z => ¬ ((p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2))
def PDvd (p m : ℕ) (q : ℚ) : Prop := q = 0 ∨ (m : ℤ) ≤ padicValRat p q
def PI (p m : ℕ) (q : ℚ) : Prop := ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (p : ℚ) ^ m * a / b
def rho (g q x : ℤ) : ℤ := (g * x - 1) % q + 1
def rho2 (g q : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := (rho g q z.1, rho g q z.2)

/-! ### Part A: the residue map `rho` -/

theorem q66_r1_rho_mem {g q x : ℤ} (hq : 0 < q) : 1 ≤ rho g q x ∧ rho g q x ≤ q := by
  have h1 := Int.emod_nonneg (g * x - 1) hq.ne'
  have h2 := Int.emod_lt_of_pos (g * x - 1) hq
  unfold rho
  constructor <;> omega

theorem q66_r1_rho_cong (g q x : ℤ) : ∃ d : ℤ, rho g q x = g * x + q * d := by
  refine ⟨-((g * x - 1) / q), ?_⟩
  unfold rho
  rw [Int.emod_def]
  ring

theorem q66_r1_pow_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : (0 : ℤ) < (p : ℤ) ^ k := by
  have : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  positivity

theorem q66_r1_dvd_pow {p : ℕ} {k : ℕ} (hk : 1 ≤ k) : (p : ℤ) ∣ (p : ℤ) ^ k :=
  dvd_pow_self _ (by omega)

theorem q66_r1_rho_dvd_iff {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) (x : ℤ) :
    (p : ℤ) ∣ rho g ((p : ℤ) ^ k) x ↔ (p : ℤ) ∣ x := by
  obtain ⟨d, hd⟩ := q66_r1_rho_cong g ((p : ℤ) ^ k) x
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hq : (p : ℤ) ∣ (p : ℤ) ^ k * d := Dvd.dvd.mul_right (q66_r1_dvd_pow hk) d
  rw [hd, dvd_add_left hq]
  constructor
  · intro h
    rcases hpp.dvd_or_dvd h with h | h
    · exact absurd h hg
    · exact h
  · intro h
    exact Dvd.dvd.mul_left h g

theorem q66_r1_rho_injOn {p : ℕ} (hp : p.Prime) (k : ℕ) {g : ℤ} (hg : ¬ (p : ℤ) ∣ g) :
    Set.InjOn (rho g ((p : ℤ) ^ k)) (Set.Icc 1 ((p : ℤ) ^ k)) := by
  intro x hx x' hx' h
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime ((p : ℤ) ^ k) g :=
    ((Prime.coprime_iff_not_dvd hpp).mpr hg).pow_left
  obtain ⟨d, hd⟩ := q66_r1_rho_cong g ((p : ℤ) ^ k) x
  obtain ⟨d', hd'⟩ := q66_r1_rho_cong g ((p : ℤ) ^ k) x'
  have h1 : (p : ℤ) ^ k ∣ g * (x - x') := by
    refine ⟨d' - d, ?_⟩
    have : g * x + (p : ℤ) ^ k * d = g * x' + (p : ℤ) ^ k * d' := by rw [← hd, ← hd', h]
    linear_combination this
  have h2 : (p : ℤ) ^ k ∣ x - x' := hcop.dvd_of_dvd_mul_left h1
  have h3 : x - x' = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h2
    have := hx.1; have := hx.2; have := hx'.1; have := hx'.2
    rw [abs_lt]; constructor <;> omega
  omega

theorem q66_r1_mem_block {p k : ℕ} {z : ℤ × ℤ} :
    z ∈ block p k ↔ ((1 ≤ z.1 ∧ z.1 ≤ (p : ℤ) ^ k) ∧ (1 ≤ z.2 ∧ z.2 ≤ (p : ℤ) ^ k)) ∧
      ¬ ((p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2) := by
  simp [block, mem_filter, mem_product, mem_Icc]

theorem q66_r1_rho2_block {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) :
    (∀ z ∈ block p k, rho2 g ((p : ℤ) ^ k) z ∈ block p k) ∧
      Set.InjOn (rho2 g ((p : ℤ) ^ k)) (block p k) := by
  constructor
  · intro z hz
    rw [q66_r1_mem_block] at hz ⊢
    refine ⟨⟨q66_r1_rho_mem (q66_r1_pow_pos hp k), q66_r1_rho_mem (q66_r1_pow_pos hp k)⟩, ?_⟩
    show ¬ ((p : ℤ) ∣ rho g ((p : ℤ) ^ k) z.1 ∧ (p : ℤ) ∣ rho g ((p : ℤ) ^ k) z.2)
    rw [q66_r1_rho_dvd_iff hp hk hg, q66_r1_rho_dvd_iff hp hk hg]
    exact hz.2
  · intro z hz z' hz' h
    have hz1 := q66_r1_mem_block.mp (Finset.mem_coe.mp hz)
    have hz1' := q66_r1_mem_block.mp (Finset.mem_coe.mp hz')
    have ha : rho g ((p : ℤ) ^ k) z.1 = rho g ((p : ℤ) ^ k) z'.1 := congrArg Prod.fst h
    have hb : rho g ((p : ℤ) ^ k) z.2 = rho g ((p : ℤ) ^ k) z'.2 := congrArg Prod.snd h
    exact Prod.ext (q66_r1_rho_injOn hp k hg hz1.1.1 hz1'.1.1 ha)
      (q66_r1_rho_injOn hp k hg hz1.1.2 hz1'.1.2 hb)

theorem q66_r1_rho2_cong (g q : ℤ) (z : ℤ × ℤ) :
    ∃ d : ℤ × ℤ, rho2 g q z = (g * z.1 + q * d.1, g * z.2 + q * d.2) := by
  obtain ⟨d1, h1⟩ := q66_r1_rho_cong g q z.1
  obtain ⟨d2, h2⟩ := q66_r1_rho_cong g q z.2
  exact ⟨(d1, d2), by simp only [rho2, h1, h2]⟩

/-- A self-map of a finset that is injective on it permutes it, so sums are invariant. -/
theorem q66_r1_sum_perm {α M : Type*} [DecidableEq α] [AddCommMonoid M] (S : Finset α) (σ : α → α)
    (hmap : ∀ z ∈ S, σ z ∈ S) (hinj : Set.InjOn σ S) (f : α → M) :
    ∑ z ∈ S, f (σ z) = ∑ z ∈ S, f z := by
  have himg : S.image σ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
      exact hmap z hz
    · rw [card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [sum_image hinj]

theorem q66_r1_block_sum_perm {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {g : ℤ}
    (hg : ¬ (p : ℤ) ∣ g) {M : Type*} [AddCommMonoid M] (f : ℤ × ℤ → M) :
    ∑ z ∈ block p k, f (rho2 g ((p : ℤ) ^ k) z) = ∑ z ∈ block p k, f z :=
  q66_r1_sum_perm _ _ (q66_r1_rho2_block hp hk hg).1 (q66_r1_rho2_block hp hk hg).2 f

/-- Inertness: the norm of `x + yω` is prime to `p` unless `p` divides both coordinates. -/
theorem q66_r1_norm_not_dvd {T N : ℤ} {p : ℕ} (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) {x y : ℤ}
    (hxy : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) : ¬ (p : ℤ) ∣ normZ T N x y := by
  have : Fact p.Prime := Fact.mk hp
  intro hd
  have h : ((x : ZMod p)) ^ 2 + (T : ZMod p) * x * y + (N : ZMod p) * (y : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (normZ T N x y) p).mpr hd
    rw [normZ] at this
    push_cast at this
    exact this
  by_cases hy : (y : ZMod p) = 0
  · have hx : (x : ZMod p) = 0 := by
      rw [hy] at h
      simpa using h
    exact hxy ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx,
      (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩
  · apply hin
    refine ⟨(2 * (x : ZMod p) + T * y) / y, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
    push_cast
    linear_combination (-4) * h

theorem q66_r1_cast_ne_zero {p : ℕ} {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : (b : ℚ) ≠ 0 := by
  intro h0
  apply hb
  have : b = 0 := by exact_mod_cast h0
  rw [this]
  exact dvd_zero _

theorem q66_r1_PI_zero {p : ℕ} (hp : p.Prime) (m : ℕ) : PI p m 0 :=
  ⟨0, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp⟩

theorem q66_r1_PI_add {p : ℕ} (hp : p.Prime) {m : ℕ} {a b : ℚ} (ha : PI p m a) (hb : PI p m b) :
    PI p m (a + b) := by
  obtain ⟨a1, b1, h1, rfl⟩ := ha
  obtain ⟨a2, b2, h2, rfl⟩ := hb
  have hpp := Nat.prime_iff_prime_int.mp hp
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, fun h => (hpp.dvd_or_dvd h).elim h1 h2, ?_⟩
  have := q66_r1_cast_ne_zero h1
  have := q66_r1_cast_ne_zero h2
  push_cast
  field_simp

theorem q66_r1_PI_sum {p : ℕ} (hp : p.Prime) {m : ℕ} {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ S, PI p m (f i)) : PI p m (∑ i ∈ S, f i) :=
  Finset.sum_induction f (PI p m) (fun _ _ => q66_r1_PI_add hp) (q66_r1_PI_zero hp m) h

/-- Cancel an integer factor prime to `p`. -/
theorem q66_r1_PI_cancel {p : ℕ} (hp : p.Prime) {m : ℕ} {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {s : ℚ}
    (h : PI p m ((c : ℚ) * s)) : PI p m s := by
  obtain ⟨a, b, hb, e⟩ := h
  have hpp := Nat.prime_iff_prime_int.mp hp
  refine ⟨a, b * c, fun h => (hpp.dvd_or_dvd h).elim hb hc, ?_⟩
  have hc0 := q66_r1_cast_ne_zero hc
  have hb0 := q66_r1_cast_ne_zero hb
  push_cast
  rw [eq_div_iff (mul_ne_zero hb0 hc0)]
  rw [eq_div_iff hb0] at e
  linear_combination e

/-- Bridge: `PI p m q` implies `PDvd p m q`. -/
theorem q66_r1_PI_PDvd {p : ℕ} (hp : p.Prime) {m : ℕ} {q : ℚ} (h : PI p m q) : PDvd p m q := by
  obtain ⟨a, b, hb, rfl⟩ := h
  have : Fact p.Prime := Fact.mk hp
  by_cases ha : a = 0
  · left; simp [ha]
  · right
    have hb0 : (b : ℚ) ≠ 0 := q66_r1_cast_ne_zero hb
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ hp0) ha0) hb0,
      padicValRat.mul (pow_ne_zero _ hp0) ha0, padicValRat.pow, padicValRat.self hp.one_lt,
      padicValRat.of_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    have : (0 : ℤ) ≤ (padicValInt p a : ℤ) := Int.natCast_nonneg _
    push_cast
    linarith

end CalderonQuad66.C63

namespace CalderonQuad66
section
variable {T N : ℤ} {p m n : ℕ} {x y : K T N}

/- Arithmetic of the local ring in coordinates. -/
theorem q66_r1b_PI_int (hp : p.Prime) (a : ℤ) : PI p 0 (a : ℚ) :=
  ⟨a, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp⟩

theorem q66_r1b_PI_mul (hp : p.Prime) {a b : ℚ} (ha : PI p m a) (hb : PI p n b) :
    PI p (m + n) (a * b) := by
  obtain ⟨u,v,hv,rfl⟩ := ha
  obtain ⟨r,s,hs,rfl⟩ := hb
  refine ⟨u*r,v*s,fun h => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim hv hs,?_⟩
  push_cast
  rw [div_mul_div_comm, pow_add]
  ring

theorem q66_r1b_PI_neg {a : ℚ} (ha : PI p m a) : PI p m (-a) := by
  obtain ⟨u,v,hv,rfl⟩ := ha
  exact ⟨-u,v,hv,by simp [neg_div]⟩

theorem q66_r1b_PIK_add (hp : p.Prime) (hx : PIK p m x) (hy : PIK p m y) :
    PIK p m (x+y) :=
  ⟨C63.q66_r1_PI_add hp hx.1 hy.1, C63.q66_r1_PI_add hp hx.2 hy.2⟩

theorem q66_r1b_PIK_neg (hx : PIK p m x) : PIK p m (-x) :=
  ⟨q66_r1b_PI_neg hx.1, q66_r1b_PI_neg hx.2⟩

theorem q66_r1b_PIK_sub (hp : p.Prime) (hx : PIK p m x) (hy : PIK p m y) :
    PIK p m (x-y) := by
  rw [sub_eq_add_neg]
  exact q66_r1b_PIK_add hp hx (q66_r1b_PIK_neg hy)

theorem q66_r1b_PIK_mul (hp : p.Prime) (hx : PIK p m x) (hy : PIK p n y) :
    PIK p (m+n) (x*y) := by
  have H (a : ℚ) (ha : PI p 0 a) : PI p m (a * x.im) := by
    simpa only [zero_add] using q66_r1b_PI_mul hp ha hx.2
  exact ⟨C63.q66_r1_PI_add hp (q66_r1b_PI_mul hp hx.1 hy.1)
    (q66_r1b_PI_mul hp (H _ (q66_r1b_PI_neg (q66_r1b_PI_int hp N))) hy.2),
    C63.q66_r1_PI_add hp (C63.q66_r1_PI_add hp (q66_r1b_PI_mul hp hx.1 hy.2)
      (q66_r1b_PI_mul hp hx.2 hy.1)) (q66_r1b_PI_mul hp (H _ (q66_r1b_PI_int hp T)) hy.2)⟩

theorem q66_r1b_zK_mem (hp : p.Prime) (z : ℤ × ℤ) : PIK p 0 (zK T N z) :=
  ⟨q66_r1b_PI_int hp _,q66_r1b_PI_int hp _⟩

/-- Z_(p)[w] as a subring of K. -/
def ZpK (T N : ℤ) (p : ℕ) (hp : p.Prime) : Subring (K T N) where
  carrier := {x | PIK p 0 x}
  add_mem' := fun hx hy => q66_r1b_PIK_add hp hx hy
  mul_mem' := fun hx hy => q66_r1b_PIK_mul hp hx hy
  neg_mem' := fun hx => q66_r1b_PIK_neg hx
  zero_mem' := ⟨C63.q66_r1_PI_zero hp 0, C63.q66_r1_PI_zero hp 0⟩
  one_mem' := ⟨show PI p 0 1 from by simpa using q66_r1b_PI_int hp 1, C63.q66_r1_PI_zero hp 0⟩

end

def invK (T N : ℤ) (z : ℤ × ℤ) : K T N :=
  ⟨((z.1 + T * z.2 : ℤ) : ℚ) / (nrm T N z : ℚ), ((-z.2 : ℤ) : ℚ) / (nrm T N z : ℚ)⟩

theorem q66_r1b_invK_mul (T N : ℤ) (z : ℤ × ℤ) (h : nrm T N z ≠ 0) :
    zK T N z * invK T N z = 1 := by
  have hn : (nrm T N z : ℚ) ≠ 0 := by exact_mod_cast h
  apply QuadraticAlgebra.ext <;>
    simp only [zK,invK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;>
    field_simp <;> simp only [nrm] <;> push_cast <;> ring

theorem q66_r1b_invK_mem (T N : ℤ) (p : ℕ) (_hp : p.Prime) (z : ℤ × ℤ)
    (h : ¬ (p : ℤ) ∣ nrm T N z) : PIK p 0 (invK T N z) :=
  ⟨⟨z.1 + T * z.2,_,h,by simp [invK]⟩,⟨-z.2,_,h,by simp [invK]⟩⟩

/- Transport the reciprocal sums from pairs to the quadratic algebra. -/
section
variable {T N : ℤ} {p m n : ℕ} {x y : K T N}

theorem q66_r1b_PI_weaken (hm : n ≤ m) {a : ℚ} (ha : PI p m a) : PI p n a := by
  obtain ⟨u,v,hv,rfl⟩ := ha
  refine ⟨(p:ℤ)^(m-n)*u,v,hv,?_⟩
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]

theorem q66_r1b_PIK_weaken (hm : n ≤ m) (hx : PIK p m x) : PIK p n x :=
  ⟨q66_r1b_PI_weaken hm hx.1, q66_r1b_PI_weaken hm hx.2⟩

theorem q66_r1b_PIK_half (hp : p.Prime) (h3 : 3 < p) (hx : PIK p m (2*x)) : PIK p m x := by
  have hc : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  rw [two_mul] at hx
  constructor
  · apply C63.q66_r1_PI_cancel hp hc
    rw [Int.cast_ofNat,two_mul]; exact hx.1
  · apply C63.q66_r1_PI_cancel hp hc
    rw [Int.cast_ofNat,two_mul]; exact hx.2

theorem q66_r1b_PIK_prod (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → K T N)
    (hf : ∀ i ∈ s, PIK p 0 (f i)) : PIK p 0 (∏ i ∈ s, f i) :=
  (ZpK T N p hp).prod_mem hf

theorem q66_r1b_block_mem (hp : p.Prime) (k : ℕ) (t : ℤ × ℤ) :
    PIK p 0 (blockProd T N p k t) :=
  q66_r1b_PIK_prod hp _ _ (fun _ _ => q66_r1b_zK_mem hp _)

theorem q66_r1b_shift_mem (hp : p.Prime) (k : ℕ) (t : ℤ × ℤ) :
    PIK p k (zK T N ((p : ℤ)^k*t.1,(p : ℤ)^k*t.2)) := by
  have h (a : ℤ) : PI p k (((p : ℤ)^k*a : ℤ) : ℚ) :=
    ⟨a,1,(Nat.prime_iff_prime_int.mp hp).not_dvd_one,by simp⟩
  exact ⟨h _,h _⟩
end
theorem q66_r1b_lattice_unit (T N : ℤ) (p : ℕ) (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) {ι : Type*} (s : Finset ι)
    (f : ι → ℤ × ℤ) (hf : ∀ i ∈ s, ¬ ((p:ℤ) ∣ (f i).1 ∧ (p:ℤ) ∣ (f i).2)) :
    ∃ w : K T N, PIK p 0 w ∧ (∏ i ∈ s, zK T N (f i)) * w = 1 := by
  have hn (i) (hi : i ∈ s) : ¬ (p : ℤ) ∣ nrm T N (f i) :=
    C63.q66_r1_norm_not_dvd hp hin (hf i hi)
  refine ⟨∏ i ∈ s, invK T N (f i),q66_r1b_PIK_prod hp _ _
    (fun i hi => q66_r1b_invK_mem T N p hp _ (hn i hi)),?_⟩
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i hi => q66_r1b_invK_mul T N _ (fun h => hn i hi (by rw [h]; exact dvd_zero _))

theorem q66_r1b_translate_iff {p k : ℕ} (hk : 1 ≤ k) (x t : ℤ) :
    (p : ℤ) ∣ x + (p : ℤ)^k * t ↔ (p : ℤ) ∣ x :=
  dvd_add_left (dvd_mul_of_dvd_left (C63.q66_r1_dvd_pow hk) t)

theorem q66_r1b_toK_mul (T N : ℤ) (u v : ℚ × ℚ) :
    toK T N (mul T N u v) = toK T N u * toK T N v := by
  apply QuadraticAlgebra.ext <;> simp [mul,toK] <;> ring

theorem q66_r1b_fold (T N : ℤ) (l : List (ℚ × ℚ)) (x : ℚ × ℚ) :
    toK T N (l.foldl (mul T N) x) = toK T N x * (l.map (toK T N)).prod := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons,ih,q66_r1b_toK_mul,List.map_cons,List.prod_cons,mul_assoc]

theorem q66_r1b_list_range (T N : ℤ) (D : ℕ) (g : ℕ → ℚ × ℚ) :
    (((List.range D).map g).map (toK T N)).prod =
      ∏ j ∈ range D, toK T N (g j) := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.prod_append,ih,prod_range_succ]
    simp

theorem q66_r1b_prodList (T N : ℤ) (C D : ℕ) (g : ℕ → ℕ → ℚ × ℚ) :
    toK T N (prodList T N ((List.range C).flatMap fun i => (List.range D).map (g i))) =
      ∏ z ∈ range C ×ˢ range D, toK T N (g z.1 z.2) := by
  rw [prodList,q66_r1b_fold,show toK T N (1,0) = 1 from rfl,one_mul,prod_product]
  induction C with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.prod_append,ih,prod_range_succ]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,q66_r1b_list_range]

theorem q66_r1b_num (T N : ℤ) (A B C D : ℕ) :
    toK T N (numR T N A B C D) = Pbox T N (box (A-C) A (B-D) B) := by
  unfold numR Pbox
  have e (l : List ℕ) : (l.flatMap fun (n : ℕ) => [(n:ℤ)]) = l.map (fun (n : ℕ) => (n:ℤ)) := by
    induction l <;> simp_all
  simp only [List.bind_eq_flatMap, List.pure_def,e, List.flatMap_map, List.map_map, Function.comp_def]
  rw [q66_r1b_prodList]
  refine prod_bij' (fun z _ => ((A:ℤ)-z.1,(B:ℤ)-z.2))
    (fun z _ => ((A-z.1).toNat,(B-z.2).toNat)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    rintro ⟨x,y⟩ h
    simp [box,Prod.ext_iff] at h ⊢
    <;> omega

theorem q66_r1b_den (T N : ℤ) (C D : ℕ) :
    toK T N (denR T N C D) = Pbox T N (box 0 C 0 D) := by
  unfold denR Pbox
  rw [q66_r1b_prodList]
  refine prod_bij' (fun z _ => ((z.1:ℤ)+1,(z.2:ℤ)+1))
    (fun z _ => ((z.1-1).toNat,(z.2-1).toNat)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h; simp [box] at h ⊢; omega
  · rintro ⟨x,y⟩ h; simp [box] at h ⊢; omega
  · rintro ⟨x,y⟩ h; simp
  · rintro ⟨x,y⟩ h; simp [box] at h ⊢; omega
  · intro z _
    simp [toK,zK]

theorem q66_r1q_norm_mul (T N : ℤ) (x y : K T N) :
    (x * y).re ^ 2 + T * (x * y).re * (x * y).im + N * (x * y).im ^ 2 =
      (x.re ^ 2 + T * x.re * x.im + N * x.im ^ 2) * (y.re ^ 2 + T * y.re * y.im + N * y.im ^ 2) := by
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

theorem q66_r1q_norm_ne_zero_of_unit (T N : ℤ) (x : K T N) (hx : IsUnit x) :
    x.re ^ 2 + T * x.re * x.im + N * x.im ^ 2 ≠ 0 := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  have h := q66_r1q_norm_mul T N x y
  rw [hy] at h
  simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at h
  intro h0
  rw [h0] at h
  norm_num at h

theorem q66_r1q_inv (T N : ℤ) (u : ℚ × ℚ)
    (hu : IsUnit (toK T N u)) : toK T N u * toK T N (inv T N u) = 1 := by
  have hn : u.1^2 + T*u.1*u.2 + N*u.2^2 ≠ 0 := q66_r1q_norm_ne_zero_of_unit T N (toK T N u) hu
  apply QuadraticAlgebra.ext <;>
    simp only [toK,inv,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;>
    generalize hdv : (u.1^2 + T*u.1*u.2 + N*u.2^2) = v at hn ⊢ <;>
    field_simp <;> rw [← hdv] <;> ring

theorem q66_r1q_nrm_ne_zero (T N : ℤ) (hd : ¬ IsSquare (T ^ 2 - 4 * N)) (z : ℤ × ℤ)
    (hz : z ≠ (0, 0)) : nrm T N z ≠ 0 := by
  obtain ⟨x, y⟩ := z
  unfold nrm
  intro h0
  simp only at h0
  have hsq : (2 * x + T * y) ^ 2 = (T ^ 2 - 4 * N) * y ^ 2 := by linear_combination 4 * h0
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by simpa using h0
    exact hz (by rw [hx])
  · have hdvd : y ^ 2 ∣ (2 * x + T * y) ^ 2 := ⟨T ^ 2 - 4 * N, by rw [hsq]; ring⟩
    obtain ⟨t, ht⟩ := (Int.pow_dvd_pow_iff (two_ne_zero)).mp hdvd
    apply hd
    refine ⟨t, ?_⟩
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    apply mul_right_cancel₀ hy2
    rw [← hsq, ht]; ring

theorem q66_r1q_den_unit (T N : ℤ) (hd : ¬ IsSquare (T ^ 2 - 4 * N)) (C D : ℕ) :
    IsUnit (toK T N (denR T N C D)) := by
  rw [q66_r1b_den,isUnit_iff_exists_inv]
  refine ⟨∏ z ∈ box 0 C 0 D, invK T N z,?_⟩
  unfold Pbox
  rw [← prod_mul_distrib]
  refine prod_eq_one fun z hz => q66_r1b_invK_mul T N z ?_
  have hy := (mem_Ioc.mp (mem_product.mp hz).2).1
  refine q66_r1q_nrm_ne_zero T N hd z ?_
  intro h
  rw [h] at hy
  exact lt_irrefl _ hy

theorem q66_r1q_ratio (T N : ℤ) (hd : ¬ IsSquare (T ^ 2 - 4 * N)) (A B C D : ℕ)
    (x : K T N) (h : Pbox T N (box (A-C) A (B-D) B) = Pbox T N (box 0 C 0 D) * x) :
    toK T N (R T N A B C D) = x := by
  rw [← q66_r1b_num, ← q66_r1b_den] at h
  rw [R,q66_r1b_toK_mul,h,mul_right_comm,q66_r1q_inv T N _ (q66_r1q_den_unit T N hd C D),one_mul]

/- Separate the lattice points divisible by p in both coordinates. -/
def ubox (p : ℕ) (s : Finset (ℤ × ℤ)) :=
  s.filter fun z => ¬ ((p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2)

theorem q66_r1b_scale_mem {a b r x : ℤ} (hr : 0 < r) :
    x ∈ Ioc (a/r) (b/r) ↔ r*x ∈ Ioc a b := by
  rw [mem_Ioc,mem_Ioc,Int.ediv_lt_iff_lt_mul hr, Int.le_ediv_iff_mul_le hr,mul_comm x]

theorem q66_r1b_split (T N : ℤ) (p : ℕ) (hp : p.Prime) (a b c d : ℤ) :
    Pbox T N (box a b c d) =
      (p : K T N) ^ (box (a/p) (b/p) (c/p) (d/p)).card *
        Pbox T N (box (a/p) (b/p) (c/p) (d/p)) * Pbox T N (ubox p (box a b c d)) := by
  have h : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  unfold Pbox ubox
  rw [← prod_filter_mul_prod_filter_not (box a b c d)
    (fun z => (p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2)]
  congr 1
  symm
  rw [← prod_const,← prod_mul_distrib]
  refine prod_nbij' (fun z => ((p:ℤ)*z.1,(p:ℤ)*z.2)) (fun z => (z.1/p,z.2/p))
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [box,mem_product,q66_r1b_scale_mem h] at hz
    exact mem_filter.mpr ⟨mem_product.mpr hz,dvd_mul_right _ _,dvd_mul_right _ _⟩
  · intro z hz
    obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
    simp only [box,mem_product,q66_r1b_scale_mem h,Int.mul_ediv_cancel_of_dvd hx,
      Int.mul_ediv_cancel_of_dvd hy]
    exact mem_product.mp hz
  · intro z _
    simp only [Int.mul_ediv_cancel_left _ h.ne', Prod.mk.eta]
  · intro z hz
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hz
    rw [Int.mul_ediv_cancel_of_dvd hx,Int.mul_ediv_cancel_of_dvd hy]
  · intro z _
    apply QuadraticAlgebra.ext <;>
      simp [zK]

/- Partition the unit part by quotient and remainder, using digits from 1 to p^k. -/
def tiles (a b c d : ℤ) : Finset (ℤ × ℤ) := Ico a b ×ˢ Ico c d

theorem q66_r1b_digit {q : ℤ} (hq : 0 < q) (a b x : ℤ) :
    x ∈ Ioc (q*a) (q*b) ↔ (x-1)/q ∈ Ico a b := by
  rw [mem_Ioc, mem_Ico, Int.le_ediv_iff_mul_le hq, Int.ediv_lt_iff_lt_mul hq,
    mul_comm a,mul_comm b]
  omega

theorem q66_r1b_high {q : ℤ} (hq : 0 < q) {z : ℤ} (hz : z ∈ Icc 1 q) (t : ℤ) :
    (z+q*t-1)/q = t := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hz
  rw [show z+q*t-1 = (z-1)+q*t by ring,Int.add_mul_ediv_left _ _ hq.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

theorem q66_r1b_low {q : ℤ} (hq : 0 < q) (x : ℤ) :
    x - q*((x-1)/q) ∈ Icc 1 q := by
  have h1 := Int.ediv_mul_le (x-1) hq.ne'
  have h2 := (Int.ediv_lt_iff_lt_mul hq).mp (show (x-1)/q < (x-1)/q+1 by omega)
  rw [add_mul,one_mul] at h2
  rw [mem_Icc,mul_comm q]
  omega

theorem q66_r1b_tile (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (T N a b c d : ℤ) :
    Pbox T N (ubox p (box ((p:ℤ)^k*a) ((p:ℤ)^k*b) ((p:ℤ)^k*c) ((p:ℤ)^k*d))) =
      ∏ t ∈ tiles a b c d, blockProd T N p k t := by
  let q := (p:ℤ)^k
  have hq : 0 < q := C63.q66_r1_pow_pos hp k
  let high (x : ℤ) := (x-1)/q
  let low (x : ℤ) := x-q*high x
  have hd (x : ℤ) : (p:ℤ) ∣ low x ↔ (p:ℤ) ∣ x := by
    have h := q66_r1b_translate_iff (p:=p) hk (low x) (high x)
    rw [show low x + (p:ℤ)^k * high x = x from sub_add_cancel _ _] at h
    exact h.symm
  have hl (x : ℤ) (hx : x ∈ Icc 1 q) (t : ℤ) : low (x+q*t) = x := by
    unfold low high
    rw [q66_r1b_high hq hx,add_sub_cancel_right]
  subst q
  symm
  unfold blockProd Pbox
  rw [← prod_product']
  refine prod_nbij'
    (fun u => (u.2.1+(p:ℤ)^k*u.1.1,u.2.2+(p:ℤ)^k*u.1.2))
    (fun z => ((high z.1,high z.2),(low z.1,low z.2))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨i,j⟩,⟨x,y⟩⟩ h
    obtain ⟨⟨hi,hj⟩,⟨hx,hy⟩,hz⟩ : (i ∈ Ico a b ∧ j ∈ Ico c d) ∧
      (x ∈ Icc 1 ((p:ℤ)^k) ∧ y ∈ Icc 1 ((p:ℤ)^k)) ∧ ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y) := by
      simpa only [tiles,block,mem_product,mem_filter] using h
    simp only [ubox,box,mem_filter,mem_product,q66_r1b_digit hq,q66_r1b_high hq hx,q66_r1b_high hq hy,
      q66_r1b_translate_iff hk]
    exact ⟨⟨hi,hj⟩,hz⟩
  · rintro ⟨x,y⟩ h
    simp only [ubox,box,mem_filter,mem_product,q66_r1b_digit hq] at h
    simp only [tiles,block,mem_product,mem_filter,hd]
    exact ⟨h.1,⟨q66_r1b_low hq x,q66_r1b_low hq y⟩,h.2⟩
  · rintro ⟨⟨i,j⟩,⟨x,y⟩⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (mem_product.mp h).2).1
    simp only [hl x hx,hl y hy,high,q66_r1b_high hq hx,q66_r1b_high hq hy]
  · rintro ⟨x,y⟩ _
    simp only [low,sub_add_cancel]

/- One scale transition. The common factor cancels by exhibiting a quotient at the next scale. -/
def rect (q a b c d : ℤ) := box (q*(a-c)) (q*a) (q*(b-d)) (q*b)
def shifts (a b c d : ℤ) := tiles (a-c) a (b-d) b

theorem q66_r1b_rect_card (q a b c d : ℤ) :
    (rect q a b c d).card = (rect q c d c d).card := by
  simp [rect,box,card_product,Int.card_Ioc,mul_sub]

theorem q66_r1b_shifts_card (a b c d : ℤ) :
    (shifts a b c d).card = (shifts c d c d).card := by
  simp [shifts,tiles,card_product,Int.card_Ico]

theorem q66_r1b_level (T N : ℤ) (p : ℕ) (hp : p.Prime) (j : ℕ) (a b c d : ℤ) :
    Pbox T N (rect ((p:ℤ)^(j+1)) a b c d) =
      (p:K T N)^(rect ((p:ℤ)^j) c d c d).card * Pbox T N (rect ((p:ℤ)^j) a b c d) *
        ∏ t ∈ shifts a b c d, blockProd T N p (j+1) t := by
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiv (x : ℤ) : ((p:ℤ)^(j+1)*x)/p = (p:ℤ)^j*x := by
    rw [pow_succ',mul_assoc,Int.mul_ediv_cancel_left _ hp0]
  rw [rect,q66_r1b_split T N p hp,q66_r1b_tile p (j+1) hp (by omega)]
  simp only [hdiv]
  rw [← q66_r1b_rect_card ((p:ℤ)^j) a b c d]
  rfl

theorem q66_r1q_scaled_ratio (T N : ℤ) (hd : ¬ IsSquare (T ^ 2 - 4 * N)) (p j A B C D : ℕ)
    (x : K T N) (h : Pbox T N (rect ((p:ℤ)^j) A B C D) =
      Pbox T N (rect ((p:ℤ)^j) C D C D) * x) :
    toK T N (R T N (p^j*A) (p^j*B) (p^j*C) (p^j*D)) = x := by
  apply q66_r1q_ratio T N hd
  simpa only [rect,mul_sub,sub_self,mul_zero,Nat.cast_mul,Nat.cast_pow] using h

section
variable {T N : ℤ} {p k : ℕ}

def move (p k : ℕ) (t s : ℤ × ℤ) :=
  (s.1 + (p:ℤ)^k*t.1,s.2 + (p:ℤ)^k*t.2)

def stepFactor (T N : ℤ) (p k : ℕ) (x y s : ℤ × ℤ) :=
  zK T N (move p k x s) * invK T N (move p k y s)

def linFactor (T N : ℤ) (p k : ℕ) (x s : ℤ × ℤ) :=
  1 + (p:K T N)^k * (zK T N x * invK T N s)

theorem q66_move_unit (hp : p.Prime) (hk : 1 ≤ k)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (t : ℤ × ℤ)
    {s : ℤ × ℤ} (hs : s ∈ block p k) :
    zK T N (move p k t s) * invK T N (move p k t s) = 1 ∧
    PIK p 0 (invK T N (move p k t s)) := by
  have h : ¬ (p:ℤ) ∣ nrm T N (move p k t s) := by
    apply C63.q66_r1_norm_not_dvd hp hin
    simp only [move,q66_r1b_translate_iff hk]
    exact (mem_filter.mp hs).2
  exact ⟨q66_r1b_invK_mul _ _ _ (fun e => h (e ▸ dvd_zero _)),
    q66_r1b_invK_mem _ _ _ hp _ h⟩

theorem q66_unit (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    {s : ℤ × ℤ} (hs : s ∈ block p k) :
    zK T N s * invK T N s = 1 ∧ PIK p 0 (invK T N s) := by
  have h : ¬ (p:ℤ) ∣ nrm T N s :=
    C63.q66_r1_norm_not_dvd hp hin (mem_filter.mp hs).2
  exact ⟨q66_r1b_invK_mul _ _ _ (fun e => h (e ▸ dvd_zero _)),
    q66_r1b_invK_mem _ _ _ hp _ h⟩

theorem q66_linear (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    (t : ℤ × ℤ) {s : ℤ × ℤ} (hs : s ∈ block p k) :
    linFactor T N p k t s = zK T N (move p k t s) * invK T N s := by
  have h : zK T N (move p k t s) = zK T N s + (p:K T N)^k * zK T N t := by
    rw [← Nat.cast_pow]
    apply QuadraticAlgebra.ext <;> simp [move,zK,-Nat.cast_pow,-Nat.cast_npow]
  rw [h,add_mul,(q66_unit hp hin hs).1,mul_assoc]
  rfl

theorem q66_factor (hp : p.Prime) (hk : 1 ≤ k)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    (x y : ℤ × ℤ) {s : ℤ × ℤ} (hs : s ∈ block p k) :
    linFactor T N p k y s * stepFactor T N p k x y s = linFactor T N p k x s ∧
    linFactor T N p k y s * (zK T N s * invK T N (move p k y s)) = 1 := by
  rw [q66_linear hp hin y hs,q66_linear hp hin x hs,stepFactor]
  constructor
  · calc
      _ = (zK T N (move p k y s) * invK T N (move p k y s)) *
          (zK T N (move p k x s) * invK T N s) := by ac_rfl
      _ = _ := by rw [(q66_move_unit hp hk hin y hs).1,one_mul]
  · rw [mul_mul_mul_comm]
    calc
      _ = (zK T N s * invK T N s) *
            (zK T N (move p k y s) * invK T N (move p k y s)) := by ac_rfl
      _ = 1 := by rw [(q66_unit hp hin hs).1,(q66_move_unit hp hk hin y hs).1,one_mul]

theorem q66_R_unit (hd : ¬ IsSquare (T^2-4*N)) {A B C D : ℕ}
    (_ha : C ≤ A) (hb : D ≤ B) :
    IsUnit (toK T N (R T N A B C D)) := by
  rw [R,q66_r1b_toK_mul]
  apply IsUnit.mul
  · rw [q66_r1b_num,isUnit_iff_exists_inv]
    refine ⟨∏ z ∈ box (A-C) A (B-D) B, invK T N z,?_⟩
    unfold Pbox
    rw [← prod_mul_distrib]
    refine prod_eq_one fun z hz => q66_r1b_invK_mul T N z (q66_r1q_nrm_ne_zero T N hd z ?_)
    have hy := (mem_Ioc.mp (mem_product.mp hz).2).1
    intro e
    rw [e] at hy
    simp only at hy
    omega
  · exact isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans (q66_r1q_inv T N _ (q66_r1q_den_unit T N hd C D))⟩

theorem q66_lower (hd : ¬ IsSquare (T^2-4*N)) (p j A B C D : ℕ) :
    Pbox T N (rect ((p:ℤ)^j) A B C D) =
    Pbox T N (rect ((p:ℤ)^j) C D C D) *
      toK T N (R T N (p^j*A) (p^j*B) (p^j*C) (p^j*D)) := by
  have e (a b c d : ℕ) : toK T N (numR T N a b c d) =
      toK T N (denR T N c d) * toK T N (R T N a b c d) := by
    rw [R,q66_r1b_toK_mul,mul_left_comm,q66_r1q_inv T N _ (q66_r1q_den_unit T N hd c d),mul_one]
  simpa only [rect,mul_sub,sub_self,mul_zero,q66_r1b_num,q66_r1b_den,Nat.cast_mul,Nat.cast_pow]
    using e (p^j*A) (p^j*B) (p^j*C) (p^j*D)

def offsets (C D : ℕ) := tiles 0 C 0 D
def delta (A B C D : ℕ) : ℤ × ℤ := ((A:ℤ)-C,(B:ℤ)-D)

theorem q66_offsets {M : Type*} [CommMonoid M] (A B C D : ℕ) (f : ℤ × ℤ → M) :
    (∏ t ∈ shifts A B C D, f t) =
    ∏ t ∈ offsets C D, f (t + delta A B C D) := by
  symm
  refine prod_nbij' (fun t => t + delta A B C D) (fun t => t - delta A B C D)
    ?_ ?_ (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) (fun _ _ => rfl)
  all_goals
    rintro ⟨x,y⟩ h
    simp [offsets,tiles,shifts,delta] at h ⊢
    omega

def stepProd (T N : ℤ) (p k A B C D : ℕ) :=
  ∏ t ∈ offsets C D, ∏ s ∈ block p k, stepFactor T N p k (t + delta A B C D) t s

theorem q66_step_cancel (hp : p.Prime) (hk : 1 ≤ k)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (A B C D : ℕ) :
    (∏ t ∈ shifts A B C D, blockProd T N p k t) =
    (∏ t ∈ shifts C D C D, blockProd T N p k t) * stepProd T N p k A B C D := by
  rw [q66_offsets,show shifts C D C D = offsets C D by simp [shifts,offsets],
    stepProd,← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  unfold blockProd
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun s hs => ?_
  change zK T N (move p k (t + delta A B C D) s) = zK T N (move p k t s) * _
  rw [stepFactor,mul_left_comm,(q66_move_unit hp hk hin t hs).1,mul_one]

/-- He (2.1), with each quotient characterized by q66_factor. -/
theorem q66_block_identity (hp : p.Prime) (hk : 1 ≤ k)
    (hd : ¬ IsSquare (T^2-4*N))
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) {A B C D : ℕ}
    (ha : C ≤ A) (hb : D ≤ B) :
    toK T N (Rratio T N p k A B C D) = stepProd T N p k A B C D := by
  cases k with
  | zero => omega
  | succ j =>
    have h : toK T N (R T N (p^(j+1)*A) (p^(j+1)*B) (p^(j+1)*C) (p^(j+1)*D)) =
        toK T N (R T N (p^j*A) (p^j*B) (p^j*C) (p^j*D)) * stepProd T N p (j+1) A B C D := by
      apply q66_r1q_scaled_ratio T N hd
      rw [q66_r1b_level T N p hp,q66_r1b_level T N p hp j C D C D,
        q66_lower hd p j A B C D,q66_step_cancel hp hk hin A B C D]
      ac_rfl
    rw [Rratio,q66_r1b_toK_mul,h,Nat.succ_sub_one,mul_right_comm,
      q66_r1q_inv T N _ (q66_R_unit hd (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb)),one_mul]
end

section
variable {T N : ℤ} {p k m n : ℕ} {x y : K T N}

theorem q66_zero (hp : p.Prime) : PIK p m (0 : K T N) :=
  ⟨C63.q66_r1_PI_zero hp m,C63.q66_r1_PI_zero hp m⟩

theorem q66_one (hp : p.Prime) : PIK p 0 (1 : K T N) := (ZpK T N p hp).one_mem

theorem q66_int (hp : p.Prime) (a : ℤ) : PIK p 0 (a : K T N) := by
  simpa [PIK,zK] using (q66_r1b_zK_mem (T:=T) (N:=N) hp (a,0))

theorem q66_nat (hp : p.Prime) (a : ℕ) : PIK p 0 (a : K T N) := by
  simpa using (q66_int (T:=T) (N:=N) hp a)

theorem q66_q (T N : ℤ) (hp : p.Prime) (k : ℕ) : PIK p k ((p:K T N)^k) := by
  rw [← Nat.cast_pow]
  constructor
  · refine ⟨1,1,(Nat.prime_iff_prime_int.mp hp).not_dvd_one,?_⟩
    simp [-Nat.cast_pow,-Nat.cast_npow]
  · simpa only [PI,C63.PI,QuadraticAlgebra.im_natCast] using C63.q66_r1_PI_zero hp k

theorem q66_left (hp : p.Prime) (hx : PIK p 0 x) (hy : PIK p m y) : PIK p m (x*y) := by
  simpa only [zero_add] using q66_r1b_PIK_mul hp hx hy

theorem q66_right (hp : p.Prime) (hx : PIK p m x) (hy : PIK p 0 y) : PIK p m (x*y) :=
  q66_r1b_PIK_mul hp hx hy

theorem q66_times (hp : p.Prime) (c : ℕ) (hx : PIK p m x) : PIK p m ((c:K T N)*x) :=
  q66_left hp (q66_nat hp c) hx

theorem q66_cancel (hp : p.Prime) {c : ℤ} (hc : ¬ (p:ℤ) ∣ c)
    (hx : PIK p m ((c:K T N)*x)) : PIK p m x := by
  constructor
  · apply C63.q66_r1_PI_cancel hp hc
    simpa [PI,C63.PI] using hx.1
  · apply C63.q66_r1_PI_cancel hp hc
    simpa [PI,C63.PI] using hx.2

theorem q66_sum (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → K T N)
    (hf : ∀ i ∈ s, PIK p m (f i)) : PIK p m (∑ i ∈ s, f i) :=
  Finset.sum_induction f (PIK p m) (fun _ _ => q66_r1b_PIK_add hp) (q66_zero hp) hf

theorem q66_pow (hp : p.Prime) (hx : PIK p 0 x) (j : ℕ) : PIK p 0 (x^j) :=
  (ZpK T N p hp).pow_mem hx j

theorem q66_pow_cong (hp : p.Prime) (hx : PIK p 0 x) (hy : PIK p 0 y)
    (h : PIK p m (x-y)) (j : ℕ) : PIK p m (x^j-y^j) := by
  induction j with
  | zero => simpa using (q66_zero (T:=T) (N:=N) (m:=m) hp)
  | succ j ih =>
    rw [show x^(j+1)-y^(j+1) = (x^j-y^j)*x+y^j*(x-y) by ring]
    exact q66_r1b_PIK_add hp (q66_right hp ih hx) (q66_left hp (q66_pow hp hy j) h)

def moment (T N : ℤ) (p k j : ℕ) : K T N := ∑ s ∈ block p k, (invK T N s)^j

theorem q66_residue (hp : p.Prime) (hk : 1 ≤ k)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    {g : ℤ} (hg : ¬ (p:ℤ) ∣ g) {s : ℤ × ℤ} (hs : s ∈ block p k) :
    PIK p k ((g:K T N)*invK T N (C63.rho2 g ((p:ℤ)^k) s) - invK T N s) := by
  let r := C63.rho2 g ((p:ℤ)^k) s
  have hr : r ∈ block p k := (C63.q66_r1_rho2_block hp hk hg).1 s hs
  obtain ⟨d,hd⟩ := C63.q66_r1_rho2_cong g ((p:ℤ)^k) s
  have e : zK T N r = (g:K T N)*zK T N s + (p:K T N)^k*zK T N d := by
    unfold r
    rw [hd,← Nat.cast_pow]
    apply QuadraticAlgebra.ext <;> simp [zK,-Nat.cast_pow,-Nat.cast_npow] <;> norm_cast <;> ring
  have h : (g:K T N)*invK T N r - invK T N s =
      -((p:K T N)^k*zK T N d*invK T N r*invK T N s) := by
    calc
      _ = (g:K T N)*invK T N r*(zK T N s*invK T N s) -
          invK T N s*(zK T N r*invK T N r) := by
            rw [(q66_unit hp hin hs).1,(q66_unit hp hin hr).1,mul_one,mul_one]
      _ = _ := by rw [e]; ring
  change PIK p k ((g:K T N)*invK T N r - invK T N s)
  rw [h]
  exact q66_r1b_PIK_neg (q66_right hp (q66_right hp
    (q66_right hp (q66_q T N hp k) (q66_r1b_zK_mem hp d))
    (q66_unit hp hin hr).2) (q66_unit hp hin hs).2)

theorem q66_moment (hp : p.Prime) (hk : 1 ≤ k)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    (j : ℕ) (g : ℤ) (hg : ¬ (p:ℤ) ∣ g) (hc : ¬ (p:ℤ) ∣ g^j-1) :
    PIK p k (moment T N p k j) := by
  apply q66_cancel hp hc
  push_cast
  rw [sub_mul,one_mul,moment]
  have e : ∑ s ∈ block p k, invK T N (C63.rho2 g ((p:ℤ)^k) s)^j =
      ∑ s ∈ block p k, invK T N s ^ j :=
    C63.q66_r1_block_sum_perm hp hk hg (fun s => invK T N s ^ j)
  rw [← e,mul_sum, e, ← sum_sub_distrib]
  apply q66_sum hp
  intro s hs
  rw [← mul_pow]
  exact q66_pow_cong hp (q66_right hp (q66_int hp g)
    (q66_unit hp hin ((C63.q66_r1_rho2_block hp hk hg).1 s hs)).2)
    (q66_unit hp hin hs).2 (q66_residue hp hk hin hg hs) j

theorem q66_small {c : ℤ} (h : 0 < c) (h' : c < p) : ¬ (p:ℤ) ∣ c :=
  fun e => (not_le.mpr h') (Int.le_of_dvd h e)

theorem q66_moments (hp : p.Prime) (h5 : 5 < p) (hk : 1 ≤ k)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) :
    PIK p k (moment T N p k 1) ∧ PIK p k (moment T N p k 2) ∧ PIK p k (moment T N p k 3) := by
  have h1 : ¬ (p:ℤ) ∣ -1 := by simpa using (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  have h2 : ¬ (p:ℤ) ∣ 2 := q66_small (by norm_num) (by omega)
  have h3 : ¬ (p:ℤ) ∣ 3 := q66_small (by norm_num) (by omega)
  exact ⟨q66_moment hp hk hin 1 (-1) h1 (by norm_num; exact h2),
    q66_moment hp hk hin 2 2 h2 (by norm_num; exact h3),
    q66_moment hp hk hin 3 (-1) h1 (by norm_num; exact h2)⟩

/-- Cubic expansion of the individual quotient using the exact denominator. -/
theorem q66_factor_expand (hp : p.Prime) (hk : 1 ≤ k)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    (x y : ℤ × ℤ) {s : ℤ × ℤ} (hs : s ∈ block p k) :
    let X := (p:K T N)^k * (zK T N x * invK T N s)
    let Y := (p:K T N)^k * (zK T N y * invK T N s)
    PIK p (4*k) (stepFactor T N p k x y s - (1+(X-Y)*(1-Y+Y^2))) := by
  intro X Y
  let w := zK T N s * invK T N (move p k y s)
  have hw := q66_right hp (q66_r1b_zK_mem hp s) (q66_move_unit hp hk hin y hs).2
  have h (t : ℤ × ℤ) := q66_right hp (q66_q T N hp k)
    (q66_right hp (q66_r1b_zK_mem hp t) (q66_unit hp hin hs).2)
  obtain ⟨e,f⟩ := q66_factor hp hk hin x y hs
  change (1+Y)*stepFactor T N p k x y s = 1+X at e
  change (1+Y)*w = 1 at f
  have he : stepFactor T N p k x y s - (1+(X-Y)*(1-Y+Y^2)) =
      -((X-Y)*Y*Y*Y*w) := by
    calc
      _ = ((1+Y)*stepFactor T N p k x y s - (1+Y)*(1+(X-Y)*(1-Y+Y^2)))*w := by
        rw [← mul_sub (1+Y),mul_right_comm (1+Y),f,one_mul]
      _ = _ := by rw [e]; ring
  rw [he,show 4*k = k+k+k+k by omega]
  exact q66_r1b_PIK_neg (q66_right hp (q66_r1b_PIK_mul hp (q66_r1b_PIK_mul hp
    (q66_r1b_PIK_mul hp (q66_r1b_PIK_sub hp (h x) (h y)) (h y)) (h y)) (h y)) hw)
end

/-- Newton identities through degree three with an integral remainder. -/
theorem q66_newton {S ι : Type*} [CommRing S] [DecidableEq ι] (O : Subring S) (s : Finset ι)
    (a : ι → S) (q : S) (hq : q ∈ O) (ha : ∀ i ∈ s, a i ∈ O) :
    let X := ∑ i ∈ s, a i
    let Y := ∑ i ∈ s, a i ^ 2
    let Z := ∑ i ∈ s, a i ^ 3
    ∃ r ∈ O, 6 * (∏ i ∈ s, (1+q*a i)) =
      6 + 6*q*X + 3*q^2*(X^2-Y) + q^3*(X^3-3*X*Y+2*Z) + q^4*r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,O.zero_mem,by simp⟩
  | @insert i s hi ih =>
    have h := ha i (mem_insert_self _ _)
    have hs : ∀ j ∈ s, a j ∈ O := fun j hj => ha j (mem_insert_of_mem hj)
    obtain ⟨r,hr,e⟩ := ih hs
    let X := ∑ j ∈ s, a j
    let Y := ∑ j ∈ s, a j ^ 2
    let Z := ∑ j ∈ s, a j ^ 3
    have hx : X ∈ O := O.sum_mem hs
    have hy : Y ∈ O := O.sum_mem fun j hj => O.pow_mem (hs j hj) 2
    have hz : Z ∈ O := O.sum_mem fun j hj => O.pow_mem (hs j hj) 3
    refine ⟨r*(1+q*a i) + a i*(X^3-3*X*Y+2*Z),?_,?_⟩
    · exact O.add_mem (O.mul_mem hr (O.add_mem O.one_mem (O.mul_mem hq h)))
        (O.mul_mem h (O.add_mem (O.sub_mem (O.pow_mem hx 3)
          (O.mul_mem (O.mul_mem (by norm_num) hx) hy)) (O.mul_mem (by norm_num) hz)))
    · simp only [sum_insert hi,prod_insert hi]
      rw [mul_left_comm,e]
      unfold X Y Z
      ring

section
variable {T N : ℤ} {p k : ℕ} {q X Y Z P : K T N}

theorem q66_square (hp : p.Prime) (hx : PIK p k X) : PIK p (2*k) (X^2) := by
  rw [sq,two_mul]
  exact q66_r1b_PIK_mul hp hx hx

theorem q66_reduce (hp : p.Prime) (h5 : 5 < p)
    (hq : PIK p k q) (hx : PIK p k X) (hy : PIK p 0 Y) (hz : PIK p k Z)
    (e : ∃ r, PIK p 0 r ∧ 6*P =
      6 + 6*q*X + 3*q^2*(X^2-Y) + q^3*(X^3-3*X*Y+2*Z) + q^4*r) :
    PIK p (4*k) (2*(P-1) - (2*q*X-q^2*Y)) := by
  obtain ⟨r,hr,e⟩ := e
  apply q66_cancel hp (c:=3) (q66_small (by norm_num) (by omega))
  push_cast
  have h3 : PIK p 0 (3:K T N) := by simpa using (q66_nat (T:=T) (N:=N) hp 3)
  have h2 : PIK p 0 (2:K T N) := by simpa using (q66_nat (T:=T) (N:=N) hp 2)
  have hq2 := q66_square hp hq
  have hx2 := q66_square hp hx
  have hc : PIK p k (X^3-3*X*Y+2*Z) := by
    rw [pow_succ]
    exact q66_r1b_PIK_add hp (q66_r1b_PIK_sub hp
      (q66_left hp (q66_r1b_PIK_weaken (Nat.zero_le _) hx2) hx)
      (q66_right hp (q66_left hp h3 hx) hy)) (q66_left hp h2 hz)
  rw [show 3 * (2*(P-1) - (2*q*X-q^2*Y)) =
      3*(q^2*X^2) + q^2*(q*(X^3-3*X*Y+2*Z)) + (q^2*q^2)*r by linear_combination e,
      show 4*k = 2*k+2*k by omega]
  exact q66_r1b_PIK_add hp (q66_r1b_PIK_add hp
    (q66_left hp h3 (q66_r1b_PIK_mul hp hq2 hx2))
    (q66_r1b_PIK_mul hp hq2 (by rw [two_mul]; exact q66_r1b_PIK_mul hp hq hc)))
    (q66_right hp (q66_r1b_PIK_mul hp hq2 hq2) hr)

theorem q66_deviation (hp : p.Prime) (h5 : 5 < p) (hq : PIK p k q)
    (hx : PIK p k X) (hy : PIK p 0 Y)
    (e : PIK p (4*k) (2*(P-1)-(2*q*X-q^2*Y))) :
    PIK p (2*k) (P-1) := by
  apply q66_r1b_PIK_half hp (by omega)
  have ht : PIK p (2*k) (2*q*X-q^2*Y) := by
    apply q66_r1b_PIK_sub hp
    · rw [mul_assoc,two_mul (q*X),two_mul k]
      exact q66_r1b_PIK_add hp (q66_r1b_PIK_mul hp hq hx) (q66_r1b_PIK_mul hp hq hx)
    · exact q66_right hp (q66_square hp hq) hy
  simpa only [sub_add_cancel] using q66_r1b_PIK_add hp (q66_r1b_PIK_weaken (by omega) e) ht
end

def normProd (T N : ℤ) (p k C D : ℕ) (d : ℤ × ℤ) :=
  ∏ t ∈ offsets C D, ∏ s ∈ block p k, linFactor T N p k (t+d) s

def coarse (T N : ℤ) (C D : ℕ) (d : ℤ × ℤ) (j : ℕ) :=
  ∑ t ∈ offsets C D, zK T N (t+d)^j

def bulk (T N : ℤ) (p k C D : ℕ) (d : ℤ × ℤ) (j : ℕ) :=
  coarse T N C D d j * moment T N p k j

section
variable {T N : ℤ} {p k A B C D : ℕ}

theorem q66_power_sum (T N : ℤ) (p k C D : ℕ) (d : ℤ × ℤ) (j : ℕ) :
    ∑ i ∈ offsets C D ×ˢ block p k, (zK T N (i.1+d)*invK T N i.2)^j =
      bulk T N p k C D d j := by
  simp only [sum_product,mul_pow,bulk,coarse,moment,← mul_sum,← sum_mul]

theorem q66_bulk (hp : p.Prime) (C D : ℕ) (d : ℤ × ℤ) (j : ℕ)
    (h : PIK p k (moment T N p k j)) : PIK p k (bulk T N p k C D d j) :=
  q66_left hp (q66_sum hp _ _ fun i _ => q66_pow hp (q66_r1b_zK_mem hp (i+d)) j) h

theorem q66_norm_expand (hp : p.Prime) (h5 : 5 < p) (hk : 1 ≤ k)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (C D : ℕ) (d : ℤ × ℤ) :
    let q := (p:K T N)^k
    let P := normProd T N p k C D d
    let S := bulk T N p k C D d
    PIK p (4*k) (2*(P-1) - (2*q*S 1-q^2*S 2)) ∧ PIK p (2*k) (P-1) := by
  intro q P S
  obtain ⟨h1,h2,h3⟩ := q66_moments hp h5 hk hin
  have hq := q66_q T N hp k
  have hX := q66_bulk hp C D d 1 h1
  have hY := q66_r1b_PIK_weaken (Nat.zero_le _) (q66_bulk hp C D d 2 h2)
  have hZ := q66_bulk hp C D d 3 h3
  suffices h : PIK p (4*k) (2*(P-1) - (2*q*S 1-q^2*S 2)) from
    ⟨h,q66_deviation hp h5 hq hX hY h⟩
  apply q66_reduce hp h5 hq hX hY hZ
  have e := q66_newton (ZpK T N p hp) (offsets C D ×ˢ block p k)
    (fun i => zK T N (i.1+d)*invK T N i.2) q
    (q66_r1b_PIK_weaken (Nat.zero_le _) hq)
    (fun i hi => q66_right hp (q66_r1b_zK_mem hp _) (q66_unit hp hin (mem_product.mp hi).2).2)
  have e1 : ∑ i ∈ offsets C D ×ˢ block p k, zK T N (i.1+d)*invK T N i.2 = S 1 := by
    simpa only [pow_one] using q66_power_sum T N p k C D d 1
  dsimp only at e
  rw [e1,q66_power_sum,q66_power_sum,prod_product] at e
  exact e

theorem q66_norm_quot (hp : p.Prime) (hk : 1 ≤ k)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (A B C D : ℕ) :
    let P := normProd T N p k C D
    P 0 * stepProd T N p k A B C D = P (delta A B C D) ∧
      ∃ w, PIK p 0 w ∧ P 0 * w = 1 := by
  intro P
  let f (t s : ℤ × ℤ) := zK T N s * invK T N (move p k t s)
  refine ⟨?_,∏ t ∈ offsets C D, ∏ s ∈ block p k, f t s,?_,?_⟩
  · simp only [P,normProd,stepProd,add_zero,← prod_mul_distrib]
    exact prod_congr rfl fun t _ => prod_congr rfl fun s hs =>
      (q66_factor hp hk hin (t+delta A B C D) t hs).1
  · exact q66_r1b_PIK_prod hp _ _ fun t _ => q66_r1b_PIK_prod hp _ _ fun s hs =>
      q66_right hp (q66_r1b_zK_mem hp s) (q66_move_unit hp hk hin t hs).2
  · simp only [P,normProd,add_zero,← prod_mul_distrib]
    exact prod_eq_one fun t _ => prod_eq_one fun s hs => (q66_factor hp hk hin t t hs).2

theorem q66_divide (hp : p.Prime) {U V R X Y w : K T N}
    (hU : PIK p (4*k) (2*(U-1)-X)) (hV : PIK p (4*k) (2*(V-1)-Y))
    (hu : PIK p (2*k) (U-1)) (hv : PIK p (2*k) (V-1))
    (hw : PIK p 0 w) (e : V*R=U) (f : V*w=1) :
    PIK p (4*k) (2*(R-1)-(X-Y)) := by
  have hr : PIK p (2*k) (R-1) := by
    rw [show R-1 = ((U-1)-(V-1))*w by rw [← e]; linear_combination (1-R)*f]
    exact q66_right hp (q66_r1b_PIK_sub hp hu hv) hw
  have hc : PIK p (4*k) ((V-1)*(R-1)) := by
    rw [show 4*k = 2*k+2*k by omega]
    exact q66_r1b_PIK_mul hp hv hr
  rw [show 2*(R-1)-(X-Y) = ((2*(U-1)-X)-(2*(V-1)-Y)) -
      ((V-1)*(R-1)+(V-1)*(R-1)) by rw [← e]; ring]
  exact q66_r1b_PIK_sub hp (q66_r1b_PIK_sub hp hU hV) (q66_r1b_PIK_add hp hc hc)

def phi (T N : ℤ) (A B C D j : ℕ) :=
  coarse T N C D (delta A B C D) j - coarse T N C D 0 j

theorem q66_phi_expand (hp : p.Prime) (h5 : 5 < p) (hk : 1 ≤ k)
    (hd : ¬ IsSquare (T^2-4*N))
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    (ha : C ≤ A) (hb : D ≤ B) :
    let q := (p:K T N)^k
    let M := moment T N p k
    let F := phi T N A B C D
    PIK p (4*k) (2*(toK T N (Rratio T N p k A B C D)-1) -
      (2*q*M 1*F 1-q^2*M 2*F 2)) := by
  intro q M F
  obtain ⟨e,w,hw,f⟩ := q66_norm_quot hp hk hin A B C D
  obtain ⟨hU,hu⟩ := q66_norm_expand hp h5 hk hin C D (delta A B C D)
  obtain ⟨hV,hv⟩ := q66_norm_expand hp h5 hk hin C D 0
  rw [q66_block_identity hp hk hd hin ha hb]
  convert q66_divide hp hU hV hu hv hw e f using 1
  unfold bulk F phi M q
  ring
end

theorem q66_zadd (T N : ℤ) (x y : ℤ × ℤ) :
    zK T N (x+y) = zK T N x + zK T N y := by
  apply QuadraticAlgebra.ext <;> simp [zK]

theorem q66_card (C D : ℕ) : (offsets C D).card = C * D := by
  simp [offsets,tiles,card_product,Int.card_Ico]

theorem q66_offset_sum (T N : ℤ) (C D : ℕ) :
    (∑ t ∈ offsets C D, zK T N t) + (∑ t ∈ offsets C D, zK T N t) =
      (C:K T N)*D*zK T N ((C:ℤ)-1,(D:ℤ)-1) := by
  let u : ℤ × ℤ := ((C:ℤ)-1,(D:ℤ)-1)
  have hm (t) (ht : t ∈ offsets C D) : u-t ∈ offsets C D := by
    simp [u,offsets,tiles] at ht ⊢
    omega
  have h : ∑ t ∈ offsets C D, zK T N t = ∑ t ∈ offsets C D, zK T N (u-t) := by
    symm
    exact sum_nbij' (fun t => u-t) (fun t => u-t) hm hm
      (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _) (fun _ _ => rfl)
  conv_lhs => lhs; rw [h]
  simp only [← sum_add_distrib,← q66_zadd,sub_add_cancel,sum_const,q66_card,nsmul_eq_mul,
    Nat.cast_mul,u]

theorem q66_phi_one (T N : ℤ) (A B C D : ℕ) :
    phi T N A B C D 1 = (C:K T N)*D*zK T N (delta A B C D) := by
  simp [phi,coarse,pow_one,add_zero,q66_zadd,sum_add_distrib,sum_const,q66_card,nsmul_eq_mul]

theorem q66_phi_two (T N : ℤ) (A B C D : ℕ) :
    phi T N A B C D 2 = (C:K T N)*D*zK T N (delta A B C D) *
      (zK T N (A,B) - zK T N (1,1)) := by
  let d := delta A B C D
  let z := zK T N d
  have e : zK T N ((C:ℤ)-1,(D:ℤ)-1) + z = zK T N (A,B) - zK T N (1,1) := by
    apply QuadraticAlgebra.ext <;> simp [z,d,delta,zK]
  have h (t : ℤ × ℤ) : zK T N (t+d)^2-zK T N (t+0)^2 =
      (zK T N t + zK T N t + z)*z := by
    rw [add_zero,q66_zadd]; unfold z; ring
  unfold phi coarse
  rw [← sum_sub_distrib,← e]
  simp only [← show d = delta A B C D from rfl,h,← sum_mul,sum_add_distrib,
    q66_offset_sum,sum_const,q66_card,nsmul_eq_mul,Nat.cast_mul]
  unfold z
  ring

/-- The full expansion before reflection, with both sides doubled. -/
theorem q66_expand {T N : ℤ} {p k A B C D : ℕ}
    (hp : p.Prime) (h5 : 5 < p) (hk : 1 ≤ k)
    (hd : ¬ IsSquare (T^2-4*N))
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    (ha : C ≤ A) (hb : D ≤ B) :
    let q := (p:K T N)^k
    let M := moment T N p k
    let z := zK T N (delta A B C D)
    PIK p (4*k) (2*(toK T N (Rratio T N p k A B C D)-1) -
      (C:K T N)*(D:K T N)*q*z*(2*M 1-q*(zK T N (A,B)-zK T N (1,1))*M 2)) := by
  have h := q66_phi_expand hp h5 hk hd hin ha hb
  dsimp only at h ⊢
  rw [q66_phi_one,q66_phi_two] at h
  convert h using 1
  ring

/-- Recover a localized integer witness from the statement's valuation bound. -/
theorem q66_PDvd_PI {p m : ℕ} (hp : p.Prime) {x : ℚ} (h : PDvd p m x) : PI p m x := by
  have : Fact p.Prime := ⟨hp⟩
  rcases h with rfl|h
  · exact C63.q66_r1_PI_zero hp m
  rw [padicValRat_def] at h
  have hd : ¬ (p:ℤ) ∣ (x.den:ℤ) := by
    intro e
    have ep : p ∣ x.den := by exact_mod_cast e
    have hv := one_le_padicValNat_of_dvd x.den_ne_zero ep
    have he : (p:ℤ)^1 ∣ x.num := (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
    rw [pow_one] at he
    have hn : p ∣ x.num.natAbs := by
      rw [← Int.ofNat_dvd_left]; exact he
    have he' := Nat.dvd_gcd hn ep
    rw [x.reduced.gcd_eq_one] at he'
    exact hp.not_dvd_one he'
  obtain ⟨a,ha⟩ : (p:ℤ)^m ∣ x.num := (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
  refine ⟨a,x.den,hd,?_⟩
  have e := Rat.num_div_den x
  rw [ha] at e
  push_cast at e ⊢
  exact e.symm

theorem q66_map_add (T N : ℤ) (u v : ℚ × ℚ) : toK T N (u+v) = toK T N u + toK T N v := rfl

theorem q66_map_sum (T N : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) :
    toK T N (∑ i ∈ s, f i) = ∑ i ∈ s, toK T N (f i) :=
  map_sum (show ℚ × ℚ →+ K T N from
    { toFun := toK T N, map_zero' := rfl, map_add' := q66_map_add T N }) f s

theorem q66_reindex {M : Type*} [AddCommMonoid M] (p k : ℕ) (f : ℤ × ℤ → M) :
    ∑ x ∈ Uq p (p^k), f (x.1,x.2) = ∑ s ∈ block p k, f s := by
  refine sum_nbij' (fun x => ((x.1:ℤ),(x.2:ℤ))) (fun z => (z.1.toNat,z.2.toNat))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,y⟩ h
    simp only [Uq,mem_filter,mem_product,mem_Icc] at h
    simp only [block,mem_filter,mem_product,mem_Icc]
    exact_mod_cast h
  · rintro ⟨x,y⟩ h
    simp only [block,mem_filter,mem_product,mem_Icc] at h
    have hx : 0 ≤ x := by omega
    have hy : 0 ≤ y := by omega
    simp only [Uq,mem_filter,mem_product,mem_Icc]
    have h' : ((1 ≤ (x.toNat:ℤ) ∧ (x.toNat:ℤ) ≤ (p:ℤ)^k) ∧
        (1 ≤ (y.toNat:ℤ) ∧ (y.toNat:ℤ) ≤ (p:ℤ)^k)) ∧
        ¬ ((p:ℤ) ∣ (x.toNat:ℤ) ∧ (p:ℤ) ∣ (y.toNat:ℤ)) := by
      simpa only [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy] using h
    exact_mod_cast h'
  · rintro ⟨x,y⟩ _; simp
  · rintro ⟨x,y⟩ h
    simp only [block,mem_filter,mem_product,mem_Icc] at h
    simp [Int.toNat_of_nonneg (show 0 ≤ x by omega),Int.toNat_of_nonneg (show 0 ≤ y by omega)]

theorem q66_inv_map (T N : ℤ) (x : ℕ × ℕ) :
    toK T N (inv T N ((x.1:ℚ),(x.2:ℚ))) = invK T N (x.1,x.2) := by
  apply QuadraticAlgebra.ext <;> simp [toK,inv,invK,nrm]

theorem q66_map_M1 (T N : ℤ) (p k : ℕ) :
    toK T N (M1 T N p (p^k)) = moment T N p k 1 := by
  simp only [M1,q66_map_sum,q66_inv_map,moment,pow_one]
  exact q66_reindex p k (invK T N)

theorem q66_map_M2 (T N : ℤ) (p k : ℕ) :
    toK T N (M2 T N p (p^k)) = moment T N p k 2 := by
  simp only [M2,q66_map_sum,q66_r1b_toK_mul,q66_inv_map,moment,sq]
  exact q66_reindex p k (fun s => invK T N s * invK T N s)

theorem q66_double (T N : ℤ) (n : ℕ) :
    2*toK T N ((n:ℚ)/2,0) = (n:K T N) := by
  rw [two_mul]
  apply QuadraticAlgebra.ext <;> simp [toK]

theorem q66_double_cd (T N : ℤ) (C D n : ℕ) :
    2*toK T N ((C:ℚ)*D*(n:ℚ)^2/2,0) = (C:K T N)*D*(n:K T N)^2 := by
  have e := q66_double T N (C*D*n^2)
  simpa only [Nat.cast_mul,Nat.cast_pow] using e

def axisTerm (T N : ℤ) (p k : ℕ) := toK T N
  (mul T N (omega + mul T N (inv T N omega) (inv T N omega)) (h2 p (p^k),0))

theorem q66_reflection (hM : MilestoneM2) {T N : ℤ} {p k : ℕ}
    (hp : p.Prime) (h5 : 5 < p) (hk : 1 ≤ k)
    (hd : ¬ IsSquare (T^2-4*N))
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) :
    PIK p (3*k) (2*moment T N p k 1 + (p:K T N)^k *
      (zK T N (1,1)*moment T N p k 2 + axisTerm T N p k)) := by
  have h := hM T N p k hp h5 hk hd hin
  have lift (u : ℚ × ℚ) (hu : PDvd p (3*k) u.1 ∧ PDvd p (3*k) u.2) :
      PIK p (3*k) (toK T N u) := ⟨q66_PDvd_PI hp hu.1,q66_PDvd_PI hp hu.2⟩
  have H := lift _ h
  rw [q66_map_add,q66_map_M1,q66_r1b_toK_mul,q66_map_add,q66_r1b_toK_mul,q66_map_M2] at H
  have H' := q66_times hp 2 H
  rw [Nat.cast_ofNat,mul_add,← mul_assoc 2 (toK T N _),q66_double,Nat.cast_pow] at H'
  simpa only [axisTerm,zK,Int.cast_one,toK] using H'

theorem q66_first (T N : ℤ) (p k A B C D : ℕ) :
    2*toK T N (firstTerm T N p k A B C D) =
      (C:K T N)*(D:K T N)*((p:K T N)^k)^2 *
        (zK T N (delta A B C D)*(axisTerm T N p k + zK T N (A,B)*moment T N p k 2)) := by
  rw [firstTerm,q66_r1b_toK_mul,← mul_assoc,q66_double_cd,Nat.cast_pow,
    q66_r1b_toK_mul,q66_map_add,q66_r1b_toK_mul T N ((A:ℚ),(B:ℚ)),q66_map_M2]
  simp only [axisTerm,delta,zK,toK,Int.cast_sub,Int.cast_natCast]

theorem q66_assemble (hM : MilestoneM2) {T N : ℤ} {p k A B C D : ℕ}
    (hp : p.Prime) (h5 : 5 < p) (hk : 1 ≤ k)
    (hd : ¬ IsSquare (T^2-4*N))
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p))
    (ha : C ≤ A) (hb : D ≤ B) :
    PIK p (4*k) (toK T N (errTerm T N p k A B C D)) := by
  have h := q66_expand hp h5 hk hd hin ha hb
  have h' := q66_reflection hM hp h5 hk hd hin
  have hq := q66_right hp (q66_left hp (q66_right hp (q66_nat hp C) (q66_nat hp D))
    (q66_q T N hp k)) (q66_r1b_zK_mem hp (delta A B C D))
  have h'' := q66_r1b_PIK_mul hp hq h'
  rw [show k+3*k = 4*k by omega] at h''
  apply q66_r1b_PIK_half hp (by omega)
  change PIK p (4*k) (2*((toK T N (Rratio T N p k A B C D) - 1) +
    toK T N (firstTerm T N p k A B C D)))
  rw [mul_add,q66_first]
  convert q66_r1b_PIK_add hp h h'' using 1
  ring

theorem q66_M3_of_M1_M2 : MilestoneM1 → MilestoneM2 → Conj := by
  intro _ hM T N p k hp h5 hk hd hin A B C D _ ha _ hb
  have h := q66_assemble hM hp h5 hk hd hin ha hb
  exact ⟨C63.q66_r1_PI_PDvd hp h.1,C63.q66_r1_PI_PDvd hp h.2⟩

/- Reflection lemmas copied from the Claude seat for 6.6, sharing the local arithmetic above. -/
def sK (T N : ℤ) (r : ℚ) : K T N := ⟨r, 0⟩
/-- ω in K. -/
def wK (T N : ℤ) : K T N := ⟨0, 1⟩
/-- 1/(u + v ω) in K, from the Statement's `inv`. -/
def aK (T N : ℤ) (x : ℕ × ℕ) : K T N := toK T N (inv T N ((x.1 : ℚ), (x.2 : ℚ)))
/-- 1/u as a scalar of K. -/
def eK (T N : ℤ) (u : ℕ) : K T N := sK T N ((u : ℚ)⁻¹)
/-- {1 ≤ u < q, p ∤ u}. -/
def Sq (p q : ℕ) : Finset ℕ := (Finset.Ico 1 q).filter (fun u => ¬ p ∣ u)
/-- interior of U_q. -/
def Iq (p q : ℕ) : Finset (ℕ × ℕ) := (Uq p q).filter (fun x => x.1 < q ∧ x.2 < q)

theorem q66_sK_add (T N : ℤ) (a b : ℚ) : sK T N (a + b) = sK T N a + sK T N b := by
  apply QuadraticAlgebra.ext <;> simp [sK]

theorem q66_sK_sub (T N : ℤ) (a b : ℚ) : sK T N (a - b) = sK T N a - sK T N b := by
  apply QuadraticAlgebra.ext <;> simp [sK]

theorem q66_sK_mul (T N : ℤ) (a b : ℚ) : sK T N (a * b) = sK T N a * sK T N b := by
  apply QuadraticAlgebra.ext <;> simp [sK]

theorem q66_sK_one (T N : ℤ) : sK T N 1 = 1 := rfl

theorem q66_sK_sum (T N : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    sK T N (∑ i ∈ s, f i) = ∑ i ∈ s, sK T N (f i) :=
  map_sum (show ℚ →+ K T N from
    { toFun := sK T N, map_zero' := rfl, map_add' := q66_sK_add T N }) f s

theorem q66_inv_mul (T N : ℤ) (u : ℚ × ℚ) (hn : u.1^2 + T*u.1*u.2 + N*u.2^2 ≠ 0) :
    toK T N u * toK T N (inv T N u) = 1 := by
  apply QuadraticAlgebra.ext <;>
    simp only [toK,inv,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;>
    generalize hdv : (u.1^2 + T*u.1*u.2 + N*u.2^2) = v at hn ⊢ <;>
    field_simp <;> rw [← hdv] <;> ring

/-! ## The two generic reflection/expansion lemmas (any commutative ring, any subring Z of "integers") -/

/-- Reflection: if `s (σ i) = c - s i`, `σ` an involution of `S`, `a i = 1/s i`, then
`2 Σ a + c Σ a² = c³ E` and `Σ a³ = c G` with `E, G` integral. -/
theorem q66_refl {R ι : Type*} [CommRing R] (Z : Subring R) (S : Finset ι) (σ : ι → ι)
    (s a : ι → R) (c half : R) (hhalf : 2 * half = 1) (hhZ : half ∈ Z)
    (hσ : ∀ i ∈ S, σ i ∈ S) (hσσ : ∀ i ∈ S, σ (σ i) = i)
    (hs : ∀ i ∈ S, s i * a i = 1) (hc : ∀ i ∈ S, s (σ i) = c - s i)
    (ha : ∀ i ∈ S, a i ∈ Z) :
    ∃ E G : R, E ∈ Z ∧ G ∈ Z ∧ 2 * ∑ i ∈ S, a i + c * ∑ i ∈ S, a i ^ 2 = c ^ 3 * E ∧
      ∑ i ∈ S, a i ^ 3 = c * G := by
  have hre (f : ι → R) : ∑ i ∈ S, f (σ i) = ∑ i ∈ S, f i :=
    Finset.sum_nbij' σ σ hσ hσ hσσ hσσ (fun _ _ => rfl)
  have hb (i) (hi : i ∈ S) : (c - s i) * a (σ i) = 1 := by
    rw [← hc i hi]; exact hs _ (hσ i hi)
  have key1 (i) (hi : i ∈ S) : a i + a (σ i) = c * (a i * a (σ i)) := by
    linear_combination (-(a (σ i))) * hs i hi - (a i) * hb i hi
  have key2 (i) (hi : i ∈ S) : a i ^ 3 + a (σ i) ^ 3 =
      c * (a i * a (σ i) * (a i ^ 2 - a i * a (σ i) + a (σ i) ^ 2)) := by
    linear_combination (a i ^ 2 - a i * a (σ i) + a (σ i) ^ 2) * key1 i hi
  have key3 (i) (hi : i ∈ S) : a i + a (σ i) =
      -(c * a i ^ 2) - c ^ 2 * a i ^ 3 + c ^ 3 * (a i ^ 3 * a (σ i)) := by
    linear_combination (1 + c * a i + c ^ 2 * a i ^ 2) * key1 i hi
  have h2 : 2 * ∑ i ∈ S, a i ^ 3 =
      c * ∑ i ∈ S, a i * a (σ i) * (a i ^ 2 - a i * a (σ i) + a (σ i) ^ 2) := by
    calc 2 * ∑ i ∈ S, a i ^ 3 = ∑ i ∈ S, a i ^ 3 + ∑ i ∈ S, a (σ i) ^ 3 := by
          rw [hre (fun i => a i ^ 3)]; ring
      _ = ∑ i ∈ S, (a i ^ 3 + a (σ i) ^ 3) := sum_add_distrib.symm
      _ = ∑ i ∈ S, c * (a i * a (σ i) * (a i ^ 2 - a i * a (σ i) + a (σ i) ^ 2)) :=
          sum_congr rfl key2
      _ = _ := (mul_sum _ _ _).symm
  have h1 : 2 * ∑ i ∈ S, a i =
      -(c * ∑ i ∈ S, a i ^ 2) - c ^ 2 * ∑ i ∈ S, a i ^ 3 + c ^ 3 * ∑ i ∈ S, a i ^ 3 * a (σ i) := by
    calc 2 * ∑ i ∈ S, a i = ∑ i ∈ S, a i + ∑ i ∈ S, a (σ i) := by
          rw [hre a]; ring
      _ = ∑ i ∈ S, (a i + a (σ i)) := sum_add_distrib.symm
      _ = ∑ i ∈ S, (-(c * a i ^ 2) - c ^ 2 * a i ^ 3 + c ^ 3 * (a i ^ 3 * a (σ i))) :=
          sum_congr rfl key3
      _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have hG : ∑ i ∈ S, a i ^ 3 =
      c * (half * ∑ i ∈ S, a i * a (σ i) * (a i ^ 2 - a i * a (σ i) + a (σ i) ^ 2)) := by
    linear_combination half * h2 - (∑ i ∈ S, a i ^ 3) * hhalf
  have hGZ : half * ∑ i ∈ S, a i * a (σ i) * (a i ^ 2 - a i * a (σ i) + a (σ i) ^ 2) ∈ Z :=
    Z.mul_mem hhZ (Z.sum_mem fun i hi => Z.mul_mem (Z.mul_mem (ha i hi) (ha _ (hσ i hi)))
      (Z.add_mem (Z.sub_mem (Z.pow_mem (ha i hi) 2) (Z.mul_mem (ha i hi) (ha _ (hσ i hi))))
        (Z.pow_mem (ha _ (hσ i hi)) 2)))
  refine ⟨-(half * ∑ i ∈ S, a i * a (σ i) * (a i ^ 2 - a i * a (σ i) + a (σ i) ^ 2))
      + ∑ i ∈ S, a i ^ 3 * a (σ i), _, Z.add_mem (Z.neg_mem hGZ)
      (Z.sum_mem fun i hi => Z.mul_mem (Z.pow_mem (ha i hi) 3) (ha _ (hσ i hi))), hGZ, ?_, hG⟩
  linear_combination h1 - c ^ 2 * hG

/-- Axis expansion: `a i = 1/(s0 i + Qc)`, `e i * W = 1/s0 i`. Then
`Σ a = W Σe − Qc W² Σe² + Qc² W³ Σe³ + Qc³ E`, `Σ a² = W² Σe² − 2 Qc W³ Σe³ + Qc² F`, `E, F` integral. -/
theorem q66_axis {R ι : Type*} [CommRing R] (Z : Subring R) (S : Finset ι)
    (s0 a e : ι → R) (W Qc : R)
    (hs : ∀ i ∈ S, (s0 i + Qc) * a i = 1) (ht : ∀ i ∈ S, s0 i * (e i * W) = 1)
    (ha : ∀ i ∈ S, a i ∈ Z) (he : ∀ i ∈ S, e i ∈ Z) (hW : W ∈ Z) :
    ∃ E F : R, E ∈ Z ∧ F ∈ Z ∧
      ∑ i ∈ S, a i = W * ∑ i ∈ S, e i - Qc * W ^ 2 * ∑ i ∈ S, e i ^ 2
        + Qc ^ 2 * W ^ 3 * ∑ i ∈ S, e i ^ 3 + Qc ^ 3 * E ∧
      ∑ i ∈ S, a i ^ 2 = W ^ 2 * ∑ i ∈ S, e i ^ 2 - 2 * Qc * W ^ 3 * ∑ i ∈ S, e i ^ 3
        + Qc ^ 2 * F := by
  have k0 (i) (hi : i ∈ S) : a i = e i * W - Qc * (e i * W) * a i := by
    linear_combination (e i * W) * hs i hi - a i * ht i hi
  have k1 (i) (hi : i ∈ S) : a i = W * e i - Qc * W ^ 2 * e i ^ 2 + Qc ^ 2 * W ^ 3 * e i ^ 3
      + Qc ^ 3 * (-((e i * W) ^ 3 * a i)) := by
    linear_combination (1 - Qc * (e i * W) + Qc ^ 2 * (e i * W) ^ 2) * k0 i hi
  have k2 (i) (hi : i ∈ S) : a i ^ 2 = W ^ 2 * e i ^ 2 - 2 * Qc * W ^ 3 * e i ^ 3
      + Qc ^ 2 * ((e i * W) ^ 3 * a i + (e i * W) ^ 3 * a i + (e i * W) ^ 2 * a i ^ 2) := by
    linear_combination (a i + e i * W - Qc * (e i * W) * a i - 2 * Qc * (e i * W) ^ 2) * k0 i hi
  refine ⟨∑ i ∈ S, -((e i * W) ^ 3 * a i),
    ∑ i ∈ S, ((e i * W) ^ 3 * a i + (e i * W) ^ 3 * a i + (e i * W) ^ 2 * a i ^ 2),
    Z.sum_mem fun i hi => Z.neg_mem (Z.mul_mem (Z.pow_mem (Z.mul_mem (he i hi) hW) 3) (ha i hi)),
    Z.sum_mem fun i hi => Z.add_mem
      (Z.add_mem (Z.mul_mem (Z.pow_mem (Z.mul_mem (he i hi) hW) 3) (ha i hi))
        (Z.mul_mem (Z.pow_mem (Z.mul_mem (he i hi) hW) 3) (ha i hi)))
      (Z.mul_mem (Z.pow_mem (Z.mul_mem (he i hi) hW) 2) (Z.pow_mem (ha i hi) 2)), ?_, ?_⟩
  · rw [sum_congr rfl k1, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  · rw [sum_congr rfl k2, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]

/-! ## K-specific facts -/

theorem q66_nat_norm {T N : ℤ} {p : ℕ} (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (x : ℕ × ℕ)
    (hx : ¬ (p ∣ x.1 ∧ p ∣ x.2)) :
    ¬ (p : ℤ) ∣ ((x.1 : ℤ) ^ 2 + T * (x.1 : ℤ) * (x.2 : ℤ) + N * (x.2 : ℤ) ^ 2) :=
  C63.q66_r1_norm_not_dvd hp hin
    (fun h => hx ⟨Int.natCast_dvd_natCast.mp h.1, Int.natCast_dvd_natCast.mp h.2⟩)

/-- (u + v ω) · aK(u,v) = 1 for a lattice point not divisible by p (inert p). -/
theorem q66_aK_mul {T N : ℤ} {p : ℕ} (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (x : ℕ × ℕ)
    (hx : ¬ (p ∣ x.1 ∧ p ∣ x.2)) :
    (sK T N x.1 + sK T N x.2 * wK T N) * aK T N x = 1 := by
  have hn := C63.q66_r1_cast_ne_zero (q66_nat_norm hp hin x hx)
  have hn0 : ((x.1 : ℚ)) ^ 2 + T * (x.1 : ℚ) * (x.2 : ℚ) + N * (x.2 : ℚ) ^ 2 ≠ 0 := by
    push_cast at hn; exact hn
  have e : sK T N x.1 + sK T N x.2 * wK T N = toK T N ((x.1 : ℚ), (x.2 : ℚ)) := by
    apply QuadraticAlgebra.ext <;> simp [sK, wK, toK]
  rw [e]
  exact q66_inv_mul T N _ hn0

/-- aK(u,v) is p-integral. -/
theorem q66_aK_mem {T N : ℤ} {p : ℕ} (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (x : ℕ × ℕ)
    (hx : ¬ (p ∣ x.1 ∧ p ∣ x.2)) : aK T N x ∈ ZpK T N p hp := by
  have hn := q66_nat_norm hp hin x hx
  exact ⟨⟨(x.1 : ℤ) + T * x.2, _, hn, by simp [aK, toK, inv]⟩,
    ⟨-(x.2 : ℤ), _, hn, by simp [aK, toK, inv]⟩⟩

theorem q66_eK_mem (T N : ℤ) {p : ℕ} (hp : p.Prime) (u : ℕ) (hu : ¬ p ∣ u) :
    eK T N u ∈ ZpK T N p hp :=
  ⟨⟨1, u, fun h => hu (Int.natCast_dvd_natCast.mp h), by simp [eK, sK]⟩, C63.q66_r1_PI_zero hp 0⟩

theorem q66_eK_mul (T N : ℤ) (u : ℕ) (hu : u ≠ 0) : sK T N u * eK T N u = 1 := by
  have : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  rw [eK, ← q66_sK_mul, mul_inv_cancel₀ this]; rfl

theorem q66_half_mem (T N : ℤ) {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    sK T N (1 / 2) ∈ ZpK T N p hp :=
  ⟨⟨1, 2, fun h => by have := Int.le_of_dvd (by norm_num) h; omega, by simp [sK]⟩,
    C63.q66_r1_PI_zero hp 0⟩

theorem q66_sK_two (T N : ℤ) : sK T N 2 = 2 := by
  rw [show (2 : ℚ) = 1 + 1 by norm_num, q66_sK_add, q66_sK_one]; norm_num

theorem q66_two_half (T N : ℤ) : 2 * sK T N (1 / 2) = 1 := by
  rw [← q66_sK_two, ← q66_sK_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num]; rfl

theorem q66_mem_Sq {p q u : ℕ} : u ∈ Sq p q ↔ (1 ≤ u ∧ u < q) ∧ ¬ p ∣ u := by
  simp [Sq]

theorem q66_mem_Iq {p q : ℕ} {x : ℕ × ℕ} :
    x ∈ Iq p q ↔ (((1 ≤ x.1 ∧ x.1 ≤ q) ∧ (1 ≤ x.2 ∧ x.2 ≤ q)) ∧ ¬ (p ∣ x.1 ∧ p ∣ x.2)) ∧
      (x.1 < q ∧ x.2 < q) := by
  simp only [Iq, Uq, mem_filter, mem_product, mem_Icc]

theorem q66_dvd_sub {p q u : ℕ} (hpq : p ∣ q) (hu : u ≤ q) : p ∣ q - u ↔ p ∣ u := by
  constructor
  · intro h
    have := Nat.dvd_sub hpq h
    rwa [Nat.sub_sub_self hu] at this
  · intro h; exact Nat.dvd_sub hpq h

/-- The reflection u ↦ q − u is an involution of {1 ≤ u < q, p ∤ u}. -/
theorem q66_Sq_refl {p q u : ℕ} (hpq : p ∣ q) (hu : u ∈ Sq p q) :
    q - u ∈ Sq p q ∧ q - (q - u) = u := by
  rw [q66_mem_Sq] at hu ⊢
  refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
  rw [q66_dvd_sub hpq (by omega)]; exact hu.2

/-- The reflection (u,v) ↦ (q − u, q − v) is an involution of the interior of U_q. -/
theorem q66_Iq_refl {p q : ℕ} {x : ℕ × ℕ} (hpq : p ∣ q) (hx : x ∈ Iq p q) :
    (q - x.1, q - x.2) ∈ Iq p q ∧ (q - (q - x.1), q - (q - x.2)) = x := by
  rw [q66_mem_Iq] at hx ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6, h7⟩ := hx
  refine ⟨⟨⟨⟨⟨by simp only; omega, by simp only; omega⟩, by simp only; omega, by simp only; omega⟩, ?_⟩,
    by simp only; omega, by simp only; omega⟩, ?_⟩
  · simp only
    rw [q66_dvd_sub hpq h2, q66_dvd_sub hpq h4]; exact h5
  · apply Prod.ext <;> simp only <;> omega

/-- Interior/axis split of U_q. -/
theorem q66_Uq_split {M : Type*} [AddCommMonoid M] (p q : ℕ) (hpq : p ∣ q)
    (f : ℕ × ℕ → M) :
    ∑ x ∈ Uq p q, f x = ∑ x ∈ Iq p q, f x + ∑ v ∈ Sq p q, f (q, v) + ∑ u ∈ Sq p q, f (u, q) := by
  unfold Iq
  rw [← sum_filter_add_sum_filter_not (Uq p q) (fun x => x.1 < q ∧ x.2 < q) f, add_assoc]
  congr 1
  rw [← sum_filter_add_sum_filter_not _ (fun x => x.1 = q) f]
  congr 1
  · refine sum_nbij' (fun x => x.2) (fun v => (q, v)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Uq, mem_filter, mem_product, mem_Icc] at hx
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, h7⟩ := hx
      have hnd : ¬ p ∣ x.2 := fun h => h5 ⟨by rw [h7]; exact hpq, h⟩
      have hne : x.2 ≠ q := fun h => hnd (by rw [h]; exact hpq)
      rw [q66_mem_Sq]
      exact ⟨⟨h3, by omega⟩, hnd⟩
    · intro v hv
      rw [q66_mem_Sq] at hv
      simp only [Uq, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨⟨by omega, le_refl _⟩, by omega, by omega⟩, fun h => hv.2 h.2⟩,
        fun h => lt_irrefl _ h.1⟩, trivial⟩
    · intro x hx
      simp only [mem_filter] at hx
      exact Prod.ext hx.2.symm rfl
    · intro v _; rfl
    · intro x hx
      simp only [mem_filter] at hx
      rw [show x = (q, x.2) from Prod.ext hx.2 rfl]
  · refine sum_nbij' (fun x => x.1) (fun u => (u, q)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Uq, mem_filter, mem_product, mem_Icc] at hx
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, h7⟩ := hx
      have h8 : x.2 = q := by
        by_contra h
        exact h6 ⟨by omega, by omega⟩
      have hnd : ¬ p ∣ x.1 := fun h => h5 ⟨h, by rw [h8]; exact hpq⟩
      rw [q66_mem_Sq]
      exact ⟨⟨h1, by omega⟩, hnd⟩
    · intro u hu
      rw [q66_mem_Sq] at hu
      simp only [Uq, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega, le_refl _⟩, fun h => hu.2 h.1⟩,
        fun h => lt_irrefl _ h.2⟩, by omega⟩
    · intro x hx
      simp only [Uq, mem_filter, mem_product, mem_Icc] at hx
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, h7⟩ := hx
      have h8 : x.2 = q := by
        by_contra h
        exact h6 ⟨by omega, by omega⟩
      exact Prod.ext rfl h8.symm
    · intro u _; rfl
    · intro x hx
      simp only [Uq, mem_filter, mem_product, mem_Icc] at hx
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, h7⟩ := hx
      have h8 : x.2 = q := by
        by_contra h
        exact h6 ⟨by omega, by omega⟩
      rw [show x = (x.1, q) from Prod.ext rfl h8]

theorem q66_sum_eK (T N : ℤ) (p q : ℕ) : ∑ u ∈ Sq p q, eK T N u = sK T N (h1 p q) := by
  rw [h1, q66_sK_sum]; rfl

theorem q66_sum_eK2 (T N : ℤ) (p q : ℕ) : ∑ u ∈ Sq p q, eK T N u ^ 2 = sK T N (h2 p q) := by
  rw [h2, q66_sK_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [eK, sq, ← q66_sK_mul, sq, mul_inv]

/-! ## The rational power sums (inside K, any T N) -/

/-- Reflection relation for h: `2 h₁ + q h₂ = q³ E`, and `h₃ = q G`, with `E, G` p-integral. -/
theorem q66_h_refl (T N : ℤ) {p : ℕ} (hp : p.Prime) (h2p : 2 < p) (q : ℕ) (hpq : p ∣ q) :
    ∃ E G : K T N, E ∈ ZpK T N p hp ∧ G ∈ ZpK T N p hp ∧
      2 * sK T N (h1 p q) + sK T N q * sK T N (h2 p q) = sK T N q ^ 3 * E ∧
      ∑ u ∈ Sq p q, eK T N u ^ 3 = sK T N q * G := by
  have := q66_refl (ZpK T N p hp) (Sq p q) (fun u => q - u) (fun u => sK T N u) (eK T N)
    (sK T N q) (sK T N (1 / 2)) (q66_two_half T N) (q66_half_mem T N hp h2p)
    (fun u hu => (q66_Sq_refl hpq hu).1) (fun u hu => (q66_Sq_refl hpq hu).2)
    (fun u hu => q66_eK_mul T N u (by have := (q66_mem_Sq.mp hu).1; omega))
    (fun u hu => by
      have := (q66_mem_Sq.mp hu).1
      show sK T N ((q - u : ℕ) : ℚ) = _
      rw [Nat.cast_sub (by omega), q66_sK_sub])
    (fun u hu => q66_eK_mem T N hp u (q66_mem_Sq.mp hu).2)
  rwa [q66_sum_eK, q66_sum_eK2] at this

theorem q66_sK_pow_mem (T N : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    PIK p k (sK T N ((p ^ k : ℕ) : ℚ)) :=
  ⟨⟨1, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by
    show (((p ^ k : ℕ) : ℚ)) = (p : ℚ) ^ k * ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ)
    push_cast; ring⟩, C63.q66_r1_PI_zero hp k⟩

theorem q66_cube_mem (T N : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) (E : K T N)
    (hE : E ∈ ZpK T N p hp) : PIK p (3 * k) (sK T N ((p ^ k : ℕ) : ℚ) ^ 3 * E) := by
  have hq := q66_sK_pow_mem T N hp k
  have := q66_r1b_PIK_mul hp (q66_r1b_PIK_mul hp (q66_r1b_PIK_mul hp hq hq) hq) (show PIK p 0 E from hE)
  rw [show 3 * k = k + k + k + 0 by ring, pow_three']
  exact this

theorem q66_two_not_dvd {p : ℕ} (h2p : 2 < p) : ¬ (p : ℤ) ∣ 2 := fun h => by
  have := Int.le_of_dvd (by norm_num) h; omega

/-- h₃(q) ≡ 0 mod q (PI form): Σ_{1≤u<q, p∤u} u⁻³ ∈ q Z_(p). -/
theorem q66_h3 {p : ℕ} (hp : p.Prime) (h2p : 2 < p) (k : ℕ) (hk : 1 ≤ k) :
    PDvd p k (∑ u ∈ Sq p (p ^ k), ((u : ℚ)⁻¹) ^ 3) := by
  obtain ⟨E, G, hE, hG, h, h3⟩ := q66_h_refl 0 0 hp h2p (p ^ k) (dvd_pow_self p (by omega))
  have hm : PIK p (k + 0) (sK 0 0 ((p ^ k : ℕ) : ℚ) * G) :=
    q66_r1b_PIK_mul hp (q66_sK_pow_mem 0 0 hp k) (show PIK p 0 G from hG)
  rw [← h3] at hm
  have e : (∑ u ∈ Sq p (p ^ k), eK 0 0 u ^ 3) = sK 0 0 (∑ u ∈ Sq p (p ^ k), ((u : ℚ)⁻¹) ^ 3) := by
    rw [q66_sK_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [eK, pow_three, pow_three, q66_sK_mul, q66_sK_mul]
  rw [e] at hm
  exact C63.q66_r1_PI_PDvd hp hm.1

/-- **Milestone M1**: h₁(q) ≡ −(q/2) h₂(q) mod q³. -/
theorem q66_M1 : MilestoneM1 := by
  intro p k hp h5 hk
  obtain ⟨E, G, hE, hG, h, -⟩ := q66_h_refl 0 0 hp (by omega) (p ^ k) (dvd_pow_self p (by omega))
  have hm := q66_cube_mem 0 0 hp k E hE
  rw [← h] at hm
  have h1 : PI p (3 * k) (((2 : ℤ) : ℚ) * (h1 p (p ^ k) + (((p ^ k : ℕ) : ℚ) / 2) * h2 p (p ^ k))) := by
    have e : (2 * sK 0 0 (h1 p (p ^ k)) + sK 0 0 ((p ^ k : ℕ) : ℚ) * sK 0 0 (h2 p (p ^ k))).re
        = ((2 : ℤ) : ℚ) * (h1 p (p ^ k) + (((p ^ k : ℕ) : ℚ) / 2) * h2 p (p ^ k)) := by
      rw [← q66_sK_two, ← q66_sK_mul, ← q66_sK_mul, ← q66_sK_add]
      change 2 * h1 p (p ^ k) + ((p ^ k : ℕ) : ℚ) * h2 p (p ^ k) = _
      push_cast; ring
    rw [← e]; exact hm.1
  exact C63.q66_r1_PI_PDvd hp (C63.q66_r1_PI_cancel hp (q66_two_not_dvd (by omega)) h1)

/-! ## M2: interior reflection, axis expansions, assembly -/

theorem q66_wK_mem (T N : ℤ) {p : ℕ} (hp : p.Prime) : wK T N ∈ ZpK T N p hp :=
  ⟨C63.q66_r1_PI_zero hp 0, (show PI p 0 (1 : ℚ) from by simpa using q66_r1b_PI_int hp 1)⟩

theorem q66_01 {p : ℕ} (hp : p.Prime) : ¬ (p ∣ ((0 : ℕ), (1 : ℕ)).1 ∧ p ∣ ((0 : ℕ), (1 : ℕ)).2) :=
  fun h => hp.one_lt.ne' (Nat.dvd_one.mp h.2)

/-- ω · ω⁻¹ = 1 (ω⁻¹ = aK (0,1); N is a unit mod p by inertness). -/
theorem q66_wW {T N : ℤ} {p : ℕ} (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) : wK T N * aK T N (0, 1) = 1 := by
  have h : (sK T N ((0 : ℕ) : ℚ) + sK T N ((1 : ℕ) : ℚ) * wK T N) * aK T N (0, 1) = 1 :=
    q66_aK_mul hp hin (0, 1) (q66_01 hp)
  rw [Nat.cast_zero, Nat.cast_one, show sK T N 0 = 0 from rfl, q66_sK_one, zero_add, one_mul] at h
  exact h

/-- Interior relation: with c = q(1+ω), `2 M₁int + c M₂int = c³ E` and `M₃int = c G`, E, G p-integral. -/
theorem q66_int_refl {T N : ℤ} {p : ℕ} (hp : p.Prime) (h2p : 2 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (q : ℕ) (hpq : p ∣ q) :
    ∃ E G : K T N, E ∈ ZpK T N p hp ∧ G ∈ ZpK T N p hp ∧
      2 * ∑ x ∈ Iq p q, aK T N x + sK T N q * (1 + wK T N) * ∑ x ∈ Iq p q, aK T N x ^ 2
        = (sK T N q * (1 + wK T N)) ^ 3 * E ∧
      ∑ x ∈ Iq p q, aK T N x ^ 3 = sK T N q * (1 + wK T N) * G :=
  q66_refl (ZpK T N p hp) (Iq p q) (fun x => (q - x.1, q - x.2))
    (fun x => sK T N x.1 + sK T N x.2 * wK T N) (aK T N)
    (sK T N q * (1 + wK T N)) (sK T N (1 / 2)) (q66_two_half T N) (q66_half_mem T N hp h2p)
    (fun x hx => (q66_Iq_refl hpq hx).1) (fun x hx => (q66_Iq_refl hpq hx).2)
    (fun x hx => q66_aK_mul hp hin x (q66_mem_Iq.mp hx).1.2)
    (fun x hx => by
      have h := q66_mem_Iq.mp hx
      show sK T N ((q - x.1 : ℕ) : ℚ) + sK T N ((q - x.2 : ℕ) : ℚ) * wK T N = _
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), q66_sK_sub, q66_sK_sub]
      ring)
    (fun x hx => q66_aK_mem hp hin x (q66_mem_Iq.mp hx).1.2)

/-- Column axis u = q: sums of (q + vω)^{-1}, (q + vω)^{-2} over p ∤ v, expanded in q. -/
theorem q66_col {T N : ℤ} {p : ℕ} (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (q : ℕ) (_hpq : p ∣ q) :
    ∃ E F : K T N, E ∈ ZpK T N p hp ∧ F ∈ ZpK T N p hp ∧
      ∑ v ∈ Sq p q, aK T N (q, v) = aK T N (0, 1) * sK T N (h1 p q)
        - sK T N q * aK T N (0, 1) ^ 2 * sK T N (h2 p q)
        + sK T N q ^ 2 * aK T N (0, 1) ^ 3 * ∑ u ∈ Sq p q, eK T N u ^ 3 + sK T N q ^ 3 * E ∧
      ∑ v ∈ Sq p q, aK T N (q, v) ^ 2 = aK T N (0, 1) ^ 2 * sK T N (h2 p q)
        - 2 * sK T N q * aK T N (0, 1) ^ 3 * ∑ u ∈ Sq p q, eK T N u ^ 3 + sK T N q ^ 2 * F := by
  have := q66_axis (ZpK T N p hp) (Sq p q) (fun v => sK T N v * wK T N) (fun v => aK T N (q, v))
    (eK T N) (aK T N (0, 1)) (sK T N q)
    (fun v hv => by
      have h := q66_aK_mul hp hin (q, v) (fun h => (q66_mem_Sq.mp hv).2 h.2)
      rw [add_comm]; exact h)
    (fun v hv => by
      have h1 := q66_eK_mul T N v (by have := (q66_mem_Sq.mp hv).1; omega)
      have h2 := q66_wW hp hin
      show sK T N v * wK T N * (eK T N v * aK T N (0, 1)) = 1
      linear_combination (wK T N * aK T N (0, 1)) * h1 + h2)
    (fun v hv => q66_aK_mem hp hin (q, v) (fun h => (q66_mem_Sq.mp hv).2 h.2))
    (fun v hv => q66_eK_mem T N hp v (q66_mem_Sq.mp hv).2)
    (q66_aK_mem hp hin (0, 1) (q66_01 hp))
  rwa [q66_sum_eK, q66_sum_eK2] at this

/-- Row axis v = q: sums of (u + qω)^{-1}, (u + qω)^{-2} over p ∤ u, expanded in qω. -/
theorem q66_row {T N : ℤ} {p : ℕ} (hp : p.Prime)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (q : ℕ) (_hpq : p ∣ q) :
    ∃ E F : K T N, E ∈ ZpK T N p hp ∧ F ∈ ZpK T N p hp ∧
      ∑ u ∈ Sq p q, aK T N (u, q) = 1 * sK T N (h1 p q)
        - sK T N q * wK T N * 1 ^ 2 * sK T N (h2 p q)
        + (sK T N q * wK T N) ^ 2 * 1 ^ 3 * ∑ u ∈ Sq p q, eK T N u ^ 3
        + (sK T N q * wK T N) ^ 3 * E ∧
      ∑ u ∈ Sq p q, aK T N (u, q) ^ 2 = 1 ^ 2 * sK T N (h2 p q)
        - 2 * (sK T N q * wK T N) * 1 ^ 3 * ∑ u ∈ Sq p q, eK T N u ^ 3
        + (sK T N q * wK T N) ^ 2 * F := by
  have := q66_axis (ZpK T N p hp) (Sq p q) (fun u => sK T N u) (fun u => aK T N (u, q))
    (eK T N) 1 (sK T N q * wK T N)
    (fun u hu => q66_aK_mul hp hin (u, q) (fun h => (q66_mem_Sq.mp hu).2 h.1))
    (fun u hu => by
      have h1 := q66_eK_mul T N u (by have := (q66_mem_Sq.mp hu).1; omega)
      show sK T N u * (eK T N u * 1) = 1
      rw [mul_one]; exact h1)
    (fun u hu => q66_aK_mem hp hin (u, q) (fun h => (q66_mem_Sq.mp hu).2 h.1))
    (fun u hu => q66_eK_mem T N hp u (q66_mem_Sq.mp hu).2)
    (ZpK T N p hp).one_mem
  rwa [q66_sum_eK, q66_sum_eK2] at this

/-- Pure algebra: the interior, column, row and rational relations combine to (2.5) times 2. -/
theorem q66_axis_assemble {R : Type*} [CommRing R]
    (Q w W H1 H2 H3 I1 I2 C1 C2 R1 R2 EI Ec Fc Er Fr Eh g3 M1K M2K : R)
    (hI : 2 * I1 + Q * (1 + w) * I2 = (Q * (1 + w)) ^ 3 * EI)
    (hC1 : C1 = W * H1 - Q * W ^ 2 * H2 + Q ^ 2 * W ^ 3 * H3 + Q ^ 3 * Ec)
    (hC2 : C2 = W ^ 2 * H2 - 2 * Q * W ^ 3 * H3 + Q ^ 2 * Fc)
    (hR1 : R1 = 1 * H1 - Q * w * 1 ^ 2 * H2 + (Q * w) ^ 2 * 1 ^ 3 * H3 + (Q * w) ^ 3 * Er)
    (hR2 : R2 = 1 ^ 2 * H2 - 2 * (Q * w) * 1 ^ 3 * H3 + (Q * w) ^ 2 * Fr)
    (hH : 2 * H1 + Q * H2 = Q ^ 3 * Eh) (hG : H3 = Q * g3) (hw : w * W = 1)
    (hM1 : M1K = I1 + C1 + R1) (hM2 : M2K = I2 + C2 + R2) :
    2 * M1K + Q * ((1 + w) * M2K + (w + W ^ 2) * H2) =
      Q ^ 3 * ((1 + w) ^ 3 * EI + (Ec + Ec) + w ^ 3 * (Er + Er) + (1 + w) * (Fc + w ^ 2 * Fr)
        + (1 + W) * Eh + (W ^ 3 + w ^ 2 - (1 + w) * (W ^ 3 + w)) * (g3 + g3)) := by
  linear_combination 2 * hM1 + Q * (1 + w) * hM2 + hI + 2 * hC1 + 2 * hR1 + Q * (1 + w) * hC2
    + Q * (1 + w) * hR2 + (1 + W) * hH
    + (2 * Q ^ 2 * W ^ 3 + 2 * Q ^ 2 * w ^ 2 - 2 * Q ^ 2 * (1 + w) * (W ^ 3 + w)) * hG
    + Q * H2 * W * hw

/-- He (2.5) times 2, in K: `2 M₁ + q[(1+ω) M₂ + (ω + ω⁻²) h₂] = q³ Y`, Y p-integral. -/
theorem q66_M2_core (T N : ℤ) {p : ℕ} (hp : p.Prime) (h2p : 2 < p)
    (hin : ¬ IsSquare (((T ^ 2 - 4 * N : ℤ)) : ZMod p)) (q : ℕ) (hpq : p ∣ q) :
    ∃ Y : K T N, Y ∈ ZpK T N p hp ∧
      2 * ∑ x ∈ Uq p q, aK T N x + sK T N q * ((1 + wK T N) * ∑ x ∈ Uq p q, aK T N x ^ 2
        + (wK T N + aK T N (0, 1) ^ 2) * sK T N (h2 p q)) = sK T N q ^ 3 * Y := by
  obtain ⟨EI, GI, hEI, -, hI, -⟩ := q66_int_refl hp h2p hin q hpq
  obtain ⟨Ec, Fc, hEc, hFc, hC1, hC2⟩ := q66_col hp hin q hpq
  obtain ⟨Er, Fr, hEr, hFr, hR1, hR2⟩ := q66_row hp hin q hpq
  obtain ⟨Eh, g3, hEh, hg3, hH, hG⟩ := q66_h_refl T N hp h2p q hpq
  have hM1 := q66_Uq_split p q hpq (aK T N)
  have hM2 := q66_Uq_split p q hpq (fun x => aK T N x ^ 2)
  have key := q66_axis_assemble _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI hC1 hC2 hR1 hR2 hH hG
    (q66_wW hp hin) hM1 hM2
  have hwm := q66_wK_mem T N hp
  have hWm := q66_aK_mem hp hin (0, 1) (q66_01 hp)
  have Z := ZpK T N p hp
  have hw1 : 1 + wK T N ∈ ZpK T N p hp := (ZpK T N p hp).add_mem (ZpK T N p hp).one_mem hwm
  refine ⟨_, ?_, key⟩
  exact (ZpK T N p hp).add_mem ((ZpK T N p hp).add_mem ((ZpK T N p hp).add_mem
    ((ZpK T N p hp).add_mem ((ZpK T N p hp).add_mem
      ((ZpK T N p hp).mul_mem ((ZpK T N p hp).pow_mem hw1 3) hEI)
      ((ZpK T N p hp).add_mem hEc hEc))
      ((ZpK T N p hp).mul_mem ((ZpK T N p hp).pow_mem hwm 3) ((ZpK T N p hp).add_mem hEr hEr)))
      ((ZpK T N p hp).mul_mem hw1 ((ZpK T N p hp).add_mem hFc
        ((ZpK T N p hp).mul_mem ((ZpK T N p hp).pow_mem hwm 2) hFr))))
      ((ZpK T N p hp).mul_mem ((ZpK T N p hp).add_mem (ZpK T N p hp).one_mem hWm) hEh))
    ((ZpK T N p hp).mul_mem ((ZpK T N p hp).sub_mem
      ((ZpK T N p hp).add_mem ((ZpK T N p hp).pow_mem hWm 3) ((ZpK T N p hp).pow_mem hwm 2))
      ((ZpK T N p hp).mul_mem hw1 ((ZpK T N p hp).add_mem ((ZpK T N p hp).pow_mem hWm 3) hwm)))
      ((ZpK T N p hp).add_mem hg3 hg3))

/-- The Milestone-M2 expression, transported to K. -/
theorem q66_toK_target (T N : ℤ) (p q : ℕ) (r : ℚ) :
    toK T N (M1 T N p q + mul T N (r, 0)
        (mul T N ((1 : ℚ), (1 : ℚ)) (M2 T N p q)
          + mul T N (omega + mul T N (inv T N omega) (inv T N omega)) (h2 p q, 0)))
    = ∑ x ∈ Uq p q, aK T N x + sK T N r * ((1 + wK T N) * ∑ x ∈ Uq p q, aK T N x ^ 2
        + (wK T N + aK T N (0, 1) ^ 2) * sK T N (h2 p q)) := by
  have e1 : toK T N ((1 : ℚ), (1 : ℚ)) = 1 + wK T N := by
    apply QuadraticAlgebra.ext
    · show (1 : ℚ) = 1 + 0
      norm_num
    · show (1 : ℚ) = 0 + 1
      norm_num
  have e2 : toK T N (inv T N omega) = aK T N (0, 1) := by
    rw [aK]; simp only [Nat.cast_zero, Nat.cast_one]; rfl
  rw [q66_map_add, q66_r1b_toK_mul, q66_map_add, q66_r1b_toK_mul, q66_r1b_toK_mul, q66_map_add, q66_r1b_toK_mul,
    M1, M2, q66_map_sum, q66_map_sum, e1, e2]
  simp only [q66_r1b_toK_mul, sq]
  rfl

theorem q66_halve {R : Type*} [CommRing R] (A B Q hq half Y : R) (h : 2 * A + Q * B = Q ^ 3 * Y)
    (hh : 2 * hq = Q) (h2 : 2 * half = 1) : A + hq * B = Q ^ 3 * (half * Y) := by
  linear_combination half * h - (A + hq * B) * h2 + B * half * hh

/-- **Milestone M2** (He (2.5)): M₁(q) ≡ −(q/2)[(1+ω) M₂(q) + (ω+ω⁻²) h₂(q)] mod q³. -/
theorem q66_M2 : MilestoneM2 := by
  intro T N p k hp h5 hk _ hin
  obtain ⟨Y, hY, h⟩ := q66_M2_core T N hp (by omega) hin (p ^ k) (dvd_pow_self p (by omega))
  have hh : 2 * sK T N (((p ^ k : ℕ) : ℚ) / 2) = sK T N ((p ^ k : ℕ) : ℚ) := by
    rw [← q66_sK_two, ← q66_sK_mul]; congr 1; ring
  have hm : PIK p (3 * k) (toK T N (M1 T N p (p ^ k) + mul T N ((((p ^ k : ℕ) : ℚ) / 2), 0)
        (mul T N ((1 : ℚ), (1 : ℚ)) (M2 T N p (p ^ k))
          + mul T N (omega + mul T N (inv T N omega) (inv T N omega)) (h2 p (p ^ k), 0)))) := by
    rw [q66_toK_target, q66_halve _ _ _ _ _ _ h hh (q66_two_half T N)]
    exact q66_cube_mem T N hp k _ ((ZpK T N p hp).mul_mem (q66_half_mem T N hp (by omega)) hY)
  exact ⟨C63.q66_r1_PI_PDvd hp hm.1, C63.q66_r1_PI_PDvd hp hm.2⟩


theorem q66_M3_full : Conj := q66_M3_of_M1_M2 q66_M1 q66_M2

theorem full_result : Conj := q66_M3_full
end CalderonQuad66
