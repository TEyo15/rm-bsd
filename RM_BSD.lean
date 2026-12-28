import Mathlib
import RM_Logic

/-!
# The Birch and Swinnerton-Dyer conjecture in Relational Mathematics

This file checks the deduction of the RM BSD theorem (BSD notes, Sections 18.11, 18.12 and 18.6):
for an elliptic curve `E` over `ℚ`,

* the order of vanishing of `L(E, s)` at `s = 1` equals the rank of `E(ℚ)`,
* the Tate–Shafarevich group `Ш(E)` is finite,
* `L⁽ʳ⁾(E, 1) / r! = Ω · Reg · #Ш · ∏ c_p / #E(ℚ)_tors²`.

What is a Mathlib object here: the curve (`WeierstrassCurve ℚ`), its group of rational points and
hence its rank and torsion, its L-series (`WeierstrassCurve.LSeries`), analytic order of vanishing
(`analyticOrderAt`), iterated derivatives, the k-leg spaces `Iᵏ/Iᵏ⁺¹` of an ideal.

What enters as named hypotheses (Mathlib does not define these objects or prove these theorems):

* `Invariants`: the analytic continuation `L` of the L-series, `Ш` as an abelian group, the real
  period `ω₁` of `E⁰(ℝ)`, `#(E(ℝ)/E⁰(ℝ))`, the Tamagawa product, the regulator `Reg_S` of the
  height `ĥ/2` on a basis of `E(ℚ)/tors`.
* Cited theorems: `Modularity` (the L-series extends to an entire function), `Archimedean`
  (Mordell–Weil torsion finite, Néron–Tate positivity, positivity of `ω₁` and of the local factors),
  `FinitePlaceTheorems` (Serre, Kato, Mazur's control theorem, the Kummer map, Kim's structure
  theorem).
* Theorem 2.2 of the paper (places close together), `PlacesClose`, for the whole law (membership
  and leading term, one constant `κ = 2ʳ · bracket · #Ш`, `∞` included). The paper proves it from
  Axioms 3, 6 and 7 in Section 4.1; here it enters as a hypothesis.

Logic (paper, Section 2): excluded middle and definite description for `ℕ` enter as the named
hypotheses `RMLogic.ExcludedMiddle` and `RMLogic.NatDescription` of `RM_Logic.lean`; no declaration
of this file uses `Classical` directly (checked in `RM_BSD_Audit.lean`).

Written 22 December 2026.
-/

noncomputable section

namespace RMBSD

open scoped ENNReal

/-! ## 1. The k-leg spaces (Construction 18.11a) -/

section Legs

variable {A : Type*} [CommRing A] (I : Ideal A)

/-- The `k`-leg space `𝒮ₖ = Iᵏ / Iᵏ⁺¹` of an ideal `I` (for RM: the augmentation ideal of the
group ring of the idele classes of `ℚ`, whose legs are read through the log functionals of the
places). -/
abbrev LegSpace (k : ℕ) : Type _ :=
  ↥(I ^ k) ⧸ Submodule.comap (I ^ k : Submodule A A).subtype (I ^ (k + 1))

/-- The `k`-leg piece of an element of `Iᵏ`: its class in `𝒮ₖ`. -/
def legPiece (k : ℕ) (x : ↥(I ^ k)) : LegSpace I k :=
  Submodule.Quotient.mk x

/-- An element of `Iᵏ⁺¹` has zero `k`-leg piece. -/
theorem legPiece_eq_zero_of_mem {k : ℕ} (x : ↥(I ^ k)) (hx : (x : A) ∈ I ^ (k + 1)) :
    legPiece I k x = 0 := by
  unfold legPiece
  rw [Submodule.Quotient.mk_eq_zero]
  exact hx

/-- Membership `x ∈ Iʳ` gives `x ∈ Iᵏ` for every `k ≤ r`. -/
theorem mem_pow_of_le {r k : ℕ} (hk : k ≤ r) {x : A} (hx : x ∈ I ^ r) : x ∈ I ^ k :=
  Ideal.pow_le_pow_right hk hx

/-- Membership (first part of the law): if `x ∈ Iʳ`, every `k`-leg piece with `k < r` vanishes. -/
theorem legPiece_eq_zero_below {r k : ℕ} (hk : k < r) {x : A} (hx : x ∈ I ^ r) :
    legPiece I k ⟨x, mem_pow_of_le I hk.le hx⟩ = 0 :=
  legPiece_eq_zero_of_mem I _ (mem_pow_of_le I (Nat.succ_le_of_lt hk) hx)

end Legs

/-! ## 2. The leg at `∞`: the order of vanishing is read by the Taylor coefficients at `s = 1` -/

section Infinity

/-- Membership at `∞`: an analytic function has order at least `r` at `z₀` exactly when its
first `r` Taylor coefficients vanish there. -/
theorem membership_infinity_iff {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (r : ℕ) :
    (r : ℕ∞) ≤ analyticOrderAt f z₀ ↔ ∀ k < r, iteratedDeriv k f z₀ = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf

/-- Membership at `∞` together with a nonzero `r`-th coefficient fixes the order at `r`. -/
theorem order_eq_of_membership_of_leading {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) {r : ℕ}
    (hmem : ∀ k < r, iteratedDeriv k f z₀ = 0) (hlead : iteratedDeriv r f z₀ ≠ 0) :
    analyticOrderAt f z₀ = r :=
  (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mpr ⟨hmem, hlead⟩

end Infinity

/-! ## 3. The curve and its invariants -/

variable (E : WeierstrassCurve ℚ)

/-- The rank of `E(ℚ)`: the `ℤ`-rank of Mathlib's group of rational points. -/
def rank : ℕ := Module.finrank ℤ E.toAffine.Point

/-- The number of rational torsion points. -/
def torsCard : ℕ := Nat.card (AddCommGroup.torsion E.toAffine.Point)

/-- The classical invariants of `E` that Mathlib does not define. -/
@[nolint unusedArguments]
structure Invariants (E : WeierstrassCurve ℚ) : Type 1 where
  /-- The analytic continuation of the L-series of `E`. -/
  L : ℂ → ℂ
  /-- The Tate–Shafarevich group. -/
  Sha : Type
  /-- Its group structure. -/
  shaGroup : AddCommGroup Sha
  /-- The real period of the identity component `E⁰(ℝ)` (Néron differential). -/
  omega1 : ℝ
  /-- `#(E(ℝ)/E⁰(ℝ))`, which is `1` or `2`. -/
  cInf : ℕ
  /-- The Tamagawa product `∏ c_p`. -/
  tam : ℕ
  /-- The regulator of the height `ĥ/2` on a basis of `E(ℚ)/tors` (so that the classical
  Néron–Tate regulator is `2ʳ · regS`). -/
  regS : ℝ

attribute [instance] Invariants.shaGroup

variable {E}

/-- `bracket = #(E(ℝ)/E⁰(ℝ)) · ∏ c_p / #E(ℚ)_tors²` (BSD notes, §17.48). -/
def bracket (D : Invariants E) : ℝ := ((D.cInf : ℝ) * D.tam) / (torsCard E : ℝ) ^ 2

/-- The one constant of the law, `κ = 2ʳ · bracket · #Ш`, in `[0, ∞]`: `#Ш` is the
cardinality of `Ш` in `ℕ∞`, so `κ = ∞` exactly when `Ш` is infinite (and `bracket > 0`). -/
def kappa (D : Invariants E) : ℝ≥0∞ :=
  2 ^ rank E * ENNReal.ofReal (bracket D) * ((ENat.card D.Sha : ℕ∞) : ℝ≥0∞)

/-! ## 4. Cited theorems, as named hypotheses -/

/-- Cited: modularity of `E` (Wiles; Taylor–Wiles; Breuil–Conrad–Diamond–Taylor). The L-series
extends to an entire function. -/
structure Modularity (D : Invariants E) : Prop where
  entire : Differentiable ℂ D.L
  extends_LSeries : ∀ s : ℂ, 3 / 2 < s.re → D.L s = E.LSeries s

/-- Cited: the archimedean facts. Torsion of `E(ℚ)` is finite (Mordell–Weil), the Néron–Tate
pairing is positive definite on `E(ℚ)/tors` (so `Reg_S > 0`), `ω₁ > 0`, and the local factors are
positive. -/
structure Archimedean (D : Invariants E) : Prop where
  torsion_finite : Finite (AddCommGroup.torsion E.toAffine.Point)
  omega1_pos : 0 < D.omega1
  cInf_pos : 0 < D.cInf
  tam_pos : 0 < D.tam
  regS_pos : 0 < D.regS

/-- The finite-place data of the law, for a set of primes `p` (good ordinary, `p ≥ 5`, `p ∤ 2N`,
surjective mod-`p` representation, Manin constant prime to `p`): the `ℤ_p`-corank of
`Sel_{p^∞}(E/ℚ)`, the order at `T = 0` of the characteristic power series of the cyclotomic Selmer
dual `X`, the order at `T = 0` of the `p`-adic L-function `L_p(E, T)`, and the Kurihara order
`ord(δ̃)` (the least `ν(n)` with `δ̃ₙ ≠ 0`, `n` a product of Kolyvagin primes: the tame legs;
`⊤` when every `δ̃ₙ` vanishes). -/
structure FinitePlaces where
  primes : Set ℕ
  corankSel : ℕ → ℕ
  ordChar : ℕ → ℕ∞
  ordLp : ℕ → ℕ∞
  tameOrd : ℕ → ℕ∞

variable (E) in
/-- Cited: the theorems at the finite places.
* `primes_nonempty`: such primes exist (Serre 1972: surjective mod-`p` image for large `p`;
  ordinary primes have density one).
* `kato`: Kato's divisibility, `char X ∣ L_p` in `Λ ⊗ ℚ_p`, so `ord_T char X ≤ ord_T L_p`.
* `control`: Mazur's control theorem, `ord_T char X ≥ corank Sel_{p^∞}(E/ℚ)`.
* `mw_in_sel`: the Kummer map `E(ℚ) ⊗ ℚ_p/ℤ_p ↪ Sel_{p^∞}(E/ℚ)`.
* `kim`: Kim's structure theorem (arXiv 2203.12159, Thm 1.8 (1)): if `ord(δ̃) < ∞` then
  `ord(δ̃) = corank Sel_{p^∞}(E/ℚ)`. -/
structure FinitePlaceTheorems (F : FinitePlaces) : Prop where
  primes_nonempty : F.primes.Nonempty
  kato : ∀ p ∈ F.primes, F.ordChar p ≤ F.ordLp p
  control : ∀ p ∈ F.primes, (F.corankSel p : ℕ∞) ≤ F.ordChar p
  mw_in_sel : ∀ p ∈ F.primes, rank E ≤ F.corankSel p
  kim : ∀ p ∈ F.primes, F.tameOrd p ≠ ⊤ → F.tameOrd p = F.corankSel p

/-! ## 5. The law and places close together -/

variable (E) in
/-- The law at the finite places, membership part: at every prime of the set, the order is at
least the rank at `p` and at the tame legs (`μ_E ∈ I^rank` read at the finite places). -/
def MembershipFinite (F : FinitePlaces) : Prop :=
  ∀ p ∈ F.primes, (rank E : ℕ∞) ≤ F.ordLp p ∧ (rank E : ℕ∞) ≤ F.tameOrd p

/-- The law at `∞`, both parts: membership (Taylor coefficients of `L` at `s = 1` vanish below the
rank) and leading term (the coefficient at the rank is a real number `c` with
`c = κ · ω₁ · Reg_S` in `[0, ∞]`). -/
def LawAtInfinity (D : Invariants E) : Prop :=
  (∀ k < rank E, iteratedDeriv k D.L 1 = 0) ∧
    ∃ c : ℝ, iteratedDeriv (rank E) D.L 1 / ((rank E).factorial : ℂ) = c ∧
      ENNReal.ofReal c = kappa D * ENNReal.ofReal (D.omega1 * D.regS)

/-- **Theorem 2.2 of the paper (places close together), for the whole law.** A globally
closed relation has one law, with one constant, at every place, `∞` included. In the form used in
BSD notes §18.11–18.12: the law that holds at the finite places holds at `∞`, in both parts, with
the constant `κ = 2ʳ · bracket · #Ш`. -/
structure PlacesClose (D : Invariants E) (F : FinitePlaces) : Prop where
  transport : MembershipFinite E F → LawAtInfinity D

/-! ## 6. The deduction -/

variable {D : Invariants E} {F : FinitePlaces}

/-- **Lemma 18.11c (membership at the finite places).** From Kato's divisibility, the control
theorem, the Kummer map and Kim's structure theorem: the order is at least the rank at every `p` of
the set and at the tame legs. Nothing is assumed about `Ш`. -/
theorem membership_finite (hF : FinitePlaceTheorems E F) : MembershipFinite E F := by
  intro p hp
  have hsel : (rank E : ℕ∞) ≤ (F.corankSel p : ℕ∞) := by exact_mod_cast hF.mw_in_sel p hp
  refine ⟨?_, ?_⟩
  · calc (rank E : ℕ∞) ≤ (F.corankSel p : ℕ∞) := hsel
      _ ≤ F.ordChar p := hF.control p hp
      _ ≤ F.ordLp p := hF.kato p hp
  · -- the Kurihara order is either `⊤` or, by Kim, the Selmer corank
    have hk := hF.kim p hp
    revert hk
    cases F.tameOrd p with
    | top => intro _; exact le_top
    | coe n =>
      intro hk
      rw [hk (ENat.natCast_ne_top n)]
      exact hsel

/-- The law holds at `∞` (Theorem 2.2 applied to Lemma 18.11c). -/
theorem law_at_infinity (hF : FinitePlaceTheorems E F) (hR : PlacesClose D F) :
    LawAtInfinity D :=
  hR.transport (membership_finite hF)

theorem torsCard_pos (hA : Archimedean D) : 0 < torsCard E := by
  have := hA.torsion_finite
  exact Nat.card_pos

theorem bracket_pos (hA : Archimedean D) : 0 < bracket D := by
  unfold bracket
  have h1 : (0 : ℝ) < D.cInf := by exact_mod_cast hA.cInf_pos
  have h2 : (0 : ℝ) < D.tam := by exact_mod_cast hA.tam_pos
  have h3 : (0 : ℝ) < torsCard E := by exact_mod_cast torsCard_pos hA
  positivity

theorem omega_reg_pos (hA : Archimedean D) : 0 < D.omega1 * D.regS :=
  mul_pos hA.omega1_pos hA.regS_pos

/-- **Theorem 18.12a, step 3 (Ш is finite).** The leading coefficient at `∞` is a real number,
`ω₁ · Reg_S > 0` and `bracket > 0`, so `κ < ∞`, so `#Ш < ∞`. -/
theorem sha_finite (hA : Archimedean D) (hF : FinitePlaceTheorems E F) (hR : PlacesClose D F) :
    Finite D.Sha := by
  obtain ⟨-, c, -, hc⟩ := law_at_infinity hF hR
  have hωR : ENNReal.ofReal (D.omega1 * D.regS) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (omega_reg_pos hA)).ne'
  have hb : ENNReal.ofReal (bracket D) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (bracket_pos hA)).ne'
  have hcard : ENat.card D.Sha ≠ ⊤ := by
    intro htop
    have hk : kappa D = ⊤ := by
      unfold kappa
      rw [htop, ENat.toENNReal_top]
      exact ENNReal.mul_top (mul_ne_zero (pow_ne_zero _ (by norm_num)) hb)
    rw [hk, ENNReal.top_mul hωR] at hc
    exact ENNReal.ofReal_ne_top hc
  exact ENat.card_lt_top.mp (lt_top_iff_ne_top.mpr hcard)

theorem kappa_ne_zero (hA : Archimedean D) : kappa D ≠ 0 := by
  unfold kappa
  have hb : ENNReal.ofReal (bracket D) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (bracket_pos hA)).ne'
  have hs : ((ENat.card D.Sha : ℕ∞) : ℝ≥0∞) ≠ 0 := by
    have : ENat.card D.Sha ≠ 0 := (ENat.card_ne_zero_iff_nonempty _).mpr ⟨0⟩
    exact_mod_cast this
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hb) hs

/-- The leading coefficient at `∞` is a positive real number (Theorem 18.12a, step 4). -/
theorem leading_pos (hA : Archimedean D) (hF : FinitePlaceTheorems E F) (hR : PlacesClose D F) :
    ∃ c : ℝ, 0 < c ∧ iteratedDeriv (rank E) D.L 1 / ((rank E).factorial : ℂ) = c ∧
      ENNReal.ofReal c = kappa D * ENNReal.ofReal (D.omega1 * D.regS) := by
  obtain ⟨-, c, hcL, hc⟩ := law_at_infinity hF hR
  refine ⟨c, ?_, hcL, hc⟩
  have hωR : ENNReal.ofReal (D.omega1 * D.regS) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (omega_reg_pos hA)).ne'
  have : ENNReal.ofReal c ≠ 0 := by
    rw [hc]; exact mul_ne_zero (kappa_ne_zero hA) hωR
  exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr this)

theorem leading_ne_zero (hA : Archimedean D) (hF : FinitePlaceTheorems E F)
    (hR : PlacesClose D F) : iteratedDeriv (rank E) D.L 1 ≠ 0 := by
  obtain ⟨c, hc0, hcL, -⟩ := leading_pos hA hF hR
  intro h0
  rw [h0, zero_div] at hcL
  have : (c : ℂ) = 0 := hcL.symm
  exact hc0.ne' (by exact_mod_cast this)

/-- **Theorem 18.11d (orders close together; rank = order of vanishing).** -/
theorem order_eq_rank (hM : Modularity D) (hA : Archimedean D) (hF : FinitePlaceTheorems E F)
    (hR : PlacesClose D F) : analyticOrderAt D.L 1 = rank E :=
  order_eq_of_membership_of_leading (hM.entire.analyticAt 1) (law_at_infinity hF hR).1
    (leading_ne_zero hA hF hR)

/-- The order of vanishing at `s = 1` as a natural number: the least `k` with
`L⁽ᵏ⁾(E, 1) ≠ 0`, named by definite description (paper, Section 2), not selected. -/
def ordAtOne [RMLogic.ExcludedMiddle] [RMLogic.NatDescription] (D : Invariants E)
    (h : ∃ k, iteratedDeriv k D.L 1 ≠ 0) : ℕ :=
  RMLogic.least (fun k => iteratedDeriv k D.L 1 ≠ 0) h

theorem ordAtOne_eq_rank [RMLogic.ExcludedMiddle] [RMLogic.NatDescription]
    (hA : Archimedean D) (hF : FinitePlaceTheorems E F) (hR : PlacesClose D F) :
    ordAtOne D ⟨rank E, leading_ne_zero hA hF hR⟩ = rank E := by
  obtain ⟨hne, hmin⟩ :=
    RMLogic.least_spec (fun k => iteratedDeriv k D.L 1 ≠ 0) ⟨rank E, leading_ne_zero hA hF hR⟩
  unfold ordAtOne
  refine Nat.le_antisymm (hmin _ (leading_ne_zero hA hF hR)) (Nat.le_of_not_lt fun hlt => ?_)
  exact hne ((law_at_infinity hF hR).1 _ hlt)

/-- **Theorem 18.6c (the exact formula).** With `Ω = #(E(ℝ)/E⁰(ℝ)) · ω₁` and the classical
regulator `Reg = 2ʳ · Reg_S`:
`L⁽ʳ⁾(E, 1) / r! = Ω · Reg · #Ш · ∏ c_p / #E(ℚ)_tors²`. -/
theorem exact_formula (hA : Archimedean D) (hF : FinitePlaceTheorems E F) (hR : PlacesClose D F) :
    haveI := sha_finite hA hF hR
    iteratedDeriv (rank E) D.L 1 / ((rank E).factorial : ℂ) =
      (((D.cInf * D.omega1) * (2 ^ rank E * D.regS) * Nat.card D.Sha * D.tam /
        (torsCard E : ℝ) ^ 2 : ℝ) : ℂ) := by
  have := sha_finite hA hF hR
  obtain ⟨c, hc0, hcL, hc⟩ := leading_pos hA hF hR
  rw [hcL]
  congr 1
  have hb := (bracket_pos hA).le
  have hωR := (omega_reg_pos hA).le
  have hcard : ((ENat.card D.Sha : ℕ∞) : ℝ≥0∞) = (Nat.card D.Sha : ℝ≥0∞) := by
    rw [ENat.card_eq_coe_natCard]; rfl
  unfold kappa at hc
  rw [hcard] at hc
  have := congrArg ENNReal.toReal hc
  rw [ENNReal.toReal_ofReal hc0.le, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hωR,
    ENNReal.toReal_natCast] at this
  rw [this]
  have ht : (0 : ℝ) < torsCard E := by exact_mod_cast torsCard_pos hA
  unfold bracket
  field_simp
  norm_num
  ring

/-- **Theorem 18.6d (BSD in RM).** For an elliptic curve `E` over `ℚ`, under the cited theorems
and Theorem 2.2 of the paper (places close together): `Ш(E)` is finite, `ord_{s=1} L(E, s) = rank E(ℚ)`,
and the exact formula holds. -/
theorem bsd [E.IsElliptic] [RMLogic.ExcludedMiddle] [RMLogic.NatDescription]
    (hM : Modularity D) (hA : Archimedean D) (hF : FinitePlaceTheorems E F)
    (hR : PlacesClose D F) :
    ∃ _hfin : Finite D.Sha,
      analyticOrderAt D.L 1 = rank E ∧
      ordAtOne D ⟨rank E, leading_ne_zero hA hF hR⟩ = rank E ∧
      iteratedDeriv (rank E) D.L 1 / ((rank E).factorial : ℂ) =
        (((D.cInf * D.omega1) * (2 ^ rank E * D.regS) * Nat.card D.Sha * D.tam /
          (torsCard E : ℝ) ^ 2 : ℝ) : ℂ) :=
  ⟨sha_finite hA hF hR, order_eq_rank hM hA hF hR, ordAtOne_eq_rank hA hF hR,
    exact_formula hA hF hR⟩

/-- **Theorem 18.6d, rank part, stated with Mathlib's L-series.** The L-series of `E`
(`WeierstrassCurve.LSeries`) has an entire extension whose order of vanishing at `s = 1` is the
rank of Mathlib's group `E(ℚ)`. -/
theorem bsd_rank_LSeries [E.IsElliptic] (hM : Modularity D) (hA : Archimedean D)
    (hF : FinitePlaceTheorems E F) (hR : PlacesClose D F) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      analyticOrderAt L 1 = Module.finrank ℤ E.toAffine.Point :=
  ⟨D.L, hM.entire, hM.extends_LSeries, order_eq_rank hM hA hF hR⟩

end RMBSD
