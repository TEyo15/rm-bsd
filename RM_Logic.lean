/-
RM logic (paper, Section 2): excluded middle and natural-number description, stated separately, so that no
file uses Lean's `Classical.choice` (which bundles excluded middle, definite description
and arbitrary choice into one axiom).

* `ExcludedMiddle`: every proposition holds or fails. Used by proofs by contradiction.
* `NatDescription`: a property of natural numbers with exactly one witness names that
  witness. Used to name the least or greatest count with a property (rank, subrank,
  thresholds), which are determined, not selected.

Both hold in ZF without the axiom of choice. Neither selects among alternatives, so
neither conflicts with RM's Determined Choice (Axiom 7). They enter as hypotheses
(instance arguments), not as axioms: `#print axioms` shows no `Classical.choice`, and each
theorem's statement shows which of the two it assumes.

Written 17 Dec 2026 (Strassen route); reused unchanged for the BSD chain, 22 Dec 2026. Lean core only.
-/

namespace RMLogic

/-- Excluded middle as a named hypothesis. -/
class ExcludedMiddle : Prop where
  em : ∀ p : Prop, p ∨ ¬ p

/-- Definite description for natural numbers. -/
class NatDescription : Type where
  the : (p : Nat → Prop) → (∃ n, p n ∧ ∀ m, p m → m = n) → Nat
  the_spec : ∀ (p : Nat → Prop) (h : ∃ n, p n ∧ ∀ m, p m → m = n), p (the p h)

theorem em [ExcludedMiddle] (p : Prop) : p ∨ ¬ p := ExcludedMiddle.em p

theorem byContradiction [ExcludedMiddle] {p : Prop} (h : ¬ p → False) : p :=
  (em p).elim id (fun hn => (h hn).elim)

/-- A nonempty property of naturals has a least witness. -/
theorem exists_least [ExcludedMiddle] (p : Nat → Prop) (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  have key : ∀ N, ∀ n, n ≤ N → p n → ∃ k, p k ∧ ∀ m, p m → k ≤ m := by
    intro N
    induction N with
    | zero =>
      intro n hn hp
      have h0 : n = 0 := by omega
      subst h0
      exact ⟨0, hp, fun m _ => Nat.zero_le m⟩
    | succ N ih =>
      intro n hn hp
      rcases em (∃ m, m ≤ N ∧ p m) with ⟨m, hm, hpm⟩ | hno
      · exact ih m hm hpm
      · refine ⟨n, hp, fun m hpm => ?_⟩
        exact Nat.le_of_not_lt (fun hlt => hno ⟨m, by omega, hpm⟩)
  exact key n n (Nat.le_refl n) hn

/-- A nonempty property of naturals that is bounded above has a greatest witness. -/
theorem exists_greatest [ExcludedMiddle] (p : Nat → Prop) (h : ∃ n, p n) (B : Nat)
    (hB : ∀ n, p n → n ≤ B) : ∃ n, p n ∧ ∀ m, p m → m ≤ n := by
  obtain ⟨j, hj, hmin⟩ := exists_least (fun j => ∀ m, p m → m ≤ j) ⟨B, hB⟩
  refine ⟨j, ?_, hj⟩
  cases j with
  | zero =>
    obtain ⟨n, hn⟩ := h
    have h0 : n = 0 := by have := hj n hn; omega
    subst h0
    exact hn
  | succ j =>
    apply byContradiction
    intro hpj
    have hq : ∀ m, p m → m ≤ j := by
      intro m hm
      have h1 := hj m hm
      refine Nat.le_of_not_lt (fun hlt => ?_)
      have h2 : m = j + 1 := by omega
      subst h2
      exact hpj hm
    have := hmin j hq
    omega

/-- The least witness of `p` (determined: it is unique). -/
def least [ExcludedMiddle] [NatDescription] (p : Nat → Prop) (h : ∃ n, p n) : Nat :=
  NatDescription.the (fun n => p n ∧ ∀ m, p m → n ≤ m) (by
    obtain ⟨n, hn, hmin⟩ := exists_least p h
    exact ⟨n, ⟨hn, hmin⟩, fun m ⟨hm, hmmin⟩ => Nat.le_antisymm (hmmin n hn) (hmin m hm)⟩)

theorem least_spec [ExcludedMiddle] [NatDescription] (p : Nat → Prop) (h : ∃ n, p n) :
    p (least p h) ∧ ∀ m, p m → least p h ≤ m :=
  NatDescription.the_spec (fun n => p n ∧ ∀ m, p m → n ≤ m) _

/-- The greatest witness of a bounded `p` (determined: it is unique). -/
def greatest [ExcludedMiddle] [NatDescription] (p : Nat → Prop) (h : ∃ n, p n) (B : Nat)
    (hB : ∀ n, p n → n ≤ B) : Nat :=
  NatDescription.the (fun n => p n ∧ ∀ m, p m → m ≤ n) (by
    obtain ⟨n, hn, hmax⟩ := exists_greatest p h B hB
    exact ⟨n, ⟨hn, hmax⟩, fun m ⟨hm, hmmax⟩ => Nat.le_antisymm (hmax m hm) (hmmax n hn)⟩)

theorem greatest_spec [ExcludedMiddle] [NatDescription] (p : Nat → Prop) (h : ∃ n, p n)
    (B : Nat) (hB : ∀ n, p n → n ≤ B) :
    p (greatest p h B hB) ∧ ∀ m, p m → m ≤ greatest p h B hB :=
  NatDescription.the_spec (fun n => p n ∧ ∀ m, p m → m ≤ n) _

end RMLogic



