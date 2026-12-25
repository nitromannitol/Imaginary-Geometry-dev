import IGBlueprint.Lib.N76_5Clock
import IGBlueprint.Lib.N76_5TailShift

/-! The reindexing of the beads after a marked one: the seam clock moves by an affine map. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint

variable {γ lam : ℝ} {D D' : BeadSequence} {A A' : Curve} {n₀ n₀' : ℕ} {σ : ℕ → ℕ}

/-- The order preserving correspondence of the beads from `n₀` on. -/
structure Corr (γ lam : ℝ) (D D' : BeadSequence) (n₀ n₀' : ℕ) (σ : ℕ → ℕ) : Prop where
  bij : BijOn σ {n | (D n₀).1 ≤ (D n).1} {n | (D' n₀').1 ≤ (D' n).1}
  base : σ n₀ = n₀'
  mono : ∀ n k, (D n₀).1 ≤ (D n).1 → (D n).1 < (D k).1 → (D' (σ n)).1 < (D' (σ k)).1
  len : ∀ n, (D n₀).1 ≤ (D n).1 → ∀ (s : Side) (S : Set ℝ),
    (D' (σ n)).2.length γ s S = ENNReal.ofReal lam * (D n).2.length γ s S

/-- The correspondence from the field relation of the beads. -/
theorem Corr.of_field (hγ : γ ≠ 0) (hlam : 0 < lam)
    (bij : BijOn σ {n | (D n₀).1 ≤ (D n).1} {n | (D' n₀').1 ≤ (D' n).1}) (base : σ n₀ = n₀')
    (mono : ∀ n k, (D n₀).1 ≤ (D n).1 → (D n).1 < (D k).1 → (D' (σ n)).1 < (D' (σ k)).1)
    (field : ∀ n, (D n₀).1 ≤ (D n).1 → (D' (σ n)).2.field =
      (D n).2.field + regular quantumStrip (fun _ => 2 / γ * Real.log lam))
    (good : ∀ n, StripReadings γ (D n).2.field) : Corr γ lam D D' n₀ n₀' σ := by
  refine ⟨bij, base, mono, fun n hn s S => ?_⟩
  rw [length_scale hγ hlam (field n hn) (good n) s, Measure.smul_apply, smul_eq_mul]

theorem Corr.whole_eq (h : Corr γ lam D D' n₀ n₀' σ) {n : ℕ} (hn : (D n₀).1 ≤ (D n).1) (s : Side) :
    whole γ D' (σ n) s = ENNReal.ofReal lam * whole γ D n s :=
  h.len n hn s univ

theorem Corr.upto_eq (h : Corr γ lam D D' n₀ n₀' σ) (s : Side) (x : ℝ) :
    upto γ D' n₀' s x = ENNReal.ofReal lam * upto γ D n₀ s x := by
  rw [← h.base]
  exact h.len n₀ le_rfl s _

theorem before_split {k : ℕ} (hk : (D n₀).1 ≤ (D k).1) (s : Side) :
    before γ D k s = before γ D n₀ s +
      ∑' j : {j | (D n₀).1 ≤ (D j).1 ∧ (D j).1 < (D k).1}, whole γ D j s := by
  rw [tsum_subtype {j | (D n₀).1 ≤ (D j).1 ∧ (D j).1 < (D k).1} (fun j => whole γ D j s)]
  unfold before
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  simp only [indicator_apply, mem_setOf_eq]
  by_cases h : (D j).1 < (D n₀).1
  · rw [if_pos h, if_pos (h.trans_le hk), if_neg (fun h' => absurd h'.1 (not_le.2 h)), add_zero]
  · rw [if_neg h, zero_add]
    exact if_congr (and_iff_right (not_lt.1 h)).symm rfl rfl

theorem Corr.middle (h : Corr γ lam D D' n₀ n₀' σ) (inj : Function.Injective fun n => (D n).1)
    {k : ℕ} (hk : (D n₀).1 ≤ (D k).1) (s : Side) :
    ∑' j : {j | (D' n₀').1 ≤ (D' j).1 ∧ (D' j).1 < (D' (σ k)).1}, whole γ D' j s =
      ENNReal.ofReal lam *
        ∑' j : {j | (D n₀).1 ≤ (D j).1 ∧ (D j).1 < (D k).1}, whole γ D j s := by
  set S := {j | (D n₀).1 ≤ (D j).1 ∧ (D j).1 < (D k).1}
  set S' := {j | (D' n₀').1 ≤ (D' j).1 ∧ (D' j).1 < (D' (σ k)).1}
  have hb : BijOn σ S S' := by
    refine ⟨fun j hj => ⟨h.bij.mapsTo hj.1, h.mono j k hj.1 hj.2⟩,
      h.bij.injOn.mono fun j hj => hj.1, fun j' hj' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := h.bij.surjOn hj'.1
    refine ⟨j, ⟨hj, ?_⟩, rfl⟩
    rcases lt_trichotomy (D j).1 (D k).1 with h1 | h1 | h1
    · exact h1
    · exact absurd hj'.2 (by rw [inj h1]; exact lt_irrefl _)
    · exact absurd hj'.2 (not_lt.2 (h.mono k j hk h1).le)
  rw [← ENNReal.tsum_mul_left, ← (hb.equiv σ).tsum_eq (fun j : S' => whole γ D' j s)]
  exact tsum_congr fun j => h.whole_eq j.2.1 s

/-- The shift of the seam clock on the shore `s`. -/
def shiftBy (γ lam : ℝ) (D D' : BeadSequence) (n₀ n₀' : ℕ) (s : Side) : ℝ :=
  (before γ D' n₀' s).toReal - lam * (before γ D n₀ s).toReal

theorem Corr.before_eq (h : Corr γ lam D D' n₀ n₀' σ) (hlam : 0 < lam) (C : Chain γ D A)
    (M : Maps D A) (C' : Chain γ D' A') (M' : Maps D' A') {k : ℕ} (hk : (D n₀).1 ≤ (D k).1)
    (s : Side) :
    (before γ D' (σ k) s).toReal =
      lam * (before γ D k s).toReal + shiftBy γ lam D D' n₀ n₀' s := by
  have h0 : (D' n₀').1 ≤ (D' (σ k)).1 := h.bij.mapsTo hk
  have h1 := before_split (γ := γ) hk s
  have h2 := before_split (γ := γ) h0 s
  rw [h.middle C.inj hk s] at h2
  set m := ∑' j : {j | (D n₀).1 ≤ (D j).1 ∧ (D j).1 < (D k).1}, whole γ D j s
  have hm : m ≠ ⊤ := fun e => before_ne_top C M k s (by rw [h1, e, add_top])
  unfold shiftBy
  rw [h1, h2, ENNReal.toReal_add (before_ne_top C M n₀ s) hm,
    ENNReal.toReal_add (before_ne_top C' M' n₀' s)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hlam.le]
  ring

theorem Corr.meet (h : Corr γ lam D D' n₀ n₀' σ) (hlam : 0 < lam) {x₀ κ : ℝ} {xs : Side → ℝ}
    (hm : Meet γ D n₀ x₀ xs) (hκ : ∀ s, shiftBy γ lam D D' n₀ n₀' s = κ) :
    Meet γ D' n₀' (lam * x₀ + κ) xs := by
  refine ⟨fun s => ?_⟩
  rw [h.upto_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le, ← hκ s, hm.eq s]
  unfold shiftBy
  ring

theorem Corr.pinches_mem (h : Corr γ lam D D' n₀ n₀' σ) (hlam : 0 < lam) (C : Chain γ D A)
    (M : Maps D A) (C' : Chain γ D' A') (M' : Maps D' A') {κ : ℝ}
    (hκ : ∀ s, shiftBy γ lam D D' n₀ n₀' s = κ) {z : ℝ × ℝ} (hz : z ∈ latePinches γ D n₀) :
    (lam * z.1 + κ, lam * z.2 + κ) ∈ pinches γ D' := by
  obtain ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩ := hz
  · refine ⟨σ k, C'.pos _, Or.inl ?_⟩
    rw [pre_eq C, pre_eq C', h.before_eq hlam C M C' M' hk.le, h.before_eq hlam C M C' M' hk.le,
      hκ, hκ]
  · refine ⟨σ k, C'.pos _, Or.inr ?_⟩
    rw [post_eq C M, post_eq C' M', h.before_eq hlam C M C' M' hk,
      h.before_eq hlam C M C' M' hk, hκ, hκ, h.whole_eq hk, h.whole_eq hk, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

end IGBlueprint.Lib.N76_5Tail
