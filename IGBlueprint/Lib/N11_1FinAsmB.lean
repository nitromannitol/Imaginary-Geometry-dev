import IGBlueprint.Lib.N11_1FinGlue
import IGBlueprint.Lib.N11_1FinRat

/-! # Node 11.1: the frozen statement from the nine remaining ones -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinDefs

open IGBlueprint IGBlueprint.Lib.N11_1FinGeo IGBlueprint.Lib.N11_1FinCov IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinAff

variable {n : ℕ}

/-! ### Real numbers -/

theorem log_near {c u v d : ℝ} (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v) (h : |u - v| ≤ d) :
    |Real.log u - Real.log v| ≤ d / c := by
  have key : ∀ a b : ℝ, c ≤ a → c ≤ b → |a - b| ≤ d → Real.log a - Real.log b ≤ d / c := by
    intro a b ha hb hab
    have ha0 := hc.trans_le ha
    have hb0 := hc.trans_le hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [div_sub_one hb0.ne']
    have h1 : 0 ≤ d := (abs_nonneg _).trans hab
    calc (a - b) / b ≤ d / b := by gcongr; exact (le_abs_self _).trans hab
      _ ≤ d / c := by gcongr
  refine abs_le.2 ⟨?_, key u v hu hv h⟩
  have := key v u hv hu (by rwa [abs_sub_comm])
  linarith

/-- The error in the comparison of the two ratios. -/
def errK (c : ℝ) : ℝ := 2 * ((2 * (2 * (1 + 1 / c) / c) + 2 + 2 / c) / c / c)

theorem errK_pos {c : ℝ} (hc : 0 < c) : 0 < errK c := by unfold errK; positivity

theorem exp_bounds {c x a0 a1 : ℝ} (hc : 0 < c) (h0 : c ≤ a0) (h1 : c ≤ a1) (h0' : a0 ≤ 1)
    (h1' : a1 ≤ 1) (e : a1 = Real.exp (x / 2) * a0) :
    c ≤ Real.exp (x / 2) ∧ Real.exp (x / 2) ≤ 1 / c := by
  have hp := Real.exp_pos (x / 2)
  constructor
  · nlinarith
  · rw [le_div_iff₀ hc]; nlinarith

theorem ratio_near {c s x x' a0 a1 A A' b a0' a1' E E' b' : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (h0 : c ≤ a0) (h1 : c ≤ a1) (h0' : a0 ≤ 1) (h1' : a1 ≤ 1) (e : a1 = Real.exp (x / 2) * a0)
    (k0 : c ≤ a0') (k1 : c ≤ a1') (k0' : a0' ≤ 1) (k1' : a1' ≤ 1) (e' : a1' = Real.exp (x' / 2) * a0')
    (hA : c ≤ A') (hb : c ≤ b) (hb' : c ≤ b')
    (m1 : |a1 - A * b| ≤ 2 * s) (m0 : |a0 - A' * b| ≤ 2 * s) (m1' : |a1' - E * b'| ≤ 2 * s)
    (m0' : |a0' - E' * b'| ≤ 2 * s) (n1 : |A - E| ≤ 2 * s) (n0 : |A' - E'| ≤ 2 * s) :
    |x - x'| ≤ errK c * s := by
  obtain ⟨u1, u2⟩ := exp_bounds hc h0 h1 h0' h1' e
  obtain ⟨v1, v2⟩ := exp_bounds hc k0 k1 k0' k1' e'
  set u := Real.exp (x / 2) with hu
  set v := Real.exp (x' / 2) with hv
  have hcu : 0 < u := hc.trans_le u1
  have hcv : 0 < v := hc.trans_le v1
  have key : ∀ {u a0 a1 A A' b : ℝ}, 0 < u → u ≤ 1 / c → a1 = u * a0 → c ≤ b →
      |a1 - A * b| ≤ 2 * s → |a0 - A' * b| ≤ 2 * s → |u * A' - A| ≤ 2 * s * (1 + 1 / c) / c := by
    intro u a0 a1 A A' b hu0 hu1 he hb m1 m0
    have hb0 := hc.trans_le hb
    have h1 : |(u * A' - A) * b| ≤ 2 * s * (1 + 1 / c) := by
      rw [show (u * A' - A) * b = (a1 - A * b) - u * (a0 - A' * b) by rw [he]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hu0]
      have : u * |a0 - A' * b| ≤ 1 / c * (2 * s) := by gcongr
      linarith
    rw [abs_mul, abs_of_pos hb0] at h1
    rw [le_div_iff₀ hc]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans h1
  have q1 := key hcu u2 e hb m1 m0
  have q2 := key hcv v2 e' hb' m1' m0'
  have q3 : |(u - v) * A'| ≤ s * (2 * (2 * (1 + 1 / c) / c) + 2 + 2 / c) := by
    rw [show (u - v) * A' = (u * A' - A) + (A - E) - (v * E' - E) - v * (A' - E') by ring]
    have h2 : |v * (A' - E')| ≤ 1 / c * (2 * s) := by
      rw [abs_mul, abs_of_pos hcv]; gcongr
    have h3 := abs_sub ((u * A' - A) + (A - E) - (v * E' - E)) (v * (A' - E'))
    have h4 := abs_sub ((u * A' - A) + (A - E)) (v * E' - E)
    have h5 := abs_add_le (u * A' - A) (A - E)
    have : s * (2 * (2 * (1 + 1 / c) / c) + 2 + 2 / c) =
      2 * s * (1 + 1 / c) / c + 2 * s + 2 * s * (1 + 1 / c) / c + 1 / c * (2 * s) := by ring
    linarith
  have q4 : |u - v| ≤ s * (2 * (2 * (1 + 1 / c) / c) + 2 + 2 / c) / c := by
    rw [le_div_iff₀ hc]
    rw [abs_mul, abs_of_pos (hc.trans_le hA)] at q3
    exact (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans q3
  have q5 := log_near hc u1 v1 q4
  rw [hu, hv, Real.log_exp, Real.log_exp, ← sub_div, abs_div, abs_two,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at q5
  refine q5.trans (le_of_eq ?_)
  unfold errK
  ring

/-! ### Geometry -/

theorem level_eq (P : Partition n) (i : Fin n) :
    level (P.place i rCenter) = Real.log ‖gf P i rCenter‖ := rfl

theorem zo_nearby {P : Partition n} {R : ℝ} {z : ℂ} (hz0 : z ≠ 0) (hz : z ∈ zo P R) :
    pt z ∈ P.nearby R := by
  obtain ⟨i, hi⟩ := hz
  rw [abs_lt] at hi
  refine mem_iUnion.2 ⟨i, fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact OnePoint.coe_ne_infty _ h
    · have : level (pt z) = Real.log ‖z‖ := rfl
      have h2 := h.2
      rw [this, level_eq] at h2
      linarith
  · rcases h with h | h
    · exact hz0 (pt_inj h)
    · have : level (pt z) = Real.log ‖z‖ := rfl
      have h2 := h.2
      rw [this, level_eq] at h2
      linarith

theorem nearby_mono (P : Partition n) {R R' : ℝ} (h : R ≤ R') : P.nearby R ⊆ P.nearby R' := by
  intro z hz
  obtain ⟨i, h1, h2⟩ := mem_iUnion.1 hz
  refine mem_iUnion.2 ⟨i, fun h3 => h1 ?_, fun h3 => h2 ?_⟩
  · exact h3.imp id fun h4 => ⟨h4.1, by linarith [h4.2]⟩
  · exact h3.imp id fun h4 => ⟨h4.1, by linarith [h4.2]⟩

theorem nearby_congr {P P' : Partition n} (h : ∀ i, EqOn (P.place i) (P'.place i) withRails) (R : ℝ) :
    P.nearby R = P'.nearby R := by
  unfold Partition.nearby
  refine iUnion_congr fun i => ?_
  rw [h i (show rCenter ∈ withRails by constructor <;> norm_num [rCenter])]

theorem agrees_mono {a b : ChordData} {Z Z' : Region} (h : Z ⊆ Z') (H : a.agrees b Z') :
    a.agrees b Z := by
  refine ⟨?_, fun u hu hz => H.2.1 u hu (h hz), fun u hu hz => H.2.2 u hu (h hz)⟩
  have := congrArg (fun A => A ∩ Z) H.1
  simp only [inter_assoc, inter_eq_self_of_subset_right h] at this
  exact this

theorem ordered_mono {Z Z' : Region} {c d : Curve} (h : Z ⊆ Z') (H : OrderedMatch Z' c d) :
    OrderedMatch Z c d := by
  obtain ⟨u, hu⟩ := H
  exact ⟨u, fun t ht => hu t (ht.imp (fun x => h x) fun x => h x)⟩

end IGBlueprint.Lib.N11_1FinDefs
