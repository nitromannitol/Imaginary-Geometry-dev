import IGBlueprint.Lib.N4_6BankAccess
import IGBlueprint.Lib.N6_4FinStage
import InteractingSLE.Spec.Sec7.Lemma71NArc

/-!
# Node 15.5: the chart of the rest of the path at its first visit of a positive real point

Let a good stage visit the real point `x > 0` for the first time at the time `t`.

* **`chart_right`**: the chart of the remaining domain carries all small positive reals to real
  points just beyond `x`.
* **`cum_right`**: the restarted word of an adjacent word has the right opening weight of this word.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_5Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6Zip
open InteractingSLE InteractingSLE.MartChar.RealFlow

/-- The points right of a first real contact have images filling a right neighborhood of `0`. -/
theorem exists_between_image {V : ℝ → ℝ} (hV : Continuous V) {t x y₀ s : ℝ} (ht : 0 ≤ t)
    (hrec : ∀ y, rightImg V y t = V t ↔ y ≤ x) (hs : 0 < s) (hs' : s < rightImg V y₀ t - V t) :
    ∃ y ∈ Ioo x y₀, rightImg V y t - V t = s := by
  have hx : rightImg V x t < V t + s := by rw [(hrec x).2 le_rfl]; linarith
  obtain ⟨y₁, hxy, hal, hlt⟩ := exists_lt_of_rightImg_lt hV ht hx
  have h10 : y₁ < y₀ := by
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h | h
    · linarith [rightImg_le_gImg hV ht h hal]
    · subst h
      rw [rightImg_eq_gImg hV ht hal] at hs'
      linarith
  have hal' : ∀ y, y₁ ≤ y → Alive V y t := fun y hy => hal.of_le hV hy ht
  have hcont : ContinuousOn (fun y => gImg V y t) (Icc y₁ y₀) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_gImg_sub_le hV ht (hal' _ hb.1) (hal' _ ha.1)
  rw [rightImg_eq_gImg hV ht (hal' y₀ h10.le)] at hs'
  obtain ⟨y, hy, hyg⟩ := intermediate_value_Ioo h10.le hcont
    (show V t + s ∈ Ioo (gImg V y₁ t) (gImg V y₀ t) from ⟨hlt, by linarith⟩)
  refine ⟨y, ⟨hxy.trans hy.1, hy.2⟩, ?_⟩
  rw [rightImg_eq_gImg hV ht (hal' y hy.1.le)]
  simp only at hyg
  linarith

/-- **The chart of the rest of the path near its first positive real contact.** -/
theorem chart_right {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : 0 < x)
    (hxt : a.η t = (x : ℂ)) (hfirst : ∀ s < t, a.η s ≠ (x : ℂ)) {y₀ : ℝ} (hy₀ : x < y₀) :
    ∃ s₁ > 0, ∀ s ∈ Ioo 0 s₁, ∃ y ∈ Ioo x y₀, segChart (a.segment t) (realPt s) = realPt y := by
  have hlt : (t : ℝ≥0∞) < a.life := by rw [ha.2.1]; exact ENNReal.coe_lt_top
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, hγE⟩ :=
    exists_global_prefix ha.1 ha.2.2.1.1 ha.2.2.2 hlt
  have hγt : γ t = (x : ℂ) := by
    rw [hγE ⟨t.coe_nonneg, hr.le⟩, ← hxt]
    show a.η ((t : ℝ).toNNReal) = _
    rw [Real.toNNReal_coe]
  have hf : ∀ u ∈ Ico (0 : ℝ) t, γ u ≠ (x : ℂ) := by
    intro u hu he
    have hu' : u.toNNReal < t := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.1]; exact hu.2
    rw [hγE ⟨hu.1, hu.2.le.trans hr.le⟩] at he
    exact hfirst _ hu' he
  have hγLT : IsLoewnerTraceLT V r γ :=
    ⟨hγ.1, hγ.2.1.mono Ico_subset_Ici_self, fun u hu _ => hγ.2.2 u hu⟩
  have hrec := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hV hV0 hγLT ht' hr hx hγt hf
  obtain ⟨-, hacc⟩ := N4_6ForwardBank.right_record_access hV hV0 hγLT ht' hr hx hγt hf
  have hZ := zipChart_of_global ht hγ hV hV0 hr hVE
  refine ⟨rightImg V y₀ t - V t, (hacc y₀ hy₀).1, fun s hs => ?_⟩
  obtain ⟨y, hy, hys⟩ := exists_between_image hV ht'.le hrec hs.1 hs.2
  refine ⟨y, hy, ?_⟩
  have hsm : realPt s ∈ closure half := N9_8.realPt_mem_closure_half s
  rw [segChart_spec ha ht hsm, hZ.2 hsm]
  show N6_3Inv.uzChart V t (pt (s : ℂ)) = _
  rw [uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (s : ℂ) ∈ QuantumZipper.Hbar), ← hys]
  exact congrArg pt (hacc y hy.1).2

/-- **The right opening weight after a first positive real contact.** -/
theorem cum_right {a : Stage} {l q : ℝ} (ha : N6_4Fin.Fine (Word.adjacent l q) a) {t : ℝ≥0}
    (ht : 0 < t) {x : ℝ} (hx : 0 < x) (hxt : a.η t = (x : ℂ))
    (hfirst : ∀ s < t, a.η s ≠ (x : ℂ)) :
    (a.reword (Word.adjacent l q) t).cum .right 0 = q := by
  have hlt : (t : ℝ≥0∞) < a.life := by rw [ha.good.2.1]; exact ENNReal.coe_lt_top
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, hγE⟩ :=
    exists_global_prefix ha.good.1 ha.good.2.2.1.1 ha.good.2.2.2 hlt
  have hγt : γ t = (x : ℂ) := by
    rw [hγE ⟨t.coe_nonneg, hr.le⟩, ← hxt]
    show a.η ((t : ℝ).toNNReal) = _
    rw [Real.toNNReal_coe]
  have hf : ∀ u ∈ Ico (0 : ℝ) t, γ u ≠ (x : ℂ) := by
    intro u hu he
    have hu' : u.toNNReal < t := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.1]; exact hu.2
    rw [hγE ⟨hu.1, hu.2.le.trans hr.le⟩] at he
    exact hfirst _ hu' he
  have hγLT : IsLoewnerTraceLT V r γ :=
    ⟨hγ.1, hγ.2.1.mono Ico_subset_Ici_self, fun u hu _ => hγ.2.2 u hu⟩
  have hrec := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hV hV0 hγLT ht' hr hx hγt hf
  have hVt : V t = a.W t := by
    rw [hVE ⟨t.coe_nonneg, hr.le⟩]
    show a.W ((t : ℝ).toNNReal) = _
    rw [Real.toNNReal_coe]
  rw [N4_6TipClass.cum_right_open]
  show (∑ j : Fin 1, if a.toDrive.right (Word.adjacent l q) j t = a.W t then
    (Word.adjacent l q).ρR j else 0) = q
  have hj : ∀ j, a.toDrive.right (Word.adjacent l q) j t = a.W t := by
    intro j
    have hj0 : (Word.adjacent l q).xR j = 0 := by
      change Fin 1 at j
      rw [Subsingleton.elim j 0]
      rfl
    rw [ha.right, ← hVt, Sec7.Lemma71B.rightImg_congr hV t.coe_nonneg
      (fun u hu => (hVE ⟨hu.1, hu.2.trans hr.le⟩).symm), hj0]
    exact (hrec _).2 hx.le
  rw [Fin.sum_univ_one]
  exact ite_eq_left (hj _)

end IGBlueprint.Lib.N15_5Fin
