import IGBlueprint.Lib.N43_5FinVan
import IGBlueprint.Lib.N43_5FinLim
import IGBlueprint.Lib.N43_3FinRstMap
import IGBlueprint.Lib.N31_5FinCoE
import IGBlueprint.Lib.N27_1FinLaunch

/-!
# Node 43.5: a mean in the chart of a component

`word`: a harmonic mean `M` in a chart `F` of the component `V`, with the winding of the chart: `hvalue M ∘ F - χ α`. It is harmonic
(`word_harm`), it is the field `coordField` (`coord_rep`), and it grows at most logarithmically at each real point and at infinity
(`word_growth`, `word_growth_inf`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib.N30_2Fin

/-! ### Algebra of logarithmic bounds -/

theorem chartBound_add {f g : ℂ → ℝ} {r : ℝ} (hf : chartBound f r) (hg : chartBound g r) : chartBound (fun w => f w + g w) r := by
  intro u hu
  obtain ⟨C, hC, h1⟩ := hf u hu
  obtain ⟨C', hC', h2⟩ := hg u hu
  exact ⟨C + C', add_pos hC hC', fun z hz => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h1 z hz) (h2 z hz))⟩

theorem chartBound_smul {f : ℂ → ℝ} {r : ℝ} (hf : chartBound f r) (c : ℝ) : chartBound (fun w => c * f w) r := by
  intro u hu
  obtain ⟨C, hC, h1⟩ := hf u hu
  refine ⟨(|c| + 1) * C, by positivity, fun z hz => ?_⟩
  have h2 := (abs_nonneg _).trans (h1 z hz)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (by linarith) (h1 z hz) (abs_nonneg _) (by positivity)

theorem chartBound_bdd {f : ℂ → ℝ} {r C : ℝ} (h : ∀ z ∈ H, |f z| ≤ C) : chartBound f r := fun u _ =>
  ⟨max C 1, lt_max_of_lt_right one_pos, fun z hz => by
    have h1 : 0 ≤ max 0 (-Real.log z.im) := le_max_left _ _
    have h2 : (0 : ℝ) < max C 1 := lt_max_of_lt_right one_pos
    nlinarith [h z hz.1, le_max_left C 1]⟩

/-! ### Charts of a component -/

variable {A V : Set ℂ} {F : ℂ → ℂ}

theorem conf_of_ext {f : SphereMap} (hf : Extended f half (pt '' V)) : IsConformalBijection (localCoord f) H V := by
  have hval : ∀ v ∈ H, ∃ y ∈ V, f (pt v) = pt y := fun v hv => by
    obtain ⟨y, hy, he⟩ := hf.1.2.2.1.mapsTo ⟨v, hv, rfl⟩
    exact ⟨y, hy, he.symm⟩
  have hpt : ∀ v ∈ H, f (pt v) = pt (localCoord f v) := fun v hv => by
    obtain ⟨y, -, he⟩ := hval v hv
    show _ = pt (value (f (pt v)))
    rw [he]; rfl
  refine ⟨fun v hv => (hf.1.2.2.2.2 v ⟨v, hv, rfl⟩ (by rw [hpt v hv]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt,
    fun v hv => ?_, fun v hv w hw h => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, he⟩ := hval v hv
    show value (f (pt v)) ∈ V
    rw [he]; exact hy
  · exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ ((hpt v hv).trans (by rw [h]; exact (hpt w hw).symm)))
  · obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := hf.1.2.2.1.surjOn ⟨y, hy, rfl⟩
    exact ⟨v, hv, by show value (f (pt v)) = y; rw [he]; rfl⟩

/-- A chart of a component of an open set is a bank chart of the set, in every half disk. -/
theorem bank_conf (hA : IsOpen A) (hV : IsComp A V) (hF : IsConformalBijection F H V) {r : ℝ} (hr : 0 < r) : bankChart A r F := by
  refine ⟨hr, hF.1.mono inter_subset_left, hF.2.injOn.mono inter_subset_left,
    fun w hw => SphereTopology.isComp_subset hV (hF.2.mapsTo hw.1), fun x _ L hL hLc => ?_⟩
  have h1 : closure V ∩ A ⊆ V := fun y hy => by
    by_contra h
    exact SphereTopology.frontier_subset_compl_of_isComp hA hV ⟨hy.1, fun h' => h (interior_subset h')⟩ hy.2
  have h2 : IsCompact (L ∩ closure V) := hLc.inter_right isClosed_closure
  have h3 : L ∩ closure V ⊆ V := fun y hy => h1 ⟨hy.2, hL hy.1⟩
  have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hF
  have h4 : IsCompact (invFunOn F H '' (L ∩ closure V)) := h2.image_of_continuousOn (hinv.1.continuousOn.mono h3)
  have h5 : (x : ℂ) ∉ invFunOn F H '' (L ∩ closure V) := by
    rintro ⟨y, hy, he⟩
    have h6 : 0 < (invFunOn F H y).im := hinv.2.mapsTo (h3 hy)
    rw [he, Complex.ofReal_im] at h6
    exact lt_irrefl _ h6
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h4.isClosed.isOpen_compl.mem_nhds h5), self_mem_nhdsWithin] with w hw hwr hwL
  exact hw ⟨F w, ⟨hwL, subset_closure (hF.2.mapsTo hwr.1)⟩, hF.2.injOn (invFunOn_mem ⟨w, hwr.1, rfl⟩) hwr.1
    (invFunOn_eq ⟨w, hwr.1, rfl⟩)⟩

theorem conf_shift (hF : IsConformalBijection F H V) (x : ℝ) : IsConformalBijection (fun w => F (w + x)) H V := by
  refine ⟨hF.1.comp (differentiableOn_id.add_const _) fun w hw => shift_mem hw x, fun w hw => hF.2.mapsTo (shift_mem hw x),
    fun w hw v hv h => add_right_cancel (hF.2.injOn (shift_mem hw x) (shift_mem hv x) h), fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hF.2.surjOn hy
  refine ⟨w + ((-x : ℝ) : ℂ), shift_mem hw _, ?_⟩
  show F (w + ((-x : ℝ) : ℂ) + x) = F w
  congr 1; push_cast; ring

theorem conf_ivt (hF : IsConformalBijection F H V) : IsConformalBijection (F ∘ ivt) H V := by
  refine ⟨hF.1.comp differentiableOn_ivt fun w hw => ivt_mem hw, fun w hw => hF.2.mapsTo (ivt_mem hw), fun w hw v hv h => ?_,
    fun y hy => ?_⟩
  · have h1 := hF.2.injOn (ivt_mem hw) (ivt_mem hv) h
    rw [← ivt_ivt w, h1, ivt_ivt]
  · obtain ⟨w, hw, rfl⟩ := hF.2.surjOn hy
    exact ⟨ivt w, ivt_mem hw, by rw [comp_apply, ivt_ivt]⟩

/-! ### The winding -/

theorem winding_bound {α : ℂ → ℝ} (hF : IsConformalBijection F H V) (hα : Lift H F α) (r : ℝ) : chartBound α r := fun u _ => by
  obtain ⟨C, hC, h⟩ := N43_3Fin.Rst.arg_log hF.1 hF.2.injOn hα u
  exact ⟨C, hC, fun z hz => h z hz.1 (le_of_lt (mem_halfDisk.1 hz).2)⟩

theorem lift_ivt : Lift H ivt fun w => -w.arg + -w.arg := by
  have hc : ContinuousOn (fun w : ℂ => -w.arg) H := fun w hw =>
    (Complex.continuousAt_arg (.inr (ne_of_gt (show 0 < w.im from hw)))).neg.continuousWithinAt
  refine ⟨hc.add hc, fun w hw => ?_⟩
  have h0 := ne_zero_of_H hw
  have h1 : ArgOf (-w.arg) w⁻¹ := N27_1Fin.argOf_inv' (N27_1Fin.argOf_arg h0)
  have h2 : deriv ivt w = w⁻¹ * w⁻¹ := by
    have h3 : HasDerivAt ivt (-(-(w ^ 2)⁻¹)) w := (hasDerivAt_inv h0).neg
    rw [h3.deriv, neg_neg, pow_two, mul_inv]
  rw [h2]
  exact N27_3Fin.argOf_mul h1 h1

theorem winding_bound_inf {α : ℂ → ℝ} (hF : IsConformalBijection F H V) (hα : Lift H F α) (r : ℝ) : chartBound (α ∘ ivt) r := by
  obtain ⟨β, hβ⟩ := IGBlueprint.Lib.N31_5Fin.Com.exists_lift_H (conf_ivt hF).1 (conf_ivt hF).2.injOn
  have h1 : Lift H ivt fun w => β w - α (ivt w) := by
    have h := N28_2FinPer.lift_pull hF.1 hF.2.injOn hα (conf_ivt hF).1
      (by rw [hF.2.image_eq]; exact (conf_ivt hF).2.mapsTo) hβ
    have e : ∀ w ∈ H, N28_2FinPer.back F ((F ∘ ivt) w) = ivt w := fun w hw =>
      hF.2.injOn (invFunOn_mem ⟨ivt w, ivt_mem hw, rfl⟩) (ivt_mem hw) (invFunOn_eq ⟨ivt w, ivt_mem hw, rfl⟩)
    have h2 := N6_4Fin.lift_congr h (fun w hw => (e w hw).symm)
    refine ⟨h2.1.congr fun w hw => ?_, fun w hw => ?_⟩
    · show β w - α (ivt w) = β w - α (N28_2FinPer.back F ((F ∘ ivt) w))
      rw [e w hw]
    · have h3 : ArgOf (β w - α (N28_2FinPer.back F ((F ∘ ivt) w))) (deriv ivt w) := h2.2 w hw
      rwa [e w hw] at h3
  set c := β Complex.I - α (ivt Complex.I) - (-Complex.I.arg + -Complex.I.arg)
  have h2 : ∀ w ∈ H, (α ∘ ivt) w = β w + (2 * w.arg - c) := fun w hw => by
    have h3 := N7_3Fin.lift_diff (convex_halfSpace_im_gt 0).isPreconnected h1 lift_ivt hw I_mem_H
    have h4 : β w - α (ivt w) - (-w.arg + -w.arg) = c := h3
    rw [comp_apply]; linarith
  have h3 := chartBound_add (winding_bound (conf_ivt hF) hβ r) (chartBound_bdd (f := fun w => 2 * w.arg - c) (r := r)
    (C := 2 * π + |c|) fun w _ => by
      have h := Complex.abs_arg_le_pi w
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two]; linarith)
  intro u hu
  obtain ⟨C, hC, h4⟩ := h3 u hu
  exact ⟨C, hC, fun z hz => by rw [h2 z hz.1]; exact h4 z hz⟩

/-! ### The word -/

/-- The mean in a chart, with the winding. -/
def word (F : ℂ → ℂ) (α : ℂ → ℝ) (χ : ℝ) (M : HField) (w : ℂ) : ℝ := hvalue M (F w) - χ * α w

theorem harm_hvalue {M : HField} (hA : IsOpen A) (hAH : A ⊆ H) (hM : HarmonicDist M A) :
    Harmonic A (hvalue M) ∧ Represents M A (hvalue M) := by
  obtain ⟨g, h1, h2⟩ := hM
  have e : ∀ w ∈ A, hvalue M w = g w := fun w hw => N26_2.hvalue_eq (U := hWin) hA hAH h1 h2 hw
  refine ⟨fun w hw => ?_, fun φ hφ => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h1 w hw)
    filter_upwards [hA.mem_nhds hw] with v hv using e v hv
  · rw [h2 φ hφ]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show g w * φ w = hvalue M w * φ w
    by_cases hw : w ∈ A
    · rw [e w hw]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw (hφ h), mul_zero, mul_zero]

variable {α : ℂ → ℝ} {χ : ℝ} {M : HField}

theorem word_harm (hA : IsOpen A) (hAH : A ⊆ H) (hM : HarmonicDist M A) (hV : V ⊆ A) (hF : IsConformalBijection F H V)
    (hα : Lift H F α) : Harmonic H (word F α χ M) := by
  have h1 : Harmonic H (hvalue M ∘ F) := fun w hw =>
    N4_1.harmonicAt_comp ((harm_hvalue hA hAH hM).1 _ (hV (hF.2.mapsTo hw))) (hF.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hw))
  have h2 : Harmonic H α := N43_3Fin.Rst.lift_harm hF.1 hα
  exact h1.sub (InteractingSLE.Impl.harmonicOnNhd_const_mul χ h2)

theorem word_growth {S : Set ℂ} (hS : IsOpen (H \ S)) (hV : IsComp (H \ S) V) (hF : IsConformalBijection F H V) (hα : Lift H F α)
    (hg : Grows S M) (x : ℝ) : chartBound (fun w => word F α χ M (w + x)) 1 := by
  have h1 := grows_chart hg (bank_conf hS hV (conf_shift hF x) one_pos)
  have h2 : Lift H (fun w => F (w + x)) fun w => α (w + x) := by
    refine ⟨hα.1.comp (continuousOn_id.add continuousOn_const) fun w hw => shift_mem hw x, fun w hw => ?_⟩
    rw [deriv_comp_add_const]
    exact hα.2 _ (shift_mem hw x)
  have h3 := chartBound_add h1 (chartBound_smul (winding_bound (conf_shift hF x) h2 1) (-χ))
  convert h3 using 2 with w
  unfold word
  simp only [comp_apply]
  ring

theorem word_growth_inf {S : Set ℂ} (hS : IsOpen (H \ S)) (hV : IsComp (H \ S) V) (hF : IsConformalBijection F H V)
    (hα : Lift H F α) (hg : Grows S M) : chartBound (word F α χ M ∘ ivt) 1 := by
  have h1 := grows_chart hg (bank_conf hS hV (conf_ivt hF) one_pos)
  have h3 := chartBound_add h1 (chartBound_smul (winding_bound_inf hF hα 1) (-χ))
  convert h3 using 2 with w
  unfold word
  simp only [comp_apply]
  ring

end IGBlueprint.Lib.N43_5Fin
