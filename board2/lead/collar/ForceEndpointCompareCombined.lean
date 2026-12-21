import InteractingSLE.Foundations.Loewner.ConformalImage
import InteractingSLE.Foundations.Loewner.RealPoints
import InteractingSLE.Spec.ZhanGT4.D9Clear
import InteractingSLE.Spec.Sec2.AddMarksPath


/-! A surviving real endpoint is an ordinary integrated force path
through the full closed time interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem real_endpoint_flow {W : ℝ → ℝ} (hW : Continuous W) {T p : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℂ} (hu : IsForwardSol W (p : ℂ) T u) :
    let v := fun t => (gmap W t p).re
    ContinuousOn v (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, v t ≠ W t) ∧
      IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T ∧
      ∀ t ∈ Icc 0 T, v t = p + ∫ s in (0 : ℝ)..t, 2/(v s-W s) := by
  intro v
  have he : ∀ t ∈ Icc 0 T, v t = (u t).re + W t := by
    intro t ht
    simp [v,gmap,fwdMap_eq_of_isForwardSol hW hu ht]
  have hvc : ContinuousOn v (Icc 0 T) := ((continuous_re.comp_continuousOn hu.1).add hW.continuousOn).congr he
  have hg : ∀ t ∈ Icc 0 T, v t ≠ W t := by
    intro t ht h
    have him := im_eq_zero_of_isForwardSol_real hW hu ht
    have hzero : (u t).re = 0 := by linarith [he t ht]
    exact (hu.2 t ht).1 (Complex.ext (by simpa using hzero) (by simpa using him))
  have hi : IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact continuousOn_const.div (hvc.sub hW.continuousOn) fun t ht => sub_ne_zero.2 (hg t ht)
  refine ⟨hvc,hg,hi,?_⟩
  intro t ht
  have h := congrArg Complex.re (hu.2 t ht).2
  have hint : (∫ r in (0 : ℝ)..t, 2 / u r) = ((∫ r in (0 : ℝ)..t, 2/(v r-W r) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    have hr' : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
    have him := im_eq_zero_of_isForwardSol_real hW hu hr'
    have hvr : u r = ((v r-W r : ℝ) : ℂ) := Complex.ext (by rw [ofReal_re,he r hr']; ring) (by simpa using him)
    rw [hvr,ofReal_div,ofReal_ofNat]
  rw [hint] at h
  simp only [add_re,sub_re,ofReal_re] at h
  rw [he t ht]
  linarith

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.real_endpoint_flow


/-! The compact real collar bounds the retained force positions and
keeps the remote force terms separated, even when retained marks
collide with the driver. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N4_1
open InteractingSLE

theorem right_force_order_on_interval {T : ℝ} {W u v : ℝ → ℝ} (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) (h0 : v 0 ≤ u 0)
    (hui : IntervalIntegrable (fun s => 2/(u s-W s)) volume 0 T)
    (hvi : IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T)
    (hue : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in (0 : ℝ)..t, 2/(u s-W s))
    (hve : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0 : ℝ)..t, 2/(v s-W s))
    (huw : ∀ᵐ s : ℝ, s ∈ Icc 0 T → W s < u s) :
    ∀ t ∈ Icc 0 T, v t ≤ u t := by
  intro t ht
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hsu : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact hs
  have h := Sec2.nonneg_of_integral_eq (D := fun s => u s-v s)
    (φ := fun s => 2/(u s-W s)-2/(v s-W s)) ht.1 ((hu.sub hv).mono hs)
    (sub_nonneg.2 h0) ((hui.sub hvi).mono_set hsu) ?_ ?_
  · exact sub_nonneg.1 h
  · intro r hr
    have hsub : uIcc 0 r ⊆ uIcc 0 T := by rw [uIcc_of_le hr.1,uIcc_of_le hT]; exact Icc_subset_Icc_right (hr.2.trans ht.2)
    rw [intervalIntegral.integral_sub (hui.mono_set hsub) (hvi.mono_set hsub),hue r (hs hr),hve r (hs hr)]
    ring
  · filter_upwards [huw] with r hr hr' hneg
    have hp := sub_pos.2 (hr (hs hr'))
    have hl : u r-W r ≤ v r-W r := by linarith
    exact sub_nonneg.2 (div_le_div_of_nonneg_left (by norm_num) hp hl)

theorem left_force_order_on_interval {T : ℝ} {W u v : ℝ → ℝ} (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) (h0 : v 0 ≤ u 0)
    (hui : IntervalIntegrable (fun s => 2/(u s-W s)) volume 0 T)
    (hvi : IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T)
    (hue : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in (0 : ℝ)..t, 2/(u s-W s))
    (hve : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0 : ℝ)..t, 2/(v s-W s))
    (hvw : ∀ᵐ s : ℝ, s ∈ Icc 0 T → v s < W s) :
    ∀ t ∈ Icc 0 T, v t ≤ u t := by
  have flip : ∀ r x : ℝ, 2/(-x - -r) = -(2/(x-r)) := by intro r x; rw [neg_sub_neg,← neg_sub x r,div_neg]
  have h := right_force_order_on_interval (W := fun s => -W s) hT hv.neg hu.neg (neg_le_neg h0)
    (by change IntervalIntegrable (fun s => 2/(-v s - -W s)) volume 0 T; simp_rw [flip]; exact hvi.neg)
    (by change IntervalIntegrable (fun s => 2/(-u s - -W s)) volume 0 T; simp_rw [flip]; exact hui.neg)
    (fun t ht => by simp_rw [Pi.neg_apply,flip,intervalIntegral.integral_neg]; rw [hve t ht]; ring)
    (fun t ht => by simp_rw [Pi.neg_apply,flip,intervalIntegral.integral_neg]; rw [hue t ht]; ring)
    (hvw.mono fun s hs ht => neg_lt_neg (hs ht))
  exact fun t ht => neg_le_neg_iff.1 (h t ht)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.right_force_order_on_interval
#print axioms IGBlueprint.Lib.N4_1.left_force_order_on_interval


/-! The real flow at a surviving buffer point bounds all force paths
on its bank, including previously collided points. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Complex
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem right_force_endpoint_compare {W v : ℝ → ℝ} (hW : Continuous W) {T p : ℝ} (hT : 0 ≤ T)
    (hp : W 0 < p) {u : ℝ → ℂ} (hu : IsForwardSol W (p : ℂ) T u)
    (hv : ContinuousOn v (Icc 0 T)) (hvi : IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T)
    (hve : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0 : ℝ)..t, 2/(v s-W s))
    (hvw : ∀ᵐ t : ℝ, t ∈ Icc 0 T → W t < v t) :
    (∀ t ∈ Icc 0 T, v 0 ≤ p → v t ≤ (gmap W t p).re) ∧
    (∀ t ∈ Icc 0 T, p ≤ v 0 → (gmap W t p).re ≤ v t) ∧
    ∃ δ > 0, ∀ t ∈ Icc 0 T, p ≤ v 0 → δ ≤ v t-W t := by
  let g := fun t => (gmap W t p).re
  obtain ⟨hgc,-,hgi,hge⟩ := real_endpoint_flow hW hT hu
  have hg0 : g 0 = p := by simpa using hge 0 ⟨le_rfl,hT⟩
  have hge' : ∀ t ∈ Icc 0 T, g t = g 0 + ∫ s in (0 : ℝ)..t, 2/(g s-W s) := by
    rw [hg0]; exact hge
  have hgap : ∀ t ∈ Icc 0 T, W t < g t := by
    intro t ht
    change W t < (fwdMap W t p + (W t : ℂ)).re
    rw [fwdMap_eq_of_isForwardSol hW hu ht,add_re,ofReal_re]
    linarith [QuantumZipper.re_pos_isForwardSol_real hW hT hu hp t ht]
  have hhi : ∀ t ∈ Icc 0 T, v 0 ≤ p → v t ≤ g t := fun t ht h =>
    right_force_order_on_interval hT hgc hv (show v 0 ≤ g 0 by rwa [hg0]) hgi hvi hge' hve (ae_of_all _ hgap) t ht
  have hlo : ∀ t ∈ Icc 0 T, p ≤ v 0 → g t ≤ v t := fun t ht h =>
    right_force_order_on_interval hT hv hgc (show g 0 ≤ v 0 by rwa [hg0]) hvi hgi hve hge' hvw t ht
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) (hgc.sub hW.continuousOn)
  exact ⟨hhi,hlo,g t-W t,sub_pos.2 (hgap t ht),fun s hs h => (hmin hs).trans (sub_le_sub_right (hlo s hs h) _)⟩

theorem left_force_endpoint_compare {W v : ℝ → ℝ} (hW : Continuous W) {T p : ℝ} (hT : 0 ≤ T)
    (hp : p < W 0) {u : ℝ → ℂ} (hu : IsForwardSol W (p : ℂ) T u)
    (hv : ContinuousOn v (Icc 0 T)) (hvi : IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T)
    (hve : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0 : ℝ)..t, 2/(v s-W s))
    (hvw : ∀ᵐ t : ℝ, t ∈ Icc 0 T → v t < W t) :
    (∀ t ∈ Icc 0 T, p ≤ v 0 → (gmap W t p).re ≤ v t) ∧
    (∀ t ∈ Icc 0 T, v 0 ≤ p → v t ≤ (gmap W t p).re) ∧
    ∃ δ > 0, ∀ t ∈ Icc 0 T, v 0 ≤ p → δ ≤ W t-v t := by
  let g := fun t => (gmap W t p).re
  obtain ⟨hgc,-,hgi,hge⟩ := real_endpoint_flow hW hT hu
  have hg0 : g 0 = p := by simpa using hge 0 ⟨le_rfl,hT⟩
  have hge' : ∀ t ∈ Icc 0 T, g t = g 0 + ∫ s in (0 : ℝ)..t, 2/(g s-W s) := by
    rw [hg0]; exact hge
  have hgap : ∀ t ∈ Icc 0 T, g t < W t := by
    intro t ht
    change (fwdMap W t p + (W t : ℂ)).re < W t
    rw [fwdMap_eq_of_isForwardSol hW hu ht,add_re,ofReal_re]
    linarith [QuantumZipper.re_neg_isForwardSol_real hW hT hu hp t ht]
  have hlo : ∀ t ∈ Icc 0 T, p ≤ v 0 → g t ≤ v t := fun t ht h =>
    left_force_order_on_interval hT hv hgc (show g 0 ≤ v 0 by rwa [hg0]) hvi hgi hve hge' (ae_of_all _ hgap) t ht
  have hhi : ∀ t ∈ Icc 0 T, v 0 ≤ p → v t ≤ g t := fun t ht h =>
    left_force_order_on_interval hT hgc hv (show v 0 ≤ g 0 by rwa [hg0]) hgi hvi hge' hve hvw t ht
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) (hW.continuousOn.sub hgc)
  exact ⟨hlo,hhi,W t-g t,sub_pos.2 (hgap t ht),fun s hs h => (hmin hs).trans (sub_le_sub_left (hhi s hs h) _)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.right_force_endpoint_compare
#print axioms IGBlueprint.Lib.N4_1.left_force_endpoint_compare
