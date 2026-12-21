import IGBlueprint.Lib.N4_1LocalCompositeChart
import IGBlueprint.Lib.N4_1MovingRectangle
import IGBlueprint.Lib.N4_1FixedCollarRectangle
import IGBlueprint.Lib.N4_1PassiveInterval
import IGBlueprint.Lib.N4_1PassiveConjugation
import IGBlueprint.Lib.N4_1RealEndpointFlow

/-! The actual stopped Loewner chain admits a local fixed convex
reflected composite chart at every capacity of the observed prefix. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 400000 in
theorem actual_local_composite_chart {W V U : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V) (hV0 : V 0 = 0) (hU : Continuous U)
    {a l r : ℝ} (hlr : l < r) (hra : r < a) {vk : ℝ≥0 → ℝ} {T S : ℝ≥0} (hTS : T < S)
    (hP : PullData (fun t => W t) vk a (S : ℝ≥0∞))
    (hVeq : ∀ s ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), V s = newDrv a (fun t => W t) vk s.toNNReal)
    (hhullT : fwdHull V (clk (rate a (fun t => W t) vk) T) = Sec7.targetChange a '' fwdHull W T)
    {uL uR uA vL vR : ℝ → ℂ}
    (huL : IsForwardSol W (l : ℂ) T uL) (huR : IsForwardSol W (r : ℂ) T uR) (huA : IsForwardSol W (a : ℂ) T uA)
    (hvL : IsForwardSol V (Sec7.targetChangeReal a l : ℂ) (clk (rate a (fun t => W t) vk) T) vL)
    (hvR : IsForwardSol V (Sec7.targetChangeReal a r : ℂ) (clk (rate a (fun t => W t) vk) T) vR)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint (closure K) (closure (fwdHull V (clk (rate a (fun t => W t) vk) T))))
    {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 (clk (rate a (fun t => W t) vk) T)))
    (hspos : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), 0 ≤ s u)
    (hhull : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), fwdHull U (s u) = φ '' fwdHull V u)
    (heq : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), ∀ z ∈ H \ (K ∪ fwdHull V u),
      gmap U (s u) (φ z) = mapOut (obstacle V K u) (gmap V u z))
    {δ : ℝ} (hδ : 0 < δ)
    (hclear : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T),
      ∀ y ∈ Icc (fwdMap V u (Sec7.targetChangeReal a l)).re (fwdMap V u (Sec7.targetChangeReal a r)).re,
      ∀ z ∈ closure (fwdMap V u '' K), δ ≤ ‖z-(y : ℂ)‖)
    {t : ℝ≥0} (ht : t ≤ T) :
    let C := clk (rate a (fun t => W t) vk)
    let F := fun u => reflectMapOut (mapOut (obstacle V K (C u))) ∘ mobC a (fun t => W t) vk u
    ∃ ε > 0, ∃ η > 0,
      let J := Icc (0 : ℝ) T ∩ closedBall (t : ℝ) ε
      let O := thickening η (Complex.ofReal '' Icc (gmap W t l).re (gmap W t r).re)
      IsOpen O ∧ Convex ℝ O ∧ (Complex.ofReal '' Icc (gmap W t l).re (gmap W t r).re) ⊆ O ∧
      (∀ u ∈ J, DifferentiableOn ℂ (F u) O ∧ InjOn (F u) O) ∧
      ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (F p.1)) p.2) (J ×ˢ O) ∧
      (∀ u ∈ J, ∀ z ∈ O, mobC a (fun t => W t) vk u z ∉ obstacle V K (C u)) := by
  intro C F
  have hTS' : (T : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hTS
  have htS' : (t : ℝ≥0∞) < (S : ℝ≥0∞) := (ENNReal.coe_le_coe.2 ht).trans_lt hTS'
  have hsep := hP.sep.isSep_of_lt hTS'
  have hRate := hsep.isRate hP.pos
  have htI : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.coe_nonneg,by exact_mod_cast ht⟩
  have hCT : MapsTo C (Icc 0 (T : ℝ)) (Icc 0 (C T)) := fun u hu =>
    ⟨hRate.clk_nonneg hu,(hRate.clk_le_clk hu ⟨T.coe_nonneg,le_rfl⟩).2 hu.2⟩
  have hCt := hCT htI
  let l' := Sec7.targetChangeReal a l
  let r' := Sec7.targetChangeReal a r
  let L := fun u => (gmap V u l').re
  let R := fun u => (gmap V u r').re
  obtain ⟨hLc,-,-,-⟩ := real_endpoint_flow hV (hCt.1.trans hCt.2) hvL
  obtain ⟨hRc,-,-,-⟩ := real_endpoint_flow hV (hCt.1.trans hCt.2) hvR
  have hlr' : l' < r' := Sec7.strictMonoOn_targetChangeReal_Iio hP.pos (hlr.trans hra) hra hlr
  have hLR : ∀ u ∈ Icc 0 (C T), L u ≤ R u := by
    intro u hu
    change (gmap V u l').re ≤ (gmap V u r').re
    rw [gmap,gmap,fwdMap_eq_of_isForwardSol hV hvL hu,fwdMap_eq_of_isForwardSol hV hvR hu,add_re,add_re]
    linarith [Zhan.re_lt_re_of_isForwardSol hV hlr' hvL hvR hu]
  obtain ⟨ν,hν,hdisj⟩ := fixed_interval_discs hLc hRc hLR hδ (uncentered_interval_clearance hclear) hCt
  let J' := Icc 0 (C T) ∩ closedBall (C t) (ν/2)
  let O' := realRectangle (L (C t)-δ/8) (R (C t)+δ/8) (δ/4)
  have hJ' : J' ⊆ Icc 0 (C T) := inter_subset_left
  have hJc : IsCompact J' := isCompact_Icc.inter_right isClosed_closedBall
  have hO : ∀ x ∈ Ioo (L (C t)-δ/8) (R (C t)+δ/8), ∀ u ∈ J',
      Disjoint (ball (x : ℂ) (2*(δ/4))) (obstacle V K u) := by
    intro x hx u hu
    have h := hdisj u hu.1 (show |u-C t| < ν from (show |u-C t| ≤ ν/2 by simpa [Real.dist_eq] using hu.2).trans_lt (half_lt_self hν)) x hx
    convert h using 2 <;> ring
  obtain ⟨hG,hGc,-,-⟩ := moving_reflection_rectangle hV hV0 hU hK hφ hd hs hspos hhull heq hJ' hJc (show 0 < δ/4 by positivity) hO
  obtain ⟨-,-,hconj⟩ := actual_passive_conjugation hTS hP hVeq hhullT ht
  obtain ⟨hLR0,hpole,-,-,hmap⟩ := passive_interval_actual hW hV hP.pos hlr hra hP htS' hCt.1
    (isForwardSol_restrict huL htI.1 htI.2) (isForwardSol_restrict huR htI.1 htI.2) (isForwardSol_restrict huA htI.1 htI.2)
    (isForwardSol_restrict hvL hCt.1 hCt.2) (isForwardSol_restrict hvR hCt.1 hCt.2) hconj
  have hOmap : MapsTo (mobC a (fun t => W t) vk t) (Complex.ofReal '' Icc (gmap W t l).re (gmap W t r).re) O' := by
    intro z hz
    obtain ⟨x,hx,he⟩ := hmap hz
    rw [← he]
    change (x : ℂ).re ∈ Ioo (L (C t)-δ/8) (R (C t)+δ/8) ∧ |(x : ℂ).im| < δ/4
    simp only [ofReal_re,ofReal_im,abs_zero]
    change x ∈ Icc (L (C t)) (R (C t)) at hx
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,by positivity⟩
  obtain ⟨ε,hε,η,hη,hO₀,hconv,hK₀,hF,hFc,hFd,hFdd,hCJ,hM⟩ := local_composite_chart hP.pos hsep htI
    (by simpa using hpole) (realRectangle_isOpen _ _ _) hOmap hRate.continuousOn_clk hCT (show 0 < ν/2 by positivity) hG hGc
  refine ⟨ε,hε,η,hη,hO₀,hconv,hK₀,hF,hFc,hFd,hFdd,?_⟩
  intro u hu z hz
  let ζ := mobC a (fun t => W t) vk u z
  have hζ : ζ ∈ O' := hM u hu hz
  have hb : ζ ∈ ball (ζ.re : ℂ) (2*(δ/4)) := by
    rw [mem_ball,dist_eq_norm,show ζ-(ζ.re : ℂ) = (ζ.im : ℂ)*I by apply Complex.ext <;> simp,
      norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    linarith [hζ.2]
  exact Set.disjoint_left.1 (hO ζ.re hζ.1 _ (hCJ hu)) hb

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_local_composite_chart
