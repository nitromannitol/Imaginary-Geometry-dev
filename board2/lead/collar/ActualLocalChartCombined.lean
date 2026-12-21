import IGBlueprint.Lib.N4_1PassiveChart
import IGBlueprint.Lib.N4_1LocalTube
import IGBlueprint.Lib.N4_1CompositeReflection
import IGBlueprint.Lib.N4_1MovingRectangle
import IGBlueprint.Lib.N4_1FixedCollarRectangle
import IGBlueprint.Lib.N4_1PassiveInterval
import IGBlueprint.Lib.N4_1PassiveConjugation
import IGBlueprint.Lib.N4_1RealEndpointFlow


/-! The actual passive Möbius maps send a fixed convex neighborhood
of a real collar into the chosen target chart for a short closed
original-time interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem passive_local_tube {a T : ℝ} {w vk : ℝ≥0 → ℝ} (hsep : IsSep w vk T)
    {t L R : ℝ} (ht : t ∈ Icc 0 T) (hR : R < vk t.toNNReal)
    {O' : Set ℂ} (hO' : IsOpen O') (hmap : MapsTo (mobC a w vk t) (Complex.ofReal '' Icc L R) O') :
    ∃ ε > 0, ∃ η > 0,
      let J := Icc (0 : ℝ) T ∩ closedBall t ε
      let O := thickening η (Complex.ofReal '' Icc L R)
      IsOpen O ∧ Convex ℝ O ∧ (Complex.ofReal '' Icc L R) ⊆ O ∧
        (∀ s ∈ J, ∀ z ∈ O, z ≠ (vk s.toNNReal : ℂ)) ∧
        ∀ s ∈ J, MapsTo (mobC a w vk s) O O' := by
  let K := Complex.ofReal '' Icc L R
  let b := (R+vk t.toNNReal)/2
  have hbR : R < b := by dsimp [b]; linarith
  have hbV : b < vk t.toNNReal := by dsimp [b]; linarith
  let P := {z : ℂ | z.re < b}
  have hP : IsOpen P := isOpen_lt continuous_re continuous_const
  have hKP : K ⊆ P := by rintro _ ⟨x,hx,rfl⟩; change (x : ℂ).re < b; simpa only [ofReal_re] using hx.2.trans_lt hbR
  have hKc : IsCompact K := isCompact_Icc.image continuous_ofReal
  have hv := (hsep.cont_vk t ht)
  obtain ⟨ε₀,hε₀,hnear⟩ := Metric.continuousWithinAt_iff.1 hv (vk t.toNNReal-b) (sub_pos.2 hbV)
  let J₀ := Icc (0 : ℝ) T ∩ ball t ε₀
  have ht₀ : t ∈ J₀ := ⟨ht,mem_ball_self hε₀⟩
  have hgap : ∀ s ∈ J₀, b < vk s.toNNReal := by
    intro s hs
    have h := hnear hs.1 hs.2
    rw [Real.dist_eq,abs_lt] at h
    linarith [h.1]
  have hn : ∀ s ∈ J₀, ∀ z ∈ P, z ≠ (vk s.toNNReal : ℂ) := by
    intro s hs z hz he
    have h := hgap s hs
    change z.re < b at hz
    rw [he,ofReal_re] at hz
    linarith
  have hMc : ContinuousOn (fun p : ℝ × ℂ => mobC a w vk p.1 p.2) (J₀ ×ˢ P) :=
    continuousOn_mobC_family (a := a) (J := J₀) (O := P) hsep inter_subset_left hn
  obtain ⟨η,hη,hηP,hηmap⟩ := mapsTo_local_tube (α := ℂ) (β := ℂ) (J := J₀) (O := P) (K := K) (U := O')
    (f := fun p : ℝ × ℂ => mobC a w vk p.1 p.2) hP hKc hKP hMc hO' ht₀ hmap
  let ε := min ε₀ η / 2
  have hε : 0 < ε := by positivity
  have hJ₀ : Icc (0 : ℝ) T ∩ closedBall t ε ⊆ J₀ := by
    rintro s ⟨hs,hsb⟩
    refine ⟨hs,?_⟩
    exact lt_of_le_of_lt hsb (show ε < ε₀ from (half_lt_self (lt_min hε₀ hη)).trans_le (min_le_left _ _))
  have hJη : Icc (0 : ℝ) T ∩ closedBall t ε ⊆ J₀ ∩ ball t η := by
    intro s hs
    exact ⟨hJ₀ hs,lt_of_le_of_lt hs.2 ((half_lt_self (lt_min hε₀ hη)).trans_le (min_le_right _ _))⟩
  have hKconv : Convex ℝ K := by
    change Convex ℝ (Complex.ofRealCLM.toLinearMap '' Icc L R)
    exact (convex_Icc L R).linear_image Complex.ofRealCLM.toLinearMap
  refine ⟨ε,hε,η,hη,isOpen_thickening,hKconv.thickening η,self_subset_thickening hη K,?_,?_⟩
  · intro s hs z hz
    exact hn s (hJ₀ hs) z (hηP hz)
  · intro s hs z hz
    have hp : (s,z) ∈ (J₀ ∩ ball t η) ×ˢ thickening η K := ⟨hJη hs,hz⟩
    exact hηmap hp

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.passive_local_tube


/-! The protected retargeted reflected rectangle and the passive
Möbius map give a full original-coordinate convex reflected chart
near each capacity time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem local_composite_chart {a T U : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ} (hsep : IsSep w vk T)
    {t L R : ℝ} (ht : t ∈ Icc 0 T) (hR : R < vk t.toNNReal)
    {O' : Set ℂ} (hO' : IsOpen O') (hmap : MapsTo (mobC a w vk t) (Complex.ofReal '' Icc L R) O')
    {C : ℝ → ℝ} (hC : ContinuousOn C (Icc 0 T)) (hCU : MapsTo C (Icc 0 T) (Icc 0 U))
    {ν : ℝ} (hν : 0 < ν) {G : ℝ → ℂ → ℂ}
    (hG : ∀ s ∈ Icc 0 U ∩ closedBall (C t) ν, DifferentiableOn ℂ (G s) O' ∧ InjOn (G s) O')
    (hGc : ContinuousOn (fun p : ℝ × ℂ => G p.1 p.2) ((Icc 0 U ∩ closedBall (C t) ν) ×ˢ O')) :
    ∃ ε > 0, ∃ η > 0,
      let J := Icc (0 : ℝ) T ∩ closedBall t ε
      let O := thickening η (Complex.ofReal '' Icc L R)
      let F := fun s => G (C s) ∘ mobC a w vk s
      IsOpen O ∧ Convex ℝ O ∧ (Complex.ofReal '' Icc L R) ⊆ O ∧
      (∀ s ∈ J, DifferentiableOn ℂ (F s) O ∧ InjOn (F s) O) ∧
      ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (F p.1)) p.2) (J ×ˢ O) ∧
      MapsTo C J (Icc 0 U ∩ closedBall (C t) ν) ∧
      (∀ u ∈ J, MapsTo (mobC a w vk u) O O') := by
  obtain ⟨ε₁,hε₁,η,hη,hO,hconv,hK,hpole,hM⟩ := passive_local_tube hsep ht hR hO' hmap
  obtain ⟨ε₂,hε₂,hnear⟩ := Metric.continuousWithinAt_iff.1 (hC t ht) ν hν
  let ε := min ε₁ (ε₂/2)
  have hε : 0 < ε := lt_min hε₁ (by positivity)
  let J := Icc (0 : ℝ) T ∩ closedBall t ε
  have hJ : J ⊆ Icc 0 T := inter_subset_left
  have hJc : IsCompact J := isCompact_Icc.inter_right isClosed_closedBall
  have hJ₁ : J ⊆ Icc 0 T ∩ closedBall t ε₁ := inter_subset_inter_right _ (closedBall_subset_closedBall (min_le_left _ _))
  have hCJ : MapsTo C J (Icc 0 U ∩ closedBall (C t) ν) := by
    rintro s ⟨hs,hsb⟩
    refine ⟨hCU hs,?_⟩
    exact (hnear hs (hsb.trans_lt ((min_le_right ε₁ (ε₂/2)).trans_lt (half_lt_self hε₂)))).le
  obtain ⟨hF,hFc,hFd,hFdd⟩ := composite_reflection_on_region ha hsep hJ hJc hO
    (fun s hs z hz => hpole s (hJ₁ hs) z hz) (hC.mono hJ) hCJ (fun s hs => hM s (hJ₁ hs)) hG hGc
  exact ⟨ε,hε,η,hη,hO,hconv,hK,hF,hFc,hFd,hFdd,hCJ,fun u hu => hM u (hJ₁ hu)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.local_composite_chart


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
