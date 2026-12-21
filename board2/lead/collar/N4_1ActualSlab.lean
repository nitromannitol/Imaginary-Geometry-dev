import IGBlueprint.Lib.N4_1SlabConstruct
import IGBlueprint.Lib.N4_1CompositePointClearance
import IGBlueprint.Lib.N4_1ActualUpperPDE
import IGBlueprint.Lib.N4_1LowerPDE
import IGBlueprint.Lib.N4_1CompositeSymmetry

/-! A compact window of the actual composite Loewner chart is a
SharedSlab, with the image forces obtained by evaluating the chart.
The stochastic comparison can use that system even at force collisions. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal ComplexConjugate
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 500000 in
theorem actual_shared_slab {ι : Type} {W V U : ℝ → ℝ}
    (hW : Continuous W) (hV : Continuous V) (hU : Continuous U)
    {a : ℝ} {vk : ℝ≥0 → ℝ} {T S : ℝ≥0} (hTS : T < S)
    (hP : PullData (fun t => W t) vk a (S : ℝ≥0∞))
    (hVeq : ∀ r ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), V r = newDrv a (fun t => W t) vk r.toNNReal)
    (hhullT : fwdHull V (clk (rate a (fun t => W t) vk) T) = Sec7.targetChange a '' fwdHull W T)
    {K : Set ℂ} {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint K (fwdHull V (clk (rate a (fun t => W t) vk) T)))
    {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 (clk (rate a (fun t => W t) vk) T)))
    (hs0 : s 0 = 0) (hsm : StrictMonoOn s (Icc 0 (clk (rate a (fun t => W t) vk) T)))
    (hhull : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), fwdHull U (s u) = φ '' fwdHull V u)
    (heq : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), ∀ z ∈ H \ (K ∪ fwdHull V u),
      gmap U (s u) (φ z) = mapOut (obstacle V K u) (gmap V u z))
    (hE : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), IsHPHull (obstacle V K u))
    {O : Set ℂ} (hO : IsOpen O) (hconv : Convex ℝ O) (hconj : ∀ z ∈ O, conj z ∈ O)
    {l r : ℝ} (hint : ∀ x ∈ Icc l r, (x : ℂ) ∈ O)
    (hw : MapsTo W (Icc 0 (T : ℝ)) (Icc l r)) {v : ℝ → ι → ℝ}
    (hv : ∀ i, MapsTo (fun t => v t i) (Icc 0 (T : ℝ)) (Icc l r))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (fun t => v t i) 0 T)
    (hode : ∀ i, ∀ᵐ t : ℝ, t ∈ Ioo 0 (T : ℝ) → W t ≠ v t i ∧
      HasDerivAt (fun u => v u i) (2/(v t i-W t)) t)
    (hpole : ∀ t ∈ Icc 0 (T : ℝ), ∀ i, v t i ≠ vk t.toNNReal) :
    let C := clk (rate a (fun t => W t) vk)
    let F := fun u => reflectMapOut (mapOut (obstacle V K (C u))) ∘ mobC a (fun t => W t) vk u
    (∀ u ∈ Icc 0 (T : ℝ), DifferentiableOn ℂ (F u) O ∧ InjOn (F u) O) →
    ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (Icc 0 (T : ℝ) ×ˢ O) →
    ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2) (Icc 0 (T : ℝ) ×ˢ O) →
    ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (F p.1)) p.2) (Icc 0 (T : ℝ) ×ˢ O) →
    (∀ u ∈ Icc 0 (T : ℝ), ∀ z ∈ O, mobC a (fun t => W t) vk u z ∉ obstacle V K (C u)) →
    (∀ u ∈ Icc 0 (T : ℝ), F u (W u : ℂ) = (U (s (C u)) : ℂ) ∧
      0 < (deriv (F u) (W u)).re ∧ deriv (F u) (W u) = ((deriv (F u) (W u)).re : ℂ)) →
    (∀ u ∈ Ioo 0 (T : ℝ), HasDerivAt (s ∘ C) ((deriv (F u) (W u)).re^2) u) →
    ∃ p : SharedSlab ι T, p.O = O ∧ p.left = l ∧ p.right = r ∧ p.f = F ∧ p.w = W ∧
      p.W = U ∧ p.v = v ∧ p.s = s ∘ C ∧ p.V = chartImageForces T (s ∘ C) F v := by
  intro C F hF hFc hFd hFdd hclear hdr hclock
  have hRate := (hP.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 hTS)).isRate hP.pos
  have hC : MapsTo C (Icc 0 (T : ℝ)) (Icc 0 (C T)) := fun u hu =>
    ⟨hRate.clk_nonneg hu,(hRate.clk_le_clk hu ⟨T.coe_nonneg,le_rfl⟩).2 hu.2⟩
  have hCc : ContinuousOn C (Icc 0 (T : ℝ)) := hRate.continuousOn_clk
  have hCsm : StrictMonoOn C (Icc 0 (T : ℝ)) := hRate.strictMonoOn_clk
  have hs' : ContinuousOn (s ∘ C) (Icc 0 (T : ℝ)) := hs.comp hCc hC
  have hsm' : StrictMonoOn (s ∘ C) (Icc 0 (T : ℝ)) :=
    fun u hu v hv huv => hsm (hC hu) (hC hv) (hCsm hu hv huv)
  have hs0' : (s ∘ C) 0 = 0 := by simp [C,clk_zero,hs0]
  have hreal (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) : (deriv (F u) (W u)).im = 0 := by
    rw [(hdr u hu).2.2,ofReal_im]
  have hmarks (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) (i : ι) : (F u (v u i)).im = 0 :=
    composite_real_point hP.pos (hE _ (hC hu)) hO (hclear u hu)
      (hint _ (hv i hu)) (hpole u hu i)
  have hpde (u : ℝ) (hu : u ∈ Ioo 0 (T : ℝ)) (z : ℂ) (hz : z ∈ O) (hzi : z.im ≠ 0) :
      HasDerivAt (fun r => F r z)
        (2 * deriv (F u) (W u)^2/(F u z-F u (W u)) - 2*deriv (F u) z/(z-W u)) u := by
    have hupper : ∀ z ∈ O, 0 < z.im → HasDerivAt (fun r => F r z)
        (2 * deriv (F u) (W u)^2/(F u z-F u (W u)) - 2*deriv (F u) z/(z-W u)) u := by
      intro z hz hzi
      exact actual_upper_pde hW hV hU hTS hP hVeq hhullT hφ hd hs hs0 hsm hhull heq
        (J := Ioo 0 (T : ℝ)) isOpen_Ioo subset_rfl hO hconv (f := F) (fun _ _ _ _ => rfl)
        (fun t ht => (hF t (Ioo_subset_Icc_self ht)).1)
        (hFd.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
        (fun t ht => hclear t (Ioo_subset_Icc_self ht)) hu ⟨hz,hzi⟩
        (hdr u (Ioo_subset_Icc_self hu)).1 (hclock u hu) (hreal u (Ioo_subset_Icc_self hu))
    rcases lt_or_gt_of_ne hzi with hneg|hpos
    · exact lower_pde_of_reflection (J := Ioo 0 (T : ℝ)) isOpen_Ioo hO hconj
        (fun t ht => (hF t (Ioo_subset_Icc_self ht)).1)
        (fun t ht z hz hzi => composite_chart_conj_off hP.pos _ _ _ _ hzi)
        hu (hdr u (Ioo_subset_Icc_self hu)).1 (hreal u (Ioo_subset_Icc_self hu)) hupper hz hneg
    · exact hupper z hz hpos
  let p := sharedSlab_of_pde hO hconv hint hw hv hs' hs0' hsm' hclock hW.continuousOn
    (fun u hu => (hF u hu).1) (fun u hu => (hF u hu).2) hFc hFd hFdd hreal
    (fun u hu => (hdr u hu).2.1) (fun u hu => (hdr u hu).1) hmarks hac hode hpde
  exact ⟨p,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_shared_slab
