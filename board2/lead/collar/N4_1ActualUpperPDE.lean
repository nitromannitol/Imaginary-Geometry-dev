import IGBlueprint.Lib.N4_1CompositePoint
import IGBlueprint.Lib.N4_1ChartPDEAtPoint

/-! The complete actual chart has the Loewner time derivative at
all upper points in a protected local convex region. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 400000 in
theorem actual_upper_pde {W V U : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V) (hU : Continuous U)
    {a : ℝ} {vk : ℝ≥0 → ℝ} {T S : ℝ≥0} (hTS : T < S) (hP : PullData (fun t => W t) vk a (S : ℝ≥0∞))
    (hVeq : ∀ r ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), V r = newDrv a (fun t => W t) vk r.toNNReal)
    (hhullT : fwdHull V (clk (rate a (fun t => W t) vk) T) = Sec7.targetChange a '' fwdHull W T)
    {K : Set ℂ} {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint K (fwdHull V (clk (rate a (fun t => W t) vk) T)))
    {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 (clk (rate a (fun t => W t) vk) T)))
    (hs0 : s 0 = 0) (hsm : StrictMonoOn s (Icc 0 (clk (rate a (fun t => W t) vk) T)))
    (hhull : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), fwdHull U (s u) = φ '' fwdHull V u)
    (heq : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), ∀ z ∈ H \ (K ∪ fwdHull V u),
      gmap U (s u) (φ z) = mapOut (obstacle V K u) (gmap V u z))
    {J : Set ℝ} (hJ : IsOpen J) (hJT : J ⊆ Ioo 0 (T : ℝ)) {O : Set ℂ} (hO : IsOpen O) (hconv : Convex ℝ O)
    {f : ℝ → ℂ → ℂ}
    (hf : ∀ t ∈ J, EqOn (f t) (reflectMapOut (mapOut (obstacle V K (clk (rate a (fun t => W t) vk) t))) ∘ mobC a (fun t => W t) vk t) O)
    (hhol : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hdf : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O))
    (hclear : ∀ t ∈ J, ∀ z ∈ O, mobC a (fun t => W t) vk t z ∉ obstacle V K (clk (rate a (fun t => W t) vk) t))
    {t : ℝ} (ht : t ∈ J) {z : ℂ} (hz : z ∈ O ∩ H)
    (hdriver : f t (W t : ℂ) = (U (s (clk (rate a (fun t => W t) vk) t)) : ℂ))
    (hclock : HasDerivAt (s ∘ clk (rate a (fun t => W t) vk)) ((deriv (f t) (W t)).re ^ 2) t)
    (hreal : (deriv (f t) (W t)).im = 0) :
    HasDerivAt (fun r => f r z)
      (2 * deriv (f t) (W t) ^ 2 / (f t z - f t (W t)) - 2 * deriv (f t) z / (z-W t)) t := by
  let C := clk (rate a (fun t => W t) vk)
  have hR := (hP.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 hTS)).isRate hP.pos
  have hC : MapsTo C (Icc 0 (T : ℝ)) (Icc 0 (C T)) := fun r hr =>
    ⟨hR.clk_nonneg hr,(hR.clk_le_clk hr ⟨T.coe_nonneg,le_rfl⟩).2 hr.2⟩
  have htI : t ∈ Icc 0 (T : ℝ) := Ioo_subset_Icc_self (hJT ht)
  have htN : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 htI.2
  have htn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ htI.1
  obtain ⟨hp,hg,-,hp',hF⟩ := actual_composite_point hW hV hTS hP hVeq hhullT hφ hd hhull heq htN hz.2
    (by simpa only [htn] using hclear t ht z hz.1)
  rw [htn] at hp hg hp' hF
  have hW0 : W 0 = 0 := hP.w_zero
  let ψ := φ ∘ Sec7.targetChange a
  have he : ∀ r ∈ J, ∀ p ∈ H \ fwdHull W r, gmap W r p ∈ O →
      gmap U ((s ∘ C) r) (ψ p) = f r (gmap W r p) := by
    intro r hr p hp hpg
    have hr' := Ioo_subset_Icc_self (hJT hr)
    have hrN : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr'.2
    have hrn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr'.1
    have hpN : p ∈ H \ fwdHull W r.toNNReal := by simpa only [hrn] using hp
    have hc := (actual_passive_conjugation hTS hP hVeq hhullT hrN).2.2 p hpN
    rw [hrn] at hc
    have hpK : Sec7.targetChange a p ∉ K := by
      intro h
      exact hclear r hr _ hpg ⟨_,h,hc⟩
    have h := actual_composite_conjugation hV hTS hP hVeq hhullT heq hrN p hpN hpK
    rw [hrn] at h
    exact h.trans (hf r hr hpg).symm
  have hsc : ContinuousOn (s ∘ C) J := (hs.comp hR.continuousOn_clk hC).mono (hJT.trans Ioo_subset_Icc_self)
  have hCtpos : 0 < C t := by
    have h := hR.strictMonoOn_clk ⟨le_rfl,T.coe_nonneg⟩ htI (hJT ht).1
    simpa only [clk_zero] using h
  have hstpos : 0 < s (C t) := by
    have h := hsm ⟨le_rfl,(hC htI).1.trans (hC htI).2⟩ (hC htI) hCtpos
    rwa [hs0] at h
  exact chart_pde_of_live_point hW hU hJ hO hconv hhol hdf hsc he ht (hJT ht).1 hstpos hp hp' hz.1 hg hdriver hclock hreal

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_upper_pde
