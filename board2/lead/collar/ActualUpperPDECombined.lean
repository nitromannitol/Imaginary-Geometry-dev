import IGBlueprint.Lib.N4_1CompositeConjugation
import QuantumZipper.Proofs.RS.GenerationBasic
import IGBlueprint.Lib.N4_1ActualChartPDE
import InteractingSLE.Spec.Ito.Loewner


/-! Every upper point of the protected original chart corresponds to
an actual surviving initial point in both Loewner evolutions. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem actual_composite_point {W V U : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V)
    {a : ℝ} {vk : ℝ≥0 → ℝ} {T S : ℝ≥0} (hTS : T < S) (hP : PullData (fun t => W t) vk a (S : ℝ≥0∞))
    (hVeq : ∀ r ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), V r = newDrv a (fun t => W t) vk r.toNNReal)
    (hhullT : fwdHull V (clk (rate a (fun t => W t) vk) T) = Sec7.targetChange a '' fwdHull W T)
    {K : Set ℂ} {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint K (fwdHull V (clk (rate a (fun t => W t) vk) T)))
    {s : ℝ → ℝ} (hhull : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), fwdHull U (s u) = φ '' fwdHull V u)
    (heq : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), ∀ z ∈ H \ (K ∪ fwdHull V u),
      gmap U (s u) (φ z) = mapOut (obstacle V K u) (gmap V u z))
    {t : ℝ≥0} (ht : t ≤ T) {z : ℂ} (hz : z ∈ H)
    (hzclear : mobC a (fun t => W t) vk t z ∉ obstacle V K (clk (rate a (fun t => W t) vk) t)) :
    let C := clk (rate a (fun t => W t) vk) t
    let F := reflectMapOut (mapOut (obstacle V K C)) ∘ mobC a (fun t => W t) vk t
    let p := fwdMapInv W t (z-W t)
    p ∈ H \ fwdHull W t ∧ gmap W t p = z ∧ Sec7.targetChange a p ∉ K ∧
      φ (Sec7.targetChange a p) ∈ H \ fwdHull U (s C) ∧
      F z = gmap U (s C) (φ (Sec7.targetChange a p)) := by
  intro C F p
  have hR := (hP.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 hTS)).isRate hP.pos
  have htI : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.coe_nonneg,by exact_mod_cast ht⟩
  have hCI : C ∈ Icc 0 (clk (rate a (fun t => W t) vk) T) :=
    ⟨hR.clk_nonneg htI,(hR.clk_le_clk htI ⟨T.coe_nonneg,le_rfl⟩).2 htI.2⟩
  have hshift : z-(W t : ℂ) ∈ H := by change 0 < (z-(W t : ℂ)).im; rwa [sub_im,ofReal_im,sub_zero]
  have hW0 : W 0 = 0 := hP.w_zero
  have hp : p ∈ H \ fwdHull W t := RS.fwdMapInv_mem_compl_fwdHull hW hW0 t.coe_nonneg hshift
  have hpg : gmap W t p = z := by
    change fwdMap W t (fwdMapInv W t (z-W t)) + W t = z
    rw [RS.fwdMap_fwdMapInv hW hW0 t.coe_nonneg hshift,sub_add_cancel]
  obtain ⟨hHull,-,hconj⟩ := actual_passive_conjugation hTS hP hVeq hhullT ht
  have hψH : Sec7.targetChange a p ∈ H := Sec7.targetChange_mem_H hP.pos hp.1
  have hψK : Sec7.targetChange a p ∉ K := by
    intro h
    exact hzclear ⟨_,h,by rw [hconj p hp,hpg]⟩
  have hψlive : Sec7.targetChange a p ∉ fwdHull V C := by
    change Sec7.targetChange a p ∉ fwdHull V (clk (rate a (fun t => W t) vk) t)
    rw [hHull]
    rintro ⟨q,hq,he⟩
    exact hp.2 ((Sec7.bijOn_targetChange_H hP.pos).injOn (fwdHull_mono.2 t hq) hp.1 he ▸ hq)
  have hfinal : φ (Sec7.targetChange a p) ∈ H \ fwdHull U (s C) := by
    refine ⟨hφ.1.2.mapsTo ⟨hψH,hψK⟩,?_⟩
    rw [hhull C hCI]
    rintro ⟨q,hq,he⟩
    have hqK : q ∈ H \ K := ⟨fwdHull_mono.2 C hq,fun h => Set.disjoint_left.1 hd h (fwdHull_mono.1 hCI.2 hq)⟩
    exact hψlive (hφ.1.2.injOn hqK ⟨hψH,hψK⟩ he ▸ hq)
  refine ⟨hp,hpg,hψK,hfinal,?_⟩
  have h := actual_composite_conjugation hV hTS hP hVeq hhullT heq ht p hp hψK
  rw [hpg] at h
  exact h.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_composite_point


/-! A single live upper point supplies the moving trajectory used in
the differential identity in a neighborhood of the given time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem chart_pde_of_live_point {W V : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V)
    {J : Set ℝ} (hJ : IsOpen J) {O : Set ℂ} (hO : IsOpen O) (hconv : Convex ℝ O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hdf : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O))
    {φ : ℂ → ℂ} {s : ℝ → ℝ} (hs : ContinuousOn s J)
    (heq : ∀ t ∈ J, ∀ p ∈ H \ fwdHull W t, gmap W t p ∈ O →
      gmap V (s t) (φ p) = f t (gmap W t p))
    {t : ℝ} (ht : t ∈ J) (ht0 : 0 < t) (hst : 0 < s t)
    {p z : ℂ} (hp : p ∈ H \ fwdHull W t) (hp' : φ p ∈ H \ fwdHull V (s t))
    (hz : z ∈ O) (hpg : gmap W t p = z)
    (hdriver : f t (W t : ℂ) = (V (s t) : ℂ))
    (hclock : HasDerivAt s ((deriv (f t) (W t)).re ^ 2) t)
    (hreal : (deriv (f t) (W t)).im = 0) :
    HasDerivAt (fun r => f r z)
      (2 * deriv (f t) (W t) ^ 2 / (f t z - f t (W t)) - 2 * deriv (f t) z / (z-W t)) t := by
  obtain ⟨hpH,T₁,hT₁,u,hu⟩ := (FwdHolo.mem_compl_fwdHull_iff ht0.le).1 hp
  obtain ⟨hqH,S₁,hS₁,v,hv⟩ := (FwdHolo.mem_compl_fwdHull_iff hst.le).1 hp'
  let T := (t+T₁)/2
  let S := (s t+S₁)/2
  have hT : t < T := by dsimp [T]; linarith
  have hS : s t < S := by dsimp [S]; linarith
  have hpT : p ∈ H \ fwdHull W T := (FwdHolo.mem_compl_fwdHull_iff (ht0.le.trans hT.le)).2 ⟨hpH,T₁,by dsimp [T]; linarith,u,hu⟩
  have hqS : φ p ∈ H \ fwdHull V S := (FwdHolo.mem_compl_fwdHull_iff (hst.le.trans hS.le)).2 ⟨hqH,S₁,by dsimp [S]; linarith,v,hv⟩
  have hpc : ContinuousOn (fun r => gmap W r p) (Ioo 0 T) :=
    ((Ito.continuousOn_fwdMap_time' hW (ht0.le.trans hT.le) hpT).add (continuous_ofReal.comp hW).continuousOn).mono Ioo_subset_Icc_self
  let J₁ := Ioo (0 : ℝ) T ∩ (fun r => gmap W r p) ⁻¹' O
  let J₂ := J ∩ s ⁻¹' Ioo 0 S
  let J' := J₁ ∩ J₂
  have hJ₁ : IsOpen J₁ := hpc.isOpen_inter_preimage isOpen_Ioo hO
  have hJ₂ : IsOpen J₂ := hs.isOpen_inter_preimage hJ isOpen_Ioo
  have hJ' : IsOpen J' := hJ₁.inter hJ₂
  have htm : t ∈ J' := ⟨⟨⟨ht0,hT⟩,by simpa [hpg] using hz⟩,⟨ht,hst,hS⟩⟩
  have hsJ : J' ⊆ J := fun r hr => hr.2.1
  have hJT : J' ⊆ Ioo 0 T := fun r hr => hr.1.1
  have hm : MapsTo (fun r => gmap W r p) J' O := fun r hr => hr.1.2
  have hsm : MapsTo s J' (Ioo 0 S) := fun r hr => hr.2.2
  have he : ∀ r ∈ J', gmap V (s r) (φ p) = f r (gmap W r p) := fun r hr =>
    heq r (hsJ hr) p ⟨hpH,fun h => hpT.2 (fwdHull_mono.1 (hJT hr).2.le h)⟩ (hm hr)
  have h := actual_chart_pde hW hV hJ' hO hconv (fun r hr => hf r (hsJ hr))
    (hdf.mono (prod_mono hsJ subset_rfl)) hpT hqS hJT hsm hm he htm hdriver hclock hreal
  simpa only [hpg] using h

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chart_pde_of_live_point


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
