import IGBlueprint.Lib.N4_1ActualLocalChart
import IGBlueprint.Lib.N4_1CompositePointClearance
import IGBlueprint.Lib.N4_1MovingChart

/-! At a moving force contact the regularized correction is
continuous in any protected local reflected rectangle. The
rectangles may vary with the time and with the force. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem correction_cont_of_local_rectangles {I : Set ℝ} {f : ℝ → ℂ → ℂ} {w v : ℝ → ℝ}
    (hw : ContinuousOn w I) (hv : ContinuousOn v I)
    (hlocal : ∀ t∈I, ∃ J O, J⊆I ∧ J∈𝓝[I] t ∧ IsOpen O ∧ Convex ℝ O ∧
      (∀ u∈J, (w u:ℂ)∈O ∧ (v u:ℂ)∈O) ∧
      (∀ u∈J, DifferentiableOn ℂ (f u) O ∧ InjOn (f u) O ∧ deriv (f u) (w u)≠0) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (J ×ˢ O)) :
    ContinuousOn (fun t => driverCorrection (f t) (w t) (v t)) I := by
  intro t ht
  obtain ⟨J,O,hJI,hJ,hO,hconv,hmem,hhol,h₁,h₂⟩ := hlocal t ht
  have hc : ContinuousOn (fun u => driverCorrection (f u) (w u) (v u)) J := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_correction (X := J) (f := fun u => f u)
      (w := fun u => (w u:ℂ)) (v := fun u => (v u:ℂ)) hO hconv
      (Complex.continuous_ofReal.comp (hw.mono hJI).domRestrict)
      (Complex.continuous_ofReal.comp (hv.mono hJI).domRestrict)
      (fun u => (hmem u u.2).1) (fun u => (hmem u u.2).2)
      (fun u => (hhol u u.2).1) (fun u => (hhol u u.2).2.1)
      (fun u => (hhol u u.2).2.2)
      (continuousOn_chart_restrict (g := fun t => deriv (f t)) h₁ subset_rfl)
      (continuousOn_chart_restrict (g := fun t => deriv (deriv (f t))) h₂ subset_rfl)
  exact (hc t (mem_of_mem_nhdsWithin ht hJ)).mono_of_mem_nhdsWithin hJ

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.correction_cont_of_local_rectangles

/-! The actual local cap geometry controls the regularized
drift and the transformed value of every retained force mark. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal ComplexConjugate
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 700000 in
theorem actual_local_contact_data {W V U : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V) (hV0 : V 0=0) (hU : Continuous U)
    {a l r : ℝ} (hlr : l<r) (hra : r<a) {vk : ℝ≥0 → ℝ} {T S : ℝ≥0} (hTS : T<S)
    (hP : PullData (fun t => W t) vk a (S : ℝ≥0∞))
    (hVeq : ∀ s ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), V s=newDrv a (fun t => W t) vk s.toNNReal)
    (hhullT : fwdHull V (clk (rate a (fun t => W t) vk) T)=Sec7.targetChange a '' fwdHull W T)
    {uL uR uA vL vR : ℝ → ℂ}
    (huL : IsForwardSol W (l : ℂ) T uL) (huR : IsForwardSol W (r : ℂ) T uR) (huA : IsForwardSol W (a : ℂ) T uA)
    (hvL : IsForwardSol V (Sec7.targetChangeReal a l : ℂ) (clk (rate a (fun t => W t) vk) T) vL)
    (hvR : IsForwardSol V (Sec7.targetChangeReal a r : ℂ) (clk (rate a (fun t => W t) vk) T) vR)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint (closure K) (closure (fwdHull V (clk (rate a (fun t => W t) vk) T))))
    {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 (clk (rate a (fun t => W t) vk) T)))
    (hspos : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), 0 ≤ s u)
    (hhull : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), fwdHull U (s u)=φ '' fwdHull V u)
    (heq : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), ∀ z ∈ H \ (K ∪ fwdHull V u),
      gmap U (s u) (φ z)=mapOut (obstacle V K u) (gmap V u z))
    {δ : ℝ} (hδ : 0<δ)
    (hclear : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T),
      ∀ y ∈ Icc (fwdMap V u (Sec7.targetChangeReal a l)).re (fwdMap V u (Sec7.targetChangeReal a r)).re,
      ∀ z ∈ closure (fwdMap V u '' K), δ≤‖z-(y : ℂ)‖)
    (hw : ∀ t ∈ Icc 0 (T:ℝ), W t∈Icc (gmap W t l).re (gmap W t r).re)
    {X : ℝ → ℝ} (hXc : Continuous X)
    (hX : ∀ t ∈ Icc 0 (T:ℝ), X t∈Icc (gmap W t l).re (gmap W t r).re)
    (hXpole : ∀ t∈Icc 0 (T:ℝ), X t≠vk t.toNNReal)
    (hE : ∀ t∈Icc 0 (clk (rate a (fun t => W t) vk) T), IsHPHull (obstacle V K t)) :
    let C := clk (rate a (fun t => W t) vk)
    let F := fun t => reflectMapOut (mapOut (obstacle V K (C t))) ∘ mobC a (fun t => W t) vk t
    (∀ t∈Icc 0 (T:ℝ), deriv (F t) (W t)≠0) →
    ContinuousOn (fun t => driverCorrection (F t) (W t) (X t)) (Icc 0 (T:ℝ)) ∧
      (∀ t∈Icc 0 (T:ℝ), W t≠X t → F t (W t)≠F t (X t)) ∧
      (∀ t∈Icc 0 (T:ℝ), (F t (X t)).im=0) ∧
      ContinuousOn (fun t => (F t (X t)).re) (Icc 0 (T:ℝ)) := by
  intro C F ha
  let I := Icc (0:ℝ) T
  have hRate := (hP.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 hTS)).isRate hP.pos
  have hC : MapsTo C I (Icc 0 (C T)) := fun t ht =>
    ⟨hRate.clk_nonneg ht,(hRate.clk_le_clk ht ⟨T.coe_nonneg,le_rfl⟩).2 ht.2⟩
  have hlocal (t : ℝ) (ht : t∈I) :
      ∃ J O, J⊆I ∧ J∈𝓝[I] t ∧ IsOpen O ∧ Convex ℝ O ∧
      (∀ u∈J, (W u:ℂ)∈O ∧ (X u:ℂ)∈O) ∧
      (∀ u∈J, DifferentiableOn ℂ (F u) O ∧ InjOn (F u) O ∧ deriv (F u) (W u)≠0) ∧
      ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (F p.1)) p.2) (J ×ˢ O) ∧
      (∀ u∈J, ∀ z∈O, mobC a (fun t => W t) vk u z∉obstacle V K (C u)) := by
    have htT : t.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 ht.2
    obtain ⟨ε,hε,η,hη,hO,hconv,hint,hhol,hFc,hFd,hFdd,hcl⟩ :=
      actual_local_composite_chart hW hV hV0 hU hlr hra hTS hP hVeq hhullT huL huR huA hvL hvR
        hK hφ hd hs hspos hhull heq hδ hclear htT
    simp only [Real.coe_toNNReal _ ht.1] at hO hconv hint hhol hFc hFd hFdd hcl
    let O := thickening η (Complex.ofReal '' Icc (gmap W t l).re (gmap W t r).re)
    let J := I ∩ ball t ε ∩ {u | (W u:ℂ)∈O} ∩ {u | (X u:ℂ)∈O}
    have hwMem : (W t:ℂ)∈O := hint ⟨W t,hw _ ht,rfl⟩
    have hxMem : (X t:ℂ)∈O := hint ⟨X t,hX _ ht,rfl⟩
    have hJ : J∈𝓝[I] t := inter_mem (inter_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)))
      (mem_nhdsWithin_of_mem_nhds ((Complex.continuous_ofReal.comp hW).continuousAt.preimage_mem_nhds (hO.mem_nhds hwMem))))
      (mem_nhdsWithin_of_mem_nhds ((Complex.continuous_ofReal.comp hXc).continuousAt.preimage_mem_nhds (hO.mem_nhds hxMem)))
    have hJI : J⊆I := fun u hu => hu.1.1.1
    have hJA : J⊆I∩closedBall t ε := fun u hu => ⟨hJI hu,ball_subset_closedBall hu.1.1.2⟩
    exact ⟨J,O,hJI,hJ,hO,hconv,fun u hu => ⟨hu.1.2,hu.2⟩,
      fun u hu => ⟨(hhol u (hJA hu)).1,(hhol u (hJA hu)).2,ha u (hJI hu)⟩,
      hFc.mono (prod_mono hJA subset_rfl),hFd.mono (prod_mono hJA subset_rfl),
      hFdd.mono (prod_mono hJA subset_rfl),fun u hu => hcl u (hJA hu)⟩
  refine ⟨correction_cont_of_local_rectangles hW.continuousOn hXc.continuousOn (fun t ht => ?_),?_,?_,?_⟩
  · obtain ⟨J,O,hJI,hJ,hO,hconv,hmem,hhol,_,hFd,hFdd,_⟩ := hlocal t ht
    exact ⟨J,O,hJI,hJ,hO,hconv,hmem,hhol,hFd,hFdd⟩
  · intro t ht hn e
    obtain ⟨J,O,hJI,hJ,hO,hconv,hmem,hhol,hFc,hFd,hFdd,hcl⟩ := hlocal t ht
    have htJ := mem_of_mem_nhdsWithin ht hJ
    exact hn (Complex.ofReal_injective ((hhol t htJ).2.1 (hmem t htJ).1 (hmem t htJ).2 e))
  · intro t ht
    obtain ⟨J,O,hJI,hJ,hO,hconv,hmem,hhol,hFc,hFd,hFdd,hcl⟩ := hlocal t ht
    have htJ := mem_of_mem_nhdsWithin ht hJ
    exact composite_real_point hP.pos (hE _ (hC ht)) hO (hcl t htJ) (hmem t htJ).2 (hXpole t ht)
  · intro t ht
    obtain ⟨J,O,hJI,hJ,hO,hconv,hmem,hhol,hFc,hFd,hFdd,hcl⟩ := hlocal t ht
    have hh := Complex.continuous_re.comp_continuousOn
      (hFc.comp (continuousOn_id.prodMk (Complex.continuous_ofReal.comp_continuousOn hXc.continuousOn))
        (fun u hu => ⟨hu,(hmem u hu).2⟩))
    exact (hh t (mem_of_mem_nhdsWithin ht hJ)).mono_of_mem_nhdsWithin hJ

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_local_contact_data
