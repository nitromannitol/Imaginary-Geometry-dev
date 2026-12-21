import IGBlueprint.Lib.N4_1CompositeConjugation
import QuantumZipper.Proofs.RS.GenerationBasic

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
