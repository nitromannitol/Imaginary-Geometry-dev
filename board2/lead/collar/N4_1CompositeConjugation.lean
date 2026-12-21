import IGBlueprint.Lib.N4_1PassiveConjugation
import InteractingSLE.Foundations.Loewner.ConformalImageSmallHull

/-! The two actual Loewner evolutions are conjugate by the complete
passive-target and moving map-out chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem actual_composite_conjugation {W V U : ℝ → ℝ} (hV : Continuous V)
    {a : ℝ} {vk : ℝ≥0 → ℝ} {T S : ℝ≥0} (hTS : T < S) (hP : PullData (fun t => W t) vk a (S : ℝ≥0∞))
    (hVeq : ∀ r ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), V r = newDrv a (fun t => W t) vk r.toNNReal)
    (hhullT : fwdHull V (clk (rate a (fun t => W t) vk) T) = Sec7.targetChange a '' fwdHull W T)
    {K : Set ℂ} {φ : ℂ → ℂ} {s : ℝ → ℝ}
    (heq : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), ∀ z ∈ H \ (K ∪ fwdHull V t),
      gmap U (s t) (φ z) = mapOut (obstacle V K t) (gmap V t z))
    {t : ℝ≥0} (ht : t ≤ T) :
    let C := clk (rate a (fun t => W t) vk) t
    let F := reflectMapOut (mapOut (obstacle V K C)) ∘ mobC a (fun t => W t) vk t
    ∀ z ∈ H \ fwdHull W t, Sec7.targetChange a z ∉ K →
      gmap U (s C) (φ (Sec7.targetChange a z)) = F (gmap W t z) := by
  intro C F z hz hzK
  have hR := (hP.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 hTS)).isRate hP.pos
  have htI : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.coe_nonneg,by exact_mod_cast ht⟩
  have hCI : C ∈ Icc 0 (clk (rate a (fun t => W t) vk) T) :=
    ⟨hR.clk_nonneg htI,(hR.clk_le_clk htI ⟨T.coe_nonneg,le_rfl⟩).2 htI.2⟩
  obtain ⟨hhull,-,hconj⟩ := actual_passive_conjugation hTS hP hVeq hhullT ht
  have hzH := Sec7.targetChange_mem_H hP.pos hz.1
  have hzlive : Sec7.targetChange a z ∈ H \ fwdHull V C := by
    refine ⟨hzH,?_⟩
    change Sec7.targetChange a z ∉ fwdHull V (clk (rate a (fun t => W t) vk) t)
    rw [hhull]
    rintro ⟨p,hp,he⟩
    exact hz.2 ((Sec7.bijOn_targetChange_H hP.pos).injOn (fwdHull_mono.2 t hp) hz.1 he ▸ hp)
  have hmapH : gmap V C (Sec7.targetChange a z) ∈ H := by
    change 0 < (fwdMap V C (Sec7.targetChange a z) + (V C : ℂ)).im
    rw [add_im,ofReal_im,add_zero]
    exact FwdHolo.mapsTo_fwdMap hV hCI.1 hzlive
  have he := heq C hCI _ ⟨hzH,fun h => h.elim hzK hzlive.2⟩
  rw [← reflectMapOut_of_pos (mapOut (obstacle V K C)) hmapH,hconj z hz] at he
  exact he

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_composite_conjugation
