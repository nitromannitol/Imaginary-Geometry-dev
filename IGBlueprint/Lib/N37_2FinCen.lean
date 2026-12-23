import IGBlueprint.Lib.N26_1FinShift
import IGBlueprint.Lib.N27_3K1

/-!
# Node 37.2: the centred residual

`green_res`: if a field has a Green law with a mean which is a function of the observation, then the field minus this mean has the
centred Green law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem green_res {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    {F : Ω → X} {h M : Ω → Fld U} {A : Ω → Set ℂ} (hh : AEMeasurable h P) (hM : Recovers P F M)
    (hG : GreenGiven P (readSigma P F) h M A) : GreenGiven P (readSigma P F) (fun x => h x - M x) (fun _ => 0) A := by
  obtain ⟨hF, g, hg, hge⟩ := hM
  have hle : readSigma P F ≤ (inferInstance : MeasurableSpace Ω) := fun B hB => (N22_1Fin.mem_readSigma.1 hB).1
  have hc : Continuous cis := by unfold cis; fun_prop
  refine ⟨aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : Fld U) ∈ B
    · exact ⟨univ, @MeasurableSet.univ _ (readSigma P F), ae_of_all _ fun x => iff_of_true h0 trivial⟩
    · exact ⟨∅, @MeasurableSet.empty _ (readSigma P F), ae_of_all _ fun x => iff_of_false h0 (notMem_empty x)⟩
  have ha : Measurable fun k : Fld U => cis (-(k φ)) := hc.measurable.comp (measurable_distOn_apply φ).neg
  -- the factor from the mean is read from the observation
  have h1 : StronglyMeasurable[readSigma P F] fun x => cis (-(g (hF.mk F x) φ)) := by
    refine Measurable.stronglyMeasurable fun B hB => N22_1Fin.mem_readSigma.2 ?_
    have h2 : MeasurableSet ((fun y => cis (-(g y φ))) ⁻¹' B) := (ha.comp hg) hB
    refine ⟨hF.measurable_mk h2, _, h2, ?_⟩
    filter_upwards [hF.ae_eq_mk] with x hx
    rw [hx]; rfl
  have h3 : ∀ᵐ x ∂P, cis (-(g (hF.mk F x) φ)) = cis (-(M x φ)) := by
    filter_upwards [hF.ae_eq_mk, hge] with x h4 h5
    rw [← h4, h5]
  have hn : ∀ r : ℝ, ‖cis r‖ = 1 := fun r => by
    unfold cis; exact Complex.norm_exp_ofReal_mul_I r
  have hm : AEStronglyMeasurable (fun x => cis (h x φ)) P :=
    ((hc.measurable.comp (measurable_distOn_apply φ)).comp_aemeasurable hh).aestronglyMeasurable
  have hi : Integrable (fun x => cis (h x φ)) P := Integrable.of_bound hm 1 (ae_of_all _ fun x => (hn _).le)
  have hprod : Integrable ((fun x => cis (-(g (hF.mk F x) φ))) * fun x => cis (h x φ)) P :=
    Integrable.of_bound ((h1.mono hle).aestronglyMeasurable.mul hm) 1 (ae_of_all _ fun x => by
      show ‖cis _ * cis _‖ ≤ 1
      rw [norm_mul, hn, hn, one_mul])
  have h6 := condExp_bilin_of_stronglyMeasurable_left (μ := P) (.mul ℝ ℂ) h1 hprod hi
  have h7 : (fun x => cis ((h x - M x) φ)) =ᵐ[P] (fun x => cis (-(g (hF.mk F x) φ))) * fun x => cis (h x φ) := by
    filter_upwards [h3] with x hx
    show cis (h x φ - M x φ) = cis _ * cis _
    rw [hx]
    unfold cis
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  refine (condExp_congr_ae h7).trans (h6.trans ?_)
  filter_upwards [hG.2.2 φ, h3] with x h8 h9
  show cis _ * _ = charGaussian ((0 : Fld U) φ) _
  rw [h9, h8]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  simp
  ring

end IGBlueprint.Lib.N37_2Fin
