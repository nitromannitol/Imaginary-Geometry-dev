import IGBlueprint.Lib.N24_4EntranceRay

/-! Mixing on products of ray events and resonant field characters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N21_3 N24_5

theorem test_mix {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} (hJ : IsEntrance p J)
    {d : ℝ} (hd : 0 < d) (hT : MeasurePreserving (rescale p d) J J)
    {A B : Set (PlanePair p)} (hA : MeasurableSet[readSigma J Prod.fst] A)
    (hB : MeasurableSet[readSigma J Prod.fst] B)
    {φ ψ : PlaneTest} (hφ : resonant p.r φ) (hψ : resonant p.r ψ) :
    factors J (rescale p d) (A.indicator fun x => x.2.character φ)
      (B.indicator fun x => x.2.character ψ) := by
  haveI := hJ.2.1.1
  obtain ⟨hg,h0,ht⟩ := entrance_regular hp hJ
  have hm := readSigma_le J (@Prod.fst PlaneRay (WPField p.r))
  have hb (u : PlaneTest) (hu : resonant p.r u) (S : Set (PlanePair p)) :
      ∀ᵐ x ∂J, ‖S.indicator (recordChar J u) x‖ ≤ 1 :=
    (record_bound hJ.2.1 ht hu).mono fun x hx => (norm_indicator_le_norm_self _ _).trans hx
  have hmix := bounded_mix hm hT (entrance_ray_mix hp hJ hd hT)
    ((record_meas hg h0 φ).indicator hA) ((record_meas hg h0 ψ).indicator hB)
    (hb φ hφ A) (hb ψ hψ B)
  have hTm := read_change hT Prod.fst Prod.fst _ (measurable_viewedAt d)
    (.of_forall fun _ => rfl)
  have hdiff := compare_integrals hp hJ.2.1 ht hg h0 hd hT hφ hψ
    (C := fun n => A ∩ (rescale p d)^[n] ⁻¹' B) (fun n => hA.inter ((hTm.iterate n) hB))
  have ha := hm _ hA
  have hb' := hm _ hB
  simp only [factors,indicator_integral J _ ha hb' hT.measurable, integral_indicator ha,
    integral_indicator hb',record_integral hp hg h0 hφ hA,
    record_integral hp hg h0 hψ hB] at hmix ⊢
  simpa only [sub_add_cancel,zero_add] using hdiff.add hmix

end IGBlueprint.Lib.N24_4
