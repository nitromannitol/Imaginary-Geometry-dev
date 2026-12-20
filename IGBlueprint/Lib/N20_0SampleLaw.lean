import IGBlueprint.Lib.N20_0Sample

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS

/-- Equality of two continuous rays is determined by equality of their three
coordinates on the rational times. The continuity flags are part of the
frozen observation, making this fixed-point event measurable. -/
theorem measurableSet_plane_fixed {R : PlaneRay → PlaneRay} (hR : Measurable R)
    (hRc : ∀ a, (Continuous (R a).U ∧ Continuous (R a).η) ∧ Continuous (R a).X) :
    MeasurableSet {a | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X ∧ R a = a} := by
  let C := {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X}
  let D (t : ℚ) := {a : PlaneRay | (R a).U t = a.U t ∧ (R a).X t = a.X t ∧ (R a).η t = a.η t}
  have hC : MeasurableSet C := by
    have h₁ : Measurable (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp measurable_planeTuple
    have h₂ : Measurable (fun a : PlaneRay => decide (Continuous a.X)) :=
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp measurable_planeTuple
    have he : C = {a | decide (Continuous a.U ∧ Continuous a.η) = true} ∩ {a | decide (Continuous a.X) = true} := by
      ext a; simp [C]
    rw [he]
    exact (measurableSet_eq_fun h₁ measurable_const).inter (measurableSet_eq_fun h₂ measurable_const)
  have hD (t : ℚ) : MeasurableSet (D t) := by
    have hU := (measurable_pi_apply (t : ℝ)).comp measurable_planeU
    have hX := (measurable_pi_apply (t : ℝ)).comp measurable_planeX
    have hη := (measurable_pi_apply (t : ℝ)).comp measurable_planeη
    exact (measurableSet_eq_fun (hU.comp hR) hU).inter
      ((measurableSet_eq_fun (hX.comp hR) hX).inter (measurableSet_eq_fun (hη.comp hR) hη))
  have hE : {a | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X ∧ R a = a} = C ∩ ⋂ t, D t := by
    ext a
    constructor
    · rintro ⟨hc, hx, he⟩
      exact ⟨⟨hc,hx⟩, mem_iInter.2 fun t => by simp [D, he]⟩
    · rintro ⟨hc, hd⟩
      change (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X at hc
      have h1 : (R a).U = a.U := Continuous.ext_on Rat.denseRange_cast (hRc a).1.1 hc.1.1
        (fun _ ⟨t, ht⟩ => ht ▸ (mem_iInter.1 hd t).1)
      have h2 : (R a).X = a.X := Continuous.ext_on Rat.denseRange_cast (hRc a).2 hc.2
        (fun _ ⟨t, ht⟩ => ht ▸ (mem_iInter.1 hd t).2.1)
      have h3 : (R a).η = a.η := Continuous.ext_on Rat.denseRange_cast (hRc a).1.2 hc.1.2
        (fun _ ⟨t, ht⟩ => ht ▸ (mem_iInter.1 hd t).2.2)
      refine ⟨hc.1, hc.2, ?_⟩
      cases he' : R a
      cases ha' : a
      rw [he', ha'] at h1 h2 h3
      simp only [PlaneRay.mk.injEq] at *
      exact ⟨h1, h2, h3⟩
  rw [hE]
  exact hC.inter (MeasurableSet.iInter hD)

/-- The measurable continuous version of the stationary pullback is almost
surely invertible from its plane angle coordinates. Consequently every
pathwise almost sure property, including the frozen generation predicate,
passes to its image law without a separate Borel measurability assertion. -/
theorem exists_entranceRay_version {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {W : Measure CPath}
    [IsProbabilityMeasure W] (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW₀ : ∀ᵐ b ∂W, b.1 0 = 0) :
    let P := (W.prod W).prod circleAngleLaw
    ∃ R : EntranceSample → PlaneRay, Measurable R ∧
      (∀ p, (Continuous (R p).U ∧ Continuous (R p).η) ∧ Continuous (R p).X) ∧
      R =ᵐ[P] rawEntranceRay q ρ μ ∧
      (∀ᵐ p ∂P, readEntranceSample q ρ μ (R p) = p) ∧
      (∀ᵐ a ∂P.map R, a.generated ∧ Continuous a.X ∧ a.U 0 = fracTurn (a.U 0)) := by
  let P := (W.prod W).prod circleAngleLaw
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let raw := rawEntranceRay q ρ μ
  have hR := rawEntranceRay_ae_generated (μ := μ) hq hρ hB
  obtain ⟨R, hm, hRc, hEq⟩ := exists_measurable_plane_version (P := P)
    (rawEntranceRay_measurable_paths (q := q) (μ := μ) hρ).1
    (rawEntranceRay_measurable_paths (q := q) (μ := μ) hρ).2.1
    (rawEntranceRay_measurable_paths (q := q) (μ := μ) hρ).2.2
    (hR.mono fun _ h => ⟨continuous_of_generated h.1, h.2.1⟩)
  have hL := measurable_readEntranceSample q ρ μ
  have hLeft : ∀ᵐ p ∂P, readEntranceSample q ρ μ (R p) = p := by
    have hp : ∀ᵐ p ∂W.prod W, p.1.1 0 = 0 ∧ p.2.1 0 = 0 := by
      have hfst : MeasurePreserving (Prod.fst : CPath × CPath → CPath) (W.prod W) W := measurePreserving_fst
      have hsnd : MeasurePreserving (Prod.snd : CPath × CPath → CPath) (W.prod W) W := measurePreserving_snd
      filter_upwards [ae_of_ae_map hfst.measurable.aemeasurable (hfst.map_eq.symm ▸ hW₀),
        ae_of_ae_map hsnd.measurable.aemeasurable (hsnd.map_eq.symm ▸ hW₀)] with _ h1 h2
      exact ⟨h1, h2⟩
    have hfst : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) P (W.prod W) := measurePreserving_fst
    filter_upwards [ae_of_ae_map hfst.measurable.aemeasurable (hfst.map_eq.symm ▸ hp), hEq] with p hp he
    rw [← he]
    exact readEntranceSample_raw hq hρ p hp.1 hp.2
  refine ⟨R, hm, hRc, hEq.symm, hLeft, ?_⟩
  let E := {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X ∧ R (readEntranceSample q ρ μ a) = a}
  have hEm : MeasurableSet E := measurableSet_plane_fixed (hm.comp hL) (fun a => hRc _)
  apply RadTransfer.ae_map_of_leftInverse hm hL hEm (fun _ h => h.2.2) ?_ ?_
  · filter_upwards [hLeft] with p hp
    exact ⟨⟨(hRc p).1, (hRc p).2, by rw [hp]⟩, hp⟩
  · filter_upwards [hR, hEq] with p hp he
    rwa [← he]

end IGBlueprint.Lib.N20_0
