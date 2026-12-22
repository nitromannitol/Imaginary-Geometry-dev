import IGBlueprint.Lib.N27_1_RegularPairs
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N27_1RayFacts
import IGBlueprint.Lib.N27_3JointDefs

/-!
The two receiver rays of an ordinary family are almost surely regular (two-label form of the
ray support of node 27.1).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
  IGBlueprint.Lib.N27_1.Q025.Items.Versions

theorem raySupport {Ω : Type} [MeasurableSpace Ω] {b : Background} {k : ℝ} {P : Measure Ω}
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}
    (hf : OrdinaryFamily b k P z θ h γ) (i : Fin 2) :
    Exhausts (around b.U (z i)) (exhauster (around b.U (z i))) ∧
    ∀ᵐ v ∂P.map (fun x => γ x i), goodRay (exhauster (around b.U (z i))) v := by
  have hE := (N25_1.ordinaryFamily_ray_regularity hf N25_1.n22_1_hyp).2.2 i
  obtain ⟨hk, hfits, _, _, hSam, _⟩ := hf
  refine ⟨hE, ?_⟩
  set p : Seed := .flow k 0 0 with hpd
  have hp : p.good := ⟨hk.1, by
    simp [p, Seed.flow]
    linarith [hk.2]⟩
  have hq : p.q < 4 := by
    change k < 4
    exact hk.2
  by_cases htop : b.U = ⊤
  · have hS := hSam i
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨_, hγm, e, heLaw, hseq⟩ := hS
    have hfst : HasLawOn P e p.rayLaw := by
      refine ⟨heLaw.1.fst, ?_⟩
      have h := congrArg (fun m => m.map Prod.fst) heLaw.2
      rw [N24_5.map_fst_entrance hp,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable heLaw.1] at h
      exact h
    have har : around b.U (z i) = ⊤ := by simp [around, htop]
    rw [har] at hE ⊢
    have : IsProbabilityMeasure p.rayLaw := (N24_5.planeLaw_rayLaw hp).1
    have hsrc : ∀ᵐ a ∂p.rayLaw, a ∈ N20_0.planeCont ∧ N29_1.LogProps a ∧ Continuous a.tipLog := by
      filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, N29_1.ae_logProps hp hq,
        N29_1.ae_continuous_tipLog hp hq] with a ha hl htl
      have hU : Continuous a.U := continuous_iff_continuousAt.2 fun t =>
        (ha.1 (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
      exact ⟨⟨⟨hU, hl.cont⟩, ha.2.1⟩, hl, htl⟩
    have hj : ∀ j : ℤ, ∀ᵐ v ∂p.rayLaw.map (turnedRay j), goodRay (exhauster ⊤) v := by
      intro j
      have : Nonempty N21_2.PlaneCode := by
        have : Nonempty PlaneRay := ⟨default⟩
        exact ⟨N21_2.encodePlane default⟩
      refine ae_map_ray_of_coded N21_2.measurable_encodePlane N21_2.measurable_decodePlane
        (hsrc.mono fun a ha => N21_2.decodePlane_encode ha.1) (measurable_turnedRay j) ?_ ?_
      · filter_upwards [hsrc] with a ha m
        show (N20_0.planeContinuous (a.addIndex j)).exitRay _ ∈ N20_0.planeCont
        rw [N25_1.planeContinuous_eq_of_cont (turned_cont ha.1 j)]
        exact N25_1.absolute_mem_planeCont (turned_cont ha.1 j) _
      · filter_upwards [hsrc] with a ha
        exact turned_good ha.1 ha.2.1 ha.2.2 hE j
    set N : ℤ → Set Ray := fun j =>
      toMeasurable (p.rayLaw.map (turnedRay j)) {v | ¬ goodRay (exhauster ⊤) v} with hN
    have hNm : MeasurableSet (⋂ j, N j) :=
      MeasurableSet.iInter fun j => measurableSet_toMeasurable _ _
    have hN0 : ∀ j, p.rayLaw.map (turnedRay j) (N j) = 0 := fun j => by
      rw [hN]; dsimp only
      rw [measure_toMeasurable]; exact ae_iff.1 (hj j)
    have hnot : ∀ᵐ x ∂P, γ x i ∉ ⋂ j, N j := by
      have h1 : ∀ᵐ x ∂P, ∀ j, turnedRay j (e x) ∉ N j := by
        refine ae_all_iff.2 fun j => ?_
        have h2 : ∀ᵐ a ∂p.rayLaw, turnedRay j a ∉ N j :=
          ae_of_ae_map (measurable_turnedRay j).aemeasurable
            (measure_eq_zero_iff_ae_notMem.1 (hN0 j))
        exact ae_of_ae_map (p := fun a => turnedRay j a ∉ N j) hfst.1 (hfst.2.symm ▸ h2)
      have h3 : ∀ᵐ x ∂P, e x ∈ N20_0.planeCont :=
        ae_of_ae_map (p := fun a : PlaneRay => a ∈ N20_0.planeCont) hfst.1
          (hfst.2.symm ▸ hsrc.mono fun a ha => ha.1)
      filter_upwards [h1, h3, hseq] with x hx hc hs hmem
      obtain ⟨j, _, hγx⟩ := hs
      change γ x i = _ at hγx
      have he : γ x i = turnedRay j (e x) := by
        rw [hγx]
        funext n
        show ((e x).addIndex j).exitRay (exhauster ⊤ n)
          = (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ n)
        rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
      exact hx j (he ▸ mem_iInter.1 hmem j)
    have h0 : P.map (fun x => γ x i) (⋂ j, N j) = 0 := by
      rw [Measure.map_apply_of_aemeasurable hγm hNm]
      exact measure_eq_zero_iff_ae_notMem.2 hnot
    refine ae_iff.2 (measure_mono_null ?_ h0)
    exact fun v hv' => mem_iInter.2 fun j => subset_toMeasurable _ _ hv'
  · have hS := hSam i
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨hzU, _, hLaw⟩ := hS
    have hprop : properData (around b.U (z i)) (fun w => b.m (w + z i) + θ i * p.σ) :=
      N25_1.properData_around hfits.1 hfits.2.1 htop hzU (θ i * p.σ)
    have h := proper_goodRay hp hq hprop hE
    have he : P.map (fun x => γ x i)
        = (maximal p (around b.U (z i)) (fun w => b.m (w + z i) + θ i * p.σ)).map
          Prod.fst := by
      rw [← hLaw.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hLaw.1]
      rfl
    rw [he]
    exact h

theorem ae_regular_rays {Ω : Type} [MeasurableSpace Ω] {b : Background} {k : ℝ} {P : Measure Ω}
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}
    (hf : OrdinaryFamily b k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ i, Transfer.regular b.U (z i) (γ x i) := by
  refine ae_all_iff.2 fun i => ?_
  have hS : AEMeasurable (fun x => γ x i) P := (hf.2.2.2.2.1 i).2.1
  obtain ⟨hE, hg⟩ := raySupport hf i
  exact (ae_of_ae_map hS hg).mono fun x hx => regular_of_goodRay hE hx

end IGBlueprint.Lib.N27_3
