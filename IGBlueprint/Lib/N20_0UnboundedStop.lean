import IGBlueprint.Lib.N20_0EntranceLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal Function

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS RMk RadTransfer

/-- Patching the reciprocal conditional law on the countably many integer
clock strips removes any deterministic lower bound on a finite record stop. -/
theorem entranceRestart_measurable {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {W : Measure CPath} [IsProbabilityMeasure W] (hB : IsBrownianReal canonBM0 W)
    {R : EntranceSample → PlaneRay} (hR : Measurable R) (hc : ∀ p, R p ∈ planeCont)
    (he : R =ᵐ[((W.prod W).prod circleAngleLaw)] rawEntranceRay q ρ μ)
    (hg : ∀ᵐ p ∂((W.prod W).prod circleAngleLaw), (R p).generated)
    {τ : PlaneRay → ℝ} (hτ : Measurable τ)
    (hstop : RecordStop (((W.prod W).prod circleAngleLaw).map R) PlaneRay.past τ) :
    PlaneRestart q ρ μ (((W.prod W).prod circleAngleLaw).map R) τ := by
  let Q := (W.prod W).prod circleAngleLaw
  let P := Q.map R
  let F (a : PlaneRay) := a.record ρ (τ a)
  let G (a : PlaneRay) := a.inward (τ a)
  let K (z : PlaneRecord) := radial q (-μ) z.2.2
  have hCont : ∀ᵐ a ∂P, a ∈ planeCont :=
    (ae_map_iff hR.aemeasurable measurableSet_planeCont).2 (ae_of_all _ hc)
  have hF : AEMeasurable F P := aemeasurable_plane_record hCont hτ.aemeasurable ρ
  have hG : AEMeasurable G P := aemeasurable_plane_inward hCont hτ.aemeasurable
  have hL : ∀ᵐ z ∂P.map F, z ∈ legalPlaneRecord ρ := by
    rw [AEMeasurable.map_map_of_aemeasurable hF hR.aemeasurable]
    have hξ : Measurable (F ∘ R) := measurable_record_of_cont hR hc (hτ.comp hR) ρ
    exact (ae_map_iff hξ.aemeasurable (measurableSet_legalPlaneRecord ρ)).2
      (hg.mono fun p hp => record_legalPlaneRecord hp ρ (τ (R p)))
  let L (z : PlaneRecord) := W.map (fun b => planeSolver q ρ μ (z,b))
  have hΨ := measurable_planeSolver (μ := μ) hq hρ
  have hLm : Measurable L := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have heq : (fun z => L z A) = fun z => W (Prod.mk z ⁻¹' (planeSolver q ρ μ ⁻¹' A)) := by
      funext z
      exact Measure.map_apply (show Measurable (fun b => planeSolver q ρ μ (z,b)) from hΨ.comp measurable_prodMk_left) hA
    rw [heq]
    exact measurable_measure_prodMk_left (hΨ hA)
  have hLK : L =ᵐ[P.map F] K := hL.mono fun _ hz => planeSolver_kernel_eq hρ hB hz
  refine ⟨hF, hG, hLm.aemeasurable.congr hLK, ?_, ?_⟩
  · filter_upwards [hLK] with z hz
    change IsProbabilityMeasure (K z)
    rw [← hz]
    exact (Measure.isProbabilityMeasure_map_iff (hΨ.comp measurable_prodMk_left).aemeasurable).2 inferInstance
  · intro A C hA hC
    let A' (k : ℤ) : Set PlaneRecord := A ∩ {z | ⌊z.1⌋ = k}
    have hA' (k : ℤ) : MeasurableSet (A' k) :=
      hA.inter ((Int.measurable_floor.comp measurable_fst) (measurableSet_singleton k))
    let E (k : ℤ) := {a | F a ∈ A' k ∧ G a ∈ C}
    let D (k : ℤ) := F ⁻¹' A' k
    have hE (k : ℤ) : NullMeasurableSet (E k) P :=
      (hF.nullMeasurableSet_preimage (hA' k)).inter (hG.nullMeasurableSet_preimage hC)
    have hD (k : ℤ) : NullMeasurableSet (D k) P := hF.nullMeasurableSet_preimage (hA' k)
    have hdisD : Pairwise (Disjoint on D) := by
      intro i j hij
      apply Set.disjoint_left.2
      intro a ha hb
      have hi : ⌊(F a).1⌋ = i := ha.2
      have hj : ⌊(F a).1⌋ = j := hb.2
      exact hij (hi.symm.trans hj)
    have hdisE : Pairwise (AEDisjoint P on E) := fun i j hij =>
      ((hdisD hij).mono (fun _ h => h.1) (fun _ h => h.1)).aedisjoint
    have huE : {a | F a ∈ A ∧ G a ∈ C} = ⋃ k, E k := by
      ext a; simp only [mem_setOf_eq, mem_iUnion, E, A', mem_inter_iff]
      constructor
      · exact fun ha => ⟨⌊(F a).1⌋, ⟨ha.1, rfl⟩, ha.2⟩
      · rintro ⟨k, ⟨h, -⟩, h'⟩; exact ⟨h,h'⟩
    have huD : F ⁻¹' A = ⋃ k, D k := by
      ext a
      constructor
      · intro ha
        exact mem_iUnion.2 ⟨⌊(F a).1⌋, ⟨ha, rfl⟩⟩
      · intro ha
        obtain ⟨k, hk⟩ := mem_iUnion.1 ha
        exact hk.1
    rw [huE, huD, measure_iUnion₀ hdisE hE, lintegral_iUnion₀ hD (fun _ _ h => (hdisD h).aedisjoint)]
    congr 1
    funext k
    let τ' (a : PlaneRay) := max (τ a) (k - 1)
    have hτ' : Measurable τ' := hτ.max measurable_const
    have hstop' : RecordStop P PlaneRay.past τ' := by
      refine ⟨hτ'.aemeasurable, fun t => ?_⟩
      by_cases ht : (k : ℝ) - 1 ≤ t
      · obtain ⟨B, hB, hb⟩ := hstop.2 t
        exact ⟨B, hB, hb.mono fun a ha => by simpa [τ', max_le_iff, ht] using ha⟩
      · exact ⟨∅, @MeasurableSet.empty PlaneRay (observed fun a : PlaneRay => a.past t), ae_of_all _ fun a => by simp [τ', max_le_iff, ht]⟩
    have hstep := entranceRestart_boundedBelow hq hρ hB hR hc he hg hτ' hstop'
      ((k : ℝ) - 1) (fun _ => le_max_right _ _)
    let F' (a : PlaneRay) := a.record ρ (τ' a)
    let G' (a : PlaneRay) := a.inward (τ' a)
    have htime (a : PlaneRay) : ⌊τ' a⌋ = k → τ' a = τ a := by
      intro hk
      have hle := Int.floor_le (τ' a)
      rw [hk] at hle
      have h : τ' a = max (τ a) ((k : ℝ) - 1) := rfl
      rw [h, le_max_iff] at hle
      exact max_eq_left (by rcases hle with h | h <;> linarith)
    have htime' (a : PlaneRay) : ⌊τ a⌋ = k → τ' a = τ a := by
      intro hk
      have hle := Int.floor_le (τ a)
      rw [hk] at hle
      exact max_eq_left (by linarith)
    have hEq (a : PlaneRay) : F a ∈ A' k ↔ F' a ∈ A' k := by
      constructor
      · intro ha
        have hh : τ' a = τ a := htime' a ha.2
        simpa [F', F, hh] using ha
      · intro ha
        have hh : τ' a = τ a := htime a ha.2
        simpa [F', F, hh] using ha
    have hSet : E k = {a | F' a ∈ A' k ∧ G' a ∈ C} := by
      ext a
      constructor
      · rintro ⟨ha,hb⟩
        exact ⟨(hEq a).1 ha, by simpa [G', G, htime' a ha.2] using hb⟩
      · rintro ⟨ha,hb⟩
        exact ⟨(hEq a).2 ha, by simpa [G', G, htime a ha.2] using hb⟩
    have hDset : D k = F' ⁻¹' A' k := by ext a; exact hEq a
    have hr : P {a | F' a ∈ A' k ∧ G' a ∈ C} = ∫⁻ a in F' ⁻¹' A' k, K (F' a) C ∂P :=
      hstep.2.2.2.2 (A' k) C (hA' k) hC
    rw [hSet, hr, ← hDset]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem₀ (hD k)] with a ha
    have hh := htime' a ha.2
    simp [F', F, K, hh]

/-- The full frozen stopping assertion permits an almost everywhere measurable
finite clock. Choose its measurable version, transfer its record-stop property
and then return to the original almost surely equal clock. -/
theorem entranceRestart {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {W : Measure CPath} [IsProbabilityMeasure W] (hB : IsBrownianReal canonBM0 W)
    {R : EntranceSample → PlaneRay} (hR : Measurable R) (hc : ∀ p, R p ∈ planeCont)
    (he : R =ᵐ[((W.prod W).prod circleAngleLaw)] rawEntranceRay q ρ μ)
    (hg : ∀ᵐ p ∂((W.prod W).prod circleAngleLaw), (R p).generated)
    {τ : PlaneRay → ℝ}
    (hstop : RecordStop (((W.prod W).prod circleAngleLaw).map R) PlaneRay.past τ) :
    PlaneRestart q ρ μ (((W.prod W).prod circleAngleLaw).map R) τ := by
  let P := ((W.prod W).prod circleAngleLaw).map R
  let σ := hstop.1.mk τ
  have hm : Measurable σ := hstop.1.measurable_mk
  have heq : τ =ᵐ[P] σ := hstop.1.ae_eq_mk
  have hstop' : RecordStop P PlaneRay.past σ := by
    refine ⟨hm.aemeasurable, fun t => ?_⟩
    obtain ⟨S, hS, hSe⟩ := hstop.2 t
    refine ⟨S, hS, ?_⟩
    filter_upwards [heq, hSe] with a ha hs
    simpa only [mem_setOf_eq, ← ha] using hs
  have h := entranceRestart_measurable hq hρ hB hR hc he hg hm hstop'
  apply RMk.given_congr h
  · filter_upwards [heq] with a ha
    rw [ha]
  · filter_upwards [heq] with a ha
    rw [ha]

/-- The frozen stationary law is strong Markov in the observed physical
configuration on the original two-sided real clock. -/
theorem wpLaw_restart {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {τ : PlaneRay → ℝ} (hstop : RecordStop (wpLaw q ρ μ) PlaneRay.past τ) :
    PlaneRestart q ρ μ (wpLaw q ρ μ) τ := by
  obtain ⟨W, hWp, hB, hW₀⟩ := exists_wiener
  letI : IsProbabilityMeasure W := hWp
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let Q := (W.prod W).prod circleAngleLaw
  obtain ⟨R, hm, hc, he, -, hg⟩ := exists_entranceRay_version (μ := μ) hq hρ hB hW₀
  let P := Q.map R
  have hRg : ∀ᵐ p ∂Q, (R p).generated :=
    (ae_of_ae_map hm.aemeasurable hg).mono fun _ h => h.1
  have hL : PlaneLaw q ρ μ P := entranceRay_planeLaw hq hρ hB hW₀ hm hc he hg
  have hLaw : PlaneLaw q ρ μ (wpLaw q ρ μ) := Classical.epsilon_spec ⟨P, hL⟩
  have hEq : wpLaw q ρ μ = P := planeLaw_unique hq hρ hLaw hL
  rw [hEq] at hstop ⊢
  exact entranceRestart hq hρ hB hm hc he hRg hstop

end IGBlueprint.Lib.N20_0
