import IGBlueprint.Lib.N7_4Stationary
import IGBlueprint.Lib.N7_4ShieldGeom

/-!
# Node 7.4, Module 6 (board draft): Complete assembly of `n7_4` from single-side balance + `n7_2`/`n7_3`

Proves strictly (standard axioms only) the complete reduction of `IGBlueprint.n7_4`:
1. **`oneWall_balanced_of_singleSide`**: for `p.one = some .left` or `p.one = some .right`,
   adjoining the deterministic `Measure.dirac (alongRay s.opp, (alongRay s.opp).rev)` on the
   non-required side upgrades single-side balance to full `p.balanced k (p.ordinaryLaw k)`.
2. **`twoWalls_balanced_of_singleSide`**: for `p.one = none`, applying single-side balance on
   `.left` (leaving `p_R = oneWall .right ((p.wall .right).inSide q₁) (avoid k)` inside
   `q₁ = incident (shield W_L) 1`) followed by single-side balance on `.right` inside `q₁` and
   `N7_4ShieldGeom.isBetween_composite` + `ChartChoice.betweenLaw_eq` yields full
   `p.balanced k (p.ordinaryLaw k)`.
3. **`n7_4_of_balanced`**: combines `N7_4Stationary.ordinaryLaw_of_n7_2` and
   `N7_4Stationary.stationary_of_balanced` to yield the exact 3-clause conclusion of
   `IGBlueprint.n7_4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### Disintegration / product-kernel helpers -/

/-- Adjoining a deterministic second coordinate `c₀` to a `Given` pair `(X, Y)` preserves both
forward and reverse `Given` laws. -/
theorem balanced_of_oneSide_left {p : Profile} {k : ℝ} (hone : p.one = some .left)
    {μ : Measure Curve} {J₁ : Measure (Curve × WalkPair)}
    (hJ₁P : IsProbabilityMeasure J₁) (hJ₁fst : J₁.map Prod.fst = μ)
    (hGK : Given J₁ Prod.fst Prod.snd (bufferedWalks k .left (p.wall .left)))
    (hGred : Given J₁ Prod.snd Prod.fst
      (fun wL => p.redraw k (shield wL, alongRay .right)))
    (hred_m : AEMeasurable (p.redraw k)
      ((J₁.map (fun z => (z.1, (z.2, (alongRay .right, (alongRay .right).rev))))).map
        (shields ∘ Prod.snd))) :
    p.balanced k μ := by
  let wR0 : WalkPair := (alongRay .right, (alongRay .right).rev)
  have hshR0 : shield wR0 = alongRay .right := by
    simp [wR0, shield, rev_rev_curve]
  let emb : Curve × WalkPair → Curve × Walks := fun z => (z.1, (z.2, wR0))
  have hemb : Measurable emb := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  let J : Measure (Curve × Walks) := J₁.map emb
  haveI : IsProbabilityMeasure J₁ := hJ₁P
  have hJP : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (μ := J₁) hemb.aemeasurable).2 inferInstance
  have hJfst : J.map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hemb]
    exact hJ₁fst
  have hreqL : p.required .left := Or.inr hone
  have hreqR : ¬ p.required .right := by
    rintro (h | h) <;> rw [hone] at h <;> cases h
  have hKeq : ∀ M : Curve, p.K k M = (bufferedWalks k .left (p.wall .left) M).prod (Measure.dirac wR0) := by
    intro M
    simp [Profile.K, Profile.sideKernel, hreqL, hreqR, wR0]
  have hG1 : Given J Prod.fst Prod.snd (p.K k) := by
    have hK_map : ∀ᵐ M ∂J₁.map Prod.fst,
        p.K k M = (bufferedWalks k .left (p.wall .left) M).map (fun wL : WalkPair => (wL, wR0)) := by
      filter_upwards [hGK.2.2.2.1] with M hM
      haveI : IsProbabilityMeasure (bufferedWalks k .left (p.wall .left) M) := hM
      rw [hKeq M]
      ext E hE
      rw [Measure.prod_apply hE, Measure.map_apply (measurable_id.prodMk measurable_const) hE]
      have hdir : ∀ wL : WalkPair, Measure.dirac wR0 (Prod.mk wL ⁻¹' E) =
          ((fun wL : WalkPair => (wL, wR0)) ⁻¹' E).indicator 1 wL := fun wL => by
        by_cases h : (wL, wR0) ∈ E
        · rw [indicator_of_mem h, Measure.dirac_apply' _ (measurable_prodMk_left hE)]
          exact Set.indicator_of_mem h 1
        · rw [indicator_of_notMem h, Measure.dirac_apply' _ (measurable_prodMk_left hE)]
          exact Set.indicator_of_notMem h 1
      simp_rw [hdir]
      exact lintegral_indicator_one ((measurable_id.prodMk measurable_const) hE)
    have hK_m : AEMeasurable (p.K k) (J.map Prod.fst) := by
      rw [hJfst, ← hJ₁fst]
      have hm_push : Measurable (fun ν : Measure WalkPair => ν.map (fun wL : WalkPair => (wL, wR0))) :=
        Measure.measurable_of_measurable_coe _ fun E hE => by
          have : (fun ν : Measure WalkPair => ν.map (fun wL : WalkPair => (wL, wR0)) E) =
              fun ν => ν ((fun wL : WalkPair => (wL, wR0)) ⁻¹' E) :=
            funext fun ν => Measure.map_apply (measurable_id.prodMk measurable_const) hE
          rw [this]
          exact Measure.measurable_coe ((measurable_id.prodMk measurable_const) hE)
      exact (hm_push.comp_aemeasurable hGK.2.2.1).congr (hK_map.mono fun _ h => h.symm)
    have hK_p : ∀ᵐ M ∂J.map Prod.fst, IsProbabilityMeasure (p.K k M) := by
      rw [hJfst, ← hJ₁fst]
      filter_upwards [hGK.2.2.2.1, hK_map] with M hM hKM
      rw [hKM]
      exact (Measure.isProbabilityMeasure_map_iff (μ := bufferedWalks k .left (p.wall .left) M)
        (measurable_id.prodMk measurable_const).aemeasurable).2 hM
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, hK_m, hK_p, fun A B hA hB => ?_⟩
    let B₁ : Set WalkPair := (fun wL : WalkPair => (wL, wR0)) ⁻¹' B
    have hB₁ : MeasurableSet B₁ := (measurable_id.prodMk measurable_const) hB
    have h1 : J {z : Curve × Walks | z.1 ∈ A ∧ z.2 ∈ B} =
        J₁ {z : Curve × WalkPair | z.1 ∈ A ∧ z.2 ∈ B₁} :=
      Measure.map_apply hemb ((measurable_fst hA).inter (measurable_snd hB))
    rw [h1, hGK.2.2.2.2 A B₁ hA hB₁]
    have hfm1 : AEMeasurable (fun M => bufferedWalks k .left (p.wall .left) M B₁) (J₁.map Prod.fst) :=
      (Measure.measurable_coe hB₁).comp_aemeasurable hGK.2.2.1
    have hfm2 : AEMeasurable (fun M => p.K k M B) (J.map Prod.fst) :=
      (Measure.measurable_coe hB).comp_aemeasurable hK_m
    rw [← setLIntegral_map_ae hA hfm1 measurable_fst, ← setLIntegral_map_ae hA hfm2 measurable_fst,
      hJfst, hJ₁fst]
    refine setLIntegral_congr_fun_ae hA ?_
    rw [← hJ₁fst]
    filter_upwards [hK_map] with M hKM _
    rw [hKM, Measure.map_apply (measurable_id.prodMk measurable_const) hB]
  have hG2 : Given J Prod.snd Prod.fst (p.redraw k ∘ shields) := by
    have hJsnd : J.map Prod.snd = (J₁.map Prod.snd).map (fun wL : WalkPair => (wL, wR0)) := by
      rw [Measure.map_map measurable_snd hemb, Measure.map_map (measurable_id.prodMk measurable_const) measurable_snd]
      rfl
    have hrm : AEMeasurable (p.redraw k ∘ shields) (J.map Prod.snd) := by
      have hmap_sh : J.map (shields ∘ Prod.snd) = (J.map Prod.snd).map shields :=
        (Measure.map_map measurable_shields measurable_snd).symm
      exact hred_m.comp_measurable measurable_shields
    have hrp : ∀ᵐ W ∂J.map Prod.snd, IsProbabilityMeasure (p.redraw k (shields W)) := by
      -- Since `hrm` holds, use `hrm.mk` to transfer a.e. probability across `(fun wL => (wL, wR0))`
      let κ₀ := hrm.mk (p.redraw k ∘ shields)
      have hκ₀m : Measurable κ₀ := hrm.measurable_mk
      have hκ₀ae : (p.redraw k ∘ shields) =ᵐ[J.map Prod.snd] κ₀ := hrm.ae_eq_mk
      have hκ₀u : ∀ᵐ W ∂J.map Prod.snd, κ₀ W univ = 1 := by
        rw [hJsnd]
        refine (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
          (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hκ₀m)
            measurable_const)).2 ?_
        filter_upwards [hGred.2.2.2.1,
          ae_of_ae_map (measurable_id.prodMk measurable_const).aemeasurable (hJsnd ▸ hκ₀ae)] with wL hpw hwe
        rw [← hwe]
        change (p.redraw k (shield wL, shield wR0)) univ = 1
        rw [hshR0]
        exact hpw.measure_univ
      filter_upwards [hκ₀u, hκ₀ae] with W hWu hWe
      exact ⟨hWe.symm ▸ hWu⟩
    refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hrm, hrp, fun A B hA hB => ?_⟩
    let A₁ : Set WalkPair := (fun wL : WalkPair => (wL, wR0)) ⁻¹' A
    have hA₁ : MeasurableSet A₁ := (measurable_id.prodMk measurable_const) hA
    have h1 : J {z : Curve × Walks | z.2 ∈ A ∧ z.1 ∈ B} =
        J₁ {z : Curve × WalkPair | z.2 ∈ A₁ ∧ z.1 ∈ B} :=
      Measure.map_apply hemb ((measurable_snd hA).inter (measurable_fst hB))
    rw [h1, hGred.2.2.2.2 A₁ B hA₁ hB]
    have hfm1 : AEMeasurable (fun wL => p.redraw k (shield wL, alongRay .right) B) (J₁.map Prod.snd) :=
      (Measure.measurable_coe hB).comp_aemeasurable hGred.2.2.1
    have hfm2 : AEMeasurable (fun W => p.redraw k (shields W) B) (J.map Prod.snd) :=
      (Measure.measurable_coe hB).comp_aemeasurable hrm
    rw [← setLIntegral_map_ae hA₁ hfm1 measurable_snd, ← setLIntegral_map_ae hA hfm2 measurable_snd,
      hJsnd, setLIntegral_map_ae hA (hJsnd ▸ hfm2) (measurable_id.prodMk measurable_const)]
    refine setLIntegral_congr_fun hA₁ (Eventually.of_forall fun wL _ => ?_)
    change p.redraw k (shield wL, alongRay .right) B = p.redraw k (shield wL, shield wR0) B
    rw [hshR0]
  exact ⟨J, hJP, hJfst, hG1, hG2, given_shields_of_given_walks hG2 hred_m⟩

/-- Symmetric one-side balancing assembly for `p.one = some .right`. -/
theorem balanced_of_oneSide_right {p : Profile} {k : ℝ} (hone : p.one = some .right)
    {μ : Measure Curve} {J₁ : Measure (Curve × WalkPair)}
    (hJ₁P : IsProbabilityMeasure J₁) (hJ₁fst : J₁.map Prod.fst = μ)
    (hGK : Given J₁ Prod.fst Prod.snd (bufferedWalks k .right (p.wall .right)))
    (hGred : Given J₁ Prod.snd Prod.fst
      (fun wR => p.redraw k (alongRay .left, shield wR)))
    (hred_m : AEMeasurable (p.redraw k)
      ((J₁.map (fun z => (z.1, ((alongRay .left, (alongRay .left).rev), z.2)))).map
        (shields ∘ Prod.snd))) :
    p.balanced k μ := by
  let wL0 : WalkPair := (alongRay .left, (alongRay .left).rev)
  have hshL0 : shield wL0 = alongRay .left := by
    simp [wL0, shield, rev_rev_curve]
  let emb : Curve × WalkPair → Curve × Walks := fun z => (z.1, (wL0, z.2))
  have hemb : Measurable emb := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  let J : Measure (Curve × Walks) := J₁.map emb
  haveI : IsProbabilityMeasure J₁ := hJ₁P
  have hJP : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (μ := J₁) hemb.aemeasurable).2 inferInstance
  have hJfst : J.map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hemb]
    exact hJ₁fst
  have hreqR : p.required .right := Or.inr hone
  have hreqL : ¬ p.required .left := by
    rintro (h | h) <;> rw [hone] at h <;> cases h
  have hKeq : ∀ M : Curve, p.K k M = (Measure.dirac wL0).prod (bufferedWalks k .right (p.wall .right) M) := by
    intro M
    simp [Profile.K, Profile.sideKernel, hreqL, hreqR, wL0]
  have hG1 : Given J Prod.fst Prod.snd (p.K k) := by
    have hK_map : ∀ᵐ M ∂J₁.map Prod.fst,
        p.K k M = (bufferedWalks k .right (p.wall .right) M).map (fun wR : WalkPair => (wL0, wR)) := by
      filter_upwards [hGK.2.2.2.1] with M hM
      haveI : IsProbabilityMeasure (bufferedWalks k .right (p.wall .right) M) := hM
      rw [hKeq M]
      ext E hE
      rw [Measure.prod_apply hE, Measure.map_apply (measurable_const.prodMk measurable_id) hE,
        lintegral_dirac' _ (measurable_measure_prodMk_left hE)]
      rfl
    have hK_m : AEMeasurable (p.K k) (J.map Prod.fst) := by
      rw [hJfst, ← hJ₁fst]
      have hm_push : Measurable (fun ν : Measure WalkPair => ν.map (fun wR : WalkPair => (wL0, wR))) :=
        Measure.measurable_of_measurable_coe _ fun E hE => by
          have : (fun ν : Measure WalkPair => ν.map (fun wR : WalkPair => (wL0, wR)) E) =
              fun ν => ν ((fun wR : WalkPair => (wL0, wR)) ⁻¹' E) :=
            funext fun ν => Measure.map_apply (measurable_const.prodMk measurable_id) hE
          rw [this]
          exact Measure.measurable_coe ((measurable_const.prodMk measurable_id) hE)
      exact (hm_push.comp_aemeasurable hGK.2.2.1).congr (hK_map.mono fun _ h => h.symm)
    have hK_p : ∀ᵐ M ∂J.map Prod.fst, IsProbabilityMeasure (p.K k M) := by
      rw [hJfst, ← hJ₁fst]
      filter_upwards [hGK.2.2.2.1, hK_map] with M hM hKM
      rw [hKM]
      exact (Measure.isProbabilityMeasure_map_iff (μ := bufferedWalks k .right (p.wall .right) M)
        (measurable_const.prodMk measurable_id).aemeasurable).2 hM
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, hK_m, hK_p, fun A B hA hB => ?_⟩
    let B₁ : Set WalkPair := (fun wR : WalkPair => (wL0, wR)) ⁻¹' B
    have hB₁ : MeasurableSet B₁ := (measurable_const.prodMk measurable_id) hB
    have h1 : J {z : Curve × Walks | z.1 ∈ A ∧ z.2 ∈ B} =
        J₁ {z : Curve × WalkPair | z.1 ∈ A ∧ z.2 ∈ B₁} :=
      Measure.map_apply hemb ((measurable_fst hA).inter (measurable_snd hB))
    rw [h1, hGK.2.2.2.2 A B₁ hA hB₁]
    have hfm1 : AEMeasurable (fun M => bufferedWalks k .right (p.wall .right) M B₁) (J₁.map Prod.fst) :=
      (Measure.measurable_coe hB₁).comp_aemeasurable hGK.2.2.1
    have hfm2 : AEMeasurable (fun M => p.K k M B) (J.map Prod.fst) :=
      (Measure.measurable_coe hB).comp_aemeasurable hK_m
    rw [← setLIntegral_map_ae hA hfm1 measurable_fst, ← setLIntegral_map_ae hA hfm2 measurable_fst,
      hJfst, hJ₁fst]
    refine setLIntegral_congr_fun_ae hA ?_
    rw [← hJ₁fst]
    filter_upwards [hK_map] with M hKM _
    rw [hKM, Measure.map_apply (measurable_const.prodMk measurable_id) hB]
  have hG2 : Given J Prod.snd Prod.fst (p.redraw k ∘ shields) := by
    have hJsnd : J.map Prod.snd = (J₁.map Prod.snd).map (fun wR : WalkPair => (wL0, wR)) := by
      rw [Measure.map_map measurable_snd hemb, Measure.map_map (measurable_const.prodMk measurable_id) measurable_snd]
      rfl
    have hrm : AEMeasurable (p.redraw k ∘ shields) (J.map Prod.snd) :=
      hred_m.comp_measurable measurable_shields
    have hrp : ∀ᵐ W ∂J.map Prod.snd, IsProbabilityMeasure (p.redraw k (shields W)) := by
      let κ₀ := hrm.mk (p.redraw k ∘ shields)
      have hκ₀m : Measurable κ₀ := hrm.measurable_mk
      have hκ₀ae : (p.redraw k ∘ shields) =ᵐ[J.map Prod.snd] κ₀ := hrm.ae_eq_mk
      have hκ₀u : ∀ᵐ W ∂J.map Prod.snd, κ₀ W univ = 1 := by
        rw [hJsnd]
        refine (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable
          (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hκ₀m)
            measurable_const)).2 ?_
        filter_upwards [hGred.2.2.2.1,
          ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable (hJsnd ▸ hκ₀ae)] with wR hpw hwe
        rw [← hwe]
        change (p.redraw k (shield wL0, shield wR)) univ = 1
        rw [hshL0]
        exact hpw.measure_univ
      filter_upwards [hκ₀u, hκ₀ae] with W hWu hWe
      exact ⟨hWe.symm ▸ hWu⟩
    refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hrm, hrp, fun A B hA hB => ?_⟩
    let A₁ : Set WalkPair := (fun wR : WalkPair => (wL0, wR)) ⁻¹' A
    have hA₁ : MeasurableSet A₁ := (measurable_const.prodMk measurable_id) hA
    have h1 : J {z : Curve × Walks | z.2 ∈ A ∧ z.1 ∈ B} =
        J₁ {z : Curve × WalkPair | z.2 ∈ A₁ ∧ z.1 ∈ B} :=
      Measure.map_apply hemb ((measurable_snd hA).inter (measurable_fst hB))
    rw [h1, hGred.2.2.2.2 A₁ B hA₁ hB]
    have hfm1 : AEMeasurable (fun wR => p.redraw k (alongRay .left, shield wR) B) (J₁.map Prod.snd) :=
      (Measure.measurable_coe hB).comp_aemeasurable hGred.2.2.1
    have hfm2 : AEMeasurable (fun W => p.redraw k (shields W) B) (J.map Prod.snd) :=
      (Measure.measurable_coe hB).comp_aemeasurable hrm
    rw [← setLIntegral_map_ae hA₁ hfm1 measurable_snd, ← setLIntegral_map_ae hA hfm2 measurable_snd,
      hJsnd, setLIntegral_map_ae hA (hJsnd ▸ hfm2) (measurable_const.prodMk measurable_id)]
    refine setLIntegral_congr_fun hA₁ (Eventually.of_forall fun wR _ => ?_)
    change p.redraw k (alongRay .left, shield wR) B = p.redraw k (shield wL0, shield wR) B
    rw [hshL0]
  exact ⟨J, hJP, hJfst, hG1, hG2, given_shields_of_given_walks hG2 hred_m⟩

/-- Top-level assembly of `IGBlueprint.n7_4` from `n7_2` and `Profile.balanced`. -/
theorem n7_4_of_balanced {k : ℝ} {p : Profile} (he : p.endsOK)
    (h72 : IsProbabilityMeasure (p.reference k) ∧
      (∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c) ∧
      0 < p.weighted k univ ∧ proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) ∧
      (p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
        proportional (p.weighted k) (p.restricted k)))
    (hbal : p.balanced k (p.ordinaryLaw k)) :
    0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k) := by
  obtain ⟨hpos, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 he h72
  exact ⟨hpos, hbal, stationary_of_balanced hbal hmid⟩

end IGBlueprint.Lib.N7_4
