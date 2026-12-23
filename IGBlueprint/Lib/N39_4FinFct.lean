import IGBlueprint.Lib.N39_4FinDefs
import IGBlueprint.Lib.N27_5FinFam

/-!
# Node 39.4: the readings come from a ray

`Tr θ U z γ h`: the ray `γ` from `z` gives all the readings of `h` in windows inside `U`. `ae_tr`: this holds for every sample.
`exists_tr`: almost every field has such a ray, whatever the harmonic mean is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N28_2Fin
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N39_2Fin (graph2 fl2)

variable {θ : ℝ} {U : Window} {z : ℂ} {m : ℂ → ℝ}

/-- The ray `γ` from `z` gives all the readings. -/
structure Tr (θ : ℝ) (U : Window) (z : ℂ) (γ : Ray) (h : Fld U) : Prop where
  rg : Rg (sd 2) (around U z) γ
  fine : Fine (around U z) γ
  read : ∀ (T : ℚ) (s : Finset (ℕ × ℕ)), cw s ≤ U → rdg θ T (cw s) z h =
    if Ray.live (around U z) γ T ∧ (Ray.front U z γ T).finiteTrace ⊆ points (cw s) then some (fun _ => Ray.front U z γ T) else none

theorem ae_tr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hm : properMean U m) {h : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m))
    {γ : Ω → Ray} (hs : RaySample (.proper U m) (sd 2) P z θ h γ) : ∀ᵐ x ∂P, Tr θ U z (γ x) (h x) := by
  have h1 : ∀ᵐ x ∂P, ∀ (T : ℚ) (s : Finset (ℕ × ℕ)), cw s ≤ U → _ := ae_all_iff.2 fun T => ae_all_iff.2 fun s => by
    by_cases hW : cw s ≤ U
    · exact (N39_2Fin.right_proper hm hh (T : ℝ) hs hW).mono fun _ hx _ => hx
    · exact ae_of_all _ fun _ hx => absurd hx hW
  have h2 := N29_11Fin.proper_sample (P := P) (z := z) (c := θ * (sd 2).σ) (h := h) (γ := γ) fl2 graph2
    (N30_2Around.properData_around (θ * (sd 2).σ) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hs.1) (by
      have h1 := hs.2.2
      dsimp only at h1
      rwa [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hm.2.1)] at h1)
  filter_upwards [h1, h2] with x h3 h4
  refine ⟨h4.1, h4.2.1, fun T s hW => ?_⟩
  obtain ⟨h5, h6⟩ := h3 T s hW
  show N39_2Fin.rdr _ _ _ = _
  rw [N39_2Fin.rdr_eq (fun _ => h5), h6]
  simp only [forall_const, iUnion_const]
  exact N39_2Fin.ite_dec _ _

/-- One ray over the field, on a standard space. -/
theorem exists_sample (θ : ℝ) (hm : properMean U m) (hz : z ∈ points U) : ∃ Λ : Measure (Fld U × RayStd), IsProbabilityMeasure Λ ∧
    HasLawOn Λ Prod.fst (gffLaw U m) ∧ RaySample (.proper U m) (sd 2) Λ z θ Prod.fst fun e => decR e.2 := by
  obtain ⟨hV, hVt, hVc, h0⟩ := hm
  have h0c : ContinuousOn m (points U) := N25_2.continuousOn_of_harmonic h0
  set c : ℝ := θ * (sd 2).σ with hc
  have E : ExitLaws (sd 2) (around U z) (fun w => m (w + z) + c) :=
    exitLaws_of N22_1Fin.n22_1_of (good fl2) (N30_2Around.properData_around c hV hVt hVc h0 hz)
  let M : Measure (MaxPair (around U z)) := maximal (sd 2) (around U z) (fun w => m (w + z) + c)
  have hMp : IsProbabilityMeasure M := E.max.1
  have hB : Measurable (moveField U (-z) (-c) : Fld (around U z) → Fld U) := measurable_moveField maps_around
  have hF : Measurable (moveField (around U z) z c : Fld U → Fld (around U z)) := measurable_moveField around_maps
  let T : MaxPair (around U z) → Fld U × RayStd := fun x => (moveField U (-z) (-c) x.2, encR x.1)
  have hT : Measurable T := (hB.comp measurable_snd).prodMk (measurable_encR.comp measurable_fst)
  have hfst : (M.map T).map Prod.fst = gffLaw U m := by
    rw [Measure.map_map measurable_fst hT]
    have e1 : M.map (Prod.fst ∘ T) = (M.map Prod.snd).map (moveField U (-z) (-c)) := by
      rw [Measure.map_map hB measurable_snd]; rfl
    rw [e1, maximal_snd E, ← moveField_law hV h0c, Measure.map_map hB hF]
    have e2 : (moveField U (-z) (-c) ∘ moveField (around U z) z c : Fld U → Fld U) = id := funext fun h => move_back_self h
    rw [e2, Measure.map_id]
  have hS : Measurable fun y : Fld U × RayStd => (decR y.2, moveField (around U z) z c y.1) :=
    (measurable_decR.comp measurable_snd).prodMk (hF.comp measurable_fst)
  have key : (M.map T).map (fun y => (decR y.2, moveField (around U z) z c y.1)) = M := by
    rw [Measure.map_map hS hT]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_good_maximal E] with x hx
    show (decR (encR x.1), moveField _ _ c (moveField U (-z) (-c) x.2)) = x
    rw [decR_encR hx, move_forth]
  refine ⟨M.map T, (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance, ⟨measurable_fst.aemeasurable, hfst⟩, hz,
    (measurable_decR.comp measurable_snd).aemeasurable, ?_⟩
  refine (ite_eq_right hVt).mpr ?_
  exact ⟨hS.aemeasurable, key⟩

/-- **Almost every field has a ray.** -/
theorem exists_tr (θ : ℝ) (hm : properMean U m) (hz : z ∈ points U) : ∀ᵐ h ∂gffLaw U m, ∃ γ, Tr θ U z γ h := by
  obtain ⟨Λ, hΛ, h1, h2⟩ := exists_sample θ hm hz
  have h3 := ae_tr hm h1 h2
  have h4 : Λ = gffLaw U m ⊗ₘ Λ.condKernel := by rw [← h1.2]; exact (Λ.disintegrate Λ.condKernel).symm
  have : IsProbabilityMeasure (gffLaw U m) := by
    rw [← h1.2]; exact (Measure.isProbabilityMeasure_map_iff h1.1).2 hΛ
  rw [h4] at h3
  filter_upwards [Measure.ae_ae_of_ae_compProd h3] with h h5
  obtain ⟨r, hr⟩ := h5.exists
  exact ⟨_, hr⟩

end IGBlueprint.Lib.N39_4Fin
