import IGBlueprint.Lib.N28_2FinFam

/-!
# Node 43.1: an ordinary family over a proper window with any harmonic mean

`exists_familyM`: the family of `N28_2Fin.exists_family` over the field of a proper window with the
mean `m`. The seeds may be repeated: two rays from one seed are conditionally independent copies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint N22_1Fin N25_1Fin N28_2Fin

/-- **An ordinary family on a standard space.** -/
theorem exists_familyM (h22 : N25_6Fin.Frozen22_1) {k : ℝ} (hk : flowing k) {V : Window}
    (hV : Greenian V) (hVt : V ≠ ⊤) (hVc : IsConnected (points V)) (z : ℕ → ℂ)
    (hz : ∀ i, z i ∈ points V) (φ : ℝ) {m : ℂ → ℝ} (hm : Harmonic (points V) m) :
    ∃ Λ : Measure (Fld V × (ℕ → RayStd)),
      OrdinaryFamily (.proper V m) k Λ z (fun _ => φ) Prod.fst (fun e i => decR (e.2 i)) ∧
      ∀ i, Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i)
          (φ * (Seed.flow k 0 0).σ) e.1)) =
        maximal (.flow k 0 0) (around V (z i)) (fun w => m (w + z i) +
          φ * (Seed.flow k 0 0).σ) := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N26_1Fin.flow_good k hk
  set c := φ * p.σ with hc
  have h0c : ContinuousOn m (points V) := N25_2.continuousOn_of_harmonic hm
  have E : ∀ i, ExitLaws p (around V (z i)) (fun w => m (w + z i) + c) := fun i =>
    exitLaws_of h22 hp (N30_2Around.properData_around c hV hVt hVc hm (hz i))
  let M : ∀ i, Measure (MaxPair (around V (z i))) := fun i =>
    maximal p (around V (z i)) (fun w => m (w + z i) + c)
  have hMp : ∀ i, IsProbabilityMeasure (M i) := fun i => (E i).max.1
  let G : Measure (Fld V) := gffLaw V m
  have hG : IsProbabilityMeasure G :=
    N25_2.isProbabilityMeasure_gffLaw hV.2 (h0c.locallyIntegrableOn V.isOpen.measurableSet)
  have hB : ∀ i, Measurable (moveField V (-z i) (-c) : Fld (around V (z i)) → Fld V) :=
    fun i => measurable_moveField maps_around
  have hF : ∀ i, Measurable (moveField (around V (z i)) (z i) c : Fld V → Fld (around V (z i))) :=
    fun i => measurable_moveField around_maps
  let T : ∀ i, MaxPair (around V (z i)) → Fld V × RayStd := fun i x =>
    (moveField V (-z i) (-c) x.2, encR x.1)
  have hT : ∀ i, Measurable (T i) := fun i =>
    ((hB i).comp measurable_snd).prodMk (measurable_encR.comp measurable_fst)
  have hfst : ∀ i, ((M i).map (T i)).map Prod.fst = G := fun i => by
    rw [Measure.map_map measurable_fst (hT i)]
    have e1 : (M i).map (Prod.fst ∘ T i) = ((M i).map Prod.snd).map (moveField V (-z i) (-c)) := by
      rw [Measure.map_map (hB i) measurable_snd]; rfl
    rw [e1, maximal_snd (E i), ← moveField_law hV h0c, Measure.map_map (hB i) (hF i)]
    have e2 : (moveField V (-z i) (-c) ∘ moveField (around V (z i)) (z i) c : Fld V → Fld V) = id :=
      funext fun h => move_back_self h
    rw [e2, Measure.map_id]
  obtain ⟨Λ, hΛ, hΛf, hΛi, hInd⟩ := exists_noise_family G (fun i => (M i).map (T i))
    (fun i => inferInstance) hfst
  have key : ∀ i, Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i) c e.1)) = M i := by
    intro i
    have hS : Measurable fun y : Fld V × RayStd =>
        (decR y.2, moveField (around V (z i)) (z i) c y.1) :=
      (measurable_decR.comp measurable_snd).prodMk ((hF i).comp measurable_fst)
    have hpi : Measurable fun e : Fld V × (ℕ → RayStd) => (e.1, e.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have e1 : Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i) c e.1)) =
        (Λ.map fun e => (e.1, e.2 i)).map fun y =>
          (decR y.2, moveField (around V (z i)) (z i) c y.1) := by
      rw [Measure.map_map hS hpi]; rfl
    rw [e1, hΛi i, Measure.map_map hS (hT i)]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_good_maximal (E i)] with x hx
    show (decR (encR x.1), moveField _ _ c (moveField V (-z i) (-c) x.2)) = x
    rw [decR_encR hx, move_forth]
  have hlaw : (Background.proper V m).law = G := ite_eq_right hVt
  refine ⟨Λ, ⟨hk, ⟨Or.inl ⟨hV, hVt, hm, rfl⟩, hVc, fun h => absurd h hVt⟩, hΛ,
    ⟨measurable_fst.aemeasurable, hΛf.trans hlaw.symm⟩, fun i => ?_, ?_⟩, key⟩
  · have hme : Measurable fun e : Fld V × (ℕ → RayStd) => decR (e.2 i) :=
      measurable_decR.comp ((measurable_pi_apply i).comp measurable_snd)
    refine ⟨hz i, hme.aemeasurable, ?_⟩
    refine (ite_eq_right hVt).mpr ?_
    exact ⟨(hme.prodMk ((hF i).comp measurable_fst)).aemeasurable, key i⟩
  · exact N29_2.independentOver_coordinate_map hInd (fun _ => decR) fun _ => measurable_decR

end IGBlueprint.Lib.N43_1Fin
