import IGBlueprint.Lib.N28_2FinAtlas
import IGBlueprint.Lib.N22_1Fin

/-!
# Node 27.5: one field with two lists of ordinary rays

`exists_family`: an ordinary family over the zero-boundary field of a proper window with a prescribed
angle for every seed (node 28.2 has the case of one angle). `exists_cast`: such a family can be put
over any space which carries a field with an absolutely continuous law on `O`, with the same field in
`O`; the rays only look at this field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint N22_1Fin N25_1Fin N28_2Fin

/-- **An ordinary family on a standard space**, with a prescribed angle for every seed. -/
theorem exists_family {k : ℝ} (hk : flowing k) {V : Window}
    (hV : Greenian V) (hVt : V ≠ ⊤) (hVc : IsConnected (points V)) (z : ℕ → ℂ)
    (hz : ∀ i, z i ∈ points V) (φ : ℕ → ℝ) :
    ∃ Λ : Measure (Fld V × (ℕ → RayStd)),
      OrdinaryFamily (.proper V 0) k Λ z φ Prod.fst (fun e i => decR (e.2 i)) ∧
      ∀ i, Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i)
          (φ i * (Seed.flow k 0 0).σ) e.1)) =
        maximal (.flow k 0 0) (around V (z i)) (fun w => (0 : ℂ → ℝ) (w + z i) +
          φ i * (Seed.flow k 0 0).σ) := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N26_1Fin.flow_good k hk
  set c : ℕ → ℝ := fun i => φ i * p.σ with hc
  have h0 : Harmonic (points V) (0 : ℂ → ℝ) := fun x _ => by
    exact (InnerProductSpace.harmonicOnNhd_const (0 : ℝ) (s := univ)) x trivial
  have h0c : ContinuousOn (0 : ℂ → ℝ) (points V) := continuousOn_const
  have E : ∀ i, ExitLaws p (around V (z i)) (fun w => (0 : ℂ → ℝ) (w + z i) + c i) := fun i =>
    exitLaws_of N22_1Fin.n22_1_of hp (N30_2Around.properData_around (c i) hV hVt hVc h0 (hz i))
  let M : ∀ i, Measure (MaxPair (around V (z i))) := fun i =>
    maximal p (around V (z i)) (fun w => (0 : ℂ → ℝ) (w + z i) + c i)
  have hMp : ∀ i, IsProbabilityMeasure (M i) := fun i => (E i).max.1
  let G : Measure (Fld V) := gffLaw V 0
  have hG : IsProbabilityMeasure G :=
    N25_2.isProbabilityMeasure_gffLaw hV.2 (h0c.locallyIntegrableOn V.isOpen.measurableSet)
  have hB : ∀ i, Measurable (moveField V (-z i) (-c i) : Fld (around V (z i)) → Fld V) :=
    fun i => measurable_moveField maps_around
  have hF : ∀ i, Measurable (moveField (around V (z i)) (z i) (c i) : Fld V → Fld (around V (z i))) :=
    fun i => measurable_moveField around_maps
  let T : ∀ i, MaxPair (around V (z i)) → Fld V × RayStd := fun i x =>
    (moveField V (-z i) (-c i) x.2, encR x.1)
  have hT : ∀ i, Measurable (T i) := fun i =>
    ((hB i).comp measurable_snd).prodMk (measurable_encR.comp measurable_fst)
  have hfst : ∀ i, ((M i).map (T i)).map Prod.fst = G := fun i => by
    rw [Measure.map_map measurable_fst (hT i)]
    have e1 : (M i).map (Prod.fst ∘ T i) = ((M i).map Prod.snd).map (moveField V (-z i) (-c i)) := by
      rw [Measure.map_map (hB i) measurable_snd]; rfl
    rw [e1, maximal_snd (E i), ← moveField_law hV h0c, Measure.map_map (hB i) (hF i)]
    have e2 : (moveField V (-z i) (-c i) ∘ moveField (around V (z i)) (z i) (c i) : Fld V → Fld V) = id :=
      funext fun h => move_back_self h
    rw [e2, Measure.map_id]
  obtain ⟨Λ, hΛ, hΛf, hΛi, hInd⟩ := exists_noise_family G (fun i => (M i).map (T i))
    (fun i => inferInstance) hfst
  have key : ∀ i, Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i) (c i) e.1)) = M i := by
    intro i
    have hS : Measurable fun y : Fld V × RayStd =>
        (decR y.2, moveField (around V (z i)) (z i) (c i) y.1) :=
      (measurable_decR.comp measurable_snd).prodMk ((hF i).comp measurable_fst)
    have hpi : Measurable fun e : Fld V × (ℕ → RayStd) => (e.1, e.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have e1 : Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i) (c i) e.1)) =
        (Λ.map fun e => (e.1, e.2 i)).map fun y =>
          (decR y.2, moveField (around V (z i)) (z i) (c i) y.1) := by
      rw [Measure.map_map hS hpi]; rfl
    rw [e1, hΛi i, Measure.map_map hS (hT i)]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_good_maximal (E i)] with x hx
    show (decR (encR x.1), moveField _ _ (c i) (moveField V (-z i) (-c i) x.2)) = x
    rw [decR_encR hx, move_forth]
  have hlaw : (Background.proper V 0).law = G := ite_eq_right hVt
  refine ⟨Λ, ⟨hk, ⟨Or.inl ⟨hV, hVt, h0, rfl⟩, hVc, fun h => absurd h hVt⟩, hΛ,
    ⟨measurable_fst.aemeasurable, hΛf.trans hlaw.symm⟩, fun i => ?_, ?_⟩, key⟩
  · have hm : Measurable fun e : Fld V × (ℕ → RayStd) => decR (e.2 i) :=
      measurable_decR.comp ((measurable_pi_apply i).comp measurable_snd)
    refine ⟨hz i, hm.aemeasurable, ?_⟩
    refine (ite_eq_right hVt).mpr ?_
    exact ⟨(hm.prodMk ((hF i).comp measurable_fst)).aemeasurable, key i⟩
  · exact N29_2.independentOver_coordinate_map hInd (fun _ => decR) fun _ => measurable_decR


/-- **The field on `O` carries a family.** The fourth clause returns to the given space. -/
theorem exists_cast {k : ℝ} (hk : flowing k) {O V : Window} (hV : Greenian V) (hVt : V ≠ ⊤)
    (hVc : IsConnected (points V)) (hO : O ≤ V) {z : ℕ → ℂ} (hz : ∀ i, z i ∈ points V) (φ : ℕ → ℝ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Fld O}
    (hF : AEMeasurable F P) (hac : P.map F ≪ (gffLaw V 0).map (restrictField O)) :
    ∃ (Λ : Measure (Std V)) (J : Measure (Ω × Std V)),
      OrdinaryFamily (.proper V 0) k Λ z φ Prod.fst raysOf ∧ IsProbabilityMeasure J ∧
      J.map Prod.fst = P ∧ J.map Prod.snd ≪ Λ ∧
      (∀ᵐ e ∂J, restrictField O e.2.1 = F e.1) ∧
      (∀ q : Ω × Std V → Prop, (∀ᵐ e ∂J, q e) → ∀ᵐ x ∂P, ∃ y, q (x, y)) ∧
      ∃ (κ : Kernel (Fld O) (Std V)) (_ : IsMarkovKernel κ) (F' : Ω → Fld O) (hF' : Measurable F'),
        (Λ.map fun e => (restrictField O e.1, e)) = (Λ.map fun e => restrictField O e.1) ⊗ₘ κ ∧
        F =ᵐ[P] F' ∧ J = P ⊗ₘ κ.comap F' hF' := by
  obtain ⟨Λ, hΛ, -⟩ := exists_family hk hV hVt hVc z hz φ
  have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
  have hlawF : Λ.map Prod.fst = gffLaw V 0 := hΛ.2.2.2.1.2.trans (ite_eq_right hVt)
  have hR : Measurable fun e : Std V => restrictField O e.1 :=
    (N25_2.measurable_restrictField hO).comp measurable_fst
  have e2 : Λ.map (fun e : Std V => restrictField O e.1) = (gffLaw V 0).map (restrictField O) := by
    rw [← hlawF, Measure.map_map (N25_2.measurable_restrictField hO) measurable_fst]; rfl
  obtain ⟨J, hJ, j1, j2, j3, j4, j5⟩ := exists_conditional_sample P Λ hF hR (by rw [e2]; exact hac)
  exact ⟨Λ, J, hΛ, hJ, j1, j2, j3, j4, j5⟩

end IGBlueprint.Lib.N27_5Fin
