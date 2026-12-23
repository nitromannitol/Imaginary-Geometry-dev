import IGBlueprint.Lib.N28_2FinAtlas
import IGBlueprint.Lib.N14_4Kernel
import IGBlueprint.Lib.N7_3FinGiven
import IGBlueprint.Lib.N27_5FinOrd

/-!
# Node 28.2: a further sample which depends only on the field

`indep_pair`: a sample drawn by a kernel from the observation `g` is independent of every older sample, given `g`.
`compProd_joint`: a further sample in a composition with a kernel. `family_angles`: an ordinary family over a proper
window with an angle for every index.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P8

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- Two coordinates of a product law are independent. -/
theorem indep_two {Y : Type} [MeasurableSpace Y] (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    iIndepFun (fun (i : Fin 2) (z : Fin 2 → Y) => z i) ((μ.prod ν).map MeasurableEquiv.finTwoArrow.symm) := by
  have h2 : ∀ i, IsProbabilityMeasure ((![μ, ν] : Fin 2 → Measure Y) i) := by
    intro i; fin_cases i
    · exact inferInstanceAs (IsProbabilityMeasure μ)
    · exact inferInstanceAs (IsProbabilityMeasure ν)
  have h1 : (μ.prod ν).map MeasurableEquiv.finTwoArrow.symm = Measure.pi ![μ, ν] := by
    apply (MeasurableEquiv.finTwoArrow (α := Y)).measurableEmbedding.map_injective
    rw [Measure.map_map MeasurableEquiv.finTwoArrow.measurable MeasurableEquiv.finTwoArrow.symm.measurable]
    have h3 := (measurePreserving_piFinTwo (![μ, ν] : Fin 2 → Measure Y)).map_eq
    have h4 : (MeasurableEquiv.finTwoArrow (α := Y)) ∘ (MeasurableEquiv.finTwoArrow (α := Y)).symm = id :=
      funext fun x => (MeasurableEquiv.finTwoArrow (α := Y)).apply_symm_apply x
    rw [h4, Measure.map_id]
    exact h3.symm
  rw [h1]
  exact iIndepFun_pi (X := fun _ : Fin 2 => id) (fun _ => measurable_id.aemeasurable)

section Pair

variable {S E X Y : Type} [MeasurableSpace S] [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y]
  {Λ : Measure S} [IsProbabilityMeasure Λ] {g : S → E} {δ : S → Y} {ε : X → Y}

/-- The law of the observation, the new and the old sample. -/
theorem law_pair (hg : Measurable g) (hδ : Measurable δ) (hε : Measurable ε) {κ : Kernel E Y} [IsMarkovKernel κ]
    (hκ : Λ.map (fun s => (g s, δ s)) = Λ.map g ⊗ₘ κ) (η : Kernel E X) [IsMarkovKernel η] :
    (Λ ⊗ₘ η.comap g hg).map (fun e : S × X => (g e.1, (ε e.2, δ e.1))) = Λ.map g ⊗ₘ (η.map ε ×ₖ κ) := by
  have : IsMarkovKernel (η.map ε) := Kernel.IsMarkovKernel.map _ hε
  have hT : Measurable fun e : S × X => (g e.1, (ε e.2, δ e.1)) :=
    (hg.comp measurable_fst).prodMk ((hε.comp measurable_snd).prodMk (hδ.comp measurable_fst))
  refine Measure.ext fun A hA => ?_
  let ψ : E × Y → ℝ≥0∞ := fun y => η y.1 {x | (y.1, (ε x, y.2)) ∈ A}
  have hψ : Measurable ψ := by
    have h1 : MeasurableSet {q : (E × Y) × X | (q.1.1, (ε q.2, q.1.2)) ∈ A} := by
      refine (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_) : Measurable fun q : (E × Y) × X =>
        (q.1.1, (ε q.2, q.1.2))) hA
      · exact measurable_fst.comp measurable_fst
      · exact hε.comp measurable_snd
      · exact measurable_snd.comp measurable_fst
    exact Kernel.measurable_kernel_prodMk_left (κ := η.comap (Prod.fst : E × Y → E) measurable_fst) h1
  rw [Measure.map_apply hT hA, Measure.compProd_apply (hT hA)]
  have e1 : ∫⁻ s, (η.comap g hg) s (Prod.mk s ⁻¹' ((fun e : S × X => (g e.1, (ε e.2, δ e.1))) ⁻¹' A)) ∂Λ =
      ∫⁻ y, ψ y ∂Λ.map fun s => (g s, δ s) := by
    rw [lintegral_map hψ (hg.prodMk hδ)]; rfl
  rw [e1, hκ, Measure.lintegral_compProd hψ, Measure.compProd_apply hA]
  refine lintegral_congr fun x => ?_
  rw [Kernel.prod_apply, Measure.prod_apply_symm (measurable_prodMk_left hA)]
  refine lintegral_congr fun y => ?_
  rw [Kernel.map_apply _ hε, Measure.map_apply hε (measurable_prodMk_right (measurable_prodMk_left hA))]
  rfl

/-- **A new sample drawn from the observation is independent of the old ones given the observation.** -/
theorem indep_pair (hg : Measurable g) (hδ : Measurable δ) (hε : Measurable ε) {K : E → Measure Y}
    (hK : Given Λ g δ K) (η : Kernel E X) [IsMarkovKernel η] :
    IndependentOver (Λ ⊗ₘ η.comap g hg) (fun e : S × X => g e.1) fun e => ![ε e.2, δ e.1] := by
  have : Nonempty Y := by
    have : Nonempty S := (inferInstance : NeZero Λ).out |> fun h => by
      by_contra h'
      rw [not_nonempty_iff] at h'
      exact h (Measure.eq_zero_of_isEmpty Λ)
    exact ⟨δ this.some⟩
  obtain ⟨κ, hκ, he⟩ := N9_4Fin.exists_markov hK.2.2.1 hK.2.2.2.1
  have hκ' : Λ.map (fun s => (g s, δ s)) = Λ.map g ⊗ₘ κ := by
    have h1 := N9_4Fin.given_congr hK he
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hg.prodMk hδ) (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (κ.measurable_coe hB) hg]
    exact h1.2.2.2.2 A B hA hB
  have hmε : IsMarkovKernel (η.map ε) := Kernel.IsMarkovKernel.map _ hε
  have hJ := law_pair (ε := ε) hg hδ hε hκ' η
  set T : S × X → E × (Y × Y) := fun e => (g e.1, (ε e.2, δ e.1)) with hTd
  have hT : Measurable T :=
    (hg.comp measurable_fst).prodMk ((hε.comp measurable_snd).prodMk (hδ.comp measurable_fst))
  have h1 := N14_4.given_compProd (Λ.map g) (η.map ε ×ₖ κ)
  rw [← hJ] at h1
  have h2 := (N9_4Fin.given_map hT measurable_fst measurable_snd).1 h1
  have hm : Measurable (MeasurableEquiv.finTwoArrow (α := Y)).symm := MeasurableEquiv.measurable _
  have h3 := IGBlueprint.Lib.N29_2.given_comp_output h2 hm
  refine ⟨_, h3, ae_of_all _ fun x => ?_⟩
  show iIndepFun _ (((η.map ε ×ₖ κ) x).map _)
  rw [Kernel.prod_apply]
  exact indep_two _ _

end Pair

/-- **An ordinary family on a standard space, with an angle for every index.** -/
theorem family_angles (h22 : N25_6Fin.Frozen22_1) {k : ℝ} (hk : flowing k) {V : Window}
    (hV : Greenian V) (hVt : V ≠ ⊤) (hVc : IsConnected (points V)) (z : ℕ → ℂ)
    (hz : ∀ i, z i ∈ points V) (φ : ℕ → ℝ) :
    ∃ Λ : Measure (Std V), OrdinaryFamily (.proper V 0) k Λ z φ Prod.fst raysOf := by
  open N22_1Fin N25_1Fin in
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N26_1Fin.flow_good k hk
  let c : ℕ → ℝ := fun i => φ i * p.σ
  have h0 : Harmonic (points V) (0 : ℂ → ℝ) := fun x _ => by
    exact (InnerProductSpace.harmonicOnNhd_const (0 : ℝ) (s := univ)) x trivial
  have h0c : ContinuousOn (0 : ℂ → ℝ) (points V) := continuousOn_const
  have E : ∀ i, ExitLaws p (around V (z i)) (fun w => (0 : ℂ → ℝ) (w + z i) + c i) := fun i =>
    exitLaws_of h22 hp (N30_2Around.properData_around (c i) hV hVt hVc h0 (hz i))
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
  refine ⟨Λ, hk, ⟨Or.inl ⟨hV, hVt, h0, rfl⟩, hVc, fun h => absurd h hVt⟩, hΛ,
    ⟨measurable_fst.aemeasurable, hΛf.trans hlaw.symm⟩, fun i => ?_, ?_⟩
  · have hm : Measurable fun e : Fld V × (ℕ → RayStd) => decR (e.2 i) :=
      measurable_decR.comp ((measurable_pi_apply i).comp measurable_snd)
    refine ⟨hz i, hm.aemeasurable, ?_⟩
    refine (ite_eq_right hVt).mpr ?_
    exact ⟨(hm.prodMk ((hF i).comp measurable_fst)).aemeasurable, key i⟩
  · exact N29_2.independentOver_coordinate_map hInd (fun _ => decR) fun _ => measurable_decR

end IGBlueprint.Lib.N28_2P8
