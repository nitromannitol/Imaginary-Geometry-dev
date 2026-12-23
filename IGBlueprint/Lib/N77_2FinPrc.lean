import IGBlueprint.Lib.N77_2FinPrv
import IGBlueprint.Lib.N29_5FinPart

/-!
# Node 77.2: the resampling property of the reversed pair

`pair_rev`: the component law for `(A, M)` gives the component law, with the weights exchanged, for the reversed curve and the
reversed law. `resampling_rev`: so the reversed pair has the resampling property.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-- Independence after a measurable equivalence. -/
theorem indep_map {ι X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {M : Measure X} (T : X ≃ᵐ X) {f : ι → X → Y}
    (h : iIndepFun (fun i x => f i (T x)) M) : iIndepFun f (M.map T) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S s hs
  simp only [T.map_apply]
  rw [preimage_iInter₂]
  exact h S hs

theorem law_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {M : Measure X} (T : X ≃ᵐ X) {f : X → Y} {μ : Measure Y}
    (h : HasLawOn M (fun x => f (T x)) μ) : HasLawOn (M.map T) f μ := by
  have h1 : AEMeasurable f (M.map T) := T.measurableEmbedding.aemeasurable_map_iff.2 h.1
  refine ⟨h1,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable h1 T.measurable.aemeasurable]
  exact h.2

variable {p : PairParameters} {A : Curve} {M : Measure Curve}

/-- **The component law of the reversed curve.** -/
theorem pair_rev (hp : p.good) [IsProbabilityMeasure M] (h : pairComponents' p A M) :
    pairComponents' p.swap (invertedReverse A) (M.map invertedReverse) := by
  obtain ⟨B₀,hB₀⟩ := partner h
  obtain ⟨h1,h2⟩ := laws_all hp.1.1 h
  have h4 := h.2.2.2
  set a := heldLift' A with haa
  have ha : a.lifts A := hB₀.1
  have pa := (proper_of_line ha.1).1
  obtain ⟨ha₁,n,o,e⟩ := held_spec (ng_lifts ha)
  set a₁ := heldLift' (invertedReverse A) with haa₁
  have e' : a₁.pos = deck n ∘ ngl a.pos ∘ o := e
  have core (B : Curve) (hB : orderedLifts a (relativeLift a B) (A,B)) :
      Core a₁.pos ((ng (relativeLift a B)).translate (n+1)).pos := by
    have k1 : Core (ngl a.pos ∘ o) (deck 1 ∘ ngl (relativeLift a B).pos) := by
      simpa using (core_of_ordered hB).neg.time o (OrderIso.refl ℝ)
    have := k1.trans n
    rw [deck_comp] at this
    rw [e']; exact this
  have pass (B : Curve) (hB : orderedLifts a (relativeLift a B) (A,B)) :
      orderedLifts a₁ (relativeLift a₁ (invertedReverse B)) (invertedReverse A,invertedReverse B) ∧
        (relativeLift a₁ (invertedReverse B)).packedLine = ((ng (relativeLift a B)).translate (n+1)).packedLine :=
    rel_spec (ordered_of_core ha₁ (trans_lifts (ng_lifts hB.2.1) (n+1)) (core B hB))
  have k₀ := core B₀ hB₀
  have hac : Below a₁.pos (a₁.translate 1).pos := k₀.lo.trans k₀.hi
  have key (l : Lens) (hl : l.incident a₁ (a₁.translate 1)) :
      (fun B => E ((bk n l).traversal (relativeLift a B).packedLine)) =ᵐ[M]
        fun B => l.traversal (relativeLift a₁ (J B)).packedLine := by
    filter_upwards [h4] with B hB
    show _ = l.traversal (relativeLift a₁ (invertedReverse B)).packedLine
    rw [(pass B hB.1).2,(match_lens pa e' hl).2 _ (core_of_ordered hB.1)]
  have hJ : M.map invertedReverse = M.map J := rfl
  rw [hJ]
  refine ⟨?_,?_,?_,?_⟩
  · rintro U ⟨z,hz,rfl⟩
    obtain ⟨l,hl,hd⟩ := exists_incident k₀.lf (c := a₁.translate 1) rfl hac hz
    obtain ⟨r,hr,hs⟩ := N29_8Prop.exists_scale (exists_walls k₀.lf (proper_deck k₀.lf 1) hl.1 hl.2.2).1
    exact ⟨dil l r,⟨incident_dil hr hl,hs⟩,hd⟩
  · rintro l ⟨hl,-⟩
    obtain ⟨h5,h6⟩ := h1 _ (match_lens pa e' hl).1
    refine law_map J ⟨(meas_E.comp_aemeasurable h5).congr (key l hl),?_⟩
    rw [←Measure.map_congr (key l hl)]
    have h7 : M.map (fun B => E ((bk n l).traversal (relativeLift a B).packedLine)) =
        (M.map fun B => (bk n l).traversal (relativeLift a B).packedLine).map E :=
      (AEMeasurable.map_map_of_aemeasurable meas_E.aemeasurable h5).symm
    rw [h7,h6]
    exact law_E hp
  · intro m l hl hi
    refine indep_map J ?_
    have h5 := h2 m (fun i => bk n (l i)) (fun i => (match_lens pa e' (hl i).1).1) fun i j hij => hi (bk_dom n hij)
    exact (h5.comp (fun _ => E) fun _ => meas_E).congr fun i => key (l i) (hl i).1
  · rw [J.measurableEmbedding.ae_map_iff]
    filter_upwards [h4] with B hB
    have h5 := (pass B hB.1).1
    have h6 := core_of_ordered h5
    refine ⟨h5,fun l hl => cross_of_core h6 hl.1,fun l j hl hj hlj => ?_⟩
    have h7 := (h5.2.2 0).2.2.2.2
    rw [trans_zero,trans_zero] at h7
    exact (h7.2.2.2.2.2.2 l j hl.1 hj.1 hlj).2

/-- A disintegration after reversal. -/
theorem given_rev {P : Measure DirectedPair} {F G : DirectedPair → Curve} {K : Curve → Measure Curve} (hF : Measurable F) (hG : Measurable G)
    (eF : ∀ x, F (directedReverse x) = invertedReverse (F x)) (eG : ∀ x, G (directedReverse x) = invertedReverse (G x))
    (hD : Measurable directedReverse) (h : Given P F G K) :
    (P.map directedReverse).map F = (P.map F).map J ∧
      Given (P.map directedReverse) F G (fun A => (K (invertedReverse A)).map invertedReverse) := by
  have e1 : (P.map directedReverse).map F = (P.map F).map J := by
    rw [Measure.map_map hF hD,Measure.map_map J.measurable hF]
    exact congrArg (fun f => P.map f) (funext eF)
  obtain ⟨-,-,h3,h4,h5⟩ := h
  refine ⟨e1,hF.aemeasurable,hG.aemeasurable,?_,?_,fun S T hS hT => ?_⟩
  · rw [e1]
    refine J.measurableEmbedding.aemeasurable_map_iff.2 ?_
    refine ((Measure.measurable_map _ meas_inv).comp_aemeasurable h3).congr (Eventually.of_forall fun A => ?_)
    show (K A).map invertedReverse = (K (invertedReverse (invertedReverse A))).map invertedReverse
    rw [inv_invol]
  · rw [e1,J.measurableEmbedding.ae_map_iff]
    filter_upwards [h4] with A hA
    show IsProbabilityMeasure ((K (invertedReverse (invertedReverse A))).map invertedReverse)
    rw [inv_invol]
    exact (Measure.isProbabilityMeasure_map_iff meas_inv.aemeasurable).2 hA
  · have hS' := meas_inv hS
    have hT' := meas_inv hT
    have m1 : MeasurableSet {ω | F ω ∈ S ∧ G ω ∈ T} := (hF hS).inter (hG hT)
    rw [Measure.map_apply hD m1]
    have e2 : directedReverse ⁻¹' {ω | F ω ∈ S ∧ G ω ∈ T} = {ω | F ω ∈ invertedReverse ⁻¹' S ∧ G ω ∈ invertedReverse ⁻¹' T} := by
      ext x; simp only [mem_preimage,mem_ofPred_eq,eF,eG]
    rw [e2,h5 _ _ hS' hT']
    have hDi : Involutive directedReverse := fun x => Prod.ext (inv_invol x.1) (inv_invol x.2)
    let D : DirectedPair ≃ᵐ DirectedPair := ⟨hDi.toPerm,hD,hD⟩
    have e3 : F ⁻¹' (invertedReverse ⁻¹' S) = directedReverse ⁻¹' (F ⁻¹' S) := by
      ext x; simp only [mem_preimage,eF]
    have e4 : (P.map directedReverse).restrict (F ⁻¹' S) = (P.restrict (directedReverse ⁻¹' (F ⁻¹' S))).map directedReverse :=
      Measure.restrict_map hD (hF hS)
    rw [e4,e3]
    have e5 := lintegral_map_equiv (μ := P.restrict (directedReverse ⁻¹' (F ⁻¹' S)))
      (fun ω => ((K (invertedReverse (F ω))).map invertedReverse) T) D
    refine Eq.trans ?_ e5.symm
    refine lintegral_congr fun ω => ?_
    show _ = ((K (invertedReverse (F (directedReverse ω)))).map invertedReverse) T
    rw [eF,inv_invol,Measure.map_apply meas_inv hT]

theorem meas_dir : Measurable directedReverse := (meas_inv.comp measurable_fst).prodMk (meas_inv.comp measurable_snd)

theorem cond_rev {P : Measure DirectedPair} {F G : DirectedPair → Curve} (hp : p.good) (hF : Measurable F) (hG : Measurable G)
    (eF : ∀ x, F (directedReverse x) = invertedReverse (F x)) (eG : ∀ x, G (directedReverse x) = invertedReverse (G x))
    (h : Conditional P F G (pairComponents' p)) : Conditional (P.map directedReverse) F G (pairComponents' p.swap) := by
  obtain ⟨K,hK,h1⟩ := h
  obtain ⟨e1,h2⟩ := given_rev hF hG eF eG meas_dir hK
  refine ⟨_,h2,?_⟩
  rw [e1,J.measurableEmbedding.ae_map_iff]
  filter_upwards [h1,hK.2.2.2.1] with A hA hM
  show pairComponents' p.swap (invertedReverse A) ((K (invertedReverse (invertedReverse A))).map invertedReverse)
  rw [inv_invol]
  exact pair_rev hp hA

theorem good_swap (hp : p.good) : p.swap.good := by
  obtain ⟨h1,h2,h3⟩ := hp
  exact ⟨h1,by show 0 < p.r-p.d; linarith,by show p.r-p.d < p.r; linarith⟩

/-- **The reversed pair has the resampling property**, with the weights exchanged. -/
theorem resampling_rev {P : Measure DirectedPair} (hp : p.good) (h : OrderedResampling' p P) :
    OrderedResampling' p.swap (P.map directedReverse) := by
  have := h.1
  have h1 := cond_rev hp measurable_fst measurable_snd (fun _ => rfl) (fun _ => rfl) h.2.2.1
  have h2 := cond_rev (good_swap hp) measurable_snd measurable_fst (fun _ => rfl) (fun _ => rfl) h.2.2.2
  refine ⟨(Measure.isProbabilityMeasure_map_iff meas_dir.aemeasurable).2 h.1,?_,h1,h2⟩
  filter_upwards [ae_ordered h1,ae_ordered h2] with x ⟨B,hB⟩ ⟨C,hC⟩
  exact ⟨proper_of_lift hB.1,proper_of_lift hC.1⟩

end IGBlueprint.Lib.N77_2Fin
