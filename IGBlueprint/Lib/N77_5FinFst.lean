import IGBlueprint.Lib.N77_5FinFstSwp
import IGBlueprint.Lib.N77_5FinFstMea
import IGBlueprint.Lib.N77_5Second

/-!
# Node 77.5: support of the first path given the second one, from the six steps

`fibre`: for one second path `Y`, under the conditional law of the first path, outside a null set. A curve `X'` which keeps the stubs of `X` is
approximated by a curve `X₁` which is not exceptional and has the retained data of `X`: `LensStep` names finitely many lenses, `RerouteStep`
the cuts and the new chords, `ResampleStep` (with `ChordStep`) the curve `X₁`, and `KeepStep` says that the data have not changed.
`support_first`: with `joint` for all `Y` at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_1Fin

/-- One lens for each component. -/
theorem exists_fam {p : PairParameters} {Y X : Curve} {M : Measure Curve} (h : pairComponents p Y M) (hO : Ordered (X,Y)) :
    ∃ (ι : Type) (_ : Countable ι) (L : ι → Lens), Fam Y L := by
  obtain ⟨T,-,-⟩ := N77_5Second.triple_of (ord_lifts hO)
  let ι := {U : Set ℂ // IsComp ((heldLift Y).gapRegion ((heldLift Y).translate 1)) U}
  have pick : ∀ U : ι, ∃ l : Lens, (l.incident (heldLift Y) ((heldLift Y).translate 1) ∧ l.scaled) ∧ points l.dom = U.1 := fun U => h.1 U.1 U.2
  choose L hL hdom using pick
  have hr : ∀ U : ι, ∃ q : ℕ, TopologicalSpace.denseSeq ℂ q ∈ U.1 := by
    intro U
    obtain ⟨z,hz,e⟩ := U.2
    have ho : IsOpen U.1 := e ▸ (N77_5Second.isOpen_gap T.ha T.hc).connectedComponentIn
    exact (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open ho ⟨z,e ▸ mem_connectedComponentIn hz⟩
  choose q hq using hr
  have hc : Countable ι := by
    refine Function.Injective.countable (f := q) fun U V e => Subtype.ext ?_
    have h1 := hq U
    have h2 := hq V
    rw [e] at h1
    obtain ⟨z,-,eu⟩ := U.2
    obtain ⟨w,-,ev⟩ := V.2
    rw [eu] at h1 ⊢
    rw [ev] at h2 ⊢
    rw [connectedComponentIn_eq h1,connectedComponentIn_eq h2]
  refine ⟨ι,hc,L,hL,fun U V e => Subtype.ext ?_,fun U hU => ⟨⟨U,hU⟩,hdom _⟩⟩
  have e' : points (L U).dom = points (L V).dom := congrArg points e
  rwa [hdom,hdom] at e'

/-- **The conclusion for one second path.** `N` is the exceptional set, `O` a countable family of sets which contains small neighbourhoods. -/
theorem fibre (h₁ : CutMeasStep) (h₂ : ChordStep) (h₃ : RerouteStep) (h₄ : LensStep) (h₅ : KeepStep) (h₆ : ResampleStep)
    {p : PairParameters} (hp : p.good) {Y : Curve} {μ : Measure Curve} [IsProbabilityMeasure μ] (hc : pairComponents p Y μ) {s t : ℝ}
    (hn : ∀ᵐ X ∂μ, Nice X Y) {N : Set Curve} (hN : μ N = 0) :
    ∀ᵐ X ∂μ, singleEnds X s t → ∀ X', Keep (retainedPair X s t) X' Y → ∀ ε > 0,
      ∃ X₁ ∉ N, X'.fd X₁ < ε ∧ singleEnds X₁ s t ∧ retainedPair X₁ s t = retainedPair X s t := by
  obtain ⟨X₀,hX₀⟩ := hn.exists
  obtain ⟨ι,_,L,hL⟩ := exists_fam hc hX₀.ord
  have hll : -2 < p.left ∧ -2 < p.right := by
    have := N14_1.lam_pos' hp.1.1
    obtain ⟨-,h2,h3⟩ := hp
    constructor
    · have := div_pos (sub_pos.2 h3) this; unfold PairParameters.left; linarith
    · have := div_pos h2 this; unfold PairParameters.right; linarith
  have hN' : μ (N ∪ {X | ¬ Nice X Y}) = 0 := measure_union_null hN hn
  have hr := h₆ μ ι (fun i => ch Y (L i)) (chordal p.q p.word) (fun i => hc.2.1 _ (hL.inc i))
    (fun n k hk => hc.2.2.1 n (fun j => L (k j)) (fun j => hL.inc _) (fun a b e => hk (hL.inj e)))
    (Disc × Disc) (fun c => {Z | isCut c Z}) ends {Z | Chord Z} h₁
    (fun c => by
      obtain ⟨K,hK,hR⟩ := h₂ p.q p.left p.right hp.1 hll.1 hll.2 c
      exact ⟨K,hK,hR.mono fun w hw Z hZ hZ' e => hw Z hZ hZ' e⟩) _ hN'
  filter_upwards [hr,hn] with X hX hXn hT X' hX' ε hε
  obtain ⟨F,η,u,v,hη,hF,hclose⟩ := h₄ Y ι L hL X X' s t hXn hT hX' ε hε
  have hz : ∀ i, ∃ (c : Disc × Disc) (Z : Curve), i ∈ F → isCut c (ch Y (L i) X) ∧ u i < (ch Y (L i) X).firstTime c.1.set ∧
      lastT (ch Y (L i) X) c.2.set < v i ∧ Chord Z ∧ isCut c Z ∧ ends c Z = ends c (ch Y (L i) X) ∧ (ch Y (L i) X').fd Z < η/2 := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨g1,g2,g3,g4,g5,g6,-⟩ := hF i hi
      obtain ⟨c,a1,a2,a3,Z,a4,a5,a6,a7⟩ := h₃ _ _ g1 g2 g3 _ _ g4 g5 g6 (η/2) (half_pos hη)
      exact ⟨c,Z,fun _ => ⟨a1,a2,a3,a4,a5,a6,a7⟩⟩
    · exact ⟨(⟨(0,1,1/2),by norm_num⟩,⟨(0,1,1/2),by norm_num⟩),X,fun h => absurd h hi⟩
  choose c Z hZ using hz
  obtain ⟨X₁,b1,b2,b3⟩ := hX F c Z (fun i hi => (hZ i hi).1) (fun i hi => ⟨(hZ i hi).2.2.2.1,(hZ i hi).2.2.2.2.1,(hZ i hi).2.2.2.2.2.1⟩)
    (η/2) (half_pos hη)
  have hX₁ : Nice X₁ Y := by
    by_contra h
    exact b1 (Or.inr h)
  have hk := h₅ Y ι L hL X X₁ s t hXn hX₁ hT hX'.2.2.1 hX'.2.2.2.1 F c b2 fun i hi => ⟨(hZ i hi).1,(b3 i hi).1,(b3 i hi).2.1,
    (hF i hi).2.2.2.2.2.2 _ _ (hZ i hi).2.1 (hZ i hi).1.2.2.le (hZ i hi).2.2.1⟩
  refine ⟨X₁,fun h => b1 (Or.inl h),hclose X₁ hX₁.ord b2 fun i hi => ?_,hk⟩
  have := IGBlueprint.Lib.fd_triangle (ch Y (L i) X') (Z i) (ch Y (L i) X₁)
  have h7 := (hZ i hi).2.2.2.2.2.2
  have h8 := (b3 i hi).2.2
  linarith

/-- The countable family of balls. -/
def ball (n : ℕ) : Set Curve := {B | (TopologicalSpace.denseSeq Curve n.unpair.1).fd B < 1/((n.unpair.2 : ℝ)+1)}

theorem ball_open {n : ℕ} {A : Curve} (h : A ∈ ball n) : ∃ ε > 0, ∀ B, A.fd B < ε → B ∈ ball n := by
  refine ⟨_,sub_pos.2 h,fun B hB => ?_⟩
  have := IGBlueprint.Lib.fd_triangle (TopologicalSpace.denseSeq Curve n.unpair.1) A B
  have h' : (TopologicalSpace.denseSeq Curve n.unpair.1).fd A < 1/((n.unpair.2 : ℝ)+1) := h
  show (TopologicalSpace.denseSeq Curve n.unpair.1).fd B < 1/((n.unpair.2 : ℝ)+1)
  linarith

theorem exists_ball (A : Curve) {ε : ℝ} (hε : 0 < ε) : ∃ n, A ∈ ball n ∧ ∀ B ∈ ball n, A.fd B < ε := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.1 (TopologicalSpace.denseRange_denseSeq Curve A) (1/((m : ℝ)+1)) (by positivity)
  have hi' : A.fd (TopologicalSpace.denseSeq Curve i) < 1/((m : ℝ)+1) := hi
  refine ⟨Nat.pair i m,?_,fun B hB => ?_⟩
  · simp only [ball,mem_ofPred_eq,Nat.unpair_pair]
    rwa [IGBlueprint.Lib.fd_comm]
  · simp only [ball,mem_ofPred_eq,Nat.unpair_pair] at hB
    have := IGBlueprint.Lib.fd_triangle A (TopologicalSpace.denseSeq Curve i) B
    linarith

/-- A disintegration for the exchanged pair. -/
theorem given_swap {P : Measure DirectedPair} {K : Curve → Measure Curve} (hm : Measurable K) (h : Given P Prod.snd Prod.fst K) :
    Given (P.map Prod.swap) Prod.fst Prod.snd K := by
  have e : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := Measure.map_map measurable_fst measurable_swap
  refine ⟨measurable_fst.aemeasurable,measurable_snd.aemeasurable,hm.aemeasurable,by rw [e]; exact h.2.2.2.1,fun A B hA hB => ?_⟩
  rw [show {ω : DirectedPair | ω.1 ∈ A ∧ ω.2 ∈ B} = Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B from rfl,
    Measure.map_apply measurable_swap ((measurable_fst hA).inter (measurable_snd hB)),
    setLIntegral_map (f := fun z : DirectedPair => K z.1 B) (measurable_fst hA) (((Measure.measurable_coe hB).comp hm).comp measurable_fst) measurable_swap]
  exact h.2.2.2.2 A B hA hB

/-- A null-measurable event of the first path is a Borel event up to a null set. -/
theorem event_fst {P : Measure DirectedPair} [IsFiniteMeasure P] {T : Set Curve} (hT : NullMeasurableSet {x : DirectedPair | x.1 ∈ T} P) :
    ∃ T', MeasurableSet T' ∧ ∀ᵐ x ∂P, x.1 ∈ T ↔ x.1 ∈ T' := by
  have hTa : AEMeasurable (fun x : DirectedPair => T.indicator (fun _ => (1 : ℝ)) x.1) P :=
    (aemeasurable_const (b := (1 : ℝ))).indicator₀ hT
  obtain ⟨t,ht,hte⟩ := N77_5Second.aemeasurable_fst P (T.indicator fun _ => (1 : ℝ)) hTa
  refine ⟨t ⁻¹' {1},ht (measurableSet_singleton 1),?_⟩
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hte] with x hx
  rw [mem_preimage,←hx,mem_singleton_iff]
  by_cases h : x.1 ∈ T <;> simp [h]

/-- **Support of the first path given the second one, under almost every conditional law given the retained data.** -/
theorem support_first_of (h₁ : CutMeasStep) (h₂ : ChordStep) (h₃ : RerouteStep) (h₄ : LensStep) (h₅ : KeepStep) (h₆ : ResampleStep)
    (p : PairParameters) (hp : p.good) (P : Measure DirectedPair) (hP : OrderedResampling p P) (s t : ℝ)
    (hg : ∀ᵐ x ∂P, stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1))
    (hR : AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P) (hT : NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P)
    (K : Kernel Data DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t) ⊗ₘ K) =
      (P.restrict {x | singleEnds x.1 s t}).map fun x => (retainedPair x.1 s t, x)) :
    ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t),
      Conditional (K w) Prod.snd Prod.fst fun Y M => ∀ X, keepsStubs w.1 (invertedReverse w.2.1) w.2.2 (X,Y) → supportAt M X := by
  have := hP.1
  have hq := swap_good hp
  obtain ⟨W',hW',hWe⟩ := N77_5Second.aemeasurable_fst P (fun A => retainedPair A s t) hR
  obtain ⟨T',hT',hTe⟩ := event_fst (T := {A | singleEnds A s t}) hT
  have hWe' : ∀ᵐ x ∂P, retainedPair x.1 s t = W' x.1 := ae_of_ae_map measurable_fst.aemeasurable hWe
  obtain ⟨K₀,hK₀,hC₀⟩ := hP.2.2.2
  obtain ⟨K₁,m1,m2,m3,m4⟩ := given_borel hK₀
  have hC₁ : ∀ᵐ x ∂P, pairComponents p.swap x.2 (K₁ x.2) := by
    filter_upwards [m4,ae_of_ae_map measurable_snd.aemeasurable hC₀] with x h1 h2
    rw [h1]; exact h2
  let κ₁ : Kernel Curve Curve := ⟨K₁,m1⟩
  have : IsMarkovKernel κ₁ := ⟨m2⟩
  have : Nonempty Curve := ⟨Curve.const pole⟩
  set P' := P.map Prod.swap with hP'
  have : IsProbabilityMeasure P' := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hG : Given P' Prod.fst Prod.snd κ₁ := given_swap m1 m3
  have hPd : P' = P'.map Prod.fst ⊗ₘ κ₁ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB,setLIntegral_map hA (κ₁.measurable_coe hB) measurable_fst]
    exact hG.2.2.2.2 A B hA hB
  have hfst : P'.map Prod.fst = P.map Prod.snd := Measure.map_map measurable_fst measurable_swap
  have hord : ∀ᵐ x ∂P, Ordered x := by
    refine ordered_ae (p := p) ?_
    exact hP.2.2.1
  -- the exceptional events are null in almost every fibre
  have down : ∀ q : DirectedPair → Prop, (∀ᵐ x ∂P, q x) → ∀ᵐ Y ∂P'.map Prod.fst, ∀ᵐ X ∂κ₁ Y, q (X,Y) := by
    intro q hq
    refine Measure.ae_ae_of_ae_compProd (p := fun z : DirectedPair => q (z.2,z.1)) ?_
    rw [←hPd]
    have e : MeasurableEquiv.prodComm (α := Curve) (β := Curve) = (Prod.swap : DirectedPair → DirectedPair) := rfl
    have : P'.map Prod.swap = P := by
      rw [hP',Measure.map_map measurable_swap measurable_swap,Prod.swap_swap_eq,Measure.map_id]
    exact ae_of_ae_map (f := Prod.swap) (p := q) measurable_swap.aemeasurable (by rw [this]; exact hq)
  have hQe : P.restrict {x | singleEnds x.1 s t} = P.restrict {x | x.1 ∈ T'} := Measure.restrict_congr_set (hTe.mono fun x h => propext h)
  have hWr : ∀ᵐ x ∂P.restrict {x : DirectedPair | x.1 ∈ T'}, retainedPair x.1 s t = W' x.1 := ae_restrict_of_ae hWe'
  have e1 : (P.restrict {x | singleEnds x.1 s t}).map (fun x => retainedPair x.1 s t) = (P.restrict {x | x.1 ∈ T'}).map fun x => W' x.1 := by
    rw [hQe]; exact Measure.map_congr hWr
  have e2 : (P.restrict {x | singleEnds x.1 s t}).map (fun x => (retainedPair x.1 s t,x)) =
      (P.restrict {x | x.1 ∈ T'}).map fun x => (W' x.1,x) := by
    rw [hQe]; exact Measure.map_congr (hWr.mono fun x h => by simp only [h])
  rw [e1,e2] at hK
  rw [e1]
  have e3 : P'.restrict {z | z.2 ∈ T'} = (P.restrict {x | x.1 ∈ T'}).map Prod.swap := by
    exact Measure.restrict_map measurable_swap (measurable_snd hT')
  have mW : Measurable fun z : DirectedPair => W' z.2 := hW'.comp measurable_snd
  have e4 : ((P'.restrict {z | z.2 ∈ T'}).map fun z => W' z.2) = (P.restrict {x | x.1 ∈ T'}).map fun x => W' x.1 := by
    rw [e3]; exact Measure.map_map mW measurable_swap
  have hK' : (((P'.restrict {z | z.2 ∈ T'}).map fun z => W' z.2) ⊗ₘ K.map Prod.swap) = (P'.restrict {z | z.2 ∈ T'}).map fun z => (W' z.2,z) := by
    rw [e4,Measure.compProd_map measurable_swap,hK,e3]
    have a1 : ((P.restrict {x : DirectedPair | x.1 ∈ T'}).map fun x => (W' x.1,x)).map (Prod.map id Prod.swap) =
        (P.restrict {x : DirectedPair | x.1 ∈ T'}).map fun x => (W' x.1,x.swap) :=
      Measure.map_map (by fun_prop) ((hW'.comp measurable_fst).prodMk measurable_id)
    have a2 : ((P.restrict {x : DirectedPair | x.1 ∈ T'}).map Prod.swap).map (fun z => (W' z.2,z)) =
        (P.restrict {x : DirectedPair | x.1 ∈ T'}).map fun x => (W' x.1,x.swap) := Measure.map_map (mW.prodMk measurable_id) measurable_swap
    exact a1.trans a2.symm
  have : IsMarkovKernel (K.map (Prod.swap : DirectedPair → DirectedPair)) := Kernel.IsMarkovKernel.map _ measurable_swap
  have hj := joint hG hW' hT' (O := ball) (fun n => N77_5Second.measurableSet_fd _ _) ana_keep (fun κ _ hnull => ?_) hK'
  · rw [e4] at hj
    filter_upwards [hj] with w hw
    rw [Kernel.map_apply _ measurable_swap] at hw
    obtain ⟨M,hM,hMs⟩ := cond_swap hw
    refine ⟨M,hM,hMs.mono fun Y hY X hX ε hε => ?_⟩
    obtain ⟨n,h1,h2⟩ := exists_ball X hε
    exact ⟨ball n,N77_5Second.measurableSet_fd _ _,h2,pos_iff_ne_zero.2 (hY X ⟨hX.1,hX.2.1,hX.2.2.2.2.1,hX.2.2.2.2.2.1,
      (ordered_iff _).2 ⟨_,_,hX.2.2.2.2.2.2.2⟩⟩ n h1)⟩
  · have hcY : ∀ᵐ Y ∂P'.map Prod.fst, pairComponents p.swap Y (κ₁ Y) := by
      filter_upwards [down _ hC₁] with Y hY
      exact hY.exists.choose_spec
    filter_upwards [hnull,hcY,down _ (hord.and hg),down _ (hTe.and hWe')] with Y k1 k2 k3 k4
    have k5 := fibre h₁ h₂ h₃ h₄ h₅ h₆ hq k2 (s := s) (t := t) (k3.mono fun X hX => ⟨hX.1,hX.2.1,hX.2.2⟩) (measure_union_null k1 (ae_iff.1 k4))
    filter_upwards [k5,k4] with X a1 a2 hX X' hX' n hn h0
    obtain ⟨ε,hε,hb⟩ := ball_open hn
    obtain ⟨X₁,b1,b2,b3,b4⟩ := a1 (a2.1.2 hX) X' (by rw [a2.2]; exact hX') ε hε
    refine b1 (Or.inl ?_)
    have hx : (X₁ ∈ {A | singleEnds A s t} ↔ X₁ ∈ T') ∧ retainedPair X₁ s t = W' X₁ := by
      by_contra h
      exact b1 (Or.inr h)
    refine ⟨hx.1.1 b3,n,?_,hb X₁ b2⟩
    rw [←hx.2,b4,a2.2]
    exact h0

end IGBlueprint.Lib.N77_5FinFst
