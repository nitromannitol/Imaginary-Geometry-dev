import IGBlueprint.Lib.N78_MxpCLas
import IGBlueprint.Lib.N78_MxpCSee
import IGBlueprint.Lib.N78_MxpCPoc
import IGBlueprint.Lib.N78_MugEx
import IGBlueprint.Lib.N78_MtoFin

/-!
# Node 78.1, `chambers_exist`: the laws of the pieces, and `chambers_exist`

Taken over from the other group, `proposals/w1-decorlaw-root/DL78/PiecesChambers.lean`, commit 949428d3, proofs unchanged, under another name space.
Changed: the word of the last chamber is a tight one (`terminalWord_exists`, `terminal_law`), as `Canon` asks now.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped Real Topology
open Filter

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd AnnularCut

attribute [-instance] IGBlueprint.curveTopology

/-- F2: the pieces of the moving path in the chambers, one chamber for each domain, are independent chordal curves; the word of the last one is tight. -/
theorem chamber_laws (I : AnnularCut) (p : PairParameters) (hp : p.good) (A : Curve) (s : Bool)
    (hI : I.marked) (hA : HeldPath I A s) (G : ChamberGeometry I A s) (ν : Measure Curve) [IsProbabilityMeasure ν] (h : FlowPart I p A s ν) :
    ∃ (ι : Type) (_ : Countable ι) (D : ι → Chamber) (w : ι → Word) (X : ι → Curve → Curve),
      (∀ i, D i ∈ I.disks A s) ∧ (∀ E ∈ I.disks A s, ∃ i, (D i).U = E.U) ∧
      Pairwise (fun i j => (D i).U ≠ (D j).U) ∧ (∀ i, (w i).ready) ∧
      (∀ i, (Disjoint (closure (D i).U) I.oneEdge ∧ w i = I.word p s A (D i)) ∨
        ((closure (D i).U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p s A (D i) (w i) ∧ TightWord (w i))) ∧
      (∀ i, Measurable (X i)) ∧ iIndepFun X ν ∧
      (∀ i, ν.map (X i) = (paired p.q (w i)).map (fun x => x.1.through (cellStop I (D i)))) ∧
      ∀ i, ∀ᵐ B ∂ν, X i B = cellPiece I (D i) B := by
  classical
  have hq : 0 < p.q := hp.1.1
  obtain ⟨⟨Gf, hGf, hind⟩, ⟨D0, hD0, e0, w1, hw1, hgiv⟩, -, hord⟩ := h
  obtain ⟨w0, hw0, hw0t⟩ := terminalWord_exists p hp I hI A s hA D0 hD0 e0
  rw [terminal_law p hp I hI A s hA D0 D0 hD0 hD0 e0 e0 w1 w0 hw1 hw0] at hgiv
  have hcount : Countable ((fun D : Chamber => D.U) '' I.disks A s) := G.countable.to_subtype
  have hex : ∀ i : (fun D : Chamber => D.U) '' I.disks A s, ∃ E ∈ I.disks A s, E.U = i.1 := fun i => i.2
  set Dc : (fun D : Chamber => D.U) '' I.disks A s → Chamber :=
    fun i => if i.1 = D0.U then D0 else (hex i).choose with hDc
  have Dmem : ∀ i, Dc i ∈ I.disks A s := by
    intro i
    by_cases k : i.1 = D0.U
    · simp only [hDc, if_pos k]; exact hD0
    · simp only [hDc, if_neg k]; exact (hex i).choose_spec.1
  have DU : ∀ i, (Dc i).U = i.1 := by
    intro i
    by_cases k : i.1 = D0.U
    · simp only [hDc, if_pos k]; exact k.symm
    · simp only [hDc, if_neg k]; exact (hex i).choose_spec.2
  set Q : (fun D : Chamber => D.U) '' I.disks A s → Prop := fun i => Disjoint (closure (Dc i).U) I.oneEdge with hQ
  have term : ∀ i, ¬ Q i → Dc i = D0 := by
    intro i k
    have ne : (closure (Dc i).U ∩ I.oneEdge).Nonempty := not_disjoint_iff_nonempty_inter.1 k
    have e := (G.last _ (Dmem i) _ hD0 ne e0).1
    have : i.1 = D0.U := (DU i).symm.trans e
    simp only [hDc, if_pos this]
  have not0 : ∀ i, Q i → i.1 ≠ D0.U := by
    intro i k he
    have : Dc i = D0 := by simp only [hDc, if_pos he]
    simp only [hQ, this] at k
    exact (not_disjoint_iff_nonempty_inter.2 e0) k
  set w : (fun D : Chamber => D.U) '' I.disks A s → Word :=
    fun i => if Q i then I.word p s A (Dc i) else w0 with hw
  have wr : ∀ i, (w i).ready := by
    intro i
    by_cases k : Q i
    · simp only [hw, if_pos k]
      have o : (I.word p s A (Dc i)).ordered := (hGf (Dc i) ⟨Dmem i, k⟩).1
      exact IGBlueprint.Lib.N5_2Fin.ready_of_cum o (fun side => word_gt p hp s I A (Dc i) side le_rfl)
    · simp only [hw, if_neg k]; exact hw0.1
  have hq0 := hw0.1.1
  set K : Set Sph := closure half with hK
  set L : Set Sph := D0.chart '' K with hL
  set g0 := InverseOn D0.chart K with hg0
  have hKc : IsCompact K := isClosed_closure.isCompact
  set F : Measure Curve := (inChart D0.chart (chordal p.q w0)).map (fun B => B.through I.oneEdge) with hF
  obtain ⟨mT0, FL, hLc, lawT⟩ := last_law I hq D0 hD0.2.1 (G.nopole D0 hD0) w0 hq0
  have mthS : Measurable (fun c : Curve => c.through (cellStop I D0)) := IGBlueprint.Lib.N2_9.measurable_through (G.closed D0 hD0)
  have hprobF : ∀ᵐ x ∂ν.map (fun B => B.through {D0.enter}), IsProbabilityMeasure F := hgiv.2.2.2.1
  have mpast : AEMeasurable (fun B : Curve => B.through {D0.enter}) ν := hgiv.1
  have mafter : AEMeasurable (fun B : Curve => B.after (B.through {D0.enter})) ν := hgiv.2.1
  have : IsProbabilityMeasure (ν.map (fun B => B.through {D0.enter})) := (Measure.isProbabilityMeasure_map_iff mpast).2 inferInstance
  have Fp : IsProbabilityMeasure F := hprobF.exists.choose_spec
  have hrect : ∀ (a b : Set Curve), MeasurableSet a → MeasurableSet b →
      ν {B | B.through {D0.enter} ∈ a ∧ B.after (B.through {D0.enter}) ∈ b} =
        F b * ν ((fun B => B.through {D0.enter}) ⁻¹' a) := by
    intro a b ha hb
    rw [hgiv.2.2.2.2 a b ha hb, lintegral_const, Measure.restrict_apply_univ]
  have lawafter : ν.map (fun B => B.after (B.through {D0.enter})) = F := by
    refine Measure.ext fun b hb => ?_
    have := hrect univ b MeasurableSet.univ hb
    simp only [mem_univ, true_and, preimage_univ, measure_univ, mul_one] at this
    rw [Measure.map_apply_of_aemeasurable mafter hb]
    exact this
  have afterL : ∀ᵐ B ∂ν, (B.after (B.through {D0.enter})).trace ⊆ L := by
    have m : MeasurableSet {c : Curve | c.trace ⊆ L} :=
      (IGBlueprint.Lib.N17_2Chart.isClosed_traceIn hLc).measurableSet
    have : ∀ᵐ c ∂F, c.trace ⊆ L := FL
    rw [← lawafter] at this
    exact ae_of_ae_map mafter this
  -- the pieces
  set Y : (fun D : Chamber => D.U) '' I.disks A s → Curve → Curve := fun i B =>
    if Q i then graphPath p.q (w i) (Gf (Dc i) B)
    else IGBlueprint.Lib.N14_4.mapOnTrace L g0 (B.after (B.through {D0.enter})) with hY
  have mgraph : ∀ i, Measurable (graphPath p.q (w i)) := fun i =>
    (IGBlueprint.Lib.N5_4.fieldGraph_graphPath hq (wr i).1).1
  have mY : ∀ i, AEMeasurable (Y i) ν := by
    intro i
    by_cases k : Q i
    · have e : Y i = fun B => graphPath p.q (w i) (Gf (Dc i) B) := funext fun B => if_pos k
      rw [e]
      exact (mgraph i).comp_aemeasurable (hGf (Dc i) ⟨Dmem i, k⟩).2.1.1
    · have e : Y i = fun B => IGBlueprint.Lib.N14_4.mapOnTrace L g0 (B.after (B.through {D0.enter})) :=
        funext fun B => if_neg k
      rw [e]; exact mT0.comp_aemeasurable mafter
  set X : (fun D : Chamber => D.U) '' I.disks A s → Curve → Curve := fun i => (mY i).mk (Y i) with hX
  have XY : ∀ i, Y i =ᵐ[ν] X i := fun i => (mY i).ae_eq_mk
  -- the interior pieces
  have inner : ∀ i, Q i → ∀ᵐ B ∂ν, X i B = ((Dc i).piece B).map (InverseOn (Dc i).chart (closure half)) := by
    intro i k
    filter_upwards [XY i, (hGf (Dc i) ⟨Dmem i, k⟩).2.2] with B hB h2
    rw [← hB, h2]
    simp only [hY, hw, if_pos k]
  have lastp : ∀ i, ¬ Q i → ∀ᵐ B ∂ν, X i B = (B.after (B.through {D0.enter})).map g0 := by
    intro i k
    filter_upwards [XY i, afterL] with B hB h2
    rw [← hB]
    simp only [hY, if_neg k]
    exact IGBlueprint.Lib.N14_4.mapOnTrace_apply h2
  have intinj : ∀ a b, Dc a = Dc b → a = b := fun a b k =>
    Subtype.ext ((DU a).symm.trans ((congrArg (fun D : Chamber => D.U) k).trans (DU b)))
  have indep : iIndepFun X ν := by
    set past : Curve → Curve := fun B => B.through {D0.enter} with hpast
    set after : Curve → Curve := fun B => B.after (B.through {D0.enter}) with hafter
    set H : (fun D : Chamber => D.U) '' I.disks A s → Curve → Curve := fun i c =>
      IGBlueprint.Lib.N14_4.mapOnTrace (closure (Dc i).U) (InverseOn (Dc i).chart K)
        (c.between (Dc i).enter (Dc i).leave) with hH
    have mB : ∀ x y : Sph, Measurable (fun c : Curve => c.between x y) := by
      intro x y
      have m1 : Measurable (fun c : Curve => c.firstTime {x}) :=
        IGBlueprint.Lib.N2_9.measurable_firstTime isClosed_singleton
      have m2 : Measurable (fun c : Curve => c.firstTime {y}) :=
        IGBlueprint.Lib.N2_9.measurable_firstTime isClosed_singleton
      exact IGBlueprint.Lib.CurveMeas.measurable_part.comp (measurable_id.prodMk (m1.prodMk m2))
    have mH : ∀ i, Measurable (H i) := by
      intro i
      have h : StripChart (Dc i).chart (Dc i).U (Dc i).enter (Dc i).leave :=
        Classical.epsilon_spec (Dmem i).2.1
      have hL' : (Dc i).chart '' K = closure (Dc i).U := chart_image (Dmem i).2.1
      have cp : IsCompact (closure (Dc i).U) := hL' ▸ hKc.image_of_continuousOn h.1.1.2
      have co : ContinuousOn (InverseOn (Dc i).chart K) (closure (Dc i).U) :=
        hL' ▸ IGBlueprint.Lib.N14_1.continuousOn_inverseOn hKc h.1.1.2 h.2
      exact (IGBlueprint.Lib.N14_4.measurable_mapOnTrace cp co).comp (mB (Dc i).enter (Dc i).leave)
    have intH : ∀ i, Q i → X i =ᵐ[ν] H i ∘ past := by
      intro i k
      filter_upwards [inner i k, hord] with B h1 ho
      have b := G.before B ho (Dc i) (Dmem i) k D0 hD0 e0
      have tr : ((Dc i).piece (B.through {D0.enter})).trace ⊆ closure (Dc i).U := by
        rw [b.1]; exact b.2
      rw [h1, ← b.1]
      exact (IGBlueprint.Lib.N14_4.mapOnTrace_apply tr).symm
    have ipa : ∀ a b : Set Curve, MeasurableSet a → MeasurableSet b →
        ν (past ⁻¹' a ∩ after ⁻¹' b) = ν (past ⁻¹' a) * ν (after ⁻¹' b) := by
      intro a b ha hb
      have e1 : ν (after ⁻¹' b) = F b := by
        rw [← lawafter, Measure.map_apply_of_aemeasurable mafter hb]
      rw [e1, mul_comm]
      exact hrect a b ha hb
    have hI : iIndepFun (fun i : {i // Q i} => X i.1) ν := by
      set j : {i // Q i} → {D ∈ I.disks A s | Disjoint (closure D.U) I.oneEdge} :=
        fun i => ⟨Dc i.1, Dmem i.1, i.2⟩ with hj
      have ji : Function.Injective j := fun a b k =>
        Subtype.ext (intinj _ _ (congrArg Subtype.val k))
      have h1 := (hind.precomp ji).comp (fun i => graphPath p.q (w i.1) ∘ Prod.snd)
        (fun i => (mgraph i.1).comp measurable_snd)
      refine h1.congr fun i => ?_
      refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun B => ?_) (XY i.1)
      exact (if_pos i.2).symm
    set i0 : (fun D : Chamber => D.U) '' I.disks A s := ⟨D0.U, D0, hD0, rfl⟩ with hi0
    have other : ∀ i, i ≠ i0 → Q i := by
      intro i ne
      by_contra k
      exact ne (Subtype.ext ((DU i).symm.trans (congrArg (fun D : Chamber => D.U) (term i k))))
    have k0 : ¬ Q i0 := by
      have e : Dc i0 = D0 := by simp only [hDc, hi0, if_pos]
      simp only [hQ, e]
      exact not_disjoint_iff_nonempty_inter.2 e0
    refine indep_last (i0 := i0) (past := past) (after := after) mT0 mH intH ?_ other ipa hI
    refine (XY i0).symm.trans (Filter.Eventually.of_forall fun B => ?_)
    exact if_neg k0
  refine ⟨_, hcount, Dc, w, X, Dmem, fun E hE => ⟨⟨E.U, E, hE, rfl⟩, DU _⟩,
    fun a b hab k => hab (Subtype.ext ((DU a).symm.trans (k.trans (DU b)))), wr, fun i => ?_,
    fun i => (mY i).measurable_mk, indep, fun i => ?_, fun i => ?_⟩
  · by_cases k : Q i
    · exact Or.inl ⟨k, by simp only [hw, if_pos k]⟩
    · refine Or.inr ⟨not_disjoint_iff_nonempty_inter.1 k, ?_⟩
      have e : w i = w0 := by simp only [hw, if_neg k]
      rw [e, term i k]; exact ⟨hw0, hw0t⟩
  · by_cases k : Q i
    · have hG := (hGf (Dc i) ⟨Dmem i, k⟩).2.1
      have e : X i =ᵐ[ν] graphPath p.q (w i) ∘ Gf (Dc i) := by
        refine (XY i).symm.trans (Filter.Eventually.of_forall fun B => ?_)
        exact if_pos k
      have gl := IGBlueprint.Lib.N5_4.hasLawOn_graphPath hq (wr i).1
      have eS : cellStop I (Dc i) = ∅ := by
        unfold cellStop
        have : closure (Dc i).U ∩ I.oneEdge = ∅ := disjoint_iff_inter_eq_empty.1 k
        rw [this, image_empty]
      have et : (fun x : Curve × HField => x.1.through (cellStop I (Dc i))) = Prod.fst := by
        funext x
        rw [eS]
        unfold Curve.through
        have : x.1.firstTime ∅ = 1 := by simp [Curve.firstTime]
        rw [this, IGBlueprint.Lib.N1_1.part_zero_one]
      have gp : (ν.map (Gf (Dc i))) = (w i).field p.q := by
        have e : w i = I.word p s A (Dc i) := by simp only [hw, if_pos k]
        rw [e]; exact hG.2
      rw [Measure.map_congr e, et, IGBlueprint.Lib.N15_6.paired_fst hq (wr i).1,
        ← AEMeasurable.map_map_of_aemeasurable (mgraph i).aemeasurable hG.1, gp]
      exact gl.2
    · have e0' : w i = w0 := by simp only [hw, if_neg k]
      have e : X i =ᵐ[ν] IGBlueprint.Lib.N14_4.mapOnTrace L g0 ∘ fun B => B.after (B.through {D0.enter}) := by
        refine (XY i).symm.trans (Filter.Eventually.of_forall fun B => ?_)
        exact if_neg k
      have et : (fun x : Curve × HField => x.1.through (cellStop I (Dc i)))
          = (fun c : Curve => c.through (cellStop I D0)) ∘ Prod.fst := by
        rw [term i k]; rfl
      rw [Measure.map_congr e, ← AEMeasurable.map_map_of_aemeasurable mT0.aemeasurable mafter, lawafter, e0', et,
        ← Measure.map_map mthS measurable_fst, IGBlueprint.Lib.N15_6.paired_fst hq hq0]
      exact lawT
  · by_cases k : Q i
    · refine (inner i k).mono fun B hB => ?_
      unfold cellPiece
      rw [if_pos k]; exact hB
    · refine (lastp i k).mono fun B hB => ?_
      have nk : ¬ Disjoint (closure (Dc i).U) I.oneEdge := k
      unfold cellPiece
      rw [if_neg nk, term i k]; exact hB

/-- F, from F0, F1, F2: the words of `chambers_exist`. -/
theorem chambers_exist_of (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      ∃ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1)) (fun B => pairDomain (z.1, pairAt j z.2.2 B))
          (κ (z.1, z.2.2))) (ch : C.ι → Chamber), Canon z.1 p z.2.2 (!j) C ch := by
  have hflow := ae_of_ae_map (μ := ρ) (f := fun z : Seen => (z.1, z.2.2))
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable hML.2.2.2.2
  filter_upwards [hflow, held_facts p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hz0 hpos
  obtain ⟨hI, hs, htr⟩ := hz0 hpos
  have := hML.2.1 (z.1, z.2.2)
  have hfl := hz hpos
  obtain ⟨B0, hB0⟩ : (Tests z.1 z.2.2 (!j)).Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  have G := chamber_geometry z.1 hI hs z.2.2 (!j) ⟨B0, hB0.2⟩
  have hord : ∀ᵐ B ∂κ (z.1, z.2.2), z.1.ordered (if !j then (z.2.2, B) else (B, z.2.2)) := by
    obtain ⟨-, -, -, h⟩ := hfl
    exact h
  obtain ⟨ι, hι, Dc, w, X, hD, hsurj, hne, hr, hw, hX, hind, hlaw, hXeq⟩ :=
    chamber_laws z.1 p hp z.2.2 (!j) hI ⟨B0, hB0.2.1⟩ G (κ (z.1, z.2.2)) hfl
  have hV : heldDomain (z.1.outer, z.1, z.2.1) = pt ⁻¹' (z.1.region \ inRegion z.1 z.2.2) := by
    exact congrArg (fun T => pt ⁻¹' T) htr
  have hW : ∀ B, pairDomain (z.1, pairAt j z.2.2 B) =
      pt ⁻¹' (z.1.region \ inRegion z.1 z.2.2) \ pt ⁻¹' inRegion z.1 B := by
    intro B
    unfold pairDomain pairAt
    cases j
    · show pt ⁻¹' (z.1.region \ (inRegion z.1 z.2.2 ∪ inRegion z.1 B)) = _
      rw [← diff_diff, preimage_diff]
    · show pt ⁻¹' (z.1.region \ (inRegion z.1 B ∪ inRegion z.1 z.2.2)) = _
      rw [union_comm, ← diff_diff, preimage_diff]
  have hU : (⋃ i, cellDomain z.1 (Dc i)) = ⋃ E ∈ z.1.disks z.2.2 (!j), cellDomain z.1 E := by
    refine Subset.antisymm (iUnion_subset fun i => subset_biUnion_of_mem (u := cellDomain z.1) (hD i))
      (iUnion₂_subset fun E hE => ?_)
    obtain ⟨i, hi⟩ := hsurj E hE
    have : cellDomain z.1 (Dc i) = cellDomain z.1 E := by unfold cellDomain; rw [hi]
    exact this ▸ subset_iUnion (fun i => cellDomain z.1 (Dc i)) i
  choose f hf hg hgf hfg using fun i => G.chart (Dc i) (hD i)
  have hmoved : ∀ᵐ B ∂κ (z.1, z.2.2), pairDomain (z.1, pairAt j z.2.2 B) =
      (heldDomain (z.1.outer, z.1, z.2.1) \ ⋃ i, cellDomain z.1 (Dc i)) ∪
        ⋃ i, cellDomain z.1 (Dc i) \ cellCoord z.1 (Dc i) ⁻¹' (pt ⁻¹' (X i B).trace) := by
    filter_upwards [hord, ae_all_iff.2 hXeq] with B hB hXB
    have hpiece : ∀ i x, x ∈ cellDomain z.1 (Dc i) →
        (x ∈ pt ⁻¹' inRegion z.1 B ↔ cellCoord z.1 (Dc i) x ∈ pt ⁻¹' (X i B).trace) := by
      intro i x hx
      have := Set.ext_iff.1 (G.piece B hB (Dc i) (hD i)) x
      rw [hXB i]
      exact ⟨fun h => (this.1 ⟨h, hx⟩).2, fun h => (this.2 ⟨hx, h⟩).1⟩
    rw [hW, hV]
    ext x
    constructor
    · rintro ⟨hxV, hxB⟩
      by_cases hx : x ∈ ⋃ i, cellDomain z.1 (Dc i)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨i, hi, fun h => hxB ((hpiece i x hi).2 h)⟩)
      · exact Or.inl ⟨hxV, hx⟩
    · rintro (⟨hxV, hx⟩ | hx)
      · exact ⟨hxV, fun h => hx (hU ▸ G.cover B hB ⟨h, hxV⟩)⟩
      · obtain ⟨i, hi, hn⟩ := mem_iUnion.1 hx
        exact ⟨G.sub (Dc i) (hD i) hi, fun h => hn ((hpiece i x hi).1 h)⟩
  refine ⟨{ ι := ι, countable := hι, w := w, ready := hr, S := fun i => cellStop z.1 (Dc i),
            closed := fun i => G.closed _ (hD i), U := fun i => cellDomain z.1 (Dc i),
            isOpen := fun i => G.isOpen _ (hD i),
            disj := fun a b hab => G.disj _ (hD a) _ (hD b) (hne hab),
            sub := fun i => hV ▸ G.sub _ (hD i), rest := by rw [hU, hV]; exact G.rest,
            f := f, g := fun i => cellCoord z.1 (Dc i), hf := hf, hg := hg, gf := hgf, fg := hfg,
            X := X, meas := hX, indep := hind, law := hlaw, moved := hmoved }, Dc, fun i => ?_⟩
  exact ⟨hD i, rfl, rfl, rfl, hw i, hXeq i⟩

/-- **`chambers_exist`** in the words of `N78_MhdWrd`, with `TightWord`. -/
theorem chambersExist : ChambersExist := fun p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML =>
  chambers_exist_of p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML

end IGBlueprint.Lib.N78_MxpB
