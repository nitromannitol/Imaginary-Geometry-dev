import IGBlueprint.Lib.N78_MhgFwd

/-!
# Node 78.1, the graph of the flow law: codes give the clause `FlowPart`

`bwd`: a law with codes for which `Geo` and `Lws` hold has `FlowPart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)
open IGBlueprint.E3 (HeldPath FlowPart)
open IGBlueprint.Lib.N61_1 (wdil)
open IGBlueprint.Lib.N79_1Rul (complete IsLast)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)

namespace IGBlueprint.Lib.N78_Mhg

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {s : Bool} {D : Chamber} {ν : Measure Curve}

/-- **Each complete chamber has a used index.** -/
theorem index_of (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) {b : Bc} {l : Lc} {k : ℕ → Kc} (g : Geo p s I A b l k)
    (hD : D ∈ complete I A s) : ∃ n, (k n).1.1 = true ∧ ch (k n).1.2 = D := by
  have hreg := (N79_1Rul.chart_strip hD.1.2.1).1.1.1.2.1
  have hsub : D.U ⊆ I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) := by
    obtain ⟨z, hz, e⟩ := hD.1.1
    rw [e]; exact connectedComponentIn_subset _ _
  obtain ⟨x, hx⟩ := hreg.2.nonempty
  obtain ⟨z, -, hzx⟩ := hD.1.2.2.1 hx
  have ho : IsOpen (pt ⁻¹' D.U) := hreg.1.preimage OnePoint.continuous_coe
  obtain ⟨-, hi, i, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ ho ⟨z, by show pt z ∈ D.U; rw [hzx]; exact hx⟩
  have hi : pt (qd i) ∈ D.U := hi
  rcases g.cov i (hsub hi) with h | ⟨n, hn, h⟩ | h
  · exfalso
    have h1 := comp_same hD.1.1 g.last.1.1.1 hi (inH_iff.1 h)
    have h2 := (N79_1Rul.Nea.ends_closure g.last.1.1.2.1).2
    rw [← h1] at h2
    exact disjoint_left.1 hD.2 h2 g.last.2
  · refine ⟨n, hn, ?_⟩
    obtain ⟨h3, h4⟩ := g.act n hn
    exact same_marks hI o ⟨h3.1, (off_iff hI o h3.1).2 h4⟩ hD (comp_same h3.1.1 hD.1.1 (inH_iff.1 h) hi)
  · exact absurd hi (esc_off hD.1 h)

theorem bwd (hp : p.good) (hI : I.marked) (o : HeldPath I A s) [IsProbabilityMeasure ν] {b : Bc} {l : Lc} {k : ℕ → Kc} (g : Geo p s I A b l k)
    (L : Lws p s I A ν l k) : FlowPart I p A s ν := by
  classical
  obtain ⟨A', o⟩ := o
  have hq : 0 < p.q := hp.1.1
  have hcnt : Countable (complete I A s) := (N78_Mhd.countable_disks hI o).to_subtype
  choose n hn hch using fun D : complete I A s => index_of hI o g D.2
  have hF : ∀ D : complete I A s, StripChart (ext (k (n D)).1.2) D.1.U D.1.enter D.1.leave := fun D => by
    have h := (g.act _ (hn D)).1.2
    rwa [hch D] at h
  choose a ha he using fun D : complete I A s => exists_dil D.2.1.2.1 (far_pole hI o D.2.1) (hF D)
  have h0 : ∀ D, (k (n D)).1.2 o0 = D.1.enter := fun D => congrArg Chamber.enter (hch D)
  have h1 : ∀ D, (k (n D)).1.2 o1 = D.1.leave := fun D => congrArg Chamber.leave (hch D)
  let G : Chamber → Curve → HField := fun D => if h : D ∈ complete I A s then dilField (ha ⟨D, h⟩) ∘ fun B => uni ((k (n ⟨D, h⟩)).2.2, B)
    else fun _ => uni (fun _ _ => 0, Curve.const pole)
  have hG : ∀ D : complete I A s, G D.1 = dilField (ha D) ∘ fun B => uni ((k (n D)).2.2, B) := fun D => dite_eq_left D.2
  -- the last chamber
  set D₀ := ch l.1.1 with hD₀
  have hd := g.last.1.1
  have hF₀ : StripChart (ext l.1.1) D₀.U D₀.enter D₀.leave := g.last.1.2
  obtain ⟨a₀, ha₀, he₀⟩ := exists_dil hd.2.1 (far_pole hI o hd) hF₀
  have hT := (trm_iff hI g.rdg (fre_ne g.fre)).2 ⟨_, g.trm⟩
  have hwo : l.2.1.ordered := hT.1.1
  have hv : I.word p s A D₀ = wdil a₀ (wd p s I (l.1.1 o0) l.1.2) := word_of hd.2.1 ha₀ he₀ g.ptl
  refine ⟨⟨G, ?_, ?_⟩, ⟨D₀, hd, ⟨D₀.leave, (N79_1Rul.Nea.ends_closure hd.2.1).2, g.last.2⟩, wdil a₀ l.2.1, term_of ha₀ he₀ hv hT, ?_⟩, ?_, L.ord⟩
  · intro D hD
    have h2 := L.flw _ (hn ⟨D, hD⟩)
    have h3 : I.word p s A D = wdil (a ⟨D, hD⟩) (wd p s I ((k (n ⟨D, hD⟩)).1.2 o0) (k (n ⟨D, hD⟩)).2.1) := by
      rw [h0]
      refine word_of hD.1.2.1 (ha ⟨D, hD⟩) (he ⟨D, hD⟩) ?_
      rw [← show (k (n ⟨D, hD⟩)).1.2 o0 = D.enter from h0 ⟨D, hD⟩]; exact g.pts _ (hn ⟨D, hD⟩)
    have h4 := flow_of hq hD.1.2.1 (hF ⟨D, hD⟩) (ha ⟨D, hD⟩) (he ⟨D, hD⟩) h2
    rw [← h3, ← hG ⟨D, hD⟩] at h4
    exact h4
  · show iIndepFun (fun D : complete I A s => fun B => (D.val.piece B, G D.val B)) ν
    have h2 := (free_iff (ν := ν) (fun n => (k n).1.1 = true) (fun n B => (B.between ((k n).1.2 o0) ((k n).1.2 o1), uni ((k n).2.2, B)))
        (Curve.const pole, uni (fun _ _ => 0, Curve.const pole))).1 L.ind
    have hinj : Function.Injective fun D : complete I A s => (⟨n D, hn D⟩ : {n // (k n).1.1 = true}) := fun D D' h => by
      have h3 : n D = n D' := congrArg Subtype.val h
      exact Subtype.ext (by rw [← hch D, ← hch D', h3])
    have h5 := (h2.precomp hinj).comp (fun D x => (x.1, dilField (ha D) x.2)) fun D =>
      measurable_fst.prodMk ((measurable_dilField (ha D)).comp measurable_snd)
    refine (iIndepFun_congr fun D => Eventually.of_forall fun B => ?_).1 h5
    show (B.between ((k (n D)).1.2 o0) ((k (n D)).1.2 o1), dilField (ha D) (uni ((k (n D)).2.2, B))) = (D.1.piece B, G D.1 B)
    rw [hG D, h0, h1]; rfl
  · have hL : (inChart D₀.chart (chordal p.q (wdil a₀ l.2.1))).map (fun B => B.through I.oneEdge) = Lw p.q I.modulus l.1.1 l.2.1 := by
      rw [law_dil hq hwo hd.2.1 ha₀ he₀, lw_eq g.fre hwo]
    show Given ν (fun B => B.through {D₀.enter}) (fun B => B.after (B.through {D₀.enter})) fun _ => (inChart D₀.chart (chordal p.q (wdil a₀ l.2.1))).map (fun B => B.through I.oneEdge)
    rw [hL]
    exact (given_iff (upto_meas measurable_id measurable_const) (past_meas measurable_id measurable_const)).2 ⟨lw_prob hq _ _ _, L.rst⟩
  · have h2 : ∀ᵐ B ∂ν, ∀ D D' : complete I A s, D ≠ D' → D.1.prior D'.1 B ∨ D'.1.prior D.1 B := by
      refine ae_all_iff.2 fun D => ae_all_iff.2 fun D' => ?_
      by_cases h : D = D'
      · exact Eventually.of_forall fun B h' => absurd h h'
      · have h3 := L.bef (n D) (n D') (fun h' => h (Subtype.ext (by rw [← hch D, ← hch D', h']))) (hn D) (hn D')
        rw [hch, hch] at h3
        exact h3.mono fun B hB _ => hB
    exact h2.mono fun B hB D hD C hC hne => hB ⟨D, hD⟩ ⟨C, hC⟩ fun h => hne (congrArg Subtype.val h)

end IGBlueprint.Lib.N78_Mhg
