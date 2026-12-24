import IGBlueprint.Lib.N78_MufTal

/-!
# Node 78.1, `ObsStepJ`: the tail of the moving path after a lens

`Moves.trace_out`: the lift after the lens `m` is the closure of its chords in the later lenses. `exit_tail`: two moving paths with the same chords in the later lenses have the same
tail after the end of `m`. (`tail_fixed` of `N78_MufTal` is the same after the gate of `m`.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Myu

attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex Clk exists_clk)

local notation "I" => unitInterval

variable {A B B' : Curve} {m : ℕ}

/-- **The lift after the lens `m`.** -/
theorem trace_out (hB : Moves A B) (hW : Whole A) (hm : m ∈ lensIdx A) {σ τ : ℝ}
    (S : Span (lensAt A m) (relativeLift (heldLift A) B) σ τ) (hτ1 : τ < 1) :
    (fun x => pt (lineArc (relativeLift (heldLift A) B).pos x)) '' Icc τ 1 =
      closure (⋃ n ∈ {n | Later A m n}, ((relativeLift (heldLift A) B).packedLine.between (lensAt A n).entry (lensAt A n).exit).trace) := by
  have T := (N77_5Second.triple_of hB.lifts).1
  have hc := N77_2Fin.arc_cont (pl T.hb)
  have hsub : Icc τ 1 ⊆ I := Icc_subset_Icc S.t1.1 le_rfl
  refine subset_antisymm ?_ (closure_minimal ?_ (isCompact_Icc.image_of_continuousOn (hc.mono hsub)).isClosed)
  · rintro _ ⟨x, hx, rfl⟩
    have hd : x ∈ closure {y | y ∈ I ∧ ∃ n, Later A m n ∧ ∀ s t, Span (lensAt A n) (relativeLift (heldLift A) B) s t → y ∈ Ioo s t} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨y, hy, n, hn, hs⟩ := hB.dense hW (u := max τ (x - ε)) (v := min 1 (x + ε)) (le_max_of_le_left S.t1.1)
        (max_lt (lt_min hτ1 (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))) (min_le_left _ _)
      have h1 := (le_max_left τ (x - ε)).trans_lt hy.1
      have h2 := (le_max_right τ (x - ε)).trans_lt hy.1
      have h3 := hy.2.trans_le (min_le_right 1 (x + ε))
      have h4 := hy.2.trans_le (min_le_left 1 (x + ε))
      refine ⟨y, ⟨⟨S.t1.1.trans h1.le, h4.le⟩, n, ?_, hs⟩, ?_⟩
      · have hne : m ≠ n := by
          rintro rfl
          linarith [(hs σ τ S).2]
        refine (later_or hB hm hn hne).resolve_right fun hl => ?_
        obtain ⟨s, t, U⟩ := hB.span hn
        linarith [hB.later hn hl U S, (hs s t U).2, S.lt]
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have h1 := ((hc x (hsub hx)).mono (fun y hy => hy.1)).mem_closure_image hd
    refine closure_mono ?_ h1
    rintro _ ⟨y, ⟨-, n, hn, hs⟩, rfl⟩
    obtain ⟨s, t, hst⟩ := hB.span hn.1
    refine mem_iUnion₂.2 ⟨n, hn, ?_⟩
    rw [(N77_5Second.between_span T.hb hst).1]
    exact ⟨_, ⟨y, Ioo_subset_Icc_self (hs s t hst), rfl⟩, rfl⟩
  · refine iUnion₂_subset fun n hn => ?_
    have hn : Later A m n := hn
    obtain ⟨s, t, hst⟩ := hB.span hn.1
    rw [(N77_5Second.between_span T.hb hst).1, image_image]
    exact image_mono (Icc_subset_Icc (hB.later hm hn S hst) hst.t1.2)

/-- **The tail after the lens `m` is fixed by the later chords.** -/
theorem exit_tail (hW : Whole A) (hm : m ∈ lensIdx A) (hB : Moves A B) (hB' : Moves A B')
    (hch : ∀ n, Later A m n → lensPart A (lensAt A n) B = lensPart A (lensAt A n) B') {σ τ σ' τ' : ℝ}
    (S : Span (lensAt A m) (relativeLift (heldLift A) B) σ τ) (S' : Span (lensAt A m) (relativeLift (heldLift A) B') σ' τ')
    {φ ψ φ' ψ' : ℝ → ℝ} (hc : Clk B (relativeLift (heldLift A) B) φ ψ) (hc' : Clk B' (relativeLift (heldLift A) B') φ' ψ') :
    B'.part (φ' τ') 1 = B.part (φ τ) 1 := by
  have T := (N77_5Second.triple_of hB.lifts).1
  have T' := (N77_5Second.triple_of hB'.lifts).1
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have key : ∀ {b : Passage}, b.line → ∀ {s t : ℝ}, Span (lensAt A m) b s t → (t = 1 ↔ (lensAt A m).exit = pt 1) := fun {b} hb {s t} U => by
    constructor
    · rintro rfl; rw [U.exit, N29_5Fin.lineArc_one]
    · intro e
      refine N77_5Second.arc_inj hb U.t1 h1 ?_
      rw [← U.exit, e, N29_5Fin.lineArc_one]
  by_cases ht : τ = 1
  · have ht' : τ' = 1 := (key T'.hb S').2 ((key T.hb S).1 ht)
    have ends : ∀ C : Curve, C.part 1 1 = Curve.const (C.run 1) := fun C => by
      show Curve.ofFun _ = Curve.ofFun _
      congr 1; funext s; rw [sub_self, zero_mul, add_zero]
    rw [ht, ht', hc.one, hc'.one, ends, ends]
    congr 1
    have e1 := hc.run 1 h1
    have e2 := hc'.run 1 h1
    rw [hc.one] at e1; rw [hc'.one] at e2
    rw [e1, e2, N77_5FinFst.Len.ex_one, N77_5FinFst.Len.ex_one]
  have ht1 : τ < 1 := lt_of_le_of_ne S.t1.2 ht
  have ht1' : τ' < 1 := lt_of_le_of_ne S'.t1.2 fun e => ht ((key T.hb S).2 ((key T'.hb S').1 e))
  obtain ⟨ω, P⟩ := N29_5Fin.packed_par (pl T.hb)
  obtain ⟨ω', P'⟩ := N29_5Fin.packed_par (pl T'.hb)
  rw [N78_SlnFin.tail_curve hc P S.t1, N78_SlnFin.tail_curve hc' P' S'.t1]
  have hω : ω τ < 1 := by rw [← P.one]; exact P.mono S.t1 h1 ht1
  have hω' : ω' τ' < 1 := by rw [← P'.one]; exact P'.mono S'.t1 h1 ht1'
  set b := (relativeLift (heldLift A) B).packedLine with hb
  set b' := (relativeLift (heldLift A) B').packedLine with hb'
  have hbs : b.Simple := N29_5Fin.packed_simple (pl hB.lifts.2.1.1)
  have hbs' : b'.Simple := N29_5Fin.packed_simple (pl hB'.lifts.2.1.1)
  have t1 : (b.part (ω τ) 1).trace = (fun x => pt (lineArc (relativeLift (heldLift A) B).pos x)) '' Icc τ 1 := by
    rw [N15_1.trace_part _ (P.mem τ S.t1).1 hω.le le_rfl]
    have := P.image S.t1 h1
    rwa [P.one] at this
  have t2 : (b'.part (ω' τ') 1).trace = (fun x => pt (lineArc (relativeLift (heldLift A) B').pos x)) '' Icc τ' 1 := by
    rw [N15_1.trace_part _ (P'.mem τ' S'.t1).1 hω'.le le_rfl]
    have := P'.image S'.t1 h1
    rwa [P'.one] at this
  have htrace : (b.part (ω τ) 1).trace = (b'.part (ω' τ') 1).trace := by
    rw [t1, t2, trace_out hB hW hm S ht1, trace_out hB' hW hm S' ht1']
    exact congrArg closure (iUnion₂_congr fun n hn => by
      have hn : Later A m n := hn
      rw [between_eq hB hB' hn.1 (hch n hn)])
  have hs1 : (b.part (ω τ) 1).Simple := N4_5B.simple_part hbs (P.mem τ S.t1).1 hω le_rfl
  have hs2 : (b'.part (ω' τ') 1).Simple := N4_5B.simple_part hbs' (P'.mem τ' S'.t1).1 hω' le_rfl
  have hfn : (b.part (ω τ) 1).finish = (b'.part (ω' τ') 1).finish := by
    have a1 := P.run 1 h1
    have a2 := P'.run 1 h1
    rw [P.one] at a1; rw [P'.one] at a2
    rw [N1_1J.part_finish, N1_1J.part_finish, a1, a2, N29_5Fin.lineArc_one, N29_5Fin.lineArc_one]
  rw [N7_4.eq_of_simple_trace_ends hs1 hs2 (E3.start_of_trace_finish hs1 hs2 hfn htrace) hfn htrace]

end IGBlueprint.Lib.N78_Myu
