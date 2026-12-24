import IGBlueprint.Lib.N78_MyoArc
import IGBlueprint.Lib.N78_MyoRst
import IGBlueprint.Lib.N78_MxtFix

/-!
# Node 78.1, `PieceStep`: the piece of the crossing is the chord of the lens

`lens_time`: a point of the lens on the moving line is the point of the chord at the time of the line. `chord_rest`: the chord, or its rest after the tip, is the
image of a curve `e`, and holds the points of the line in the lens after the tip. `pieceStep`: the piece in the chamber is `e`, read in the chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Myo
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N78_Muf IGBlueprint.Lib.N78_Mxh
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lineArc lt)
open IGBlueprint.Lib.N77_5Second (Span gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ChT inv exists_cht)
open IGBlueprint.Lib.N78_Mxt (lf Lf)
open IGBlueprint.Lib.StrongMarkov (GoodSt segChart cl)

attribute [-instance] IGBlueprint.curveTopology

/-- **A point of the lens on the moving line** is the point of the chord at this time. -/
theorem lens_time {F B : Curve} (ho : N78_Mxt.Ov F B) {n : ℕ} (hn : n ∈ lensIdx F) {s' t' : ℝ} {χ : ℝ → ℝ} (S : Span (lensAt F n) (lf F B) s' t')
    (hχ : ChT (lensPart F (lensAt F n) B) (lensAt F n) (lf F B) s' t' χ) {z : Sph} (hz : z ∈ half) {r : ℝ}
    (hr : (lf F B).pos r ∈ gap (heldLift F) ((heldLift F).translate 1))
    (he : pt (Complex.exp ((lf F B).pos r)) = expPacked ((lensAt F n).chart z)) :
    ∃ x ∈ Icc s' t', x ∈ Ioo (0:ℝ) 1 ∧ lt x = r ∧ (lensPart F (lensAt F n) B).run (χ x) = z := by
  have hi := (N78_Mxt.Lf_inc (F := F) ⟨n, hn⟩).1
  change (lensAt F n).incident _ _ at hi
  have hv := hi.1
  obtain ⟨u, hu, eu⟩ := hv.2.1 hz
  obtain ⟨z0, -, ed⟩ := hi.2.1
  have hsub : points (lensAt F n).dom ⊆ gap (heldLift F) ((heldLift F).translate 1) := by rw [ed]; exact connectedComponentIn_subset _ _
  rw [← eu, N34_3.expPacked_packed_gap] at he
  have e1 : (lf F B).pos r = u := (N78_Mxt.gapInj ho).injOn hr (hsub hu) (OnePoint.coe_injective he)
  obtain ⟨x, hx, rfl⟩ := N29_5Fin.exists_lt r
  have hc := subset_closure (mem_image_of_mem packed hu)
  have e2 : pt (lineArc (lf F B).pos x) = (lensAt F n).chart z := by rw [N77_5Second.arc_mid hx, e1, eu]
  have hxs := N77_5Second.mem_span (N78_Mxt.trip ho).hb S (N78_Mxt.crs ho ⟨n, hn⟩) (Ioo_subset_Icc_self hx) (by
    rw [N77_5Second.arc_mid hx, e1]; exact hc)
  exact ⟨x, hxs, hx, rfl, by rw [hχ.run x hxs, e2]; exact N77_5FinFst.Len.inv_left hv (subset_closure hz)⟩

/-- **The chord, or its rest after the tip.** -/
theorem chord_rest {p : PairParameters} {s : ℝ} {j : Bool} {y : DirectedPair} (hg : Gd p s j y) {n : ℕ} (hn : n ∈ lensIdx (pr y j)) {τ : ℝ}
    (hτ : j = true → ∀ t, pt (Complex.exp (moveLine y j t)) = (orderedPrefix y.1 s).finish → t = τ) :
    ∃ e : Curve, Sees e ∧ e.finish = pole ∧
      fam (pr y j) j (orderedPrefix y.1 s) n (pr y (!j)) = e.map (sig (pr y j) j (orderedPrefix y.1 s) n (pr y (!j))) ∧
      ∀ z ∈ half, sig (pr y j) j (orderedPrefix y.1 s) n (pr y (!j)) z ∈ half → ∀ r : ℝ, (j = true → τ < r) →
        moveLine y j r ∈ gap (heldLift (pr y j)) ((heldLift (pr y j)).translate 1) →
        pt (Complex.exp (moveLine y j r)) = expPacked ((lensAt (pr y j) n).chart (sig (pr y j) j (orderedPrefix y.1 s) n (pr y (!j)) z)) → z ∈ e.trace := by
  have ho : N78_Mxt.Ov (pr y j) (pr y (!j)) := hg.moves.lifts
  by_cases h : j = true ∧ TipIn (pr y j) n (orderedPrefix y.1 s)
  · have hG := good_sig hg hn
    obtain ⟨rfl, hT⟩ := h
    obtain ⟨w, s', t', χ, a, t, S, hχ, hw, hw0, ew, -, -, h2, h3, ha, -, -, ea, ht, hcl, h4⟩ := hed hg hn hT
    have hS : Sees a.path := by rw [ea]; exact (hg.chord n hn).sees
    obtain ⟨e, he, hf, hm⟩ := rest_stage ha hS ht (hcl ▸ h3)
    rw [ea, hcl, ← h2, ← h4] at hm
    have e1 : sig (pr y true) true (orderedPrefix y.1 s) n (pr y (!true)) = segChart (headT y.2 n (orderedPrefix y.1 s) y.1) := ite_eq_left ⟨rfl, hT⟩
    have e2 : fam (pr y true) true (orderedPrefix y.1 s) n (pr y (!true)) = restT y.2 n (orderedPrefix y.1 s) y.1 := ite_eq_left ⟨rfl, hT⟩
    rw [e1] at hG ⊢
    rw [e2]
    refine ⟨e, he, hf, hm, fun z hz hz' r hr hgap hexp => ?_⟩
    obtain ⟨x, hx, hx0, rfl, hrun⟩ := lens_time ho hn S hχ hz' hgap hexp
    have ew' : lt w = τ := hτ rfl _ (by rw [ew, N77_5FinFst.Len.ex_mid hw0]; rfl)
    have hwx : w < x := (N29_5Fin.lt_strictMono.lt_iff_lt hw0 hx0).1 (ew' ▸ hr rfl)
    have hmem : segChart (headT y.2 n (orderedPrefix y.1 s) y.1) z ∈ (restT y.2 n (orderedPrefix y.1 s) y.1).trace := by
      rw [h2, N15_1.trace_part _ h3.1.le h3.2.le le_rfl]
      exact ⟨χ x, ⟨(hχ.mono (Ioo_subset_Icc_self hw) hx hwx).le, (hχ.mem x hx).2⟩, hrun⟩
    rw [hm, N6_4Fin.trace_map_on N6_4Fin.cpt_half he.2.2.1 hG.cont] at hmem
    obtain ⟨z', hz1, e3⟩ := hmem
    have hz2 : z' ∈ half := by
      by_contra hn'
      exact hG.off z' (he.2.2.1 hz1) hn' ⟨z, hz, e3.symm⟩
    rw [← hG.inj hz2 hz e3]; exact hz1
  · have e1 : sig (pr y j) j (orderedPrefix y.1 s) n (pr y (!j)) = id := ite_eq_right h
    have e2 : fam (pr y j) j (orderedPrefix y.1 s) n (pr y (!j)) = lensPart (pr y j) (lensAt (pr y j) n) (pr y (!j)) := ite_eq_right h
    rw [e1, e2]
    obtain ⟨a, ha, -, -, ea⟩ := (hg.chord n hn).stage
    refine ⟨_, (hg.chord n hn).sees, by rw [← ea]; exact StrongMarkov.path_finish' ha.1 ha.2.1, (N1_1.map_id _).symm, fun z hz _ r _ hgap hexp => ?_⟩
    obtain ⟨s', t', S⟩ := N78_Mxt.span ho ⟨n, hn⟩
    obtain ⟨χ, hχ⟩ := exists_cht (N78_Mxt.fam ho hg.whole) (N78_Mxt.lift ho) S
    obtain ⟨x, hx, -, -, hrun⟩ := lens_time ho hn S hχ hz hgap hexp
    exact ⟨χ x, hχ.mem x hx, hrun⟩

/-- The chart of `famLaw` is a function of the stub. -/
theorem sig_eq {p : PairParameters} {s : ℝ} {j : Bool} {x y : DirectedPair} (hx : Gd p s j x) (hy : Gd p s j y) (h1 : pr y j = pr x j)
    (h2 : orderedPrefix y.1 s = orderedPrefix x.1 s) {n : ℕ} (hn : n ∈ lensIdx (pr x j)) :
    sig (pr y j) j (orderedPrefix y.1 s) n (pr y (!j)) = sig (pr x j) j (orderedPrefix x.1 s) n (pr x (!j)) := by
  by_cases h : j = true ∧ TipIn (pr x j) n (orderedPrefix x.1 s)
  · obtain ⟨rfl, hT⟩ := h
    have gd : ∀ {x : DirectedPair}, Gd p s true x → N78_Mxt.Good x.2 x.1 := fun {x} hx =>
      ⟨hx.moves.lifts, hx.first, (N78_OlfFin.clock_of (N77_2Fin.cuts_of_ordered hx.lifts).1 hx.lifts.1).1⟩
    have h1 : y.2 = x.2 := h1
    have gy := gd hy
    rw [h1] at gy
    have key := (N78_Mxt.chords_of_stub (i := ⟨n, hn⟩) hx.whole (gd hx) gy s hT h2.symm).2
    have key : headT x.2 n (orderedPrefix x.1 s) x.1 = headT x.2 n (orderedPrefix y.1 s) y.1 := key
    have hT' : TipIn x.2 n (orderedPrefix y.1 s) := by rw [h2]; exact hT
    show sig y.2 true _ n y.1 = sig x.2 true _ n x.1
    rw [h1, show sig x.2 true (orderedPrefix y.1 s) n y.1 = _ from ite_eq_left ⟨rfl, hT'⟩, ← key]
    exact (ite_eq_left ⟨rfl, hT⟩).symm
  · have h' : ¬ (j = true ∧ TipIn (pr y j) n (orderedPrefix y.1 s)) := by rw [h1, h2]; exact h
    exact (ite_eq_right h').trans (ite_eq_right h).symm

/-- The chart of `famLaw` maps the half-plane into itself. -/
theorem sig_half {p : PairParameters} {s : ℝ} {j : Bool} {x : DirectedPair} (hg : Gd p s j x) {n : ℕ} (hn : n ∈ lensIdx (pr x j)) :
    MapsTo (sig (pr x j) j (orderedPrefix x.1 s) n (pr x (!j))) half half := by
  by_cases h : j = true ∧ TipIn (pr x j) n (orderedPrefix x.1 s)
  · obtain ⟨rfl, hT⟩ := h
    obtain ⟨y, s', t', χ, a, t, -, -, -, -, -, -, -, -, -, ha, -, -, -, ht, -, e⟩ := hed hg hn hT
    rw [show sig (pr x true) true (orderedPrefix x.1 s) n (pr x (!true)) = segChart (headT x.2 n (orderedPrefix x.1 s) x.1) from ite_eq_left ⟨rfl, hT⟩, e]
    obtain ⟨U, ⟨z, -, hU⟩, hc, -⟩ := StrongMarkov.segChart_chord ha ht
    have him : segChart (a.segment t) '' half = U := hc.1.2.2.1.image_eq
    refine mapsTo_iff_image_subset.2 ?_
    rw [him, hU]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  · rw [show sig (pr x j) j (orderedPrefix x.1 s) n (pr x (!j)) = id from ite_eq_right h]
    exact mapsTo_id _

theorem dil_back {c : ℝ} (hc : c ≠ 0) (z : Sph) : dilation c (dilation c⁻¹ z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt ((c:ℂ) * (((c⁻¹ : ℝ) : ℂ) * w)) = pt w
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hc)]

theorem dil_inj {c : ℝ} (hc : c ≠ 0) : Function.Injective (dilation c) := fun x y h => by
  have k := dil_back (inv_ne_zero hc)
  rw [inv_inv] at k
  rw [← k x, h, k y]

/-- **`PieceStep`.** -/
theorem pieceStep : PieceStep := by
  intro p s j m x y I B B' D₀ D n c hp hx hC hD hF hy h1 h2 h3 h4
  have hn : n ∈ lensIdx (pr x j) := hF.mid.1
  have hσ := good_sig hx hn
  have es := sig_eq hx hy h1 h2 hn
  have hhalf := sig_half hx hn
  have hread := hF.read
  rw [← es] at hσ hhalf hread ⊢
  rw [← h1] at hn hread ⊢
  have C : Cut p s j m y I B' D₀ := ⟨hC.stub.trans h2.symm, hC.time, hC.marked, hC.sep, hC.mark, h3, h4 ▸ hC.held, h1 ▸ hC.lens, h4 ▸ hC.last,
    hC.edge, h1 ▸ hC.gate⟩
  rw [← h4] at hD
  rw [← h2]
  obtain ⟨Λ, hΛ⟩ := N78_Mwc.exists_lg hC.marked
  obtain ⟨N, β, θ, r₁, r₂, yy, τ, -, R, hu⟩ := exists_rd hy C hΛ
  obtain ⟨e, he, hf, hm, hin⟩ := chord_rest hy hn (τ := τ) (fun h t ht => hu h t (ht.trans (congrArg Curve.finish C.stub).symm))
  refine ⟨e, he, hm, ?_⟩
  have hdm := hD.1.2.1
  have cs := N79_1Rul.chart_strip hdm
  have dc : MapsTo (dilation c) (closure half) (closure half) := fun z hz => N6_5.dilation_mapsTo_closure_half hF.pos hz
  have gc : ContinuousOn (D.chart ∘ dilation c) (closure half) := (N79_1Rul.chart_cont hdm).comp (N61_1.continuous_dilation hF.pos.ne').continuousOn dc
  have gi : InjOn (D.chart ∘ dilation c) (closure half) := (N79_1Rul.chart_inj hdm).comp (dil_inj hF.pos.ne').injOn dc
  obtain ⟨-, -, -, -, -, -, ps, p1, p2, -⟩ := piece_simple R.marked R.sep R.ord hD.1 hD.2
  have htr := N6_4Fin.trace_map_on N6_4Fin.cpt_half he.2.2.1 gc
  refine eq_of_sub ps (N6_4Fin.simple_map_on he.1 he.2.2.1 gc gi) ?_ ?_ ?_
  · rw [p1, N6_4Fin.start_map_on he.2.2.1 gc, he.2.1]
    show _ = D.chart (dilation c (pt 0))
    rw [show dilation c (pt 0) = pt 0 from congrArg pt (mul_zero _)]
    exact cs.1.2.1.symm
  · rw [p2, N6_4Fin.finish_map_on he.2.2.1 gc, hf]
    exact cs.1.2.2.symm
  rw [htr]
  have T := N78_Mxt.trip hy.moves.lifts
  refine piece_sub R (fun s t hst => N77_5Second.exists_gap T hst) hD.1 hD.2
    ((isCompact_Icc.image (N17_2Window.continuous_run e)).image_of_continuousOn (gc.mono he.2.2.1)).isClosed fun u hu0 ho hU => ?_
  obtain ⟨z₁, hz₁, e₁⟩ := cs.1.1.1.2.2.1.surjOn hU
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ half, dilation c z = z₁ := ⟨_, N6_5.dilation_mapsTo_half (inv_pos.2 hF.pos) hz₁, dil_back hF.pos.ne' _⟩
  have hd := R.most u hu0
  obtain ⟨hFi, em⟩ := R.move u hd
  have hr := hread z (subset_closure hz)
  rw [show D.chart (dilation c z) = pt (β u) from e₁, show value (pt (β u)) = β u from rfl] at hr
  have hg : β u ∈ I.gap (pr B' j) (!j) := by
    obtain ⟨w, hw, ew⟩ := hD.1.2.2.1 hU
    exact OnePoint.coe_injective ew ▸ hw
  have hG := R.gap _ ho hg
  rw [em] at hG
  refine ⟨z, hin z hz (hhalf hz) (yy u) (fun h => ?_) hG ?_, e₁⟩
  · obtain ⟨d0, y0, -⟩ := R.tip (by rw [h]; rfl)
    exact y0 ▸ R.ymono d0 hd hu0.1
  · rw [← hr, ← em, R.exp _ hFi]
    exact N78_FlfFin.pt_value hFi.2.2

end IGBlueprint.Lib.N78_Myo
