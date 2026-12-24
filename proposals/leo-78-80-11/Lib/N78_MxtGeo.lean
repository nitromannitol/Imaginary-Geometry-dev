import IGBlueprint.Lib.N78_MufTip
import IGBlueprint.Lib.N78_SlnFinTai
import IGBlueprint.Lib.N77_5FinFstLen
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 78.1, `TipStep`: geometry of one path

`F` is the held path, `B` a path over it: `Ov F B`. `Lv F m₀`: every component of the gap over `F` has its lens. The lift of `B` is read on the clock of `lineArc`:
`arc b x y` its pieces, `Span` the place of a lens. `early_le`, `later_le`: the lenses before and after `m₀`. `fill`: the lift up to a time in the lens `m₀` is
the closure of its pieces in the earlier lenses and in `m₀`. `tip_dom`: a tip in the lens is a point of the lift in the lens. `tip_eq`: its place on the chord.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mxt

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one inner Clk exists_clk arc btw inv ChT)

local notation "I" => unitInterval

/-- The lift of `B` over the held path. -/
abbrev lf (F B : Curve) : Passage := relativeLift (heldLift F) B

/-- `B` is a path over `F`. -/
def Ov (F B : Curve) : Prop := orderedLifts (heldLift F) (lf F B) (F, B)

/-- Every component of the gap has a lens. -/
def Full (F : Curve) : Prop := ∀ U, IsComp ((heldLift F).gapRegion ((heldLift F).translate 1)) U →
  ∃ l : Lens, (l.incident (heldLift F) ((heldLift F).translate 1) ∧ l.scaled) ∧ points l.dom = U

/-! ### Pieces of a line -/

section Arc

variable {b : Passage} (hb : b.line)
include hb

theorem arc_facts {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
    (arc b x y).start = pt (lineArc b.pos x) ∧ (arc b x y).finish = pt (lineArc b.pos y) ∧
      (arc b x y).trace = (fun u => pt (lineArc b.pos u)) '' Icc x y ∧ (x < y → (arc b x y).Simple) := by
  obtain ⟨ω, P⟩ := N29_5Fin.packed_par (pl hb)
  have e : b.packedLine.part (ω x) (ω y) = arc b x y := N77_5FinFst.Len.par_part P hx hy hxy
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · rw [← e, N60_4Fin.part_start, P.run x hx]
  · rw [← e, N60_4Fin.part_finish, P.run y hy]
  · rw [← e, N15_1.trace_part _ (P.mem x hx).1 (P.mono.monotoneOn hx hy hxy) (P.mem y hy).2]
    exact P.image hx hy
  · rw [← e]
    exact N4_5B.simple_part P.simple (P.mem x hx).1 (P.mono hx hy h) (P.mem y hy).2

/-- The path below a line up to a time. -/
theorem part_arc {B : Curve} {φ ψ : ℝ → ℝ} (hc : Clk B b φ ψ) {y : ℝ} (hy : y ∈ I) : B.part 0 (φ y) = (arc b 0 y).map expPacked := by
  have hm : ∀ x ∈ I, (0 : ℝ) + (y - 0) * x ∈ I := fun x hx => by constructor <;> nlinarith [hy.1, hy.2, hx.1, hx.2]
  have h1 : ContinuousOn (fun x : ℝ => pt (lineArc b.pos (0 + (y - 0) * x))) I := (N77_2Fin.arc_cont (pl hb)).comp (by fun_prop) hm
  have h2 : ContinuousOn (fun x : ℝ => expPacked (pt (lineArc b.pos (0 + (y - 0) * x)))) I :=
    (N77_2Fin.exp_arc_cont (pl hb)).comp (by fun_prop) hm
  have hs : Icc 0 y ⊆ I := Icc_subset_Icc_right hy.2
  rw [arc, N62_7Fin.map_ofFun h1 h2]
  have h3 := N11_1FinFin.upTo_clock (F := ex b) (G := B.run) (φ := φ) hy.1 hc.zero rfl (hc.mono.monotoneOn.mono hs)
    (hc.cφ.mono hs) (N17_2Window.continuous_run B).continuousOn fun x hx => (hc.run x (hs hx)).symm
  have h4 : B.part 0 (φ y) = N11_1FinFin.upTo B.run (φ y) := N1_2.ofFun_congr fun u _ => by simp
  rw [h4, ← h3]
  exact N1_2.ofFun_congr fun u _ => by simp [ex]

end Arc

/-! ### The lenses over `F` -/

/-- The family of the lenses, indexed by the numbers of `lensIdx F`. -/
def Lf (F : Curve) (i : lensIdx F) : Lens := lensAt F i

theorem Lf_inc {F : Curve} (i : lensIdx F) : (Lf F i).incident (heldLift F) ((heldLift F).translate 1) ∧ (Lf F i).scaled := (lensAt_spec i.2).1

section Over

variable {F B : Curve} (ho : Ov F B)
include ho

theorem trip : Triple (heldLift F) (lf F B) ((heldLift F).translate 1) := (N77_5Second.triple_of ho).1

theorem gapInj : BijOn Complex.exp (gap (heldLift F) ((heldLift F).translate 1)) (heldLift F).slitRegion := (N77_5Second.triple_of ho).2.2.2.2.2.1

theorem crs (i : lensIdx F) : (Lf F i).crosses (lf F B).packedLine := (N77_5Second.triple_of ho).2.2.2.2.2.2.2.1 _ (Lf_inc i).1

theorem fam (hF : Full F) : N77_5FinFst.Fam F (Lf F) := by
  refine ⟨Lf_inc, fun i j e => Subtype.ext (lensAt_injOn F i.2 j.2 e), fun U hU => ?_⟩
  obtain ⟨l, hl, e⟩ := hF U hU
  obtain ⟨y, hy, eU⟩ := hU
  have hD : DenseRange planeList := Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f) ⟨_, TopologicalSpace.denseRange_denseSeq ℂ⟩
  have hyl : y ∈ points l.dom := by rw [e, eU]; exact mem_connectedComponentIn hy
  have hex : ∃ i, planeList i ∈ l.physical := hD.exists_mem_open (Complex.isOpenMap_exp _ l.dom.isOpen) ⟨_, y, hyl, rfl⟩
  classical
  have hm : Nat.find hex ∈ lensIdx F := ⟨l, hl, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  refine ⟨⟨_, hm⟩, ?_⟩
  have hk := lensAt_spec hm
  obtain ⟨v, hv, ev⟩ := hk.2.1
  obtain ⟨u, hu, eu⟩ := Nat.find_spec hex
  obtain ⟨y', hy', e'⟩ := hk.1.1.2.1
  have hvg : v ∈ gap (heldLift F) ((heldLift F).translate 1) := connectedComponentIn_subset _ _ (e' ▸ hv)
  have hu' : u ∈ connectedComponentIn (gap (heldLift F) ((heldLift F).translate 1)) y := by
    have : u ∈ points l.dom := hu
    rw [e, eU] at this; exact this
  have hvu : v = u := (gapInj ho).injOn hvg (connectedComponentIn_subset _ _ hu') (ev.trans eu.symm)
  subst hvu
  show points (lensAt F _).dom = U
  rw [e'] at hv ⊢
  rw [eU]
  exact (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hu').symm

theorem lift : N77_5FinFst.Len.Lift F (Lf F) B (lf F B) :=
  ⟨ho.2.1.2, ⟨trip ho, crs ho, fun i j e => ((N77_5Second.triple_of ho).2.2.2.2.2.2.2.2 _ _ (Lf_inc i).1 (Lf_inc j).1 e).2⟩, rfl,
    N77_2Fin.core_of_ordered ho⟩

theorem span (i : lensIdx F) : ∃ s t, Span (Lf F i) (lf F B) s t := N77_5Second.exists_span (Lf_inc i).1.1 (trip ho).hb (crs ho i).1

theorem later_le {i j : lensIdx F} (h : Later F i j) {s t s' t' : ℝ} (Si : Span (Lf F i) (lf F B) s t) (Sj : Span (Lf F j) (lf F B) s' t') : t ≤ s' :=
  (N77_5Second.precedes_span (trip ho).hb Si Sj).1 ((lift ho).ord.order i j h.2)

/-- A lens which is not later is earlier. -/
theorem early_le {i j : lensIdx F} (hne : j ≠ i) (h : ¬ Later F i j) {s t s' t' : ℝ} (Si : Span (Lf F i) (lf F B) s t)
    (Sj : Span (Lf F j) (lf F B) s' t') : t' ≤ s := by
  have T := trip ho
  have hi := (Lf_inc i).1
  have hj := (Lf_inc j).1
  obtain ⟨α, β, Ai⟩ := N77_5Second.exists_span hi.1 T.ha hi.2.2.1
  obtain ⟨α', β', Aj⟩ := N77_5Second.exists_span hj.1 T.ha hj.2.2.1
  have hd : points (Lf F i).dom ≠ points (Lf F j).dom := fun e => hne (Subtype.ext (lensAt_injOn F j.2 i.2 (TopologicalSpace.Opens.ext e.symm)))
  have wa : ∀ {l : Lens}, l.incident (heldLift F) ((heldLift F).translate 1) →
      ((heldLift F).packedLine.between l.entry l.exit).openTrace ⊆ closure l.room := fun {l} hl => by
    rw [hl.2.2.2.2.1]; exact N77_5Second.openTrace_closure hl.1 _
  rcases N77_5Second.wall_disjoint T (N77_5Second.triple_of ho).2.1 hi hj hd _ (Or.inl rfl) Ai Aj (wa hi) (wa hj) (crs ho i) (crs ho j) with h1 | h1
  · exact (h ⟨j.2, (N77_5Second.precedes_span T.ha Ai Aj).2 h1⟩).elim
  · exact (N77_5Second.precedes_span T.hb Sj Si).1 ((lift ho).ord.order j i ((N77_5Second.precedes_span T.ha Aj Ai).2 h1))

/-- The lift up to a time in the lens `i`. -/
theorem fill (hF : Full F) {i : lensIdx F} {s t : ℝ} (Si : Span (Lf F i) (lf F B) s t) {y : ℝ} (h1 : s < y) (h2 : y ≤ t) :
    (fun u => pt (lineArc (lf F B).pos u)) '' Icc 0 y =
      closure ((⋃ j ∈ {j : lensIdx F | j ≠ i ∧ ¬ Later F i j}, (btw (lf F B) (Lf F j)).trace) ∪ (arc (lf F B) s y).trace) := by
  have T := trip ho
  have hc := N77_2Fin.arc_cont (pl T.hb)
  have hyI : y ∈ I := ⟨Si.s0.1.trans h1.le, h2.trans Si.t1.2⟩
  have hsub : Icc 0 y ⊆ I := Icc_subset_Icc_right hyI.2
  have hL := fam ho hF
  rw [(arc_facts T.hb Si.s0 hyI h1.le).2.2.1]
  refine subset_antisymm ?_ (closure_minimal ?_ (isCompact_Icc.image_of_continuousOn (hc.mono hsub)).isClosed)
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxs : s ≤ x
    · exact subset_closure (Or.inr ⟨x, ⟨hxs, hx.2⟩, rfl⟩)
    have hxs := not_le.1 hxs
    have hd : x ∈ closure {u | u ∈ I ∧ ∃ j : lensIdx F, (j ≠ i ∧ ¬ Later F i j) ∧ ∀ s' t', Span (Lf F j) (lf F B) s' t' → u ∈ Icc s' t'} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨p, q, hp, hpq, hq, h3, h4⟩ := N77_5Second.inner_interval (s := x) (t := min s (x + ε)) hx.1 (lt_min hxs (by linarith))
        ((min_le_left _ _).trans Si.s0.2)
      obtain ⟨u, hu, hg⟩ := N77_5Second.exists_param T hp hpq hq
      have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans_le hu.1, hu.2.trans_lt hq⟩
      have hus : u < s := (hu.2.trans_lt h4).trans_le (min_le_left _ _)
      obtain ⟨j, ej⟩ := hL.all _ ⟨_, hg, rfl⟩
      have hmem : ∀ s' t', Span (Lf F j) (lf F B) s' t' → u ∈ Icc s' t' := fun s' t' S' =>
        N77_5Second.mem_span T.hb S' (crs ho j) (Ioo_subset_Icc_self huI) (by
          rw [N77_5Second.arc_mid huI]
          refine subset_closure (mem_image_of_mem _ ?_)
          rw [ej]; exact mem_connectedComponentIn hg)
      refine ⟨u, ⟨Ioo_subset_Icc_self huI, j, ⟨?_, fun hl => ?_⟩, hmem⟩, ?_⟩
      · rintro rfl; exact absurd (hmem s t Si).1 (not_le.2 hus)
      · obtain ⟨s', t', S'⟩ := span ho j
        have := later_le ho hl Si S'
        linarith [(hmem s' t' S').1, Si.lt]
      · have h5 := h3.trans_le hu.1
        have h6 := (hu.2.trans_lt h4).trans_le (min_le_right _ _)
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    refine closure_mono ?_ (((hc x (hsub hx)).mono fun u hu => hu.1).mem_closure_image hd)
    rintro _ ⟨u, ⟨-, j, hj, hu⟩, rfl⟩
    obtain ⟨s', t', S'⟩ := span ho j
    refine Or.inl (mem_iUnion₂.2 ⟨j, hj, ?_⟩)
    rw [show (N77_5FinFst.Len.btw (lf F B) (Lf F j)).trace = _ from (N77_5Second.between_span T.hb S').1]
    exact ⟨_, ⟨u, hu s' t' S', rfl⟩, rfl⟩
  · refine union_subset (iUnion₂_subset fun j hj => ?_) (image_mono (Icc_subset_Icc_left Si.s0.1))
    obtain ⟨s', t', S'⟩ := span ho j
    rw [show (N77_5FinFst.Len.btw (lf F B) (Lf F j)).trace = _ from (N77_5Second.between_span T.hb S').1, image_image]
    exact image_mono (Icc_subset_Icc S'.s0.1 ((early_le ho hj.1 hj.2 Si S').trans h1.le))

/-- A tip in the lens is a point of the lift in the lens. -/
theorem tip_dom {i : lensIdx F} {y : ℝ} (hy : y ∈ I) (h : ex (lf F B) y ∈ pt '' (Lf F i).physical) :
    y ∈ Ioo (0 : ℝ) 1 ∧ (lf F B).pos (lt y) ∈ points (Lf F i).dom := by
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h
  obtain ⟨y0, e1⟩ := inner hy (Complex.exp_ne_zero _) e.symm
  refine ⟨y0, ?_⟩
  have T := trip ho
  obtain ⟨z0, -, ed⟩ := (Lf_inc i).1.2.1
  have hzg : z ∈ gap (heldLift F) ((heldLift F).translate 1) := connectedComponentIn_subset _ _ (ed ▸ hz)
  have hsl := (gapInj ho).mapsTo hzg
  rw [← e1] at hsl
  have hg : (lf F B).pos (lt y) ∈ gap (heldLift F) ((heldLift F).translate 1) := by
    refine N77_5Second.mem_gap T fun hn => hsl (Or.inr ?_)
    rcases hn with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨_, ⟨x, rfl⟩, by rw [hx]⟩
    · refine ⟨_, ⟨x, rfl⟩, ?_⟩
      rw [← hx]
      show _ = Complex.exp (deck 1 ((heldLift F).pos x))
      rw [deck, Complex.exp_add, show (fullTurn * (1 : ℤ) * Complex.I : ℂ) = 2 * Real.pi * Complex.I by simp [fullTurn], Complex.exp_two_pi_mul_I, mul_one]
  rw [(gapInj ho).injOn hg hzg e1]
  exact hz

/-- The place of the tip in the chart of the lens. -/
theorem tip_eq {i : lensIdx F} {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (h : (lf F B).pos (lt y) ∈ points (Lf F i).dom) {S : Curve}
    (hS : S.finish = ex (lf F B) y) : tipAt F i S = inv (Lf F i) (pt (lineArc (lf F B).pos y)) ∧ tipAt F i S ∈ half ∧
      atInfinity (Lf F i).project (tipAt F i S) = S.finish := by
  have hv := (Lf_inc i).1.1
  set z := (lf F B).pos (lt y) with hz
  have hr : packed z ∈ (Lf F i).room := mem_image_of_mem _ h
  have hh := N77_5FinFst.Len.inv_room hv hr
  have hc := (N77_5FinFst.Len.inv_spec hv (subset_closure hr)).2
  have key : ∀ x ∈ half, ∀ u ∈ points (Lf F i).dom, (Lf F i).chart x = packed u → atInfinity (Lf F i).project x = pt (Complex.exp u) := by
    rintro x hx u - e
    obtain ⟨x, -, rfl⟩ := hx
    show pt (Complex.exp (unpack ((Lf F i).chart (pt x)))) = _
    rw [e, N29_5.unpack_packed]
  have hf : S.finish = pt (Complex.exp z) := by rw [hS, ex_mid hy]
  have hex : ∃ x, x ∈ half ∧ atInfinity (Lf F i).project x = S.finish := ⟨_, hh, (key _ hh z h hc).trans hf.symm⟩
  obtain ⟨h1, h2⟩ : tipAt F i S ∈ half ∧ atInfinity (Lf F i).project (tipAt F i S) = S.finish := Classical.epsilon_spec hex
  refine ⟨?_, h1, h2⟩
  obtain ⟨u, hu, eu⟩ := hv.2.1 h1
  have e3 := key _ h1 u hu eu.symm
  rw [h2, hf] at e3
  obtain ⟨z0, -, ed⟩ := (Lf_inc i).1.2.1
  have hsub : points (Lf F i).dom ⊆ gap (heldLift F) ((heldLift F).translate 1) := by rw [ed]; exact connectedComponentIn_subset _ _
  have e4 : z = u := (gapInj ho).injOn (hsub h) (hsub hu) (OnePoint.coe_injective e3)
  rw [N77_5Second.arc_mid hy, ← hz]
  exact hv.2.2.2.1.injOn (subset_closure h1) (subset_closure hh) (by rw [hc, ← eu, e4])

end Over

end IGBlueprint.Lib.N78_Mxt
