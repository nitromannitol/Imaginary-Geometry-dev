import IGBlueprint.Lib.N78_MxtGeo
import IGBlueprint.Lib.N77_5RayOuter

/-!
# Node 78.1, `TipStep`: the stub and the chords fix each other

`stub_of_chords` (G1): two paths over `F` with the same chords in the lenses before `i`; the head of the first one in the lens `i` is a prefix of the chord of the
second one. Then the stubs of level `s` are equal. `chords_of_stub` (G2): equal stubs give equal chords in the lenses before `i` and equal heads.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mxt

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one inner Clk exists_clk arc inv ChT)

local notation "I" => unitInterval

/-- What is used of a path. -/
structure Good (F B : Curve) : Prop where
  ov : Ov F B
  pr : B ∈ properCurves
  st : stubGeometry B

/-- The tip of the stub on the clock of the lift. -/
structure Tp (F B : Curve) (s τ : ℝ) (φ ψ : ℝ → ℝ) : Prop where
  clk : Clk B (lf F B) φ ψ
  mem : τ ∈ Ioo (0 : ℝ) 1
  cap : φ τ = (coordinateRay B).capTime B s
  stub : orderedPrefix B s = B.part 0 (φ τ)
  arc : orderedPrefix B s = (arc (lf F B) 0 τ).map expPacked
  fin : (orderedPrefix B s).finish = ex (lf F B) τ

theorem Lc_pos_of {B : Curve} (h : B ∈ properCurves) : 0 < N1_1.Lc B := N1_1.Lc_pos_of_ne (N77_5RayMeas.proper_ne h)

/-- The prefix of the ray at its time. -/
theorem prefix_cap {B : Curve} (hp : B ∈ properCurves) (hg : stubGeometry B) (s : ℝ) :
    B.part 0 ((coordinateRay B).capTime B s) = (coordinateRay B).prefixTo s := by
  obtain ⟨t, ht, e⟩ := N77_5RayMeas.prefix_nonempty hg s
  have h1 : {t ∈ I | B.part 0 t = (coordinateRay B).prefixTo s} = {t} := by
    ext u
    refine ⟨fun hu => ?_, fun hu => hu ▸ ⟨ht, e⟩⟩
    have e2 := congrArg N1_1.Lc (hu.2.trans e.symm)
    rw [N1_1.Lc_part B hu.1, N1_1.Lc_part B ht] at e2
    exact mul_right_cancel₀ (Lc_pos_of hp).ne' e2
  rw [PlaneRay.capTime, h1, csInf_singleton, e]

section One

variable {F B : Curve} (G : Good F B)
include G

theorem exists_tp (s : ℝ) : ∃ τ φ ψ, Tp F B s τ φ ψ := by
  obtain ⟨φ, ψ, hc⟩ := exists_clk G.ov.2.1
  have hc : Clk B (lf F B) φ ψ := hc
  have hb := (trip G.ov).hb
  have hT := N77_5RayMeas.capTime_mem G.st s
  set T := (coordinateRay B).capTime B s with hTd
  have hTI := Ioo_subset_Icc_self hT
  have e := hc.φψ T hTI
  have hm := hc.mψ hTI
  have h0 : ψ T ≠ 0 := fun h => hT.1.ne' (by rw [← e, h, hc.zero])
  have h1 : ψ T ≠ 1 := fun h => hT.2.ne (by rw [← e, h, hc.one])
  have hS : orderedPrefix B s = B.part 0 (φ (ψ T)) := by rw [e]; exact (prefix_cap G.pr G.st s).symm
  refine ⟨ψ T, φ, ψ, hc, ⟨hm.1.lt_of_ne' h0, hm.2.lt_of_ne h1⟩, e, hS, ?_, ?_⟩
  · rw [hS, part_arc hb hc hm]
  · rw [hS, N60_4Fin.part_finish, hc.run _ hm]

/-- The head of the chord in the lens of the tip. -/
structure Hd (F B : Curve) (i : lensIdx F) (S : Curve) (τ a c : ℝ) (χ : ℝ → ℝ) : Prop where
  sp : Span (Lf F i) (lf F B) a c
  ch : ChT (lensPart F (Lf F i) B) (Lf F i) (lf F B) a c χ
  lo : a < τ
  hi : τ < c
  dom : (lf F B).pos (lt τ) ∈ points (Lf F i).dom
  hf : (lensPart F (Lf F i) B).run (χ τ) ∈ half
  hd : headT F i S B = (lensPart F (Lf F i) B).part 0 (χ τ)
  ha : headT F i S B = (arc (lf F B) a τ).map (inv (Lf F i))

theorem chord (hF : Full F) (i : lensIdx F) : N77_5FinFst.Chord (lensPart F (Lf F i) B) := by
  obtain ⟨a, c, Si⟩ := span G.ov i
  obtain ⟨χ, H⟩ := N77_5FinFst.Len.exists_cht (fam G.ov hF) (lift G.ov) Si
  exact N77_5FinFst.Len.cht_chord (fam G.ov hF) (lift G.ov) Si H

theorem exists_hd (hF : Full F) {s τ : ℝ} {φ ψ : ℝ → ℝ} (P : Tp F B s τ φ ψ) {i : lensIdx F} (hT : TipIn F i (orderedPrefix B s)) :
    ∃ a c χ, Hd F B i (orderedPrefix B s) τ a c χ := by
  have ho := G.ov
  have hb := (trip ho).hb
  obtain ⟨a, c, Si⟩ := span ho i
  obtain ⟨χ, H⟩ := N77_5FinFst.Len.exists_cht (fam ho hF) (lift ho) Si
  have H : ChT (lensPart F (Lf F i) B) (Lf F i) (lf F B) a c χ := H
  have hC := chord G hF i
  have hT' : ex (lf F B) τ ∈ pt '' (Lf F i).physical := by rw [← P.fin]; exact hT
  obtain ⟨-, hd⟩ := tip_dom ho (Ioo_subset_Icc_self P.mem) hT'
  obtain ⟨e1, h1, -⟩ := tip_eq ho P.mem hd P.fin
  have hm : τ ∈ Icc a c := N77_5Second.mem_span hb Si (crs ho i) (Ioo_subset_Icc_self P.mem) (by
    rw [N77_5Second.arc_mid P.mem]; exact subset_closure (mem_image_of_mem _ hd))
  have e2 := H.run τ hm
  rw [← e1] at e2
  have h2 : (lensPart F (Lf F i) B).run (χ τ) ∈ half := by rw [e2]; exact h1
  have ha : a ≠ τ := by
    rintro rfl
    rw [H.lo, show (lensPart F (Lf F i) B).run 0 = pt 0 from hC.2.1] at h2
    exact StrongMarkov.pt_zero_not_mem_half h2
  have hc : τ ≠ c := by
    rintro rfl
    rw [H.hi, show (lensPart F (Lf F i) B).run 1 = pole from hC.2.2.1] at h2
    obtain ⟨z, -, hz⟩ := h2
    exact OnePoint.coe_ne_infty z hz
  have e3 : headT F i (orderedPrefix B s) B = (lensPart F (Lf F i) B).part 0 (χ τ) := by
    show (lensPart F (Lf F i) B).part 0 ((lensPart F (Lf F i) B).firstTime {tipAt F i (orderedPrefix B s)}) = _
    rw [← e2, N29_5Fin.firstTime_run H.simple (H.mem τ hm)]
  refine ⟨a, c, χ, Si, H, hm.1.lt_of_ne ha, hm.2.lt_of_ne hc, hd, h2, e3, ?_⟩
  rw [e3, ← H.lo, H.part a ⟨le_rfl, Si.lt.le⟩ τ hm hm.1]

theorem Hd.facts (hF : Full F) {i : lensIdx F} {S : Curve} {τ a c : ℝ} {χ : ℝ → ℝ} (H : Hd F B i S τ a c χ) :
    (headT F i S B).Prefix (lensPart F (Lf F i) B) ∧ headT F i S B ≠ lensPart F (Lf F i) B ∧ 0 < N1_1.Lc (headT F i S B) := by
  have hC := chord G hF i
  have hm := H.ch.mem τ ⟨H.lo.le, H.hi.le⟩
  have hL : 0 < N1_1.Lc (lensPart F (Lf F i) B) := N1_1.Lc_pos_of_ne (by rw [hC.2.1, hC.2.2.1]; exact OnePoint.coe_ne_infty _)
  have h0 : 0 < χ τ := by
    have := H.ch.mono ⟨le_rfl, H.sp.lt.le⟩ ⟨H.lo.le, H.hi.le⟩ H.lo
    rwa [H.ch.lo] at this
  refine ⟨⟨_, hm, H.hd.symm⟩, fun e => ?_, ?_⟩
  · have e1 : (headT F i S B).finish = pole := by rw [e]; exact hC.2.2.1
    rw [H.hd, N60_4Fin.part_finish] at e1
    have h2 := H.hf
    rw [e1] at h2
    obtain ⟨z, -, hz⟩ := h2
    exact OnePoint.coe_ne_infty z hz
  · rw [H.hd, N1_1.Lc_part _ hm]
    exact mul_pos h0 hL

end One

/-- The part of the lift in the lens up to a time is fixed by its image in the chart. -/
theorem arc_of_map {F B B' : Curve} (G : Good F B) (G' : Good F B') {i : lensIdx F} {a c a' c' y y' : ℝ} (S : Span (Lf F i) (lf F B) a c)
    (S' : Span (Lf F i) (lf F B') a' c') (hy : y ∈ Icc a c) (hy' : y' ∈ Icc a' c')
    (e : (arc (lf F B) a y).map (inv (Lf F i)) = (arc (lf F B') a' y').map (inv (Lf F i))) : arc (lf F B) a y = arc (lf F B') a' y' := by
  have hv := (Lf_inc i).1.1
  have key : ∀ {B : Curve} (G : Good F B) {a c y : ℝ}, Span (Lf F i) (lf F B) a c → y ∈ Icc a c → (arc (lf F B) a y).trace ⊆ closure (Lf F i).room := by
    intro B G a c y S hy
    rw [(arc_facts (trip G.ov).hb S.s0 ⟨S.s0.1.trans hy.1, hy.2.trans S.t1.2⟩ hy.1).2.2.1]
    rintro _ ⟨u, hu, rfl⟩
    exact N77_5Second.span_room (trip G.ov).hb S (crs G.ov i) ⟨hu.1, hu.2.trans hy.2⟩
  exact N7_4.map_injective_on (N77_5FinFst.Len.cpt_room _) (key G S hy) (key G' S' hy') (N77_5FinFst.Len.inv_cont hv) (N77_5FinFst.Len.inv_inj hv) e

/-- **G1.** -/
theorem stub_of_chords {F B B' : Curve} (hF : Full F) (G : Good F B) (G' : Good F B') (s : ℝ) {i : lensIdx F} (hT : TipIn F i (orderedPrefix B s))
    (hE : ∀ j : lensIdx F, j ≠ i → ¬ Later F i j → lensPart F (Lf F j) B = lensPart F (Lf F j) B')
    (hp : (headT F i (orderedPrefix B s) B).Prefix (lensPart F (Lf F i) B')) : orderedPrefix B s = orderedPrefix B' s := by
  obtain ⟨τ, φ, ψ, P⟩ := exists_tp G s
  obtain ⟨a, c, χ, H⟩ := exists_hd G hF P hT
  have T := trip G.ov
  have T' := trip G'.ov
  obtain ⟨a', c', S'⟩ := span G'.ov i
  obtain ⟨χ', K⟩ := N77_5FinFst.Len.exists_cht (fam G'.ov hF) (lift G'.ov) S'
  have K : ChT (lensPart F (Lf F i) B') (Lf F i) (lf F B') a' c' χ' := K
  obtain ⟨u, hu, e⟩ := hp
  obtain ⟨y, hy, rfl⟩ := K.surj u hu
  have hac' : a' ∈ Icc a' c' := ⟨le_rfl, S'.lt.le⟩
  have hyI : y ∈ I := ⟨S'.s0.1.trans hy.1, hy.2.trans S'.t1.2⟩
  have hτI := Ioo_subset_Icc_self P.mem
  have e1 : (arc (lf F B') a' y).map (inv (Lf F i)) = (arc (lf F B) a τ).map (inv (Lf F i)) := by
    rw [← K.part a' hac' y hy hy.1, K.lo, e, H.ha]
  have e2 := arc_of_map G' G S' H.sp hy ⟨H.lo.le, H.hi.le⟩ e1
  have f := arc_facts T.hb H.sp.s0 hτI H.lo.le
  have f' := arc_facts T'.hb S'.s0 hyI hy.1
  -- the end points
  have efin : pt (lineArc (lf F B').pos y) = pt (lineArc (lf F B).pos τ) := by rw [← f'.2.1, ← f.2.1, e2]
  have est : pt (lineArc (lf F B').pos a') = pt (lineArc (lf F B).pos a) := by rw [← f'.1, ← f.1, e2]
  have hay : a' < y := hy.1.lt_of_ne fun h => H.lo.ne (N77_5Second.arc_inj T.hb H.sp.s0 hτI (by rw [← est, ← efin, h]))
  have g := arc_facts T.hb (x := 0) (y := τ) ⟨le_rfl, zero_le_one⟩ hτI hτI.1
  have g' := arc_facts T'.hb (x := 0) (y := y) ⟨le_rfl, zero_le_one⟩ hyI hyI.1
  have hy0 : 0 < y := S'.s0.1.trans_lt hay
  -- the lifts agree up to the tip
  have e3 : arc (lf F B) 0 τ = arc (lf F B') 0 y := by
    refine N7_4.eq_of_simple_trace_ends (g.2.2.2 P.mem.1) (g'.2.2.2 hy0) ?_ ?_ ?_
    · rw [g.1, g'.1, N29_5Fin.lineArc_zero, N29_5Fin.lineArc_zero]
    · rw [g.2.1, g'.2.1, efin]
    · rw [g.2.2.1, g'.2.2.1, fill G.ov hF H.sp H.lo H.hi.le, fill G'.ov hF S' hay hy.2, e2]
      congr 2
      refine iUnion₂_congr fun j hj => ?_
      rw [← N77_5FinFst.Len.back (fam G.ov hF) (lift G.ov) j, ← N77_5FinFst.Len.back (fam G'.ov hF) (lift G'.ov) j]
      exact congrArg (fun c : Curve => (c.map (Lf F j).chart).trace) (hE j hj.1 hj.2)
  obtain ⟨φ', ψ', hc'⟩ := exists_clk G'.ov.2.1
  have hc' : Clk B' (lf F B') φ' ψ' := hc'
  have e4 : B'.part 0 (φ' y) = orderedPrefix B s := by rw [part_arc T'.hb hc' hyI, ← e3, P.arc]
  -- the capacity
  have hy1 : y < 1 := hy.2.lt_or_eq.elim (fun h => h.trans_le S'.t1.2) fun h => by
    refine lt_of_le_of_ne hyI.2 fun h1 => ?_
    rw [h1, N29_5Fin.lineArc_one] at efin
    refine P.mem.2.ne (N77_5Second.arc_inj T.hb hτI ⟨zero_le_one, le_rfl⟩ ?_)
    rw [N29_5Fin.lineArc_one, efin]
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have m0 : 0 < φ' y := by have := hc'.mono h0 hyI hy0; rwa [hc'.zero] at this
  have m1 : φ' y < 1 := by have := hc'.mono hyI h1 hy1; rwa [hc'.one] at this
  obtain ⟨-, hgen, -, -, hcont, hbot, htop, -⟩ := G'.st
  obtain ⟨s1, h2⟩ := ((hbot.eventually (gt_mem_nhds m0)).exists)
  obtain ⟨s2, h3⟩ := ((htop.eventually (lt_mem_nhds m1)).exists)
  obtain ⟨s', -, hs'⟩ := intermediate_value_uIcc (a := s1) (b := s2) hcont.continuousOn (Icc_subset_uIcc ⟨h2.le, h3.le⟩)
  have e5 := prefix_cap G'.pr G'.st s'
  rw [show (coordinateRay B').capTime B' s' = φ' y from hs', e4] at e5
  have e6 : s = s' := by
    have htr : (coordinateRay B).trace s = (coordinateRay B').trace s' := by
      rw [← N26_1.prefixTo_finiteTrace_eq (G.st.2.1 s), ← N26_1.prefixTo_finiteTrace_eq (hgen s'), ← e5]; rfl
    exact N26_1.reciprocalDisk_time_unique (mem_insert 0 _) ((G.st.2.1 s).2.2.2 s le_rfl).2.1.1
      (htr ▸ ((hgen s').2.2.2 s' le_rfl).2.1.1)
  rw [e5, e6]; rfl

/-- **G2.** -/
theorem chords_of_stub {F B B' : Curve} (hF : Full F) (G : Good F B) (G' : Good F B') (s : ℝ) {i : lensIdx F} (hT : TipIn F i (orderedPrefix B s))
    (e : orderedPrefix B s = orderedPrefix B' s) :
    (∀ j : lensIdx F, j ≠ i → ¬ Later F i j → lensPart F (Lf F j) B = lensPart F (Lf F j) B') ∧
      headT F i (orderedPrefix B s) B = headT F i (orderedPrefix B' s) B' := by
  obtain ⟨τ, φ, ψ, P⟩ := exists_tp G s
  obtain ⟨τ', φ', ψ', P'⟩ := exists_tp G' s
  obtain ⟨a, c, χ, H⟩ := exists_hd G hF P hT
  have hT' : TipIn F i (orderedPrefix B' s) := e ▸ hT
  obtain ⟨a', c', χ', H'⟩ := exists_hd G' hF P' hT'
  have T := trip G.ov
  have T' := trip G'.ov
  have hτI := Ioo_subset_Icc_self P.mem
  have hτI' := Ioo_subset_Icc_self P'.mem
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨z0, -, ed⟩ := (Lf_inc i).1.2.1
  have hsub : points (Lf F i).dom ⊆ gap (heldLift F) ((heldLift F).translate 1) := by rw [ed]; exact connectedComponentIn_subset _ _
  have ee : Complex.exp ((lf F B).pos (lt τ)) = Complex.exp ((lf F B').pos (lt τ')) := by
    have h1 := P.fin
    rw [e, P'.fin, ex_mid P.mem, ex_mid P'.mem] at h1
    exact (OnePoint.coe_injective h1).symm
  have hp : (lf F B).pos (lt τ) = (lf F B').pos (lt τ') := (gapInj G.ov).injOn (hsub H.dom) (hsub H'.dom) ee
  -- the change of time
  have hq : φ τ ∈ I := P.clk.mφ hτI
  have hq' : φ' τ' ∈ I := P'.clk.mφ hτI'
  have hne : (0 : ℝ) ≠ φ τ := fun h => P.mem.1.ne (by rw [← P.clk.ψφ 0 h0, P.clk.zero, h, P.clk.ψφ τ hτI])
  have hne' : (0 : ℝ) ≠ φ' τ' := fun h => P'.mem.1.ne (by rw [← P'.clk.ψφ 0 h0, P'.clk.zero, h, P'.clk.ψφ τ' hτI'])
  obtain ⟨θ, t1, t2, t3, t4, t5⟩ := N77_5FinFst.Len.exists_theta P.clk P'.clk (Or.inl rfl) hq hq' hne hne' (by rw [← P.stub, e, P'.stub])
  rw [P.clk.ψφ τ hτI, uIcc_of_le hτI.1] at t1 t2 t5
  rw [P.clk.ψφ τ hτI, P'.clk.ψφ τ' hτI'] at t4
  have Q := N77_5FinFst.Len.mk_same T.hb T'.hb P.mem.1 (Icc_subset_Icc_right hτI.2) t1 t2 t3 t4 hτI'.1 t5
    (y₀ := τ) ⟨⟨hτI.1, le_rfl⟩, P.mem⟩ (by rw [t4, N29_5Fin.lineArc_mid P.mem, N29_5Fin.lineArc_mid P'.mem, hp])
  refine ⟨fun j h1 h2 => ?_, ?_⟩
  · obtain ⟨x, y, Sj⟩ := span G.ov j
    obtain ⟨x', y', Sj'⟩ := span G'.ov j
    have hy : y ≤ τ := (early_le G.ov h1 h2 H.sp Sj).trans H.lo.le
    have mx : x ∈ Icc 0 τ := ⟨Sj.s0.1, Sj.lt.le.trans hy⟩
    have my : y ∈ Icc 0 τ := ⟨Sj.t1.1, hy⟩
    show N77_5FinFst.ch F (Lf F j) B = N77_5FinFst.ch F (Lf F j) B'
    rw [N77_5FinFst.Len.ch_eq (lift G.ov), N77_5FinFst.Len.ch_eq (lift G'.ov), N77_5FinFst.Len.btw_eq T.hb Sj, N77_5FinFst.Len.btw_eq T'.hb Sj',
      Q.arc_eq T'.hb t2 mx my Sj.lt.le, N77_5FinFst.Len.time_eq T'.hb Q t2 mx Sj'.s0 (Sj.entry.symm.trans Sj'.entry),
      N77_5FinFst.Len.time_eq T'.hb Q t2 my Sj'.t1 (Sj.exit.symm.trans Sj'.exit)]
  · have ma : a ∈ Icc 0 τ := ⟨H.sp.s0.1, H.lo.le⟩
    rw [H.ha, H'.ha, Q.arc_eq T'.hb t2 ma ⟨hτI.1, le_rfl⟩ H.lo.le, t4,
      N77_5FinFst.Len.time_eq T'.hb Q t2 ma H'.sp.s0 (H.sp.entry.symm.trans H'.sp.entry)]

end IGBlueprint.Lib.N78_Mxt
