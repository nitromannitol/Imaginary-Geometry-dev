import IGBlueprint.Lib.N7_4RemainingBridge
import IGBlueprint.Lib.N42_1RecordOperations
import IGBlueprint.Lib.N42_1StageChartCode
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N42_1FieldUpdate
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1Origin
import IGBlueprint.Lib.N42_1Connector
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N5_2Y

/-!
# Node 7.4, Module 24 (board draft): Jointly Borel cursor & upward-arc code (`upArcCode`)
# from exact `n7_3` and published `N42_1` / `N62_4` / `N4_6Gen`

Proves strictly (standard axioms only, zero `sorry`):
1. **`N7_3At k`**: exact frozen universal proposition of `IGBlueprint.n7_3 k`.
2. **`passWordCode`, `measurable_passWordCode`, `passWordCode_eq`**: jointly Borel `passWord`
   agreeing with `passWord k s u` for every valid `u : Wall`.
3. **`flipCode`, `measurable_flipCode`, `flipCode_eq`**: jointly Borel `Wall.flip` agreeing with
   `u.flip` for every valid `u : Wall`.
4. **`stepCode k s`, `measurable_stepCode`**: jointly Borel single `Cursor.step` on
   `CursorCode × HField` (`CursorCode := C(K, Sph) × Word × Bool × Curve`), built directly from
   `Sampler sampleStage` (`n7_3` Clause 1) + published `N42_1` / `N62_4` / `N1_1J` / `PathMeasurable`.
5. **`upArcCode k s : Wall × HField → Curve`, `measurable_upArcCode`**: jointly Borel upward-pass
   arc map in `(u, h)`.
6. **`upArcCode_eq_of_fresh`**: for ANY `Pass`-valued family `F : Ω → Pass` on a probability space
   `P` with `(F ω).k = k`, `(F ω).side = s`, `valid (F ω).data`, `(F ω).terminates`, and
   `Pass.fresh P k prior F`, **`upArcCode k s ((F ω).data, (F ω).field) = (F ω).arc` for `P`-a.e. `ω`**!
   Applies simultaneously to BOTH `A = upPass k s u` (from `n7_3` Clause 4) AND `A.down` (from
   `n7_3` Clause 5)!!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Exact frozen `IGBlueprint.n7_3` universal proposition at `k` (reused from `N7_4Assembly`) -/

/-! ### 2. Borel `passWordCode` and `flipCode` on `Wall` -/

theorem measurable_word_of {α : Type*} [MeasurableSpace α] {f : α → Word}
    (h : Measurable fun x => ((f x).left, (f x).right)) : Measurable f := by
  refine Measurable.of_comap_le ?_
  show MeasurableSpace.comap f
    (MeasurableSpace.comap (fun w : Word => (w.left, w.right)) Prod.instMeasurableSpace) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact h.comap_le

theorem measurable_wall_of {α : Type*} [MeasurableSpace α] {f : α → Wall}
    (h : Measurable fun x => ((f x).bottom, (f x).steps)) : Measurable f := by
  refine Measurable.of_comap_le ?_
  show MeasurableSpace.comap f
    (MeasurableSpace.comap (fun w : Wall => (w.bottom, w.steps)) Prod.instMeasurableSpace) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact h.comap_le

theorem measurable_wall_bottom : Measurable (fun u : Wall => u.bottom) :=
  measurable_fst.comp (comap_measurable (fun u : Wall => (u.bottom, u.steps)))

theorem measurable_wall_steps : Measurable (fun u : Wall => u.steps) :=
  measurable_snd.comp (comap_measurable (fun u : Wall => (u.bottom, u.steps)))

theorem measurable_list_cons {A : Type} [MeasurableSpace A] :
    Measurable (fun p : A × List A => p.1 :: p.2) := by
  refine Measurable.of_comap_le ?_
  show MeasurableSpace.comap _ (MeasurableSpace.comap (fun l : List A => fun i : ℕ => l[i]?) _) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine (measurable_pi_iff.2 fun i => ?_).comap_le
  cases i with
  | zero =>
    show Measurable fun p : A × List A => some p.1
    exact N21_3.measurable_some_comp measurable_fst
  | succ i =>
    show Measurable fun p : A × List A => p.2[i]?
    exact (N42_1ListCode.measurable_get i).comp measurable_snd

theorem measurable_list_reverse {A : Type} [MeasurableSpace A] [Inhabited A] :
    Measurable (List.reverse : List A → List A) := by
  have he : (List.reverse : List A → List A) =
      fun l => N42_1ListCode.decode (l.length, fun i => l.getD (l.length - 1 - i) default) := by
    funext l
    unfold N42_1ListCode.decode
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_reverse, List.getElem_ofFn, List.getD_eq_getElem?_getD]
    have hlt : l.length - 1 - i < l.length := by simp at hi1; omega
    simp [hlt]
  rw [he]
  refine N42_1ListCode.measurable_decode.comp (N42_1ListCode.measurable_length.prodMk ?_)
  refine measurable_pi_iff.2 fun i => ?_
  -- Countable piecewise over `l.length = n`!
  refine measurable_of_nat_cover (fun n : ℕ => {l : List A | l.length = n})
    (fun n => N42_1ListCode.measurable_length (measurableSet_singleton n))
    (fun l => ⟨l.length, rfl⟩) (fun n l => l.getD (n - 1 - i) default)
    (fun n => N42_1ListCode.measurable_getD default (n - 1 - i)) fun n l hl => ?_
  have hl' : l.length = n := hl
  rw [hl']

theorem measurable_wall_top : Measurable (fun u : Wall => u.top) := by
  have hsum : Measurable (fun l : Marks => ∑ i : Fin l.length, (l.get i).2) := by
    refine measurable_of_nat_cover (fun n : ℕ => {l : Marks | l.length = n})
      (fun n => N42_1ListCode.measurable_length (measurableSet_singleton n))
      (fun l => ⟨l.length, rfl⟩) (fun n l => ∑ i : Fin n, (l.getD i.1 (0, 0)).2)
      (fun n => Finset.measurable_sum Finset.univ fun i _ =>
        measurable_snd.comp (N42_1ListCode.measurable_getD (0, 0) i.1)) fun n l hl => ?_
    obtain rfl : l.length = n := hl
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2]
  exact measurable_wall_bottom.add (hsum.comp measurable_wall_steps)

def passWordCode (k : ℝ) (s : Side) (u : Wall) : Word :=
  let l : Marks := (0, -2 + u.bottom) :: u.steps.map (fun m => (s.sign * m.1, m.2))
  let j : Marks := [(0, avoid k)]
  s.select ⟨l, j⟩ ⟨j, l⟩

theorem measurable_passWordCode (k : ℝ) (s : Side) : Measurable (passWordCode k s) := by
  have hm_l : Measurable (fun u : Wall =>
      (0, -2 + u.bottom) :: u.steps.map (fun m => (s.sign * m.1, m.2))) :=
    measurable_list_cons.comp
      ((measurable_const.prodMk (measurable_const.add measurable_wall_bottom)).prodMk
        ((N42_1ListCode.measurable_map_list ((measurable_const.mul measurable_fst).prodMk measurable_snd)).comp
          measurable_wall_steps))
  cases s with
  | left =>
    exact measurable_word_of (hm_l.prodMk (measurable_const (a := ([(0, avoid k)] : Marks))))
  | right =>
    exact measurable_word_of ((measurable_const (a := ([(0, avoid k)] : Marks))).prodMk hm_l)

theorem passWordCode_eq (k : ℝ) (s : Side) {u : Wall} (hu : u.valid) :
    passWordCode k s u = passWord k s u := by
  have hch : u.change (fun x => -2 + x) = ⟨-2 + u.bottom, u.steps⟩ := by
    unfold Wall.change
    congr 1
    refine List.ext_getElem (by simp) fun n hn1 hn2 => ?_
    simp only [List.getElem_map]
    have hp : (u.steps[n]'hn2).1 = u.pos ⟨n, hn2⟩ := by simp [Wall.pos, List.get_eq_getElem]
    have hd : (u.steps[n]'hn2).2 = u.diff ⟨n, hn2⟩ := by simp [Wall.diff, List.get_eq_getElem]
    refine Prod.ext rfl ?_
    rw [hp, show -2 + u.val (u.pos ⟨n, hn2⟩) - (-2 + u.prior (u.pos ⟨n, hn2⟩)) =
      u.val (u.pos ⟨n, hn2⟩) - u.prior (u.pos ⟨n, hn2⟩) by ring,
      wall_val_sub_prior_at_pos hu ⟨n, hn2⟩, hd]
  unfold passWord passWordCode
  rw [hch]
  rfl

def flipCode (u : Wall) : Wall :=
  ⟨-u.top, u.steps.reverse.map fun m => (m.1⁻¹, m.2)⟩

theorem measurable_flipCode : Measurable flipCode := by
  have hm_steps : Measurable (fun u : Wall => u.steps.reverse.map fun m : ℝ × ℝ => (m.1⁻¹, m.2)) :=
    (N42_1ListCode.measurable_map_list ((measurable_inv.comp measurable_fst).prodMk measurable_snd)).comp
      (measurable_list_reverse.comp measurable_wall_steps)
  exact measurable_wall_of (measurable_wall_top.neg.prodMk hm_steps)

theorem flipCode_eq {u : Wall} (hu : u.valid) : flipCode u = u.flip :=
  (Wall.flip_eq hu).symm

/-! ### 3. Jointly Borel `stepCode k s` and `upArcCode k s` -/

abbrev CursorCode := C(N42_1ChartRead.K, Sph) × Word × Bool × Curve

def idCode : C(N42_1ChartRead.K, Sph) := ⟨Subtype.val, continuous_subtype_val⟩

def forwardDist (s : Side) (w : Word) : ℝ≥0∞ :=
  ⨅ i : ℕ, if 0 < s.sign * ((w.atSide s).getD i (0, 0)).1 then
    ENNReal.ofReal |((w.atSide s).getD i (0, 0)).1| else ⊤

theorem measurable_forwardDist (s : Side) : Measurable (forwardDist s) := by
  refine Measurable.iInf fun i => ?_
  have hm : Measurable (fun w : Word => ((w.atSide s).getD i (0, 0)).1) :=
    measurable_fst.comp (N42_1WordReads.measurable_getD s i)
  exact Measurable.ite ((measurable_const.mul hm) measurableSet_Ioi)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm)) measurable_const

theorem forwardDist_eq (s : Side) (w : Word) :
    forwardDist s w = sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) := by
  exact (N42_1WordReads.forward_distance_eq w s).symm

theorem forwardDist_eq_top_iff (s : Side) (w : Word) :
    forwardDist s w = ⊤ ↔ w.sites s ∩ s.ray = ∅ := by
  rw [forwardDist_eq]
  constructor
  · intro htop
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hle : ENNReal.ofReal |x| ≤ ⊤ := le_top
    have hs : sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) ≤ ENNReal.ofReal |x| :=
      sInf_le ⟨x, hx, rfl⟩
    rw [htop] at hs
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hs)
  · intro hemp
    rw [hemp, Set.image_empty, sInf_empty]

theorem forwardDist_toReal_eq {s : Side} {w : Word} (hne : w.sites s ∩ s.ray ≠ ∅) :
    (forwardDist s w).toReal = sInf (abs '' (w.sites s ∩ s.ray)) := by
  rw [forwardDist_eq]
  have hne' : (abs '' (w.sites s ∩ s.ray)).Nonempty :=
    (Set.nonempty_iff_ne_empty.2 hne).image abs
  have hfin : (w.sites s ∩ s.ray).Finite := by
    refine Set.Finite.subset (Finset.finite_toSet ((w.atSide s).map Prod.fst).toFinset) ?_
    rintro x ⟨⟨b, hb⟩, _⟩
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨(x, b), hb, rfl⟩)
  have hne_f : (abs '' (w.sites s ∩ s.ray)).Finite := hfin.image abs
  obtain ⟨m, hm, hmin⟩ : ∃ m ∈ abs '' (w.sites s ∩ s.ray), ∀ y ∈ abs '' (w.sites s ∩ s.ray), m ≤ y :=
    Set.exists_min_image _ id hne_f hne'
  have hm0 : 0 ≤ m := by obtain ⟨_, -, rfl⟩ := hm; exact abs_nonneg _
  have hsR : sInf (abs '' (w.sites s ∩ s.ray)) = m :=
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩ hm)
      (le_csInf hne' fun y hy => hmin y hy)
  have hsE : sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) = ENNReal.ofReal m := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, rfl⟩ := hm; exact sInf_le ⟨x, hx, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hmin |x| ⟨x, hx, rfl⟩)
  rw [hsE, hsR, ENNReal.toReal_ofReal hm0]

def stepCode (k : ℝ) (s : Side) (p : CursorCode × HField) : CursorCode × HField :=
  let chart := p.1.1
  let w := p.1.2.1
  let done := p.1.2.2.1
  let past := p.1.2.2.2
  let h := p.2
  if done then p
  else if w.ready then
    let a := sampleStage (k, w, h)
    let piece := Curve.ofRaw (PathMeasurable.raw a)
    let past' := N1_1J.joinC (past, N42_1RecordOperations.mapCurve chart piece)
    if a.life = ⊤ then ((chart, w, true, past'), h)
    else
      let t := a.life.toNNReal
      let chart' := N42_1RecordOperations.compCode (chart, N42_1StageChartCode.chartCode a t)
      let w' := N42_1WordReads.rewordC a w t
      let h' := N62_4.activeCode k a h t
      ((chart', w', false, past'), h')
  else
    let d := forwardDist s w
    if d = ⊤ then
      let past' := N1_1J.joinC (past, N42_1RecordOperations.mapCurve chart (alongRay s))
      ((chart, w, true, past'), h)
    else
      let x := s.sign * d.toReal
      let chart' := N42_1RecordOperations.compCode (chart, N42_1RecordOperations.translateCode x)
      let w' := N42_1RootCode.root k w x
      let h' := InteractingSLE.Exist.flowField x 0 h
      let past' := N1_1J.joinC (past, N42_1RecordOperations.mapCurve chart
        (Curve.ofRaw (N42_1RecordOperations.rawLine x)))
      ((chart', w', false, past'), h')

theorem measurable_stepCode {k : ℝ} (s : Side) (hsamp : Sampler sampleStage) :
    Measurable (stepCode k s) := by
  have hm_ch : Measurable (fun p : CursorCode × HField => p.1.1) := measurable_fst.fst
  have hm_w : Measurable (fun p : CursorCode × HField => p.1.2.1) := measurable_fst.snd.fst
  have hm_done : Measurable (fun p : CursorCode × HField => p.1.2.2.1) := measurable_fst.snd.snd.fst
  have hm_past : Measurable (fun p : CursorCode × HField => p.1.2.2.2) := measurable_fst.snd.snd.snd
  have hm_h : Measurable (fun p : CursorCode × HField => p.2) := measurable_snd
  have hm_a : Measurable (fun p : CursorCode × HField => sampleStage (k, p.1.2.1, p.2)) :=
    hsamp.1.comp (measurable_const.prodMk (hm_w.prodMk hm_h))
  have hm_life : Measurable (fun p : CursorCode × HField => (sampleStage (k, p.1.2.1, p.2)).life) :=
    PathMeasurable.measurable_life.comp hm_a
  have hm_t : Measurable (fun p : CursorCode × HField => (sampleStage (k, p.1.2.1, p.2)).life.toNNReal) :=
    ENNReal.measurable_toNNReal.comp hm_life
  have hm_piece_a : Measurable (fun p : CursorCode × HField =>
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, p.1.2.1, p.2)))) :=
    PathMeasurable.measurable_path'.comp hm_a
  have hm_past_a : Measurable (fun p : CursorCode × HField =>
      N1_1J.joinC (p.1.2.2.2, N42_1RecordOperations.mapCurve p.1.1
        (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, p.1.2.1, p.2)))))) :=
    N1_1J.measurable_joinC.comp (hm_past.prodMk (N42_1RecordOperations.measurable_mapCurve.comp (hm_ch.prodMk hm_piece_a)))
  have hm_act : Measurable (fun p : CursorCode × HField =>
      let a := sampleStage (k, p.1.2.1, p.2)
      let past' := N1_1J.joinC (p.1.2.2.2, N42_1RecordOperations.mapCurve p.1.1 (Curve.ofRaw (PathMeasurable.raw a)))
      if a.life = ⊤ then ((p.1.1, p.1.2.1, true, past'), p.2)
      else
        let t := a.life.toNNReal
        ((N42_1RecordOperations.compCode (p.1.1, N42_1StageChartCode.chartCode a t),
          N42_1WordReads.rewordC a p.1.2.1 t, false, past'), N62_4.activeCode k a p.2 t)) := by
    refine Measurable.ite (hm_life (MeasurableSet.singleton ⊤)) ?_ ?_
    · exact (hm_ch.prodMk (hm_w.prodMk (measurable_const.prodMk hm_past_a))).prodMk hm_h
    · have hm_ch' := N42_1RecordOperations.measurable_compCode.comp
        (hm_ch.prodMk (N42_1StageChartCode.measurable_chartCode.comp (hm_a.prodMk hm_t)))
      have hm_w' := N42_1WordReads.measurable_rewordC.comp ((hm_a.prodMk hm_t).prodMk hm_w)
      have hm_h' := (N62_4.measurable_activeCode k).comp ((hm_a.prodMk hm_t).prodMk hm_h)
      exact (hm_ch'.prodMk (hm_w'.prodMk (measurable_const.prodMk hm_past_a))).prodMk hm_h'
  have hm_d : Measurable (fun p : CursorCode × HField => forwardDist s p.1.2.1) :=
    (measurable_forwardDist s).comp hm_w
  have hm_x : Measurable (fun p : CursorCode × HField => s.sign * (forwardDist s p.1.2.1).toReal) :=
    measurable_const.mul (ENNReal.measurable_toReal.comp hm_d)
  have hm_conn : Measurable (fun p : CursorCode × HField =>
      let d := forwardDist s p.1.2.1
      if d = ⊤ then
        ((p.1.1, p.1.2.1, true, N1_1J.joinC (p.1.2.2.2, N42_1RecordOperations.mapCurve p.1.1 (alongRay s))), p.2)
      else
        let x := s.sign * d.toReal
        ((N42_1RecordOperations.compCode (p.1.1, N42_1RecordOperations.translateCode x),
          N42_1RootCode.root k p.1.2.1 x, false,
          N1_1J.joinC (p.1.2.2.2, N42_1RecordOperations.mapCurve p.1.1
            (Curve.ofRaw (N42_1RecordOperations.rawLine x)))),
          InteractingSLE.Exist.flowField x 0 p.2)) := by
    refine Measurable.ite (hm_d (MeasurableSet.singleton ⊤)) ?_ ?_
    · have hm_p' := N1_1J.measurable_joinC.comp
        (hm_past.prodMk (N42_1RecordOperations.measurable_mapCurve.comp (hm_ch.prodMk
          (measurable_const (a := alongRay s)))))
      exact (hm_ch.prodMk (hm_w.prodMk (measurable_const.prodMk hm_p'))).prodMk hm_h
    · have hm_ch' := N42_1RecordOperations.measurable_compCode.comp
        (hm_ch.prodMk (N42_1RecordOperations.measurable_translateCode.comp hm_x))
      have hm_w' := (N42_1RootCode.measurable_root k).comp (hm_w.prodMk hm_x)
      have hm_h' := InteractingSLE.Exist.StagedLaw.measurable_flowField_uncurry.comp (hm_x.prodMk hm_h)
      have hm_p' := N1_1J.measurable_joinC.comp
        (hm_past.prodMk (N42_1RecordOperations.measurable_mapCurve.comp
          (hm_ch.prodMk (CurveBorel.continuous_ofRaw.measurable.comp
            (N42_1RecordOperations.measurable_rawLine.comp hm_x)))))
      exact (hm_ch'.prodMk (hm_w'.prodMk (measurable_const.prodMk hm_p'))).prodMk hm_h'
  unfold stepCode
  exact Measurable.ite (hm_done (MeasurableSet.singleton true)) measurable_id
    (Measurable.ite (hm_w N62_4.measurableSet_ready_word) hm_act hm_conn)

def cursorCodeN (k : ℝ) (s : Side) (n : ℕ) (p : Wall × HField) : CursorCode × HField :=
  (stepCode k s)^[n] ((idCode, passWordCode k s p.1, false, Curve.const (pt 0)), p.2)

theorem measurable_cursorCodeN {k : ℝ} (s : Side) (n : ℕ) (hsamp : Sampler sampleStage) :
    Measurable (cursorCodeN k s n) :=
  ((measurable_stepCode s hsamp).iterate n).comp
    ((measurable_const.prodMk (((measurable_passWordCode k s).comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_const))).prodMk measurable_snd)

def upArcCode (k : ℝ) (s : Side) (p : Wall × HField) : Curve :=
  let n := sInf {m : ℕ | (cursorCodeN k s m p).1.2.2.1 = true}
  (cursorCodeN k s n p).1.2.2.2

theorem measurable_upArcCode {k : ℝ} (s : Side) (hsamp : Sampler sampleStage) :
    Measurable (upArcCode k s) := by
  let D : ℕ → Set (Wall × HField) := fun n => {p | sInf {m : ℕ | (cursorCodeN k s m p).1.2.2.1 = true} = n}
  have hdone_m : ∀ m : ℕ, MeasurableSet {p : Wall × HField | (cursorCodeN k s m p).1.2.2.1 = true} := fun m =>
    (measurable_fst.snd.snd.fst.comp (measurable_cursorCodeN s m hsamp)) (MeasurableSet.singleton true)
  have hDm : ∀ n : ℕ, MeasurableSet (D n) := fun n => by
    by_cases hn0 : n = 0
    · subst hn0
      have heq : D 0 = {p | (cursorCodeN k s 0 p).1.2.2.1 = true} ∪
          ⋂ m : ℕ, {p | (cursorCodeN k s m p).1.2.2.1 = true}ᶜ := by
        ext p; simp only [D, mem_setOf_eq, mem_union, mem_iInter, mem_compl_iff]
        by_cases hne : {m : ℕ | (cursorCodeN k s m p).1.2.2.1 = true}.Nonempty
        · constructor
          · intro h0; left; have := Nat.sInf_mem hne; rwa [h0] at this
          · rintro (h0 | hall)
            · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
            · obtain ⟨m, hm⟩ := hne; exact absurd hm (hall m)
        · have hemp := Set.not_nonempty_iff_eq_empty.1 hne
          rw [hemp, Nat.sInf_empty]
          exact ⟨fun _ => Or.inr fun m hm => by have : m ∈ (∅ : Set ℕ) := hemp ▸ hm; exact this, fun _ => rfl⟩
      rw [heq]; exact (hdone_m 0).union (MeasurableSet.iInter fun m => (hdone_m m).compl)
    · have heq : D n = {p | (cursorCodeN k s n p).1.2.2.1 = true} ∩
          ⋂ m ∈ Finset.range n, {p | (cursorCodeN k s m p).1.2.2.1 = true}ᶜ := by
        ext p; simp only [D, mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
        constructor
        · intro hsn
          have hne : {m : ℕ | (cursorCodeN k s m p).1.2.2.1 = true}.Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty] at hsn; exact hn0 hsn.symm
          refine ⟨hsn ▸ Nat.sInf_mem hne, fun m hm hmt => by
            have := Nat.sInf_le (s := {m : ℕ | (cursorCodeN k s m p).1.2.2.1 = true}) hmt
            omega⟩
        · rintro ⟨hnt, hprev⟩
          refine le_antisymm (Nat.sInf_le hnt) (le_csInf ⟨n, hnt⟩ fun m hm => ?_)
          by_contra hlt; push_neg at hlt; exact hprev m hlt hm
      rw [heq]; exact (hdone_m n).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun m _ => (hdone_m m).compl)
  refine measurable_of_nat_cover D hDm (fun p => ⟨_, rfl⟩) (fun n p => (cursorCodeN k s n p).1.2.2.2)
    (fun n => measurable_fst.snd.snd.snd.comp (measurable_cursorCodeN s n hsamp)) fun n p hp => ?_
  have hp' : sInf {m : ℕ | (cursorCodeN k s m p).1.2.2.1 = true} = n := hp
  show (cursorCodeN k s (sInf {m : ℕ | (cursorCodeN k s m p).1.2.2.1 = true}) p).1.2.2.2 = _
  rw [hp']

/-- Steps at which the sampled stage is usable: generated, with an ordered word after it. -/
def goodSteps (k : ℝ) : Set (Word × HField) :=
  {p | p.1.ready → sampleStage (k, p.1, p.2) ∈ N4_6Gen.Gen ∧
    ((sampleStage (k, p.1, p.2)).life ≠ ⊤ →
      (N42_1WordReads.rewordC (sampleStage (k, p.1, p.2)) p.1
        (sampleStage (k, p.1, p.2)).life.toNNReal).ordered)}

theorem goodSteps_facts {k : ℝ} (hk : ordinary k) (hsamp : Sampler sampleStage) :
    MeasurableSet (goodSteps k) ∧ ∀ w : Word, ∀ᵐ h₀ ∂w.field k, (w, h₀) ∈ goodSteps k := by
  let s1 : Word × HField → Stage := fun p => sampleStage (k, p.1, p.2)
  have hs1_m : Measurable s1 := hsamp.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  -- Measurable ordered-word predicate (via `N42_1WordReads` / `N2_3KK.encN` + `N15_1M.measurableSet_ordered`):
  have hord_m : MeasurableSet {w : Word | w.ordered} := by
    have hm (nL nR : ℕ) : MeasurableSet {p : InteractingSLE.Exist.Staged.WordData nL nR | (N2_3KK.wordOf p).ordered} := by
      have he : {p : InteractingSLE.Exist.Staged.WordData nL nR | (N2_3KK.wordOf p).ordered} =
          Prod.fst ⁻¹' {p : (Fin nL → ℝ) × (Fin nR → ℝ) | InteractingSLE.IsOrderedForceWord p.1 p.2} := by
        ext p
        have hL : (N2_3KK.wordOf p).left.length = nL := List.length_ofFn
        have hR : (N2_3KK.wordOf p).right.length = nR := List.length_ofFn
        have hxL : (N2_3KK.wordOf p).xL = fun i => p.1.1 (Fin.cast hL i) := funext (FlowLineLaw.wordOf_xL p.1.1 p.1.2 p.2.1 p.2.2)
        have hxR : (N2_3KK.wordOf p).xR = fun i => p.1.2 (Fin.cast hR i) := funext (FlowLineLaw.wordOf_xR p.1.1 p.1.2 p.2.1 p.2.2)
        change InteractingSLE.IsOrderedForceWord (N2_3KK.wordOf p).xL (N2_3KK.wordOf p).xR ↔ InteractingSLE.IsOrderedForceWord p.1.1 p.1.2
        rw [hxL, hxR]
        have hcast {a b c d : ℕ} (h1 : a = b) (h2 : c = d) (L : Fin b → ℝ) (R : Fin d → ℝ) :
            InteractingSLE.IsOrderedForceWord (fun i => L (Fin.cast h1 i)) (fun i => R (Fin.cast h2 i)) ↔
              InteractingSLE.IsOrderedForceWord L R := by subst a c; rfl
        exact hcast hL hR _ _
      rw [he]; exact measurable_fst N15_1M.measurableSet_ordered
    have he : {w : Word | w.ordered} =
        ⋃ n : ℕ × ℕ, {w | (w.left.length, w.right.length) = n} ∩
          (N2_3KK.encN n.1 n.2) ⁻¹' {p : InteractingSLE.Exist.Staged.WordData n.1 n.2 | (N2_3KK.wordOf p).ordered} := by
      ext w; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
      constructor
      · intro h; refine ⟨(w.left.length, w.right.length), rfl, ?_⟩; rwa [N4_6.wordOf_encN rfl rfl]
      · rintro ⟨⟨nL, nR⟩, hlen, hord⟩
        have hL : w.left.length = nL := congrArg Prod.fst hlen
        have hR : w.right.length = nR := congrArg Prod.snd hlen
        subst hL; subst hR; rwa [N4_6.wordOf_encN rfl rfl] at hord
    rw [he]
    refine MeasurableSet.iUnion fun n => ?_
    have hlen_m : Measurable (fun w : Word => (w.left.length, w.right.length)) :=
      (N42_1ListCode.measurable_length.comp (measurable_fst.comp (comap_measurable fun w : Word => (w.left, w.right)))).prodMk
        (N42_1ListCode.measurable_length.comp (measurable_snd.comp (comap_measurable fun w : Word => (w.left, w.right))))
    exact (hlen_m (MeasurableSet.singleton n)).inter ((N2_3KK.measurable_encN n.1 n.2) (hm n.1 n.2))
  -- Measurable good-step event `G_step`: if `w.ready`, then `s1 p ∈ N4_6Gen.Gen` AND `(rewordC (s1 p) w life.toNNReal).ordered`!
  let G_step : Set (Word × HField) := goodSteps k
  have hG_step_m : MeasurableSet G_step := by
    have h1 : MeasurableSet {p : Word × HField | p.1.ready} := measurable_fst N62_4.measurableSet_ready_word
    have h2 : MeasurableSet {p : Word × HField | s1 p ∈ N4_6Gen.Gen} := hs1_m N4_6Gen.measurableSet_gen
    have h3 : MeasurableSet {p : Word × HField | (s1 p).life ≠ ⊤ →
        (N42_1WordReads.rewordC (s1 p) p.1 (s1 p).life.toNNReal).ordered} := by
      have hm_rew : Measurable (fun p : Word × HField =>
          N42_1WordReads.rewordC (s1 p) p.1 (s1 p).life.toNNReal) :=
        N42_1WordReads.measurable_rewordC.comp
          ((hs1_m.prodMk (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp hs1_m))).prodMk
            measurable_fst)
      have he : {p : Word × HField | (s1 p).life ≠ ⊤ →
          (N42_1WordReads.rewordC (s1 p) p.1 (s1 p).life.toNNReal).ordered} =
          {p | (s1 p).life = ⊤} ∪ {p | (N42_1WordReads.rewordC (s1 p) p.1 (s1 p).life.toNNReal).ordered} := by
        ext p; simp only [mem_setOf_eq, mem_union]; tauto
      rw [he]
      exact ((PathMeasurable.measurable_life.comp hs1_m) (MeasurableSet.singleton ⊤)).union (hm_rew hord_m)
    exact (h1.compl.union (h2.inter h3)).congr (Set.ext fun p => imp_iff_not_or.symm)
  have hG_ae : ∀ w : Word, ∀ᵐ h₀ ∂w.field k, (w, h₀) ∈ G_step := by
    intro w
    by_cases hwr : w.ready
    · have hwo : w.ordered := hwr.1
      have hGw_m : MeasurableSet {h₀ : HField | (w, h₀) ∈ G_step} :=
        (measurable_const.prodMk measurable_id) hG_step_m
      obtain ⟨e, X, H, ⟨hXm, ⟨F, B, hP, hC, -⟩, hfg⟩, -, hlaw⟩ := N4_1.coupled_spec hk.1 hwo
      have hmeas_c : Measurable (fun ω => (X ω, H ω)) := hXm.prodMk hC.2.1
      have hpre_m : MeasurableSet {x : Stage × HField | (w, x.2) ∈ G_step} := measurable_snd hGw_m
      rw [← N4_1.coupled_snd' hk.1 hwo, ae_map_iff measurable_snd.aemeasurable hGw_m,
        ← hlaw, ae_map_iff hmeas_c.aemeasurable hpre_m]
      have hs1_e : ∀ᵐ ω ∂e.law, sampleStage (k, w, H ω) = X ω :=
        ae_of_ae_map hmeas_c.aemeasurable (hlaw.symm ▸ hsamp.2 k hk w hwr)
      have hgen_e : ∀ᵐ ω ∂e.law, X ω ∈ N4_6Gen.Gen :=
        ae_of_ae_map hmeas_c.aemeasurable (hlaw.symm ▸ N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hwo))
      filter_upwards [hs1_e, hgen_e, hfg, hC.1.2.2.2.2] with ω h1e hge ⟨hfr, _⟩ hp _
      show sampleStage (k, w, H ω) ∈ N4_6Gen.Gen ∧
        ((sampleStage (k, w, H ω)).life ≠ ⊤ →
          (N42_1WordReads.rewordC (sampleStage (k, w, H ω)) w (sampleStage (k, w, H ω)).life.toNNReal).ordered)
      rw [h1e]
      refine ⟨hge, fun hlt_top => ?_⟩
      rw [N42_1WordReads.rewordC_eq hfr]
      -- Pass `(X ω).reword w r` to the limit as `r ↑ (X ω).life.toNNReal` (or `r = 0` if `life = 0`)!
      set t := (X ω).life.toNNReal
      by_cases hl0 : (X ω).life = 0
      · have ht0 : t = 0 := by simp [t, hl0]
        rw [ht0]
        unfold Stage.reword Word.ordered InteractingSLE.IsOrderedForceWord
        have hW0 : (X ω).W 0 = 0 := hp.1
        have hVL0 : ∀ i, (X ω).toDrive.left w i 0 = w.xL i := hp.2.1
        have hVR0 : ∀ i, (X ω).toDrive.right w i 0 = w.xR i := hp.2.2.1
        refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
        · simpa [Word.xL, hW0, hVL0] using hwo.1 (show Fin.cast List.length_ofFn i ≤ Fin.cast List.length_ofFn j from hij)
        · simpa [Word.xL, hW0, hVL0] using hwo.2.1 (Fin.cast List.length_ofFn i)
        · simpa [Word.xR, hW0, hVR0] using hwo.2.2.1 (show Fin.cast List.length_ofFn i ≤ Fin.cast List.length_ofFn j from hij)
        · simpa [Word.xR, hW0, hVR0] using hwo.2.2.2 (Fin.cast List.length_ofFn i)
      · have ht_pos : (0 : ℝ≥0) < t := ENNReal.toNNReal_pos hl0 hlt_top
        haveI : NeBot (𝓝[<] t) := mem_closure_iff_nhdsWithin_neBot.1 (by
          rw [closure_Iio' (a := t) ⟨0, ht_pos⟩]; exact mem_Iic.2 le_rfl)
        have hrl : ∀ r : ℝ≥0, r < t → (r : ℝ≥0∞) < (X ω).life := fun r hr => by
          have : (r : ℝ≥0∞) < (t : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hr
          rwa [ENNReal.coe_toNNReal hlt_top] at this
        obtain ⟨-, -, -, -, -, -, hanti, hLw, hwR, hmono, -⟩ := hp
        have hW_c : Continuous (X ω).W := hfr.1
        have hV_c : ∀ d i, Continuous ((X ω).V d i) := hfr.2.1
        have eL : ∀ i, ((X ω).reword w t).xL i =
            (X ω).toDrive.left w (Fin.cast List.length_ofFn i) t - (X ω).W t :=
          fun i => congrArg Prod.fst (List.get_ofFn _ i)
        have eR : ∀ i, ((X ω).reword w t).xR i =
            (X ω).toDrive.right w (Fin.cast List.length_ofFn i) t - (X ω).W t :=
          fun i => congrArg Prod.fst (List.get_ofFn _ i)
        refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
        · have hc1 : Tendsto (fun r => (X ω).toDrive.left w (Fin.cast List.length_ofFn j) r - (X ω).W r) (𝓝[<] t)
              (𝓝 ((X ω).toDrive.left w (Fin.cast List.length_ofFn j) t - (X ω).W t)) :=
            ((hV_c .left _).sub hW_c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hc2 : Tendsto (fun r => (X ω).toDrive.left w (Fin.cast List.length_ofFn i) r - (X ω).W r) (𝓝[<] t)
              (𝓝 ((X ω).toDrive.left w (Fin.cast List.length_ofFn i) t - (X ω).W t)) :=
            ((hV_c .left _).sub hW_c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          refine (eL j).le.trans ((le_of_tendsto_of_tendsto hc1 hc2 ?_).trans (eL i).ge)
          filter_upwards [self_mem_nhdsWithin] with r hr
          exact sub_le_sub_right (hanti r (hrl r hr)
            (show Fin.cast List.length_ofFn i ≤ Fin.cast List.length_ofFn j from hij)) _
        · have hc1 : Tendsto (fun r => (X ω).toDrive.left w (Fin.cast List.length_ofFn i) r - (X ω).W r) (𝓝[<] t)
              (𝓝 ((X ω).toDrive.left w (Fin.cast List.length_ofFn i) t - (X ω).W t)) :=
            ((hV_c .left _).sub hW_c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          refine (eL i).le.trans (le_of_tendsto hc1 ?_)
          filter_upwards [self_mem_nhdsWithin] with r hr
          exact sub_nonpos.2 (hLw r (hrl r hr) _)
        · have hc1 : Tendsto (fun r => (X ω).toDrive.right w (Fin.cast List.length_ofFn i) r - (X ω).W r) (𝓝[<] t)
              (𝓝 ((X ω).toDrive.right w (Fin.cast List.length_ofFn i) t - (X ω).W t)) :=
            ((hV_c .right _).sub hW_c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hc2 : Tendsto (fun r => (X ω).toDrive.right w (Fin.cast List.length_ofFn j) r - (X ω).W r) (𝓝[<] t)
              (𝓝 ((X ω).toDrive.right w (Fin.cast List.length_ofFn j) t - (X ω).W t)) :=
            ((hV_c .right _).sub hW_c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          refine (eR i).le.trans ((le_of_tendsto_of_tendsto hc1 hc2 ?_).trans (eR j).ge)
          filter_upwards [self_mem_nhdsWithin] with r hr
          exact sub_le_sub_right (hmono r (hrl r hr)
            (show Fin.cast List.length_ofFn i ≤ Fin.cast List.length_ofFn j from hij)) _
        · have hc1 : Tendsto (fun r => (X ω).toDrive.right w (Fin.cast List.length_ofFn i) r - (X ω).W r) (𝓝[<] t)
              (𝓝 ((X ω).toDrive.right w (Fin.cast List.length_ofFn i) t - (X ω).W t)) :=
            ((hV_c .right _).sub hW_c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          refine le_trans (ge_of_tendsto hc1 ?_) (eR i).ge
          filter_upwards [self_mem_nhdsWithin] with r hr
          exact sub_nonneg.2 (hwR r (hrl r hr) _)
    · exact Filter.Eventually.of_forall fun _ hr => absurd hr hwr
  exact ⟨hG_step_m, hG_ae⟩

/-- The zipping chart of a generated stage, up to its life. -/
theorem zip_props {a : Stage} (hgen : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (t : ℝ≥0) (htl : (t : ℝ≥0∞) ≤ a.life) :
    ContinuousOn (a.zipChart t) (closure half) ∧
    MapsTo (a.zipChart t) (closure half) (closure half) ∧
    (∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z)) ∧
    a.zipChart t (pt 0) = pt (a.η t) := by
  by_cases ht0 : t = 0
  · rw [ht0]
    have h0 := N42_1Origin.zipChart_zero hW hW0
    refine ⟨continuousOn_id.congr h0, fun z hz => by rw [h0 hz]; exact hz, fun z hz => ?_, ?_⟩
    · rw [h0 (subset_closure ⟨z, hz, rfl⟩)]
      have hz0 := QuantumZipper.E6.fwdMapInv_zero_eq_self
        (W := a.toDrive.realDriver) (hW.comp continuous_real_toNNReal)
        (by simpa [Drive.realDriver] using hW0) hz
      exact (congrArg pt hz0).symm
    · rw [h0 N6_6.pt_zero_mem_closure_half]
      exact (congrArg pt (N4_1.eta_zero hgen)).symm
  · have h := N42_1ClosedChart.zipChart_closed hgen hW hW0 (pos_iff_ne_zero.2 ht0) htl
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### 4. Agreement `upArcCode k s ((F ω).data, (F ω).field) = (F ω).arc` for ANY fresh `Pass` family! -/

theorem upArcCode_eq_of_step_fresh {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {k : ℝ} {s : Side}
    (hk : ordinary k) (hsamp : Sampler sampleStage)
    {prior : Ω → X} {F : Ω → Pass}
    (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hFdata : ∀ᵐ ω ∂P, (F ω).data.valid)
    (hFfresh : ∀ n, Given (P.restrict {ω | ((F ω).cursor n).done = false})
      (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k))
    (hFhist : AEMeasurable (fun ω => (F ω).endHistory) P) :
    ∀ᵐ ω ∂P, upArcCode k s ((F ω).data, (F ω).field) = (F ω).arc ∧
      ∀ n, ((F ω).cursor n).w.ordered ∧
        ContinuousOn ((F ω).cursor n).chart (closure half) ∧
        MapsTo ((F ω).cursor n).chart (closure half) (closure half) ∧
        (((F ω).cursor n).done = false →
          ((F ω).cursor n).past.finish = ((F ω).cursor n).chart (pt 0)) := by
  let s1 : Word × HField → Stage := fun p => sampleStage (k, p.1, p.2)
  have hs1_m : Measurable s1 := hsamp.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  let G_step := goodSteps k
  obtain ⟨hG_step_m, hG_ae⟩ := goodSteps_facts hk hsamp
  have hstep_ae : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ((F ω).cursor n).done = false → (((F ω).cursor n).w, ((F ω).cursor n).h) ∈ G_step := by
    intro n
    have hGn := hFfresh n
    have hE_pull : MeasurableSet {q : (X × (ℕ → Curve × Word × Bool × SphereMap) × Word) × HField |
        (q.1.2.2, q.2) ∈ G_step} :=
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd) hG_step_m
    have hae_rest := N1_1.ae_of_given hGn hE_pull (Filter.Eventually.of_forall fun z => hG_ae z.2.2)
    have hdone_aem : AEMeasurable (fun ω => ((F ω).cursor n).done) P := by
      have hend := hFhist
      exact ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply n)).comp_aemeasurable hend
    exact (ae_restrict_iff'₀ (hdone_aem.nullMeasurable (MeasurableSet.singleton false))).1 hae_rest
  have htr_line : ∀ x : ℝ, (linePiece 0 x).trace ⊆ closure half := fun x => by
    have hc1 : ContinuousOn (fun t : ℝ => realPt (0 + t * (x - 0))) unitInterval :=
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    rw [show linePiece 0 x = Curve.ofRaw (N1_1.rawOf hc1) from N1_1.ofFun_eq_rawOf hc1, N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩; exact N9_8.realPt_mem_closure_half _
  have htr_ray : (alongRay s).trace ⊆ closure half := by
    rw [N14_1.alongRay_eq, N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    change N14_1.rayFun s u ∈ closure half
    unfold N14_1.rayFun; split_ifs
    · exact N9_8.realPt_mem_closure_half _
    · exact N17_2Chart.pole_mem
  filter_upwards [hFdata, ae_all_iff.2 hstep_ae] with ω hu hall
  set c : ℕ → Cursor := (F ω).cursor
  set cc : ℕ → CursorCode × HField := fun n => cursorCodeN k s n ((F ω).data, (F ω).field)
  have hinv : ∀ n : ℕ,
      (cc n).1.2.2.1 = (c n).done ∧
      (cc n).1.2.1 = (c n).w ∧
      (cc n).2 = (c n).h ∧
      (cc n).1.2.2.2 = (c n).past ∧
      (c n).w.ordered ∧
      ContinuousOn (c n).chart (closure half) ∧
      MapsTo (c n).chart (closure half) (closure half) ∧
      (∀ z : N42_1ChartRead.K, (cc n).1.1 z = (c n).chart z) ∧
      ((c n).done = false → (c n).past.finish = (c n).chart (pt 0)) := by
    have hcur : ∀ m, c m = (fun c : Cursor => c.step k s)^[m]
        (Cursor.beginPass k s (F ω).data (F ω).field) := fun m => by
      show (F ω).cursor m = _
      unfold Pass.cursor; rw [hFk ω, hFs ω]
    intro n
    induction n with
    | zero =>
      have hc0 : c 0 = Cursor.beginPass k s (F ω).data (F ω).field := hcur 0
      rw [hc0]
      refine ⟨rfl, passWordCode_eq k s hu, rfl, rfl, passWord_ordered hu, continuousOn_id,
        mapsTo_id _, fun _ => rfl, fun _ => ?_⟩
      -- `(Curve.const (pt 0)).finish = pt 0`
      have hconst : Curve.const (pt 0) = Curve.ofRaw (N1_1.rawOf (continuousOn_const (c := pt 0))) :=
        N1_1.ofFun_eq_rawOf continuousOn_const
      show (Curve.const (pt 0)).finish = pt 0
      rw [hconst, N4_3Rep.finish_ofRaw]; rfl
    | succ n ih =>
      obtain ⟨hdone, hw, hh, hpast, hword, hch_c, hch_m, hch_eq, hfin⟩ := ih
      have hc_step : c (n + 1) = (c n).step k s := by
        rw [hcur (n + 1), hcur n, Function.iterate_succ_apply']
      have hcc_step : cc (n + 1) = stepCode k s (cc n) := Function.iterate_succ_apply' _ n _
      rw [hc_step, hcc_step]
      by_cases hd : (c n).done = true
      · have h1 : (c n).step k s = c n := by unfold Cursor.step; rw [if_pos hd]
        have h2 : stepCode k s (cc n) = cc n := by unfold stepCode; exact if_pos (hdone.trans hd)
        rw [h1, h2]
        exact ⟨hdone, hw, hh, hpast, hword, hch_c, hch_m, hch_eq, hfin⟩
      · have hdf : (c n).done = false := Bool.eq_false_iff.2 hd
        unfold Cursor.step stepCode
        simp only [hdone, hw, hh, hpast, hd, Bool.false_eq_true, ↓reduceIte]
        have hfin_n : (c n).past.finish = (c n).chart (pt 0) := hfin hdf
        by_cases hrdy : (c n).w.ready
        · simp only [hrdy, ↓reduceIte]
          unfold Cursor.activeStep
          set a : Stage := sampleStage (k, (c n).w, (c n).h)
          obtain ⟨hgen_m, hrew_ord_m⟩ := hall n hdf hrdy
          have hgen : a.generated := N4_6Gen.generated_of_mem hgen_m
          have hW : Continuous a.W := hgen_m.1.1.1
          have hV : ∀ d i, Continuous (a.V d i) := hgen_m.1.1.2.1
          have hηc : Continuous a.η := hgen_m.1.1.2.2
          have hW0 : a.W 0 = 0 := hgen_m.1.2.1
          have hgood : a ∈ PathMeasurable.good := hgen_m.1.2.2
          have hpath_eq : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
            (PathMeasurable.path_eq_raw hgood).symm
          have ha_tr : a.path.trace ⊆ closure half := by
            rw [← hpath_eq, N4_1.trace_ofRaw]
            rintro _ ⟨u, rfl⟩
            rw [PathMeasurable.raw_apply, if_pos hgood]
            have hη_ge : ∀ t : ℝ≥0, 0 ≤ (a.η t).im := N2_3.eta_im_nonneg hgen
            unfold Stage.fromTime; split_ifs
            · exact N1_1.pt_mem_cl (hη_ge _)
            · unfold Stage.endPoint; split_ifs
              · exact N17_2Chart.pole_mem
              · exact N1_1.pt_mem_cl (hη_ge _)
          have hmap_eq : N42_1RecordOperations.mapCurve (cc n).1.1 (Curve.ofRaw (PathMeasurable.raw a)) =
              a.path.map (c n).chart := by
            rw [hpath_eq]
            exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq ha_tr
          have ha_start : (a.path.map (c n).chart).start = (c n).chart (pt 0) := by
            have hK : IsCompact (closure half) := isClosed_closure.isCompact
            rw [N17_2Chart.map_eq hK ha_tr hch_c, N4_3Rep.start_ofRaw]
            change (c n).chart (a.path.rep 0) = _
            have ha0 : a.path.start = pt 0 := by
              rw [← hpath_eq, N4_3Rep.start_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
              simp [Stage.fromTime, N4_1.eta_zero hgen]
            have hrep0 : a.path.rep 0 = a.path.start := by simp [Curve.start, Curve.run]
            rw [hrep0, ha0]
          have hjoin_eq : N1_1J.joinC ((c n).past, N42_1RecordOperations.mapCurve (cc n).1.1 (Curve.ofRaw (PathMeasurable.raw a))) =
              (c n).past.join (a.path.map (c n).chart) := by
            rw [hmap_eq]
            exact N1_1J.joinC_eq_join (hfin_n.trans ha_start.symm)
          by_cases hl : a.life = ⊤
          · simp only [hl, ↓reduceIte, Cursor.complete]
            exact ⟨(by first | trivial | rfl), (by first | trivial | rfl), (by first | trivial | rfl), hjoin_eq, hword, hch_c, hch_m, hch_eq,
              fun hf => Bool.noConfusion (show true = false from hf)⟩
          · simp only [hl, ↓reduceIte]
            set t : ℝ≥0 := a.life.toNNReal
            have htl : (t : ℝ≥0∞) ≤ a.life := le_of_eq (ENNReal.coe_toNNReal hl)
            have hzc_props := zip_props hgen hW hW0 t htl
            have hcc_eq : ∀ z : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t z = a.zipChart t z :=
              N42_1StageChartCode.chartCode_eq hW hW0 t hzc_props.1 hzc_props.2.2.1
            have hcomp_eq : ∀ z : N42_1ChartRead.K,
                N42_1RecordOperations.compCode ((cc n).1.1, N42_1StageChartCode.chartCode a t) z =
                  ((c n).chart ∘ a.zipChart t) z := fun z => by
              have hmaps_z : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t w ∈ closure half :=
                fun w => by rw [hcc_eq w]; exact hzc_props.2.1 w.2
              rw [N42_1RecordOperations.compCode_eq hmaps_z z, hch_eq]
              show (c n).chart (N42_1StageChartCode.chartCode a t z) = (c n).chart (a.zipChart t z)
              rw [hcc_eq z]
            have hreword_eq : N42_1WordReads.rewordC a (c n).w t = a.reword (c n).w t := by
              unfold N42_1WordReads.rewordC Stage.reword
              simp_rw [StageLaw.reg_eq hW, StageLaw.reg_eq (hV _ _)]
              rfl
            have hact_eq : N62_4.activeCode k a (c n).h t = a.active k (c n).h t :=
              N62_4.activeCode_eq hW hW0
            have hrew_ord : (a.reword (c n).w t).ordered := by
              rw [← hreword_eq]
              exact hrew_ord_m hl
            have hfin_next : ((c n).past.join (a.path.map (c n).chart)).finish =
                ((c n).chart ∘ a.zipChart t) (pt 0) := by
              rw [← hjoin_eq]
              have ha_fin : (a.path.map (c n).chart).finish = (c n).chart (pt (a.η t)) := by
                have hK : IsCompact (closure half) := isClosed_closure.isCompact
                rw [N17_2Chart.map_eq hK ha_tr hch_c, N4_3Rep.finish_ofRaw]
                change (c n).chart (a.path.rep 1) = _
                have ha1 : a.path.finish = pt (a.η t) := by
                  rw [← hpath_eq, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
                  simp [Stage.fromTime, Stage.endPoint, hl, t]
                have hrep1 : a.path.rep 1 = a.path.finish := by simp [Curve.finish, Curve.run]
                rw [hrep1, ha1]
              have hconc_fin := finish_joinC (hfin_n.trans ha_start.symm)
              rw [hmap_eq, hconc_fin, ha_fin, Function.comp_apply, hzc_props.2.2.2]
            exact ⟨(by first | trivial | rfl), hreword_eq, hact_eq, hjoin_eq, hrew_ord,
              hch_c.comp hzc_props.1 hzc_props.2.1, hch_m.comp hzc_props.2.1, hcomp_eq, fun _ => hfin_next⟩
        · -- `connect` branch!
          simp only [hrdy, ↓reduceIte]
          unfold Cursor.connect
          by_cases hemp : (c n).w.sites s ∩ s.ray = ∅
          · have hd_top : forwardDist s (c n).w = ⊤ := (forwardDist_eq_top_iff s (c n).w).2 hemp
            simp only [hemp, hd_top, ↓reduceIte, Cursor.complete]
            have hmap_r : N42_1RecordOperations.mapCurve (cc n).1.1 (alongRay s) =
                (alongRay s).map (c n).chart :=
              N42_1RecordOperations.mapCurve_eq hch_c hch_eq htr_ray
            have hr_st : ((alongRay s).map (c n).chart).start = (c n).chart (pt 0) := by
              have hK : IsCompact (closure half) := isClosed_closure.isCompact
              rw [N17_2Chart.map_eq hK htr_ray hch_c, N4_3Rep.start_ofRaw]
              have hrep0 : (alongRay s).rep 0 = (alongRay s).start := by simp [Curve.start, Curve.run]
              change (c n).chart ((alongRay s).rep 0) = _
              rw [hrep0, alongRay_start s]
            have hjoin_r : N1_1J.joinC ((c n).past, N42_1RecordOperations.mapCurve (cc n).1.1 (alongRay s)) =
                (c n).past.join ((alongRay s).map (c n).chart) := by
              rw [hmap_r]; exact N1_1J.joinC_eq_join (hfin_n.trans hr_st.symm)
            exact ⟨(by first | trivial | rfl), (by first | trivial | rfl), (by first | trivial | rfl), hjoin_r, hword, hch_c, hch_m, hch_eq,
              fun hf => Bool.noConfusion (show true = false from hf)⟩
          · have hd_ne : forwardDist s (c n).w ≠ ⊤ := fun h => hemp ((forwardDist_eq_top_iff s (c n).w).1 h)
            simp only [hemp, hd_ne, ↓reduceIte]
            set x : ℝ := s.sign * sInf (abs '' ((c n).w.sites s ∩ s.ray))
            have hx_eq : s.sign * (forwardDist s (c n).w).toReal = x := by
              rw [forwardDist_toReal_eq hemp]
            rw [hx_eq]
            have htr_aff : translate x = N17_2Chart.aff 1 x := translate_eq_aff x
            have htr_c : ContinuousOn (translate x) (closure half) := by
              rw [htr_aff]; exact (N17_2Chart.continuous_aff one_pos x).continuousOn
            have htr_m : MapsTo (translate x) (closure half) (closure half) := by
              rw [htr_aff]; exact N17_2Chart.mapsTo_aff one_pos x
            have hcomp_eq : ∀ z : N42_1ChartRead.K,
                N42_1RecordOperations.compCode ((cc n).1.1, N42_1RecordOperations.translateCode x) z =
                  ((c n).chart ∘ translate x) z := fun z => by
              rw [N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps x) z, hch_eq]
              rfl
            have hroot_eq : N42_1RootCode.root k (c n).w x = (c n).w.atNewRoot k x := by
              rw [N42_1RootCode.root_eq_steps hword k x]
              unfold Word.atNewRoot N7_1H.stepsOf
              rw [N42_1Connector.breaks_eq_marksF]
            have hflow_eq : InteractingSLE.Exist.flowField x 0 (c n).h =
                pullAdd hWin (fun z : ℂ => z + (x : ℂ)) (fun _ => 0) (c n).h :=
              (N42_1Translation.pullAdd_translate x 0 (c n).h).symm
            have hline_map : N42_1RecordOperations.mapCurve (cc n).1.1
                (Curve.ofRaw (N42_1RecordOperations.rawLine x)) = (linePiece 0 x).map (c n).chart := by
              rw [N42_1RecordOperations.linePiece_eq x]
              exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq (htr_line x)
            have hl_st : ((linePiece 0 x).map (c n).chart).start = (c n).chart (pt 0) := by
              have hK : IsCompact (closure half) := isClosed_closure.isCompact
              rw [N17_2Chart.map_eq hK (htr_line x) hch_c, N4_3Rep.start_ofRaw]
              have hrep0 : (linePiece 0 x).rep 0 = (linePiece 0 x).start := by simp [Curve.start, Curve.run]
              have hst0 : (linePiece 0 x).start = pt 0 := by
                rw [← N42_1RecordOperations.linePiece_eq x, N4_3Rep.start_ofRaw]; simp [N42_1RecordOperations.rawLine, realPt]
              change (c n).chart ((linePiece 0 x).rep 0) = _
              rw [hrep0, hst0]
            have hjoin_l : N1_1J.joinC ((c n).past, N42_1RecordOperations.mapCurve (cc n).1.1
                (Curve.ofRaw (N42_1RecordOperations.rawLine x))) =
                (c n).past.join ((linePiece 0 x).map (c n).chart) := by
              rw [hline_map]; exact N1_1J.joinC_eq_join (hfin_n.trans hl_st.symm)
            have hfin_next : ((c n).past.join ((linePiece 0 x).map (c n).chart)).finish =
                ((c n).chart ∘ translate x) (pt 0) := by
              rw [← hjoin_l]
              have hl_fin : ((linePiece 0 x).map (c n).chart).finish = (c n).chart (realPt x) := by
                have hK : IsCompact (closure half) := isClosed_closure.isCompact
                rw [N17_2Chart.map_eq hK (htr_line x) hch_c, N4_3Rep.finish_ofRaw]
                have hrep1 : (linePiece 0 x).rep 1 = (linePiece 0 x).finish := by simp [Curve.finish, Curve.run]
                have hfn1 : (linePiece 0 x).finish = realPt x := by
                  rw [← N42_1RecordOperations.linePiece_eq x, N4_3Rep.finish_ofRaw]
                  show realPt (((1 : unitInterval) : ℝ) * x) = realPt x
                  rw [Set.Icc.coe_one, one_mul]
                change (c n).chart ((linePiece 0 x).rep 1) = _
                rw [hrep1, hfn1]
              have hconc_fin := finish_joinC (hfin_n.trans hl_st.symm)
              rw [hline_map, hconc_fin, hl_fin]
              change (c n).chart (realPt x) = (c n).chart (translate x (pt 0))
              rw [translate_pt_zero]
            have hnew_ord : ((c n).w.atNewRoot k x).ordered := by
              unfold Word.atNewRoot; exact N5_2.word_ordered _ _ _ _
            exact ⟨(by first | trivial | rfl), hroot_eq, hflow_eq, hjoin_l, hnew_ord,
              hch_c.comp htr_c htr_m, hch_m.comp htr_m, hcomp_eq, fun _ => hfin_next⟩
  have hlen : sInf {m : ℕ | (cc m).1.2.2.1 = true} = (F ω).length := by
    unfold Pass.length; congr 1; ext m
    show ((cc m).1.2.2.1 = true) ↔ ((c m).done = true)
    rw [(hinv m).1]
  unfold upArcCode Pass.arc
  refine ⟨?_, fun n => ⟨(hinv n).2.2.2.2.1, (hinv n).2.2.2.2.2.1, (hinv n).2.2.2.2.2.2.1,
    (hinv n).2.2.2.2.2.2.2.2⟩⟩
  change (cc (sInf {m : ℕ | (cc m).1.2.2.1 = true})).1.2.2.2 = (c (F ω).length).past
  rw [hlen]
  exact (hinv (F ω).length).2.2.2.1

/-- The same agreement for a fresh `Pass` family. -/
theorem upArcCode_eq_of_fresh {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {k : ℝ} {s : Side}
    (hk : ordinary k) (hsamp : Sampler sampleStage)
    {prior : Ω → X} {F : Ω → Pass}
    (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hFdata : ∀ᵐ ω ∂P, (F ω).data.valid)
    (hFfresh : Pass.fresh P k prior F) :
    ∀ᵐ ω ∂P, upArcCode k s ((F ω).data, (F ω).field) = (F ω).arc :=
  (upArcCode_eq_of_step_fresh hk hsamp hFk hFs hFdata hFfresh.1
    ((measurable_fst.comp measurable_snd).comp_aemeasurable hFfresh.2.1)).mono fun _ h => h.1

end IGBlueprint.Lib.N7_4