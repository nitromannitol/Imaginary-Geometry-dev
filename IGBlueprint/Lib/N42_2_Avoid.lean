import IGBlueprint.S42FirstData
import IGBlueprint.Lib.N42_2_Junction
import IGBlueprint.Lib.N7_4ActiveFresh
import IGBlueprint.Lib.N42_1LiveChart
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N15_3Return
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_5SitesRuns

/-! # Node 42.2: the tip chord avoids the old picture

`avoid422`: almost surely the chord from the new tip, read in the old chart,
ends at the old finish point, stays in the closed half-plane and does not meet
the old trace before its end.  The junction statement gives this word by word;
its countable form is a measurable set, so the kernel transfers it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

def C422 (K : ℝ) (b : Steps) (u : BoundaryPlan) := Outward.result (dual K) b u

def E422 (K : ℝ) (b : Steps) (u : BoundaryPlan) := {h | (C422 K b u h).insideTip}

def P422 (K : ℝ) (b : Steps) (u : BoundaryPlan) := b.law.restrict (E422 K b u)

def banks422 (K : ℝ) (c : Outward) :=
  (c.tipWord K).legal ∧
    ∀ s : Side, ∃ r : ℝ, 0 < r ∧
      (∀ d ∈ Ioo (0 : ℝ) r,
        c.state.chart (exchange (realPt (s.sign*d))) ∉ c.state.past.trace) ∧
      (∀ d ≥ r, avoid K ≤ (c.tipWord K).cum s d)

def Active422 (K : ℝ) (b : Steps) (u : BoundaryPlan) :=
  NullMeasurableSet (E422 K b u) b.law ∧
    ∀ᵐ h ∂P422 K b u,
      let c := C422 K b u h
      c.state.done = false ∧ c.state.w.ordered ∧ c.state.past.trace ⊆ closure half ∧
        N42_1LiveChart.LiveChart c.state.toCursor ∧ banks422 K c

def Kernel422 (K : ℝ) (b : Steps) (u : BoundaryPlan) :=
  let R := C422 K b u
  Given (P422 K b u) (fun h => ((R h).info,(R h).tipWord K))
    (fun h => ((R h).tipChord K,(R h).tipField K)) (fun z => paired K z.2)

def D422 (K : ℝ) (c : Outward) :=
  (c.tipChord K).map (c.state.chart ∘ exchange)

def Clean422 (K : ℝ) (c : Outward) :=
  (c.tipChord K).finish = pole ∧ ContinuousOn (c.state.chart ∘ exchange) (c.tipChord K).trace ∧
    (D422 K c).finish = c.state.past.finish ∧
    (D422 K c).trace ⊆ closure half ∧
    ∀ t ∈ Ico (0 : ℝ) 1, Disjoint ((D422 K c).part 0 t).trace c.state.past.trace

/-! ## The countable form of the junction -/

/-- The word has finitely many sites, so its cumulative weight is constant just
to the right of any distance. -/
theorem cum_rat_right (w : Word) (s : Side) (d : ℝ) :
    ∃ ρ : ℚ, d < (ρ : ℝ) ∧ w.cum s ρ = w.cum s d := by
  have h : ∀ᶠ x in 𝓝[>] d, ∀ m ∈ w.atSide s, (|m.1| ≤ x ↔ |m.1| ≤ d) := by
    have hl : {m : ℝ × ℝ | m ∈ w.atSide s}.Finite := (w.atSide s).finite_toSet
    refine (hl.eventually_all).2 fun m _ => ?_
    rcases le_or_gt |m.1| d with hm | hm
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨fun _ => hm, fun _ => hm.trans (le_of_lt hx)⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm)] with x hx
      exact ⟨fun h' => absurd h' (not_le.2 hx), fun h' => absurd h' (not_le.2 hm)⟩
  obtain ⟨e, he, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show d < e from he)
  refine ⟨ρ, h1, ?_⟩
  have hρ : ∀ m ∈ w.atSide s, (|m.1| ≤ (ρ : ℝ) ↔ |m.1| ≤ d) := hsub ⟨h1, h2⟩
  rw [N14_1.cum_list' w s, N14_1.cum_list' w s]
  congr 1
  exact List.map_congr_left fun m hm => if_congr (hρ m hm) rfl rfl

def prot (K : ℝ) (w : Word) (s : Side) (x : ℝ) : Prop := ∀ d ≥ x, avoid K ≤ w.cum s d

theorem prot_iff_rat (K : ℝ) (w : Word) (s : Side) (x : ℝ) :
    prot K w s x ↔ ∀ ρ : ℚ, x ≤ (ρ : ℝ) → avoid K ≤ w.cum s ρ := by
  refine ⟨fun h ρ hρ => h _ hρ, fun h d hd => ?_⟩
  obtain ⟨ρ, h1, h2⟩ := cum_rat_right w s d
  rw [← h2]
  exact h ρ (le_of_lt (lt_of_le_of_lt hd h1))

theorem legal_iff_rat (w : Word) :
    w.legal ↔ w.ordered ∧ ∀ s : Side, ∀ ρ : ℚ, 0 < (ρ : ℝ) → -2 < w.cum s ρ := by
  refine ⟨fun h => ⟨h.1, fun s ρ hρ => h.2 s _ hρ.le⟩, fun h => ⟨h.1, fun s r hr => ?_⟩⟩
  obtain ⟨ρ, h1, h2⟩ := cum_rat_right w s r
  rw [← h2]
  exact h.2 s ρ (hr.trans_lt h1)

/-- The closed tail on the side `s` from distance `x`, with the pole. -/
def farSet (s : Side) (x : ℝ) : Set Sph := insert pole (realPt '' {y | x ≤ s.sign * y})

theorem isClosed_farSet (s : Side) (x : ℝ) : IsClosed (farSet s x) := by
  refine (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).2 ?_
  have h : (fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' farSet s x =
      (fun y : ℝ => (y : ℂ)) '' {y | x ≤ s.sign * y} := by
    ext z
    constructor
    · rintro (h | ⟨y, hy, h⟩)
      · exact absurd h (OnePoint.coe_ne_infty z)
      · exact ⟨y, hy, OnePoint.coe_injective h⟩
    · rintro ⟨y, hy, rfl⟩
      exact Or.inr ⟨y, hy, rfl⟩
  have h2 : IsClosed ((fun y : ℝ => (y : ℂ)) '' {y | x ≤ s.sign * y}) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _
      (isClosed_le continuous_const (continuous_const.mul continuous_id))
  exact h ▸ h2

def miss (s : Side) (x : ℝ) (q : Curve) : Prop := ∀ t ∈ Ico (0 : ℝ) 1, q.run t ∉ farSet s x

/-- A closed initial window missing the tail from `x` misses a tail from some
smaller rational distance. -/
theorem miss_iff_rat (s : Side) {x : ℝ} (hx : 0 < x) (q : Curve) :
    miss s x q ↔ ∀ n : ℕ, ∃ ρ : ℚ, (ρ : ℝ) < x ∧
      ∀ t ∈ Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)), q.run t ∉ farSet s ρ := by
  constructor
  · intro h n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hsub : Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)) ⊆ Ico (0 : ℝ) 1 := fun t ht =>
      ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
    have hrun : Continuous q.run := N17_2Window.continuous_run q
    have hc : IsCompact (q.run '' Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1))) :=
      isCompact_Icc.image hrun
    obtain ⟨ρ0, -, h0⟩ := exists_rat_btwn hx
    have : Nonempty {ρ : ℚ // (ρ : ℝ) < x} := ⟨⟨ρ0, h0⟩⟩
    have he : (q.run '' Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1))) ∩
        ⋂ ρ : {ρ : ℚ // (ρ : ℝ) < x}, farSet s (ρ.1 : ℝ) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨⟨t, ht, rfl⟩, hz⟩
      rw [mem_iInter] at hz
      apply h t (hsub ht)
      rcases hz ⟨ρ0, h0⟩ with hp | ⟨y, -, hy⟩
      · exact Or.inl hp
      refine Or.inr ⟨y, ?_, hy⟩
      show x ≤ s.sign * y
      refine le_of_forall_lt fun a ha => ?_
      obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn ha
      rcases hz ⟨ρ, h2⟩ with hp | ⟨y', hy', hyy⟩
      · exact absurd (hy.trans hp) (OnePoint.coe_ne_infty _)
      have : y' = y := Complex.ofReal_injective (OnePoint.coe_injective (hyy.trans hy.symm))
      rw [this] at hy'
      exact h1.trans_le hy'
    have hd : Directed (· ⊇ ·) (fun ρ : {ρ : ℚ // (ρ : ℝ) < x} => farSet s (ρ.1 : ℝ)) := by
      have mono : ∀ a b : ℝ, a ≤ b → farSet s b ⊆ farSet s a := fun a b hab =>
        insert_subset_insert (image_mono fun y hy => le_trans hab hy)
      intro a b
      rcases le_total a.1 b.1 with hab | hab
      · exact ⟨b, mono _ _ (by exact_mod_cast hab), subset_rfl⟩
      · exact ⟨a, subset_rfl, mono _ _ (by exact_mod_cast hab)⟩
    obtain ⟨ρ, hρ⟩ := hc.elim_directed_family_closed
      (fun ρ : {ρ : ℚ // (ρ : ℝ) < x} => farSet s (ρ.1 : ℝ))
      (fun ρ => isClosed_farSet s (ρ.1 : ℝ)) (disjoint_iff_inter_eq_empty.2 he) hd
    exact ⟨ρ.1, ρ.2, fun t ht htF => Set.disjoint_left.1 hρ ⟨t, ht, rfl⟩ htF⟩
  · intro h t ht htF
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
    obtain ⟨ρ, hρ, h'⟩ := h n
    refine h' t ⟨ht.1, by linarith⟩ ?_
    exact insert_subset_insert (image_mono fun y hy => le_trans (le_of_lt hρ) hy) htF

theorem measurableSet_window {F : Set Sph} (hF : IsClosed F) (a : ℝ) :
    MeasurableSet {c : Curve | ∀ t ∈ Icc (0 : ℝ) a, c.run t ∉ F} := by
  let I0 : Set (ℝ × ℝ) := Icc 0 a ×ˢ {0}
  let E : Set (Sph × Sph) := F ×ˢ univ
  have e : {c : Curve | ∀ t ∈ Icc (0 : ℝ) a, c.run t ∉ F} =
      {c : Curve | ∃ z ∈ I0, (c.run z.1, c.run z.2) ∈ E}ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro h ⟨z, hz, he⟩
      exact h z.1 hz.1 he.1
    · intro h t ht hp
      exact h ⟨(t, 0), ⟨ht, rfl⟩, ⟨hp, mem_univ _⟩⟩
  rw [e]
  exact (N4_5I.meas_exists (isCompact_Icc.prod isCompact_singleton)
    (hF.prod isClosed_univ)).compl

/-- The countable conditions which the junction gives for a word and its chord. -/
def Good422 (K : ℝ) (w : Word) (q : Curve) : Prop :=
  q.trace ⊆ closure half ∧ q.finish = pole ∧ (∀ t ∈ Ico (0 : ℝ) 1, q.run t ≠ pole) ∧
    ∀ s : Side,
      (∀ ρ : ℚ, 0 < (ρ : ℝ) → prot K w s ρ → miss s ρ q) ∧
      (∀ i : ℕ, 0 < |((w.atSide s).getD i (0, 0)).1| →
        prot K w s |((w.atSide s).getD i (0, 0)).1| →
        miss s |((w.atSide s).getD i (0, 0)).1| q)

theorem miss_of_guard {K : ℝ} {w : Word} {q : Curve} (h : Guard422 K w q) (s : Side) {x : ℝ}
    (hx : 0 < x) (hp : prot K w s x) : miss s x q := by
  rintro t ht (h1 | ⟨y, hy, h1⟩)
  · exact h.2.2.1 t ht h1
  have hsy : 0 < s.sign * y := hx.trans_le hy
  have habs : s.sign * y ≤ |y| := by
    refine (le_abs_self _).trans (le_of_eq ?_)
    rw [abs_mul]
    cases s <;> simp [Side.sign]
  exact h.2.2.2 s x hx hp t ht y hsy (hy.trans habs) h1.symm

theorem good_of_guard {K : ℝ} {w : Word} {q : Curve} (h : Guard422 K w q) : Good422 K w q :=
  ⟨h.1, h.2.1, h.2.2.1, fun s =>
    ⟨fun _ hρ hp => miss_of_guard h s hρ hp, fun _ hx hp => miss_of_guard h s hx hp⟩⟩

theorem measurableSet_prot (K : ℝ) (s : Side) {f : Word × Curve → ℝ} (hf : Measurable f) :
    MeasurableSet {p : Word × Curve | prot K p.1 s (f p)} := by
  have e : {p : Word × Curve | prot K p.1 s (f p)} =
      ⋂ ρ : ℚ, {p : Word × Curve | f p ≤ (ρ : ℝ) → avoid K ≤ p.1.cum s ρ} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact prot_iff_rat K p.1 s (f p)
  rw [e]
  refine MeasurableSet.iInter fun ρ => ?_
  have h1 : MeasurableSet {p : Word × Curve | f p ≤ (ρ : ℝ)} :=
    measurableSet_le hf measurable_const
  have h2 : MeasurableSet {p : Word × Curve | avoid K ≤ p.1.cum s ρ} :=
    measurableSet_le measurable_const
      ((N42_1WordReads.measurable_cum s).comp (measurable_const.prodMk measurable_fst))
  exact h1.imp h2

theorem measurableSet_legal : MeasurableSet {w : Word | w.legal} := by
  have e : {w : Word | w.legal} = {w : Word | w.ordered} ∩
      ⋂ s : Side, ⋂ ρ : ℚ, {w : Word | 0 < (ρ : ℝ) → -2 < w.cum s ρ} := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact legal_iff_rat w
  rw [e]
  have : Countable Side :=
    Function.Injective.countable (f := fun s : Side => decide (s = Side.left))
      (by intro a b; cases a <;> cases b <;> simp)
  refine (N7_4.measurableSet_ordered_word).inter (MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun ρ => (MeasurableSet.const _).imp ?_)
  exact measurableSet_lt measurable_const
    ((N42_1WordReads.measurable_cum s).comp (measurable_const.prodMk measurable_id))

theorem measurableSet_trace_closed {F : Set Sph} (hF : IsClosed F) :
    MeasurableSet {c : Curve | c.trace ⊆ F} := by
  have he : {c : Curve | c.trace ⊆ F} = Curve.rep ⁻¹' {p : RawCurve | ∀ u, p u ∈ F} := by
    ext c
    constructor
    · intro h u
      refine h ⟨(u : ℝ), u.2, ?_⟩
      unfold Curve.run
      rw [dif_pos u.2]
    · rintro h _ ⟨t, ht, rfl⟩
      unfold Curve.run
      rw [dif_pos ht]
      exact h _
  rw [he]
  have hcl : IsClosed {p : RawCurve | ∀ u, p u ∈ F} := by
    rw [setOf_forall]
    exact isClosed_iInter fun u => hF.preimage (continuous_eval_const u)
  exact CurveRepMeasurable.measurable_rep hcl.measurableSet

theorem measurableSet_good (K : ℝ) :
    MeasurableSet {p : Word × Curve | Good422 K p.1 p.2} := by
  have : Countable Side :=
    Function.Injective.countable (f := fun s : Side => decide (s = Side.left))
      (by intro a b; cases a <;> cases b <;> simp)
  have : BorelSpace Sph := ⟨rfl⟩
  have h1 : MeasurableSet {p : Word × Curve | p.2.trace ⊆ closure half} :=
    measurable_snd (measurableSet_trace_closed isClosed_closure)
  have h2 : MeasurableSet {p : Word × Curve | p.2.finish = pole} :=
    measurable_snd (N1_1.measurable_finish (measurableSet_singleton pole))
  have h3 : MeasurableSet {p : Word × Curve | ∀ t ∈ Ico (0 : ℝ) 1, p.2.run t ≠ pole} :=
    measurable_snd (measurableSet_avoid_beforeEnd (F := {pole}) isClosed_singleton)
  have h4 : ∀ s : Side, ∀ ρ : ℚ, MeasurableSet
      {p : Word × Curve | 0 < (ρ : ℝ) → prot K p.1 s ρ → miss s ρ p.2} := fun s ρ =>
    (MeasurableSet.const _).imp ((measurableSet_prot K s measurable_const).imp
      (measurable_snd (measurableSet_avoid_beforeEnd (isClosed_farSet s ρ))))
  have h5 : ∀ s : Side, ∀ i : ℕ, MeasurableSet
      {p : Word × Curve | 0 < |((p.1.atSide s).getD i (0, 0)).1| →
        prot K p.1 s |((p.1.atSide s).getD i (0, 0)).1| →
        miss s |((p.1.atSide s).getD i (0, 0)).1| p.2} := by
    intro s i
    set x : Word × Curve → ℝ := fun p => |((p.1.atSide s).getD i (0, 0)).1| with hxdef
    have hx : Measurable x :=
      (measurable_fst.comp ((N42_1WordReads.measurable_getD s i).comp measurable_fst)).abs
    have he : {p : Word × Curve | 0 < x p → prot K p.1 s (x p) → miss s (x p) p.2} =
        {p : Word × Curve | 0 < x p → prot K p.1 s (x p) → ∀ n : ℕ, ∃ ρ : ℚ, (ρ : ℝ) < x p ∧
          ∀ t ∈ Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)), p.2.run t ∉ farSet s ρ} := by
      ext p
      exact forall_congr' fun h0 => forall_congr' fun _ => miss_iff_rat s h0 p.2
    show MeasurableSet {p : Word × Curve | 0 < x p → prot K p.1 s (x p) → miss s (x p) p.2}
    rw [he]
    refine (measurableSet_lt measurable_const hx).imp ((measurableSet_prot K s hx).imp ?_)
    have e : {p : Word × Curve | ∀ n : ℕ, ∃ ρ : ℚ, (ρ : ℝ) < x p ∧
          ∀ t ∈ Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)), p.2.run t ∉ farSet s ρ} =
        ⋂ n : ℕ, ⋃ ρ : ℚ, ({p : Word × Curve | (ρ : ℝ) < x p} ∩
          {p | ∀ t ∈ Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)), p.2.run t ∉ farSet s ρ}) := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
    rw [e]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun ρ =>
      (measurableSet_lt measurable_const hx).inter
        (measurable_snd (measurableSet_window (isClosed_farSet s ρ) _))
  have e : {p : Word × Curve | Good422 K p.1 p.2} =
      {p : Word × Curve | p.2.trace ⊆ closure half} ∩
      ({p | p.2.finish = pole} ∩ ({p | ∀ t ∈ Ico (0 : ℝ) 1, p.2.run t ≠ pole} ∩
      ⋂ s : Side,
        (⋂ ρ : ℚ, {p : Word × Curve | 0 < (ρ : ℝ) → prot K p.1 s ρ → miss s ρ p.2}) ∩
        ⋂ i : ℕ, {p : Word × Curve | 0 < |((p.1.atSide s).getD i (0, 0)).1| →
          prot K p.1 s |((p.1.atSide s).getD i (0, 0)).1| →
          miss s |((p.1.atSide s).getD i (0, 0)).1| p.2})) := by
    ext p
    simp only [Good422, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact h1.inter (h2.inter (h3.inter (MeasurableSet.iInter fun s =>
    (MeasurableSet.iInter (h4 s)).inter (MeasurableSet.iInter (h5 s)))))

/-! ## The deterministic transport by the old chart -/

/-- From a protected distance `r` one can go down to a protected distance which
is rational or the distance of a site. -/
theorem tail_from_side (K : ℝ) (w : Word) (s : Side) {r : ℝ} (hr : 0 < r)
    (h : prot K w s r) :
    ∃ x, 0 < x ∧ x ≤ r ∧ prot K w s x ∧
      ((∃ ρ : ℚ, x = ρ) ∨ ∃ i : ℕ, x = |((w.atSide s).getD i (0, 0)).1|) := by
  have key : ∀ x, x ≤ r → (∀ m ∈ w.atSide s, |m.1| ≤ r → |m.1| ≤ x) → prot K w s x := by
    intro x _ hx d hd
    rcases le_total r d with hrd | hdr
    · exact h d hrd
    have e : w.cum s d = w.cum s r := by
      rw [N14_1.cum_list' w s, N14_1.cum_list' w s]
      congr 1
      refine List.map_congr_left fun m hm => if_congr ?_ rfl rfl
      exact ⟨fun hm' => hm'.trans hdr, fun hm' => (hx m hm hm').trans hd⟩
    rw [e]
    exact h r le_rfl
  set T : Finset (ℝ × ℝ) := (w.atSide s).toFinset.filter fun m => 0 < |m.1| ∧ |m.1| ≤ r with hT
  rcases T.eq_empty_or_nonempty with he | hne
  · obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn hr
    refine ⟨ρ, h1, h2.le, key _ h2.le fun m hm hmr => ?_, Or.inl ⟨ρ, rfl⟩⟩
    rcases (abs_nonneg m.1).lt_or_eq with h0 | h0
    · have : m ∈ T := Finset.mem_filter.2 ⟨List.mem_toFinset.2 hm, h0, hmr⟩
      rw [he] at this
      exact absurd this (Finset.notMem_empty m)
    · rw [← h0]
      exact h1.le
  · obtain ⟨m0, hm0, hmax⟩ := T.exists_max_image (fun m => |m.1|) hne
    obtain ⟨hmem, h0, hle⟩ := Finset.mem_filter.1 hm0
    refine ⟨|m0.1|, h0, hle, key _ hle fun m hm hmr => ?_, Or.inr ?_⟩
    · rcases (abs_nonneg m.1).lt_or_eq with h1 | h1
      · exact hmax m (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hm, h1, hmr⟩)
      · rw [← h1]
        exact abs_nonneg _
    · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hmem)
      exact ⟨i, by rw [List.getD_eq_getElem _ _ hi, e]⟩

theorem clean_of_good (K : ℝ) (c : Outward)
    (hc : N42_1LiveChart.LiveChart c.state.toCursor) (hb : banks422 K c)
    (hg : Good422 K (c.tipWord K) (c.tipChord K)) : Clean422 K c := by
  set q := c.tipChord K with hq
  set f : Sph → Sph := c.state.chart ∘ exchange with hf
  have hmaps : MapsTo exchange (closure half) (closure half) := N17_2Raw.mapsTo_exchange
  have hchart : ContinuousOn c.state.chart (closure half) := hc.continuous
  have hfc : ContinuousOn f (closure half) :=
    hchart.comp N17_2Rev.continuous_exchange.continuousOn hmaps
  have hclosed : MapsTo c.state.chart (closure half) (closure half) := hc.closed
  have hfm : MapsTo f (closure half) (closure half) := hclosed.comp hmaps
  have hqu : ∀ u : unitInterval, q.rep u ∈ closure half := fun u =>
    hg.1 (N17_2Chart.rep_mem_trace q u)
  set p : RawCurve := N17_2Chart.comp f q.rep (hfc.mono hg.1)
    (fun u => N17_2Chart.rep_mem_trace q u) with hp
  have hpu : ∀ u : unitInterval, p u = f (q.rep u) := fun u => rfl
  have hD : q.map f = Curve.ofRaw p :=
    N17_2Chart.map_eq isClosed_closure.isCompact hg.1 hfc
  have htrace : (q.map f).trace = range p := by
    rw [hD]
    exact N15_3G1Cut.trace_ofRaw p
  have hfinish : (q.map f).finish = c.state.past.finish := by
    rw [hD, N4_3Rep.finish_ofRaw, hpu]
    have h1 : q.rep 1 = pole := (show q.rep 1 = q.finish by simp [Curve.finish, Curve.run]).trans hg.2.1
    rw [h1]
    show c.state.chart (exchange pole) = _
    rw [N17_2Ends.exchange_pole]
    exact hc.tip
  have hsub : (q.map f).trace ⊆ closure half := by
    rw [htrace]
    rintro _ ⟨u, rfl⟩
    exact hfm (hqu u)
  have hpast : c.state.past.finish ∈ c.state.past.trace :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hfree : ∀ u : unitInterval, (u : ℝ) < 1 → p u ∉ c.state.past.trace := by
    intro u hu
    have hrun : q.run (u : ℝ) = q.rep u := N17_2Chart.run_coe q u
    have hne : q.rep u ≠ pole := hrun ▸ hg.2.2.1 (u : ℝ) ⟨u.2.1, hu⟩
    rcases N1_1.mem_cl_cases (hqu u) with h1 | ⟨y, hy, hyu⟩
    · exact absurd h1 hne
    rw [hpu]
    show c.state.chart (exchange (q.rep u)) ∉ _
    rcases lt_or_eq_of_le hy with hyH | hy0
    · refine hc.free _ (N17_2Raw.mapsTo_exchange_half ?_)
      exact hyu ▸ ⟨y, hyH, rfl⟩
    have hyr : y = (y.re : ℂ) := Complex.ext (by simp) (by simp [← hy0])
    have hz : q.rep u = realPt y.re := by
      rw [hyu]
      exact congrArg pt hyr
    by_cases h0 : y.re = 0
    · have h00 : q.rep u = pt 0 := by
        rw [hz, h0]
        rfl
      have hinf : c.state.chart pole = pole := hc.infinity
      rw [h00, N17_2Ends.exchange_pt_zero, hinf]
      exact hc.finitePast
    obtain ⟨s, d, hd, hsd⟩ : ∃ s : Side, ∃ d > (0 : ℝ), s.sign * d = y.re := by
      rcases lt_or_gt_of_ne h0 with h | h
      · exact ⟨.left, -y.re, neg_pos.2 h, by simp [Side.sign]⟩
      · exact ⟨.right, y.re, h, by simp [Side.sign]⟩
    obtain ⟨r, hr, hbank, htail⟩ := hb.2 s
    rcases lt_or_ge d r with hdr | hrd
    · have h := hbank d ⟨hd, hdr⟩
      rw [hsd, ← hz] at h
      exact h
    exfalso
    obtain ⟨x, hx0, hxr, hxp, hx⟩ := tail_from_side K (c.tipWord K) s hr htail
    have hmiss : miss s x q := by
      rcases hx with ⟨ρ, rfl⟩ | ⟨i, rfl⟩
      · exact (hg.2.2.2 s).1 ρ hx0 hxp
      · exact (hg.2.2.2 s).2 i hx0 hxp
    refine hmiss (u : ℝ) ⟨u.2.1, hu⟩ (Or.inr ⟨y.re, ?_, ?_⟩)
    · show x ≤ s.sign * y.re
      have : s.sign * y.re = d := by
        rw [← hsd]
        cases s <;> simp [Side.sign]
      rw [this]
      exact hxr.trans hrd
    · rw [hrun, hz]
  have hnt : (q.map f).Nontrivial := by
    have h0 : p 0 ∈ (q.map f).trace := htrace ▸ mem_range_self _
    have h1 : p 1 ∈ (q.map f).trace := htrace ▸ mem_range_self _
    refine ⟨_, h0, _, h1, fun h => ?_⟩
    have e1 : p 1 = c.state.past.finish := by
      rw [← hfinish, hD, N4_3Rep.finish_ofRaw]
    exact hfree 0 (by simp) (h ▸ e1 ▸ hpast)
  have hD1 : ∀ u : unitInterval, (u : ℝ) < 1 → (q.map f).rep u ∉ c.state.past.trace := by
    intro u hu hmem
    have hm : matchCost (q.map f).rep p = 0 := by
      refine IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq ?_
      rw [← hD]
      exact (Classical.epsilon_spec (p := fun r : RawCurve => Curve.ofRaw r = q.map f ∧
        ∀ t, Curve.clock r t = (t : ℝ) * Curve.clock r 1) (N4_3Rep.hasRep (q.map f))).1
    have e1 : p 1 = c.state.past.finish := by
      rw [← hfinish, hD, N4_3Rep.finish_ofRaw]
    obtain ⟨s, hs, himg⟩ := N26_1.exists_match_prefix_image hm u
    have hs1 : s = 1 := by
      by_contra h
      have : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun e => h (Subtype.ext e)
      exact hfree s this (hs ▸ hmem)
    have hconst : ∀ v : unitInterval, u ≤ v → (q.map f).rep v = (q.map f).rep u := by
      intro v huv
      obtain ⟨sv, hsv, hvimg⟩ := N26_1.exists_match_prefix_image hm v
      have h1 : p 1 ∈ p '' Iic sv := by
        rw [← hvimg]
        refine image_mono (Iic_subset_Iic.2 huv) ?_
        rw [himg, hs1]
        exact mem_image_of_mem p (le_refl (1 : unitInterval))
      obtain ⟨s0, hs0, h0⟩ := h1
      have hs01 : s0 = 1 := by
        by_contra h
        have : (s0 : ℝ) < 1 := lt_of_le_of_ne s0.2.2 fun e => h (Subtype.ext e)
        exact hfree s0 this (h0 ▸ e1 ▸ hpast)
      have hsv1 : sv = 1 := le_antisymm unitInterval.le_one' (hs01 ▸ hs0)
      rw [hsv, hs, hsv1, hs1]
    have hu1 : u < 1 := by exact_mod_cast hu
    obtain ⟨v, hv, hne⟩ := N27_5.rep_no_constant hnt u 1 hu1
    exact hne (hconst v hv.1)
  refine ⟨hg.2.1, hfc.mono hg.1, hfinish, hsub, fun t ht => ?_⟩
  show Disjoint ((q.map f).part 0 t).trace c.state.past.trace
  rw [Set.disjoint_left]
  intro z hz hzp
  obtain ⟨v, hv, rfl⟩ := (N15_3R.mem_trace_part_iff (q.map f) le_rfl ht.1 ht.2.le z).1 hz
  have hvI : v ∈ unitInterval := ⟨hv.1, hv.2.trans ht.2.le⟩
  have hrun : (q.map f).run v = (q.map f).rep ⟨v, hvI⟩ := N17_2Chart.run_coe (q.map f) ⟨v, hvI⟩
  exact hD1 ⟨v, hvI⟩ (lt_of_le_of_lt hv.2 ht.2) (hrun ▸ hzp)

/-! ## The transfer through the kernel -/

theorem avoid422 (K : ℝ) (b : Steps) (u : BoundaryPlan) (hK : 4 < K) (hb : b.valid)
    (ha : Active422 K b u) (hl : Kernel422 K b u) (hj : Junction422 K) :
    ∀ᵐ h ∂P422 K b u, Clean422 K (C422 K b u h) := by
  have hp : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
      (ContinuousOn.locallyIntegrableOn (fun z hz =>
        ((N42_1WordField.steps_mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt)
        QuantumZipper.isOpen_H.measurableSet)
  have : IsFiniteMeasure (P422 K b u) := by
    unfold P422
    infer_instance
  have hlegal : ∀ᵐ h ∂P422 K b u, ((C422 K b u h).tipWord K).legal := by
    filter_upwards [ha.2] with h hh
    exact hh.2.2.2.2.1
  have hF := hl.1
  have hx : ∀ᵐ x ∂(P422 K b u).map
      (fun h => let c := C422 K b u h; (c.info, c.tipWord K)), x.2.legal :=
    (ae_map_iff hF (measurable_snd measurableSet_legal)).2 hlegal
  have hgood := N1_1.ae_of_given hl
    (E := {x | Good422 K x.1.2 x.2.1})
    ((measurable_snd.comp measurable_fst |>.prodMk (measurable_fst.comp measurable_snd))
      (measurableSet_good K))
    (by
      filter_upwards [hx] with x hx
      filter_upwards [hj x.2 hx] with y hy
      exact good_of_guard hy)
  filter_upwards [hgood, ha.2] with h hg hact
  exact clean_of_good K _ hact.2.2.2.1 hact.2.2.2.2 hg

end IGBlueprint.Lib.N42_2
