import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N4_1Transfer
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-! Universal measurability of the conditions on a pair of crossing lines (node 79.1), first part: projections, curves,
and the sides of a closed set coded by a parameter. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Cross

open MeasureTheory Set Filter IGBlueprint
open scoped Topology Pointwise

theorem sph_borel : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel

/-- The projection of a Borel set is measurable for every finite measure. -/
theorem nm_exists {Y Z : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] (μ : Measure Y) [IsFiniteMeasure μ] {B : Set (Y × Z)} (hB : MeasurableSet B) :
    NullMeasurableSet {y | ∃ z, (y, z) ∈ B} μ := by
  obtain ⟨t, hb, hp⟩ := StandardBorelSpace.polish (α := Y)
  letI := t
  have e : {y | ∃ z, (y, z) ∈ B} = Prod.fst '' B := by
    ext y; simp
  rw [e]
  exact InteractingSLE.analyticSet_nullMeasurableSet (hB.analyticSet_image measurable_fst) μ

/-- A condition for all `z` whose failure is Borel. -/
theorem nm_forall {Y Z : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] (μ : Measure Y) [IsFiniteMeasure μ] {P : Y → Z → Prop}
    (hP : MeasurableSet {p : Y × Z | ¬ P p.1 p.2}) : NullMeasurableSet {y | ∀ z, P y z} μ := by
  have e : {y | ∀ z, P y z} = {y | ∃ z, (y, z) ∈ {p : Y × Z | ¬ P p.1 p.2}}ᶜ := by
    ext y; simp
  rw [e]
  exact (nm_exists μ hP).compl

/-! ### Curves -/

theorem run_projIcc (c : Curve) (t : ℝ) (ht : t ∈ unitInterval) : c.run t = c.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  rw [dif_pos ht, projIcc_of_mem zero_le_one ht]

theorem measurable_rep_eval : Measurable fun p : Curve × ℝ => p.1.rep (projIcc 0 1 zero_le_one p.2) := by
  have hp : Continuous fun p : RawCurve × ℝ => projIcc (0:ℝ) 1 zero_le_one p.2 :=
    (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp continuous_snd
  have h : Continuous fun p : RawCurve × ℝ => p.1 (projIcc 0 1 zero_le_one p.2) :=
    continuous_eval.comp (continuous_fst.prodMk hp)
  exact h.measurable.comp ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd)

theorem measurable_run : Measurable fun p : Curve × ℝ => p.1.run p.2 := by
  have h0 : Measurable fun p : Curve × ℝ => p.1.rep 0 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (0:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
    simpa only [Function.comp_def, e] using this
  have h1 : Measurable fun p : Curve × ℝ => p.1.rep 1 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (1:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (1:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
    simpa only [Function.comp_def, e] using this
  have e : (fun p : Curve × ℝ => p.1.run p.2) = fun p => if p.2 ∈ unitInterval then
      p.1.rep (projIcc 0 1 zero_le_one p.2) else if p.2 < 0 then p.1.rep 0 else p.1.rep 1 := by
    funext p
    by_cases h : p.2 ∈ unitInterval
    · rw [if_pos h, run_projIcc _ _ h]
    · rw [if_neg h]
      unfold Curve.run
      rw [dif_neg h]
  rw [e]
  refine Measurable.ite (measurable_snd measurableSet_Icc) measurable_rep_eval ?_
  exact Measurable.ite (measurable_snd measurableSet_Iio) h0 h1

theorem measurable_value : Measurable value := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have e : value ⁻¹' U = OnePoint.some '' U ∪ ({OnePoint.infty} ∩ {_p | (0:ℂ) ∈ U}) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [value]
    | coe z => simp [value]
  rw [e]
  refine ((OnePoint.isOpen_image_coe.2 hU).measurableSet).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact isClosed_singleton.measurableSet

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {w : Sph} (h : w ≠ OnePoint.infty) : pt (value w) = w := by
  induction w using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_ne (z : ℂ) : pt z ≠ OnePoint.infty := OnePoint.coe_ne_infty z

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

/-! ### Sides of a closed set coded by a parameter -/

/-- The sets `G y` are closed, membership is Borel and so is missing a fixed compact set. -/
structure Code {Y : Type*} [MeasurableSpace Y] (G : Y → Set ℂ) : Prop where
  closed : ∀ y, IsClosed (G y)
  mem : MeasurableSet {p : Y × ℂ | p.2 ∈ G p.1}
  miss : ∀ K : Set ℂ, IsCompact K → MeasurableSet {y | Disjoint K (G y)}

/-- The countably many closed discs. -/
abbrev Disc := (ℚ × ℚ) × ℚ

def centre (i : Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def disc (i : Disc) : Set ℂ := Metric.closedBall (centre i) (i.2 : ℝ)

def inner (i : Disc) : Set ℂ := Metric.ball (centre i) (i.2 : ℝ)

/-- A chain of discs from `z` to `w`. -/
def Chain (l : List Disc) (z w : ℂ) : Prop :=
  ∃ h : l ≠ [], l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧ z ∈ inner (l.head h) ∧ w ∈ inner (l.getLast h)

theorem exists_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : Disc, z ∈ inner i ∧ disc i ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
  have hd : dist z (centre ((a, b), r)) < ε/4 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(z - centre ((a, b), r)).re| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    have h2 : |(z - centre ((a, b), r)).im| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    linarith
  refine ⟨((a, b), r), ?_, fun w hw => hsub ?_⟩
  · exact Metric.mem_ball.2 (lt_trans hd hr0)
  · have hw' : dist w (centre ((a, b), r)) ≤ r := Metric.mem_closedBall.1 hw
    rw [Metric.mem_ball]
    have := dist_triangle_right w z (centre ((a, b), r))
    linarith

/-- In the complement of a closed set, one component is reached by chains of discs that miss the set. -/
theorem mem_component_iff {F : Set ℂ} (hF : IsClosed F) (z w : ℂ) :
    w ∈ connectedComponentIn Fᶜ z ↔ ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w := by
  constructor
  · intro hw
    have hz : z ∈ Fᶜ := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
    set R : Set ℂ := {w | ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w} with hR
    have hRopen : IsOpen R := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨l, hl, h, hc, hzl, hxl⟩
      exact ⟨inner (l.getLast h), fun v hv => ⟨l, hl, h, hc, hzl, hv⟩, Metric.isOpen_ball, hxl⟩
    have hsub : ∀ i : Disc, disc i ⊆ Fᶜ → Disjoint (disc i) F := fun i hi =>
      disjoint_left.2 fun x hx => hi hx
    have hzR : z ∈ R := by
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hz
      refine ⟨[i], by simpa using hsub i hiU, by simp, List.isChain_singleton _, hi, hi⟩
    have hcl : ∀ x ∈ Fᶜ, x ∈ closure R → x ∈ R := by
      intro x hx hxc
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hx
      obtain ⟨v, hvi, l, hl, h, hc, hzl, hvl⟩ := mem_closure_iff.1 hxc (inner i) Metric.isOpen_ball hi
      refine ⟨l ++ [i], ?_, by simp, ?_, ?_, by simpa using hi⟩
      · intro j hj
        rcases List.mem_append.1 hj with h' | h'
        · exact hl j h'
        · rw [List.mem_singleton.1 h']; exact hsub i hiU
      · refine List.isChain_append.2 ⟨hc, List.isChain_singleton _, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast h, Option.mem_some_iff] at ha
        simp only [List.head?_cons, Option.mem_some_iff] at hb
        subst ha hb
        exact ⟨v, hvl, hvi⟩
      · rw [List.head_append_of_ne_nil h]; exact hzl
    have hpre : IsPreconnected (connectedComponentIn Fᶜ z) := isPreconnected_connectedComponentIn
    have : connectedComponentIn Fᶜ z ⊆ R := by
      refine hpre.subset_of_closure_inter_subset hRopen ⟨z, mem_connectedComponentIn hz, hzR⟩ ?_
      rintro x ⟨hxc, hx⟩
      exact hcl x (connectedComponentIn_subset _ _ hx) hxc
    exact this hw
  · rintro ⟨l, hl, h, hc, hz, hw⟩
    have hin : ∀ i : Disc, inner i ⊆ disc i := fun i => Metric.ball_subset_closedBall
    have key : ∀ (l : List Disc) (h : l ≠ []), (∀ i ∈ l, Disjoint (disc i) F) →
        l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) →
        IsPreconnected (⋃ i ∈ l, inner i) := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _ hl hc
        by_cases ht : t = []
        · subst ht
          simpa [inner] using (convex_ball (centre a) (a.2 : ℝ)).isPreconnected
        have hu : (⋃ i ∈ a :: t, inner i) = inner a ∪ ⋃ i ∈ t, inner i := by simp
        rw [hu]
        obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil ht
        rw [List.isChain_cons_cons] at hc
        obtain ⟨v, hva, hvb⟩ := hc.1
        refine IsPreconnected.union v hva ?_ (convex_ball _ _).isPreconnected
          (ih ht (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hc.2)
        exact mem_biUnion (List.mem_cons_self) hvb
    have hsub : (⋃ i ∈ l, inner i) ⊆ Fᶜ := by
      refine iUnion₂_subset fun i hi x hx => ?_
      exact disjoint_left.1 (hl i hi) (hin i hx)
    exact (key l h hl hc).subset_connectedComponentIn (mem_biUnion (List.head_mem h) hz) hsub
      (mem_biUnion (List.getLast_mem h) hw)

section Sides

variable {Y : Type*} [MeasurableSpace Y] {G : Y → Set ℂ}

theorem measurableSet_component (hG : Code G) (w : ℂ) :
    MeasurableSet {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} := by
  have e : {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} =
      ⋃ l : List Disc, (⋂ i ∈ {i | i ∈ l}, Prod.fst ⁻¹' {y | Disjoint (disc i) (G y)}) ∩
        Prod.snd ⁻¹' {z | Chain l w z} := by
    ext p
    simp only [mem_setOf_eq, mem_component_iff (hG.closed p.1), mem_iUnion, mem_inter_iff, mem_iInter, mem_preimage]
  rw [e]
  refine MeasurableSet.iUnion fun l => MeasurableSet.inter ?_ (measurable_snd ?_)
  · exact MeasurableSet.biInter (List.finite_toSet l).countable fun i _ =>
      measurable_fst (hG.miss _ (isCompact_closedBall _ _))
  · by_cases h : l ≠ [] ∧ l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧
        ∃ h : l ≠ [], w ∈ inner (l.head h)
    · have e : {z | Chain l w z} = inner (l.getLast h.1) := by
        ext z
        exact ⟨fun ⟨_, _, _, hz⟩ => hz, fun hz => ⟨h.1, h.2.1, h.2.2.2, hz⟩⟩
      rw [e]
      exact Metric.isOpen_ball.measurableSet
    · have e : {z | Chain l w z} = ∅ := by
        ext z
        exact ⟨fun ⟨h0, h1, h2, _⟩ => (h ⟨h0, h1, h0, h2⟩).elim, fun hz => hz.elim⟩
      rw [e]
      exact MeasurableSet.empty

/-- The points joined to `y I` in the complement, for all large `σ y`. `σ = -1` is below, `σ = 1` above. -/
def side (σ : ℝ) (F : Set ℂ) : Set ℂ :=
  {z | ∃ N : ℕ, Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici (N : ℝ)) F ∧
    z ∈ connectedComponentIn Fᶜ (((σ * N : ℝ) : ℂ) * Complex.I)}

theorem mem_side_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (F : Set ℂ) (z : ℂ) :
    z ∈ side σ F ↔ ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn Fᶜ (((σ * y : ℝ) : ℂ) * Complex.I) := by
  have hax : ∀ N : ℝ, IsPreconnected ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici N) := fun N =>
    isPreconnected_Ici.image _ (by fun_prop)
  have hsame : ∀ N : ℝ, Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici N) F → ∀ y ≥ N,
      connectedComponentIn Fᶜ (((σ * y : ℝ) : ℂ) * Complex.I) =
        connectedComponentIn Fᶜ (((σ * N : ℝ) : ℂ) * Complex.I) := by
    intro N hN y hy
    refine (connectedComponentIn_eq ?_).symm
    refine (hax N).subset_connectedComponentIn (mem_image_of_mem _ self_mem_Ici) ?_ (mem_image_of_mem _ hy)
    exact fun x hx => disjoint_left.1 hN hx
  constructor
  · rintro ⟨N, hN, hz⟩
    filter_upwards [eventually_ge_atTop (N : ℝ)] with y hy
    rwa [hsame N hN y hy]
  · intro h
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    obtain ⟨N, hN⟩ := exists_nat_ge M
    have hd : Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici (N : ℝ)) F := by
      refine disjoint_left.2 ?_
      rintro x ⟨y, hy, rfl⟩ hx
      have := connectedComponentIn_nonempty_iff.1 ⟨z, hM y (le_trans hN hy)⟩
      exact this hx
    exact ⟨N, hd, hM N hN⟩

theorem isOpen_side (σ : ℝ) {F : Set ℂ} (hF : IsClosed F) : IsOpen (side σ F) := by
  have e : side σ F = ⋃ N ∈ {N : ℕ | Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici (N : ℝ)) F},
      connectedComponentIn Fᶜ (((σ * N : ℝ) : ℂ) * Complex.I) := by
    ext z
    simp only [side, mem_setOf_eq, mem_iUnion, exists_prop]
  rw [e]
  exact isOpen_biUnion fun N _ => hF.isOpen_compl.connectedComponentIn

theorem measurableSet_side (hG : Code G) (σ : ℝ) : MeasurableSet {p : Y × ℂ | p.2 ∈ side σ (G p.1)} := by
  have e : {p : Y × ℂ | p.2 ∈ side σ (G p.1)} = ⋃ N : ℕ,
      (Prod.fst ⁻¹' ⋂ k : ℕ, {y | Disjoint
        ((fun t : ℝ => ((σ * t : ℝ) : ℂ) * Complex.I) '' Icc (N : ℝ) (N + k)) (G y)}) ∩
      {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ (((σ * N : ℝ) : ℂ) * Complex.I)} := by
    ext p
    simp only [side, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_iInter]
    refine exists_congr fun N => and_congr_left fun _ => ?_
    constructor
    · exact fun h k => h.mono_left (image_mono Icc_subset_Ici_self)
    · intro h
      refine disjoint_left.2 ?_
      rintro x ⟨t, ht, rfl⟩ hx
      obtain ⟨k, hk⟩ := exists_nat_ge (t - N)
      exact disjoint_left.1 (h k) (mem_image_of_mem _ ⟨ht, by linarith⟩) hx
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.inter (measurable_fst ?_) (measurableSet_component hG _)
  exact MeasurableSet.iInter fun k => hG.miss _ (isCompact_Icc.image (by fun_prop))

/-- The rational points. -/
def ratPt (q : ℚ × ℚ) : ℂ := (q.1 : ℝ) + (q.2 : ℝ) * Complex.I

theorem measurableSet_closure_side (hG : Code G) (σ : ℝ) :
    MeasurableSet {p : Y × ℂ | p.2 ∈ closure (side σ (G p.1))} := by
  have key : ∀ y z, z ∈ closure (side σ (G y)) ↔
      ∀ k : ℕ, ∃ q : ℚ × ℚ, ratPt q ∈ side σ (G y) ∧ dist z (ratPt q) < 1 / (k + 1) := by
    intro y z
    constructor
    · intro h k
      have hk : (0:ℝ) < 1 / (k + 1) := by positivity
      obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 h (1 / (k + 1)) hk
      have hopen : IsOpen (side σ (G y) ∩ Metric.ball z (1 / (k + 1))) :=
        (isOpen_side σ (hG.closed y)).inter Metric.isOpen_ball
      obtain ⟨i, hi, hiU⟩ := exists_disc hopen ⟨hw, by rwa [Metric.mem_ball, dist_comm]⟩
      have hr : (0:ℝ) < (i.2 : ℝ) := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hi)
      have hc : ratPt i.1 ∈ disc i := Metric.mem_closedBall_self hr.le
      refine ⟨i.1, (hiU hc).1, ?_⟩
      rw [dist_comm]
      exact Metric.mem_ball.1 (hiU hc).2
    · intro h
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, hd⟩ := h k
      exact ⟨_, hq, lt_trans hd hk⟩
  have e : {p : Y × ℂ | p.2 ∈ closure (side σ (G p.1))} = ⋂ k : ℕ, ⋃ q : ℚ × ℚ,
      (Prod.fst ⁻¹' {y | ratPt q ∈ side σ (G y)}) ∩ (Prod.snd ⁻¹' Metric.ball (ratPt q) (1 / (k + 1))) := by
    ext p
    simp only [mem_setOf_eq, key, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage, Metric.mem_ball]
  rw [e]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => MeasurableSet.inter (measurable_fst ?_)
    (measurable_snd Metric.isOpen_ball.measurableSet)
  exact measurable_id.prodMk measurable_const (measurableSet_side hG σ)

/-- Order of two lines, read on their ranges. -/
def LowerSets (F H : Set ℂ) : Prop :=
  side (-1) F ⊆ side (-1) H ∧ side 1 H ⊆ side 1 F ∧ F ⊆ closure (side (-1) H) ∧ H ⊆ closure (side 1 F)

theorem lower_iff (a b : Passage) : a.lower b ↔ LowerSets (range a.pos) (range b.pos) := by
  have hb : ∀ c : Passage, c.below = side (-1) (range c.pos) := by
    intro c
    ext z
    rw [mem_side_iff (Or.inr rfl)]
    show (∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range c.pos)ᶜ (y * Complex.I)) ↔ _
    rw [show (atBot : Filter ℝ) = map Neg.neg atTop from map_neg_atTop.symm, eventually_map]
    simp only [neg_one_mul]
  have ha : ∀ c : Passage, c.above = side 1 (range c.pos) := by
    intro c
    ext z
    rw [mem_side_iff (Or.inl rfl)]
    simp only [one_mul]
    rfl
  unfold Passage.lower LowerSets
  rw [hb a, hb b, ha a, ha b]

theorem nm_lower [StandardBorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {H : Y → Set ℂ} (hG : Code G)
    (hH : Code H) : NullMeasurableSet {y | LowerSets (G y) (H y)} μ := by
  have sub : ∀ (A B : Y → Set ℂ), MeasurableSet {p : Y × ℂ | p.2 ∈ A p.1} →
      MeasurableSet {p : Y × ℂ | p.2 ∈ B p.1} → NullMeasurableSet {y | A y ⊆ B y} μ := by
    intro A B hA hB
    exact nm_forall μ (P := fun y z => z ∈ A y → z ∈ B y)
      ((hA.diff hB).congr (by ext p; simp [mem_diff, Classical.not_imp]))
  have e : {y | LowerSets (G y) (H y)} = {y | side (-1) (G y) ⊆ side (-1) (H y)} ∩
      ({y | side 1 (H y) ⊆ side 1 (G y)} ∩ ({y | G y ⊆ closure (side (-1) (H y))} ∩
        {y | H y ⊆ closure (side 1 (G y))})) := rfl
  rw [e]
  refine (sub _ _ (measurableSet_side hG _) (measurableSet_side hH _)).inter
    ((sub _ _ (measurableSet_side hH _) (measurableSet_side hG _)).inter
    ((sub _ _ hG.mem (measurableSet_closure_side hH _)).inter
    (sub _ _ hH.mem (measurableSet_closure_side hG _))))

end Sides

end IGBlueprint.Lib.N79_1Cross
