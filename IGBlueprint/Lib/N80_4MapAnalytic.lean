import IGBlueprint.Geometry
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N79_1EdgeLog
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S78AnnulusData

/-! # The clauses of `marked` other than the ray are an analytic set of cuts

`Piece.mapAnalytic`: there is a measurable set of codes (cut, disc map, ring map, preimage of the stub start) whose
projection is the set of cuts with good outer data, a compact fill inside the outer region, positive modulus, an extended
ring map, the tip and the driver in place, and `fits`. The statement is frozen (sha1 5f999136c372).

The coding of the disc map and the ring map (namespaces `GACross`, `GADisk`, `GARing`, `GAMarked`, `GAUniq`) is res-w7's,
built on c3's `N79_1RingCode` and `N79_1RingMarked`; s3 freed it from `stub.start = pt 0` and added the converse for the
disc chart and the measurability of the remaining clauses. -/

section GA_Cross
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GACross

open MeasureTheory Set Filter IGBlueprint
open scoped Topology Pointwise

theorem sph_borel : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel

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

end Sides

theorem run_eq (B : Curve) : B.run = fun t => B.rep (projIcc 0 1 zero_le_one t) := by
  funext t
  by_cases h : t ∈ unitInterval
  · exact run_projIcc B t h
  · unfold Curve.run
    rw [dif_neg h]
    by_cases h0 : t < 0
    · rw [if_pos h0, projIcc_of_le_left _ h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [if_neg h0, projIcc_of_right_le _ h1]; rfl

theorem continuous_run (B : Curve) : Continuous B.run := by
  rw [run_eq]
  exact B.rep.continuous.comp continuous_projIcc

theorem trace_eq (B : Curve) : B.trace = B.run '' Icc 0 1 := rfl

theorem isCompact_trace (B : Curve) : IsCompact B.trace := by
  rw [trace_eq]
  exact isCompact_Icc.image (continuous_run B)


end IGBlueprint.Piece.GACross

end GA_Cross

section GA_Disk
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GADisk

open MeasureTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.Piece.GACross
open scoped Topology

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- A nonnegative function, continuous on a compact space and measurable in the parameter, vanishes
somewhere for a measurable set of parameters. -/
theorem measurableSet_exists_zero {X K : Type*} [MeasurableSpace X] [PseudoMetricSpace K]
    [CompactSpace K] {g : X → K → ℝ} (hc : ∀ x, Continuous (g x)) (hm : ∀ k, Measurable fun x => g x k)
    (h0 : ∀ x k, 0 ≤ g x k) : MeasurableSet {x | ∃ k, g x k = 0} := by
  cases isEmpty_or_nonempty K
  · have : {x : X | ∃ k : K, g x k = 0} = ∅ := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.empty
  have e : {x | ∃ k, g x k = 0} = ⋂ n : ℕ, ⋃ i : ℕ, {x | g x (denseSeq K i) < 1 / (n + 1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩ n
      have ho : IsOpen {k | g x k < 1 / (n + 1)} := isOpen_lt (hc x) continuous_const
      obtain ⟨i, hi⟩ := (denseRange_denseSeq K).exists_mem_open ho
        ⟨k, by show g x k < 1 / (n + 1); rw [hk]; positivity⟩
      exact ⟨i, hi⟩
    · intro h
      choose i hi using h
      obtain ⟨k, -, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq (x := fun n => denseSeq K (i n))
        fun _ => mem_univ _
      refine ⟨k, ?_⟩
      have h1 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 (g x k)) :=
        ((hc x).tendsto k).comp ht
      have h2 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => h0 _ _) (fun n => (hi (φ n)).le) ?_
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt (hm _) measurable_const

/-! ### The maps -/

abbrev Ball := Metric.closedBall (0 : ℂ) 1
abbrev Maps := C(Ball, Sph)

instance : MeasurableSpace Maps := borel Maps
instance : BorelSpace Maps := ⟨rfl⟩

theorem maps_standard : StandardBorelSpace Maps := by
  have : CompleteSpace Sph := complete_of_compact
  infer_instance

theorem measurable_eval (z : Ball) : Measurable fun f : Maps => f z :=
  (ContinuousEvalConst.continuous_eval_const z).measurable

/-- The point of the closed disc nearest in the radial direction. -/
def clamp (z : ℂ) : Ball :=
  open Classical in
  if h : z ∈ Metric.closedBall (0 : ℂ) 1 then ⟨z, h⟩ else ⟨0, Metric.mem_closedBall_self zero_le_one⟩

theorem clamp_of_mem {z : ℂ} (h : z ∈ Metric.closedBall (0 : ℂ) 1) : (clamp z : ℂ) = z := by
  unfold clamp
  rw [dif_pos h]

/-- The finite value of `f` at `z`. -/
def fval (f : Maps) (z : ℂ) : ℂ := value (f (clamp z))

theorem measurable_fval (z : ℂ) : Measurable fun f : Maps => fval f z :=
  measurable_value.comp (measurable_eval _)

/-- The polynomial with the listed rational coefficients. -/
def poly : List (ℚ × ℚ) → ℂ → ℂ
  | [], _ => 0
  | q :: l, z => ((q.1 : ℝ) + (q.2 : ℝ) * Complex.I) + z * poly l z

theorem continuous_poly : ∀ l, Continuous (poly l)
  | [] => continuous_const
  | q :: l => continuous_const.add (continuous_id.mul (continuous_poly l))

/-! ### The conditions -/

variable {X : Type*} [MeasurableSpace X] (a b : X → Curve)

/-- The traces of the two curves. -/
def cut (x : X) : Set Sph := (a x).trace ∪ (b x).trace

/-- The component of `0` in the complement. -/
def region (x : X) : Set Sph := connectedComponentIn (cut a b x)ᶜ (pt 0)

/-- The finite part of the cut. -/
def flat (x : X) : Set ℂ := pt ⁻¹' cut a b x

/-- A countable dense set of points of a closed disc. -/
def pts (i : Disc) : Set (GACross.disc i) := Classical.choose (exists_countable_dense (GACross.disc i))

theorem pts_countable (i : Disc) : (pts i).Countable :=
  (Classical.choose_spec (exists_countable_dense (GACross.disc i))).1

theorem pts_dense (i : Disc) : Dense (pts i) :=
  (Classical.choose_spec (exists_countable_dense (GACross.disc i))).2

structure DiskGood (x : X) (f : Maps) : Prop where
  zero : f (clamp 0) = pt 0
  miss : ∀ z : Ball, ‖(z : ℂ)‖ < 1 → f z ∉ cut a b x
  edge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x
  inj : ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → f z = f w → z = w
  holo : ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ, ∃ l : List (ℚ × ℚ),
    ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)
  deriv : ∃ d : ℂ, Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
    0 < d.re ∧ d.im = 0

/-! ### Measurability -/

variable {a b}

theorem isClosed_cut (x : X) : IsClosed (cut a b x) :=
  (isCompact_trace _).isClosed.union (isCompact_trace _).isClosed

theorem code_flat (ha : Measurable a) (hb : Measurable b) : Code (flat a b) where
  closed x := (isClosed_cut x).preimage continuous_pt
  mem := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {p : X × ℂ | pt p.2 ∈ (c p.1).trace} :=
      fun c hc => ((hc.comp measurable_fst).prodMk (continuous_pt.measurable.comp measurable_snd))
        IGBlueprint.Lib.N5_3.measurable_tracePoint
    exact (h a ha).union (h b hb)
  miss K hK := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {x | ∃ z ∈ K, pt z ∈ (c x).trace} := by
      intro c hc
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      have key := measurableSet_exists_zero (X := X) (K := K × Icc (0:ℝ) 1)
        (g := fun x k => dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)))
        (fun x => (continuous_pt.comp (continuous_subtype_val.comp continuous_fst)).dist
          ((continuous_run (c x)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (measurable_const.dist (measurable_run.comp (hc.prodMk (measurable_const
          (a := (k.2 : ℝ))))))) (fun _ _ => dist_nonneg)
      have e : {x | ∃ z ∈ K, pt z ∈ (c x).trace} =
          {x | ∃ k : K × Icc (0:ℝ) 1, dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)) = 0} := by
        ext x
        constructor
        · rintro ⟨z, hz, t, ht, e⟩
          exact ⟨(⟨z, hz⟩, ⟨t, ht⟩), dist_eq_zero.2 e.symm⟩
        · rintro ⟨⟨z, t⟩, h⟩
          exact ⟨z, z.2, t, t.2, (dist_eq_zero.1 h).symm⟩
      rw [e]
      exact key
    have e : {x | Disjoint K (flat a b x)} =
        ({x | ∃ z ∈ K, pt z ∈ (a x).trace} ∪ {x | ∃ z ∈ K, pt z ∈ (b x).trace})ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_union, not_or]
      constructor
      · intro hd
        exact ⟨fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inl h),
          fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine disjoint_left.2 fun z hz h => ?_
        rcases h with h | h
        exacts [h1 ⟨z, hz, h⟩, h2 ⟨z, hz, h⟩]
    rw [e]
    exact ((h a ha).union (h b hb)).compl

/-- When the cut reaches infinity, the region lies in the plane. -/
theorem region_eq {x : X} (hp : pole ∈ cut a b x) :
    region a b x = pt '' connectedComponentIn (flat a b x)ᶜ 0 := by
  have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
  have hsub : (cut a b x)ᶜ ⊆ range pt := by
    intro w hw
    rcases eq_or_ne w OnePoint.infty with h | h
    · exact absurd (h ▸ hp) hw
    · exact ⟨value w, pt_value h⟩
  by_cases h0 : pt 0 ∈ cut a b x
  · rw [region, connectedComponentIn_eq_empty (not_not_intro h0),
      connectedComponentIn_eq_empty (F := (flat a b x)ᶜ) (not_not_intro h0), image_empty]
  apply Subset.antisymm
  · have hC : region a b x ⊆ (cut a b x)ᶜ := connectedComponentIn_subset _ _
    have himg : pt '' (pt ⁻¹' region a b x) = region a b x :=
      image_preimage_eq_of_subset (hC.trans hsub)
    have hpre : IsPreconnected (pt ⁻¹' region a b x) := by
      rw [← hind.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    rw [← himg]
    exact image_mono (hpre.subset_connectedComponentIn (mem_connectedComponentIn h0)
      fun z hz => hC hz)
  · refine (isPreconnected_connectedComponentIn.image pt continuous_pt.continuousOn
      ).subset_connectedComponentIn ⟨0, mem_connectedComponentIn h0, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact connectedComponentIn_subset (flat a b x)ᶜ 0 hz

theorem isOpen_region {x : X} (hp : pole ∈ cut a b x) : IsOpen (region a b x) := by
  rw [region_eq hp]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _
    (((isClosed_cut x).preimage continuous_pt).isOpen_compl.connectedComponentIn)

theorem measurableSet_good (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p : X × Maps | pole ∈ cut a b p.1 ∧ DiskGood a b p.1 p.2} := by
  have hev : ∀ z : Ball, Measurable fun p : X × Maps => p.2 z := fun z =>
    (measurable_eval z).comp measurable_snd
  have htrace : ∀ c : X → Curve, Measurable c → MeasurableSet {x | pole ∈ (c x).trace} := fun c hc =>
    (hc.prodMk (measurable_const (a := pole))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have hpole : MeasurableSet {p : X × Maps | pole ∈ cut a b p.1} :=
    measurable_fst ((htrace a ha).union (htrace b hb))
  have h0 : MeasurableSet {p : X × Maps | p.2 (clamp 0) = pt 0} :=
    hev _ (measurableSet_singleton _)
  have hmiss : MeasurableSet {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} := by
    have h : ∀ c : X → Curve, Measurable c → ∀ n : ℕ, MeasurableSet {p : X × Maps |
        ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
          dist (p.2 (clamp k.1)) ((c p.1).run (k.2 : ℝ)) = 0} := by
      intro c hc n
      have hsub : ∀ z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)), (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
        fun z => Metric.closedBall_subset_closedBall
          (sub_le_self _ (by positivity)) z.2
      have hcl : Continuous fun z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) => clamp z := by
        have : (fun z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) => clamp z) =
            fun z => ⟨z, hsub z⟩ := funext fun z => Subtype.ext (clamp_of_mem (hsub z))
        rw [this]
        exact continuous_subtype_val.subtype_mk _
      exact measurableSet_exists_zero
        (g := fun (p : X × Maps) (k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1) =>
          dist (p.2 (clamp k.1)) ((c p.1).run (k.2 : ℝ)))
        (fun p => (p.2.continuous.comp (hcl.comp continuous_fst)).dist
          ((continuous_run (c p.1)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (hev _).dist (measurable_run.comp ((hc.comp measurable_fst).prodMk
          (measurable_const (a := (k.2 : ℝ)))))) (fun _ _ => dist_nonneg)
    have e : {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} =
        ⋂ n : ℕ, ({p : X × Maps | ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
            dist (p.2 (clamp k.1)) ((a p.1).run (k.2 : ℝ)) = 0}ᶜ ∩
          {p : X × Maps | ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
            dist (p.2 (clamp k.1)) ((b p.1).run (k.2 : ℝ)) = 0}ᶜ) := by
      ext p
      simp only [mem_iInter, mem_inter_iff, mem_compl_iff]
      constructor
      · intro h n
        have key : ∀ z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)), p.2 (clamp z) ∉ cut a b p.1 := by
          intro z
          have hz : ‖(z : ℂ)‖ ≤ 1 - 1 / (n + 1) := mem_closedBall_zero_iff.1 z.2
          have hn : (0:ℝ) < 1 / (n + 1) := by positivity
          have hm : (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
          exact h _ (by rw [clamp_of_mem hm]; linarith)
        exact ⟨fun ⟨⟨z, t⟩, he⟩ => key z (Or.inl ⟨t, t.2, (dist_eq_zero.1 he).symm⟩),
          fun ⟨⟨z, t⟩, he⟩ => key z (Or.inr ⟨t, t.2, (dist_eq_zero.1 he).symm⟩)⟩
      · intro h z hz hmem
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
        have hzm : (z : ℂ) ∈ Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) :=
          mem_closedBall_zero_iff.2 (by linarith)
        have hcz : clamp (z : ℂ) = z := Subtype.ext (clamp_of_mem z.2)
        rcases hmem with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
        · exact (h n).1 ⟨(⟨z, hzm⟩, ⟨t, ht⟩), by rw [dist_eq_zero]; simp only [hcz]; exact he.symm⟩
        · exact (h n).2 ⟨(⟨z, hzm⟩, ⟨t, ht⟩), by rw [dist_eq_zero]; simp only [hcz]; exact he.symm⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (h a ha n).compl.inter (h b hb n).compl
  have hreg : MeasurableSet {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1} := by
    have e : {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1} =
        Prod.fst ⁻¹' {x | pole ∈ cut a b x} ∩ ((Prod.snd ⁻¹' {OnePoint.infty})ᶜ ∩
          {q : X × Sph | value q.2 ∈ connectedComponentIn (flat a b q.1)ᶜ 0}) := by
      ext ⟨x, w⟩
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
      refine and_congr_right fun hp => ?_
      show w ∈ region a b x ↔ _
      rw [region_eq hp]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨pt_ne z, hz⟩
      · rintro ⟨hw, h⟩
        exact ⟨value w, h, pt_value hw⟩
    rw [e]
    refine (measurable_fst ((htrace a ha).union (htrace b hb))).inter
      ((measurable_snd (measurableSet_singleton _)).compl.inter ?_)
    exact (measurable_fst.prodMk (measurable_value.comp measurable_snd))
      (measurableSet_component (code_flat ha hb) 0)
  have hedge : MeasurableSet {p : X × Maps | pole ∈ cut a b p.1 ∧
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1} := by
    have : Nonempty (Metric.sphere (0:ℂ) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    set d := denseSeq (Metric.sphere (0:ℂ) 1) with hd
    have e : {p : X × Maps | pole ∈ cut a b p.1 ∧ ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1}
        = {p : X × Maps | pole ∈ cut a b p.1} ∩ ⋂ i : ℕ,
          ((fun p : X × Maps => (p.1, p.2 (clamp (d i)))) ⁻¹'
            {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1})ᶜ := by
      ext p
      simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage]
      refine and_congr_right fun hp => ?_
      have hm : ∀ z : Metric.sphere (0:ℂ) 1, (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
        fun z => Metric.sphere_subset_closedBall z.2
      constructor
      · intro h i hc
        refine h (clamp (d i)) ?_ hc.2
        rw [clamp_of_mem (hm _)]
        exact mem_sphere_zero_iff_norm.1 (d i).2
      · intro h z hz hc
        have hcl : Continuous fun z : Metric.sphere (0:ℂ) 1 => clamp z := by
          have : (fun z : Metric.sphere (0:ℂ) 1 => clamp z) = fun z => ⟨z, hm z⟩ :=
            funext fun z => Subtype.ext (clamp_of_mem (hm z))
          rw [this]
          exact continuous_subtype_val.subtype_mk _
        have ho : IsOpen {y : Metric.sphere (0:ℂ) 1 | p.2 (clamp y) ∈ region a b p.1} :=
          (isOpen_region hp).preimage (p.2.continuous.comp hcl)
        have hz' : (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Metric.sphere (0:ℂ) 1) ∈
            {y : Metric.sphere (0:ℂ) 1 | p.2 (clamp y) ∈ region a b p.1} := by
          show p.2 (clamp (z : ℂ)) ∈ region a b p.1
          rwa [show clamp (z : ℂ) = z from Subtype.ext (clamp_of_mem z.2)]
        obtain ⟨i, hi⟩ := (denseRange_denseSeq (Metric.sphere (0:ℂ) 1)).exists_mem_open ho ⟨_, hz'⟩
        exact h i ⟨hp, hi⟩
    rw [e]
    exact hpole.inter (MeasurableSet.iInter fun i =>
      ((measurable_fst.prodMk (hev _)) hreg).compl)
  have hinj : MeasurableSet {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 →
      p.2 z = p.2 w → z = w} := by
    let K : ℕ → Set (Ball × Ball) := fun n => {q | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / (n + 1) ∧
      ‖(q.2 : ℂ)‖ ≤ 1 - 1 / (n + 1) ∧ 1 / (n + 1) ≤ dist q.1 q.2}
    have hK : ∀ n, CompactSpace (K n) := fun n => by
      refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
      show IsClosed ({q : Ball × Ball | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / (n + 1)} ∩
        ({q : Ball × Ball | ‖(q.2 : ℂ)‖ ≤ 1 - 1 / (n + 1)} ∩ {q : Ball × Ball | 1 / (n + 1) ≤ dist q.1 q.2}))
      refine (isClosed_le ?_ continuous_const).inter ((isClosed_le ?_ continuous_const).inter
        (isClosed_le continuous_const continuous_dist))
      · exact (continuous_subtype_val.comp continuous_fst).norm
      · exact (continuous_subtype_val.comp continuous_snd).norm
    have h : ∀ n, MeasurableSet {p : X × Maps | ∃ q : K n, dist (p.2 q.1.1) (p.2 q.1.2) = 0} := fun n => by
      have := hK n
      exact measurableSet_exists_zero
        (g := fun (p : X × Maps) (q : K n) => dist (p.2 q.1.1) (p.2 q.1.2))
        (fun p => (p.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (p.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun q => (hev _).dist (hev _)) (fun _ _ => dist_nonneg)
    have e : {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → p.2 z = p.2 w → z = w} =
        ⋂ n : ℕ, {p : X × Maps | ∃ q : K n, dist (p.2 q.1.1) (p.2 q.1.2) = 0}ᶜ := by
      ext p
      simp only [mem_iInter, mem_compl_iff]
      constructor
      · rintro h n ⟨⟨⟨z, w⟩, hz, hw, hd⟩, he⟩
        have hn : (0:ℝ) < 1 / (n + 1) := by positivity
        have := h z w (by dsimp only at hz; linarith) (by dsimp only at hw; linarith) (dist_eq_zero.1 he)
        subst this
        dsimp only at hd
        rw [dist_self] at hd
        linarith
      · intro h z w hz hw he
        by_contra hne
        have hpos : 0 < min (min (1 - ‖(z : ℂ)‖) (1 - ‖(w : ℂ)‖)) (dist z w) :=
          lt_min (lt_min (sub_pos.2 hz) (sub_pos.2 hw)) (dist_pos.2 hne)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        have h1 := hn.le.trans ((min_le_left _ _).trans (min_le_left _ _))
        have h2 := hn.le.trans ((min_le_left _ _).trans (min_le_right _ _))
        have h3 := hn.le.trans (min_le_right _ _)
        exact h n ⟨⟨(z, w), show _ ∧ _ ∧ _ from ⟨by linarith, by linarith, h3⟩⟩, dist_eq_zero.2 he⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (h n).compl
  have hholo : MeasurableSet {p : X × Maps | ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
      ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} := by
    have h : ∀ (i : Disc) (m : ℕ) (l : List (ℚ × ℚ)),
        MeasurableSet {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
      intro i m l
      have e : {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} =
          ⋂ z ∈ pts i, {f : Maps | ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
        ext f
        simp only [mem_iInter]
        exact Iff.rfl
      rw [e]
      exact MeasurableSet.biInter (pts_countable i) fun z _ =>
        measurableSet_le ((measurable_fval _).sub_const _).norm measurable_const
    have e : {p : X × Maps | ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} =
        ⋂ i : Disc, ⋂ _ : GACross.disc i ⊆ Metric.ball 0 1, ⋂ m : ℕ, ⋃ l : List (ℚ × ℚ),
          Prod.snd ⁻¹' {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
      ext p
      simp only [mem_iInter, mem_iUnion, mem_preimage]
      exact Iff.rfl
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun m =>
      MeasurableSet.iUnion fun l => measurable_snd (h i m l)
  have hderiv : MeasurableSet {p : X × Maps | ∃ d : ℂ,
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval p.2 (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
        0 < d.re ∧ d.im = 0} := by
    set h : ℕ → Maps → ℂ := fun n f => ((n : ℂ) + 2) * fval f (1 / ((n : ℂ) + 2)) with hh
    have hm : ∀ n, Measurable (h n) := fun n => (measurable_fval _).const_mul _
    have hex : MeasurableSet {f : Maps | ∃ c, Tendsto (fun n => h n f) atTop (𝓝 c)} :=
      measurableSet_exists_tendsto hm
    have hlim : Measurable fun f : Maps => limUnder atTop fun n => h n f :=
      (MeasureTheory.StronglyMeasurable.limUnder fun n => (hm n).stronglyMeasurable).measurable
    have e : {f : Maps | ∃ d : ℂ, Tendsto (fun n => h n f) atTop (𝓝 d) ∧ 0 < d.re ∧ d.im = 0} =
        {f : Maps | ∃ c, Tendsto (fun n => h n f) atTop (𝓝 c)} ∩
          {f | 0 < (limUnder atTop fun n => h n f).re ∧ (limUnder atTop fun n => h n f).im = 0} := by
      ext f
      constructor
      · rintro ⟨d, hd, h1, h2⟩
        refine ⟨⟨d, hd⟩, ?_⟩
        show 0 < (limUnder atTop fun n => h n f).re ∧ _
        rw [hd.limUnder_eq]
        exact ⟨h1, h2⟩
      · rintro ⟨⟨c, hc⟩, h1⟩
        have h1' : 0 < c.re ∧ c.im = 0 := by
          have := h1
          rw [mem_setOf_eq, hc.limUnder_eq] at this
          exact this
        exact ⟨c, hc, h1'⟩
    have key : MeasurableSet {f : Maps | ∃ d : ℂ, Tendsto (fun n => h n f) atTop (𝓝 d) ∧
        0 < d.re ∧ d.im = 0} := by
      rw [e]
      exact hex.inter ((measurableSet_lt measurable_const (Complex.measurable_re.comp hlim)).inter
        (measurableSet_eq_fun (Complex.measurable_im.comp hlim) measurable_const))
    exact measurable_snd key
  have e : {p : X × Maps | pole ∈ cut a b p.1 ∧ DiskGood a b p.1 p.2} =
      {p : X × Maps | p.2 (clamp 0) = pt 0} ∩
      {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} ∩
      {p : X × Maps | pole ∈ cut a b p.1 ∧ ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1} ∩
      {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → p.2 z = p.2 w → z = w} ∩
      {p : X × Maps | ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} ∩
      {p : X × Maps | ∃ d : ℂ,
        Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval p.2 (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
          0 < d.re ∧ d.im = 0} := by
    ext p
    exact ⟨fun ⟨hp, g⟩ => ⟨⟨⟨⟨⟨g.zero, g.miss⟩, hp, g.edge⟩, g.inj⟩, g.holo⟩, g.deriv⟩,
      fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨h3.1, ⟨h1, h2, h3.2, h4, h5, h6⟩⟩⟩
  rw [e]
  exact ((((h0.inter hmiss).inter hedge).inter hinj).inter hholo).inter hderiv

end

end IGBlueprint.Piece.GADisk

end GA_Disk

section GA_Ring
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GARing

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Piece.GACross
  IGBlueprint.Piece.GADisk IGBlueprint.Lib.N79_1Ring
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

variable {X : Type*} [MeasurableSpace X] {a b c : X → Curve} {s : X → ℝ}

/-! ### The disc chart -/

theorem continuousOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    ContinuousOn (fval f) (ball 0 1) := by
  intro z hz
  have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem hzc]
    exact mem_ball_zero_iff.1 hz
  have hcl : ContinuousOn clamp (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_id.congr fun w => (Subtype.ext (clamp_of_mem w.2)).symm
  have hc : ContinuousAt clamp z :=
    hcl.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hv : ContinuousAt value (f (clamp z)) := by
    revert hfin
    induction f (clamp z) using OnePoint.rec with
    | infty => exact fun h => (h rfl).elim
    | coe w =>
      intro _
      rw [OnePoint.continuousAt_coe]
      exact continuous_id.continuousAt
  have h2 : ContinuousAt (fun w => f (clamp w)) z :=
    ContinuousAt.comp (x := z) (g := fun w => f w) (f := clamp) f.continuous.continuousAt hc
  exact (ContinuousAt.comp (x := z) (g := value) (f := fun w => f (clamp w)) hv h2).continuousWithinAt

theorem differentiableOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    DifferentiableOn ℂ (fval f) (ball 0 1) := by
  intro z0 hz0
  rw [mem_ball_zero_iff] at hz0
  -- a rational disc around `z0` inside the unit disc
  set e := (1 - ‖z0‖) / 4 with he
  have he0 : 0 < e := by
    have := sub_pos.2 hz0
    positivity
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show z0.re - e / 2 < z0.re + e / 2 by linarith)
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show z0.im - e / 2 < z0.im + e / 2 by linarith)
  obtain ⟨ρ, hρa, hρb⟩ := exists_rat_btwn (show e < 2 * e by linarith)
  set i : Disc := ((q1, q2), ρ) with hi
  have hd : dist z0 (centre i) < e := by
    have h1 : |(z0 - centre i).re| < e / 2 := by
      have : (z0 - centre i).re = z0.re - q1 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    have h2 : |(z0 - centre i).im| < e / 2 := by
      have : (z0 - centre i).im = z0.im - q2 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    rw [dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
  have hsub : GACross.disc i ⊆ ball 0 1 := by
    intro w hw
    rw [GACross.disc, mem_closedBall] at hw
    rw [mem_ball_zero_iff]
    have h1 := dist_triangle w (centre i) z0
    rw [dist_comm (centre i)] at h1
    have h2 := norm_le_norm_add_norm_sub' w z0
    rw [← dist_eq_norm] at h2
    have h3 : (i.2 : ℝ) < 2 * e := hρb
    have h4 : 4 * e = 1 - ‖z0‖ := by rw [he]; ring
    linarith
  have hin : inner i ∈ 𝓝 z0 := isOpen_ball.mem_nhds (mem_ball.2 (hd.trans hρa))
  have hid : inner i ⊆ GACross.disc i := ball_subset_closedBall
  choose l hl using fun m : ℕ => hf.holo i hsub m
  have hbound : ∀ m, ∀ w ∈ GACross.disc i, ‖fval f w - poly (l m) w‖ ≤ 1 / (m + 1) := by
    intro m w hw
    have hcont : Continuous fun v : GACross.disc i => ‖fval f v - poly (l m) v‖ :=
      ((((continuousOn_fval hp hf).mono hsub).comp_continuous continuous_subtype_val fun v => v.2).sub
        ((continuous_poly _).comp continuous_subtype_val)).norm
    have hcl : IsClosed {v : GACross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} :=
      isClosed_le hcont continuous_const
    have : (⟨w, hw⟩ : GACross.disc i) ∈ closure (pts i) := pts_dense i _
    have hsubp : pts i ⊆ {v : GACross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} := fun v hv =>
      hl m v hv
    have h2 := closure_minimal hsubp hcl this
    exact h2
  have hu : TendstoUniformlyOn (fun m => poly (l m)) (fval f) atTop (inner i) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with m hm w hw
    rw [dist_eq_norm]
    refine (hbound m w (hid hw)).trans_lt (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hpoly : ∀ l, Differentiable ℂ (poly l) := by
    intro l
    induction l with
    | nil => exact differentiable_const 0
    | cons q l ih => exact (differentiable_const _).add (differentiable_id.mul ih)
  have := hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun m => (hpoly (l m)).differentiableOn) isOpen_ball
  exact (this.differentiableAt hin).differentiableWithinAt

theorem injOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    InjOn (fval f) (ball 0 1) := by
  intro z hz w hw h
  have hcz : (clamp z : ℂ) = z := clamp_of_mem (ball_subset_closedBall hz)
  have hcw : (clamp w : ℂ) = w := clamp_of_mem (ball_subset_closedBall hw)
  have hfin : ∀ v : Ball, ‖(v : ℂ)‖ < 1 → f v ≠ pole := fun v hv h => hf.miss v hv (h ▸ hp)
  have h1 : ‖(clamp z : ℂ)‖ < 1 := by rw [hcz]; exact mem_ball_zero_iff.1 hz
  have h2 : ‖(clamp w : ℂ)‖ < 1 := by rw [hcw]; exact mem_ball_zero_iff.1 hw
  have hv : ∀ p q : Sph, p ≠ pole → q ≠ pole → value p = value q → p = q := by
    intro p q hp hq h
    induction p using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe p =>
      induction q using OnePoint.rec with
      | infty => exact (hq rfl).elim
      | coe q => exact congrArg _ h
  have := hf.inj _ _ h1 h2 (hv _ _ (hfin _ h1) (hfin _ h2) h)
  rw [← hcz, ← hcw, this]

theorem pt_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : pt (fval f z) = f (clamp z) := by
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  unfold fval
  revert hfin
  induction f (clamp z) using OnePoint.rec with
  | infty => exact fun h => (h rfl).elim
  | coe w => exact fun _ => rfl

/-- The chart maps the open disc onto the component of `0`. -/
theorem image_disc {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    pt '' (fval f '' ball 0 1) = region a b x := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hopen : IsOpen (pt '' (fval f '' ball 0 1)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_image_of_injOn isOpen_ball (differentiableOn_fval hp hf) (injOn_fval hp hf) isOpen_ball
        Subset.rfl)
  have himg : pt '' (fval f '' ball 0 1) = (fun z => f (clamp z)) '' ball 0 1 := by
    rw [image_image]
    exact image_congr fun z hz => pt_fval hp hf hz
  have hconn : IsPreconnected (pt '' (fval f '' ball 0 1)) :=
    (((convex_ball (0 : ℂ) 1).isPreconnected.image _ (continuousOn_fval hp hf)).image _
      continuous_pt.continuousOn)
  have hcut : pt '' (fval f '' ball 0 1) ⊆ (cut a b x)ᶜ := by
    rw [himg]
    rintro _ ⟨z, hz, rfl⟩
    refine hf.miss _ ?_
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  have h00 : pt 0 ∈ pt '' (fval f '' ball 0 1) := by
    rw [himg]
    exact ⟨0, h0, hf.zero⟩
  have hsub : pt '' (fval f '' ball 0 1) ⊆ region a b x := hconn.subset_connectedComponentIn h00 hcut
  refine Subset.antisymm hsub ?_
  have hreg : IsPreconnected (region a b x) := isPreconnected_connectedComponentIn
  refine hreg.subset_of_closure_inter_subset hopen ⟨pt 0, hsub h00, h00⟩ ?_
  rintro y ⟨hy, hyr⟩
  have hK : IsCompact (range fun w : Ball => f w) := isCompact_range f.continuous
  have hcl : closure (pt '' (fval f '' ball 0 1)) ⊆ range fun w : Ball => f w := by
    refine closure_minimal ?_ hK.isClosed
    rw [himg]
    rintro _ ⟨z, -, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨w, rfl⟩ := hcl hy
  have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  rcases hw1.lt_or_eq with h | h
  · rw [himg]
    refine ⟨w, mem_ball_zero_iff.2 h, ?_⟩
    exact congrArg f (Subtype.ext (clamp_of_mem w.2))
  · exact absurd hyr (hf.edge w h)

/-- The normalized chart is unique. -/
theorem diskGood_unique {x : X} {f g : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f)
    (hg : DiskGood a b x g) : f = g := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz : ∀ h : Maps, DiskGood a b x h → fval h 0 = 0 := by
    intro h hh
    unfold fval
    rw [hh.zero]
    rfl
  have himg : fval f '' ball 0 1 = fval g '' ball 0 1 :=
    (image_injective.2 OnePoint.coe_injective) ((image_disc hp hf).trans (image_disc hp hg).symm)
  have key : ∀ f g : Maps, DiskGood a b x f → DiskGood a b x g → fval f '' ball 0 1 = fval g '' ball 0 1 →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, fval g (h z) = fval f z := by
    intro f g hf hg himg
    refine ⟨fun z => Function.invFunOn (fval g) (ball 0 1) (fval f z), ?_, ?_, ?_, ?_⟩
    · exact (differentiableOn_invFunOn isOpen_ball (differentiableOn_fval hp hg) (injOn_fval hp hg)).comp
        (differentiableOn_fval hp hf) fun z hz => by
          have := mem_image_of_mem (fval f) hz
          rwa [himg] at this
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_mem h1
    · show Function.invFunOn (fval g) (ball 0 1) (fval f 0) = 0
      have h1 := (injOn_fval hp hg).leftInvOn_invFunOn h0
      rw [hz g hg] at h1
      rwa [hz f hf]
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_eq h1
  obtain ⟨h, hhd, hhm, hh0, hhe⟩ := key f g hf hg himg
  obtain ⟨k, hkd, hkm, hk0, hke⟩ := key g f hg hf himg.symm
  have hkh : ∀ z ∈ ball (0 : ℂ) 1, k (h z) = z := fun z hz =>
    injOn_fval hp hf (hkm (hhm hz)) hz (by rw [hke _ (hhm hz), hhe z hz])
  have hle : ∀ (h : ℂ → ℂ), DifferentiableOn ℂ h (ball 0 1) → MapsTo h (ball 0 1) (ball 0 1) → h 0 = 0 →
      ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖ := fun h hd hm h0 z hz =>
    Complex.norm_le_norm_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) h0 (mem_ball_zero_iff.1 hz)
  have heq : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hle h hhd hhm hh0 z hz) (by simpa [hkh z hz] using hle k hkd hkm hk0 _ (hhm hz))
  have hq : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hhd
  have hslope : ∀ z : ℂ, z ≠ 0 → dslope h 0 z = h z / z := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, hh0, sub_zero, sub_zero]
  have hq1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖dslope h 0 z‖ = 1 := fun z hz hz0 => by
    rw [hslope z hz0, norm_div, heq z hz, div_self (norm_ne_zero_iff.2 hz0)]
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hhalf0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, ‖dslope h 0 z‖ ≤ 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same]
      have := Complex.norm_deriv_le_div_of_mapsTo_ball hhd
        (by rw [hh0]; exact hhm.mono_right ball_subset_closedBall) one_pos
      simpa using this
    · exact (hq1 z hz hz0).le
  have hconst : EqOn (dslope h 0) (Function.const ℂ (dslope h 0 (1 / 2))) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hq hhalf
      (fun z hz => by
        simp only [Function.comp, mem_setOf_eq, hq1 _ hhalf hhalf0]
        exact hmax z hz)
  set u := dslope h 0 (1 / 2) with hu
  have hu1 : ‖u‖ = 1 := hq1 _ hhalf hhalf0
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hhu : ∀ z ∈ ball (0 : ℂ) 1, h z = u * z := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hh0, mul_zero]
    have := hconst hz
    rw [hslope z hz0, Function.const_apply] at this
    rwa [div_eq_iff hz0] at this
  -- the derivatives at 0 are positive
  obtain ⟨d, hd, hdre, hdim⟩ := hf.deriv
  obtain ⟨d', hd', hdre', hdim'⟩ := hg.deriv
  have hdq : ∀ (f : Maps), DiskGood a b x f → ∀ v : ℂ, v ≠ 0 →
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (v * (1 / ((n : ℂ) + 2)))) atTop
        (𝓝 (v * deriv (fval f) 0)) := by
    intro f hf v hv
    have hD : HasDerivAt (fval f) (deriv (fval f) 0) 0 :=
      ((differentiableOn_fval hp hf).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have ht : Tendsto (fun n : ℕ => v * (1 / ((n : ℂ) + 2))) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝 0) := by
          refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
          push_cast
          ring_nf
        simpa using h1.const_mul v
      · have : ((n : ℂ) + 2) ≠ 0 := by
          have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          exact_mod_cast this
        exact mul_ne_zero hv (one_div_ne_zero this)
    have := (hD.tendsto_slope.comp ht).const_mul v
    refine this.congr fun n => ?_
    have h2 : ((n : ℂ) + 2) ≠ 0 := by
      have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact_mod_cast this
    simp only [Function.comp, slope_def_field, hz f hf, sub_zero]
    field_simp
  have hdD : d = deriv (fval f) 0 := by
    have := hdq f hf 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd this
  have hdD' : d' = deriv (fval g) 0 := by
    have := hdq g hg 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd' this
  have hdd : d = u * d' := by
    rw [hdD']
    refine tendsto_nhds_unique hd ((hdq g hg u hu0).congr fun n => ?_)
    have hm : (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_one]
      have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
        have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [h, Complex.norm_natCast]
        push_cast
        ring
      rw [this, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [← hhu _ hm, hhe _ hm]
  have hu_eq : u = 1 := by
    have hdr : d = (d.re : ℂ) := Complex.ext (by simp) (by simp [hdim])
    have hdr' : d' = (d'.re : ℂ) := Complex.ext (by simp) (by simp [hdim'])
    have hnorm : d.re = d'.re := by
      have := congrArg norm hdd
      rw [norm_mul, hu1, one_mul, hdr, hdr', Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hdre.le, Real.norm_of_nonneg hdre'.le] at this
      exact this
    have hd0 : d' ≠ 0 := fun h => by rw [h] at hdre'; simp at hdre'
    have : d = d' := by rw [hdr, hdr', hnorm]
    rw [this] at hdd
    exact mul_right_cancel₀ hd0 (by rw [one_mul]; exact hdd.symm)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, f (clamp z) = g (clamp z) := by
    intro z hz
    have : fval f z = fval g z := by rw [← hhe z hz, hhu z hz, hu_eq, one_mul]
    rw [← pt_fval hp hf hz, ← pt_fval hp hg hz, this]
  have hdense : Dense {w : Ball | ‖(w : ℂ)‖ < 1} := by
    rw [Metric.dense_iff]
    intro w r hr
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    set t := min (r / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
    have ht1 : t ≤ r / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    have hn : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ = (1 - t) * ‖(w : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hlt : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ < 1 := by
      rw [hn]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) hw) (by linarith)
    refine ⟨⟨((1 - t : ℝ) : ℂ) * (w : ℂ), mem_closedBall_zero_iff.2 hlt.le⟩, ?_, hlt⟩
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    have : ((1 - t : ℝ) : ℂ) * (w : ℂ) - w = -((t : ℂ) * w) := by push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht0.le hw) (by linarith)
  refine ContinuousMap.ext fun w => ?_
  have := Continuous.ext_on hdense f.continuous g.continuous (fun w hw => by
    have h := hball w (mem_ball_zero_iff.2 hw)
    have e : clamp (w : ℂ) = w := Subtype.ext (clamp_of_mem w.2)
    rwa [e] at h)
  exact congrFun this w

/-! ### The code of the ring map -/

/-- The ring of modulus `s` in the coordinates `(−log|z| / s, z / |z|)`. -/
abbrev Dom := Ioo (0 : ℝ) 1 × Circle
abbrev Code := C(Dom, ℂ)

instance : MeasurableSpace Code := borel Code
instance : BorelSpace Code := ⟨rfl⟩

instance : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace

theorem code_standard : StandardBorelSpace Code := by
  infer_instance

def proj (u : ℝ) : Ioo (0 : ℝ) 1 :=
  open Classical in
  if h : u ∈ Ioo (0 : ℝ) 1 then ⟨u, h⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

theorem proj_of_mem {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) : (proj u : ℝ) = u := by
  unfold proj
  rw [dif_pos h]

/-- The point of the code domain of a point of the ring of modulus `s`. -/
def place (s : ℝ) (z : ℂ) : Dom := (proj (-Real.log ‖z‖ / s), Circle.exp z.arg)

def kfun (κ : Code) (s : ℝ) (z : ℂ) : ℂ := κ (place s z)

/-- The function on the strip. -/
def sfun (κ : Code) (s : ℝ) (w : ℂ) : ℂ := κ (proj (1 - w.re / s), Circle.exp w.im)

theorem circle_arg {z : ℂ} (hz : z ≠ 0) : ((Circle.exp z.arg : Circle) : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem mem_ann_iff {s : ℝ} (hs : 0 < s) {z : ℂ} :
    z ∈ ann (Real.exp (-s)) ↔ z ≠ 0 ∧ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1 := by
  have key : z ≠ 0 → (z ∈ ann (Real.exp (-s)) ↔ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1) := by
    intro hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : Real.exp (-s) < ‖z‖ ↔ -s < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hn).symm
    have h2 : ‖z‖ < 1 ↔ Real.log ‖z‖ < 0 := (Real.log_neg_iff hn).symm
    show _ ∧ _ ↔ _ ∧ _
    rw [h1, h2, lt_div_iff₀ hs, zero_mul, div_lt_one hs]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  constructor
  · intro h
    have hz : z ≠ 0 := fun h0 => by
      have := h.1
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.2 (Real.exp_pos _).le)
    exact ⟨hz, (key hz).1 h⟩
  · rintro ⟨hz, h⟩
    exact (key hz).2 h

theorem ne_zero_of_mem_ann {s : ℝ} (hs : 0 < s) {z : ℂ} (h : z ∈ ann (Real.exp (-s))) : z ≠ 0 :=
  ((mem_ann_iff hs).1 h).1

/-- The point of the ring with a given code point. -/
def unplace (s : ℝ) (p : Dom) : ℂ := (Real.exp (-s * p.1) : ℂ) * (p.2 : ℂ)

theorem norm_unplace (s : ℝ) (p : Dom) : ‖unplace s p‖ = Real.exp (-s * p.1) := by
  rw [unplace, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem unplace_spec {s : ℝ} (hs : 0 < s) (p : Dom) :
    unplace s p ∈ ann (Real.exp (-s)) ∧ place s (unplace s p) = p := by
  have h1 := p.1.2.1
  have h2 := p.1.2.2
  have hlog : -Real.log ‖unplace s p‖ / s = p.1 := by
    rw [norm_unplace, Real.log_exp]
    field_simp
  have hne : unplace s p ≠ 0 := norm_pos_iff.1 (by rw [norm_unplace]; exact Real.exp_pos _)
  refine ⟨(mem_ann_iff hs).2 ⟨hne, by rw [hlog]; exact p.1.2⟩, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    show (proj (-Real.log ‖unplace s p‖ / s) : ℝ) = p.1
    rw [hlog, proj_of_mem p.1.2]
  · apply Subtype.ext
    show ((Circle.exp (unplace s p).arg : Circle) : ℂ) = p.2
    rw [circle_arg hne, norm_unplace]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

theorem unplace_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    unplace s (place s z) = z := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h1 : (place s z).1.1 = -Real.log ‖z‖ / s := proj_of_mem h
  have h2 : ((place s z).2 : ℂ) = z / ‖z‖ := circle_arg h0
  unfold unplace
  rw [h1, h2]
  have : -s * (-Real.log ‖z‖ / s) = Real.log ‖z‖ := by field_simp
  rw [this, Real.exp_log hn]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')

theorem sfun_eq {κ : Code} {s : ℝ} (hs : 0 < s) (w : ℂ) : sfun κ s w = kfun κ s (Complex.exp (w - s)) := by
  have h1 : -Real.log ‖Complex.exp (w - s)‖ / s = 1 - w.re / s := by
    rw [Complex.norm_exp, Real.log_exp, Complex.sub_re, Complex.ofReal_re]
    field_simp
    ring
  have h2 : Circle.exp (Complex.exp (w - s)).arg = Circle.exp w.im := by
    apply Subtype.ext
    rw [circle_arg (Complex.exp_ne_zero _), Circle.coe_exp, eq_comm, eq_div_iff
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))), Complex.norm_exp,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp
  unfold sfun kfun place
  rw [h1, h2]

/-- The place of a point of the ring is continuous in the modulus and the point. -/
theorem continuousAt_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    ContinuousAt (fun q : ℝ × ℂ => place q.1 q.2) (s, z) := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hu : ContinuousAt (fun q : ℝ × ℂ => -Real.log ‖q.2‖ / q.1) (s, z) :=
    ((continuousAt_snd.norm.log hn).neg).div continuousAt_fst hs.ne'
  have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 (s, z), -Real.log ‖q.2‖ / q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ≠ 0 :=
    (hu.eventually (isOpen_Ioo.mem_nhds h)).and (continuousAt_snd.eventually_ne h0)
  refine ContinuousAt.prodMk ?_ ?_
  · rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine hu.congr (hev.mono fun q hq => ?_)
    exact (proj_of_mem hq.1).symm
  · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have : ContinuousAt (fun q : ℝ × ℂ => q.2 / (‖q.2‖ : ℂ)) (s, z) :=
      continuousAt_snd.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd.norm)
        (Complex.ofReal_ne_zero.2 hn)
    refine this.congr (hev.mono fun q hq => ?_)
    exact (circle_arg hq.2).symm

/-- The codes of holomorphic functions form a closed set. -/
theorem measurableSet_holo :
    MeasurableSet {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))} := by
  set T : Set (Ioi (0 : ℝ) × Code) := {q | DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-(q.1 : ℝ))))}
    with hT
  have hclosed : IsClosed T := by
    refine IsSeqClosed.isClosed fun q q0 hq hlim => ?_
    have hs0 : (0 : ℝ) < q0.1 := q0.1.2
    have hs : Tendsto (fun n => ((q n).1 : ℝ)) atTop (𝓝 q0.1) :=
      (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto _).comp hlim)
    have hκ : Tendsto (fun n => (q n).2) atTop (𝓝 q0.2) := (continuous_snd.tendsto _).comp hlim
    intro z0 hz0
    -- a closed disc around `z0` in all the rings
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_ann (Real.exp (-(q0.1 : ℝ)))) z0 hz0
    set W := ball z0 (r / 2) with hW
    have hWsub : W ⊆ ann (Real.exp (-(q0.1 : ℝ))) := (ball_subset_ball (by linarith)).trans hrb
    have hev : ∀ᶠ n in atTop, W ⊆ ann (Real.exp (-((q n).1 : ℝ))) := by
      have hC : closedBall z0 (r / 2) ⊆ ann (Real.exp (-(q0.1 : ℝ))) :=
        (closedBall_subset_ball (by linarith)).trans hrb
      have hne : (closedBall z0 (r / 2)).Nonempty := ⟨z0, mem_closedBall_self (by linarith)⟩
      obtain ⟨m, hm, hmin⟩ := (isCompact_closedBall z0 (r / 2)).exists_isMinOn hne continuous_norm.continuousOn
      have h1 : ∀ᶠ n in atTop, Real.exp (-((q n).1 : ℝ)) < ‖m‖ :=
        ((Real.continuous_exp.tendsto _).comp hs.neg).eventually (gt_mem_nhds (hC hm).1)
      refine h1.mono fun n hn w hw => ?_
      have hw' := ball_subset_closedBall hw
      exact ⟨hn.trans_le (hmin hw'), (hC hw').2⟩
    have hunif : TendstoLocallyUniformlyOn (fun n => kfun (q n).2 (q n).1) (kfun q0.2 q0.1) atTop W := by
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro x hx
      have hxA := hWsub hx
      have hev2 : Continuous fun p : Code × Dom => p.1 p.2 := continuous_eval
      have hG : ContinuousAt (fun p : (ℝ × Code) × ℂ => p.1.2 (place p.1.1 p.2)) (((q0.1 : ℝ), q0.2), x) := by
        have h1 : ContinuousAt (fun p : (ℝ × Code) × ℂ => place p.1.1 p.2) (((q0.1 : ℝ), q0.2), x) :=
          ContinuousAt.comp (x := (((q0.1 : ℝ), q0.2), x)) (g := fun q : ℝ × ℂ => place q.1 q.2)
            (f := fun p : (ℝ × Code) × ℂ => (p.1.1, p.2)) (continuousAt_place hs0 hxA)
            ((continuousAt_fst.fst).prodMk continuousAt_snd)
        exact hev2.continuousAt.comp ((continuousAt_fst.snd).prodMk h1)
      have hA : Tendsto (fun p : ℕ × ℂ => ((((q p.1).1 : ℝ), (q p.1).2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        ((hs.prodMk_nhds hκ).comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      have hB : Tendsto (fun p : ℕ × ℂ => (((q0.1 : ℝ), q0.2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      exact ((hG.tendsto.comp hB).prodMk_nhds (hG.tendsto.comp hA)).mono_right (nhds_le_uniformity _)
    have hd : DifferentiableOn ℂ (kfun q0.2 q0.1) W :=
      hunif.differentiableOn (hev.mono fun n hn => (hq n).mono hn) isOpen_ball
    exact (hd.differentiableAt (ball_mem_nhds _ (half_pos hr))).differentiableWithinAt
  have himg : {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))}
      = (fun q : Ioi (0 : ℝ) × Code => ((q.1 : ℝ), q.2)) '' T := by
    ext q
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨(⟨q.1, h0⟩, q.2), h, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, hp⟩
  rw [himg]
  exact (((MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id).measurableSet_image).2
    hclosed.measurableSet

/-! ### The conditions on the ring map -/

/-- The closest point of the closed disc. -/
def ret (z : ℂ) : Ball :=
  ⟨z / (max 1 ‖z‖ : ℝ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _⟩

theorem continuous_ret : Continuous ret := by
  refine Continuous.subtype_mk (continuous_id.div ?_ fun z => ?_) _
  · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  · exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem ret_of_mem {z : ℂ} (h : ‖z‖ ≤ 1) : (ret z : ℂ) = z := by
  show z / (max 1 ‖z‖ : ℝ) = z
  rw [max_eq_left h]
  simp

def dense : Set Dom := Classical.choose (exists_countable_dense Dom)

theorem dense_countable : dense.Countable := (Classical.choose_spec (exists_countable_dense Dom)).1

theorem dense_dense : Dense dense := (Classical.choose_spec (exists_countable_dense Dom)).2

/-- The code of a normalized map of the ring of modulus `s x` onto the region of the chart `f` without the curve
`c x`. -/
structure AnnGood (c : X → Curve) (s : X → ℝ) (x : X) (f : Maps) (κ : Code) : Prop where
  pos : 0 < s x
  apart : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ (c x).trace
  holo : DifferentiableOn ℂ (kfun κ (s x)) (ann (Real.exp (-s x)))
  inj : Function.Injective κ
  maps : ∀ p, ‖κ p‖ < 1 ∧ f (ret (κ p)) ∉ (c x).trace
  outer : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖κ p‖
  inner : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
    infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)
  base : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
    ‖κ p - 1‖ ≤ 1 / (m + 1)
  arc : ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
    1 / (m + 1) ≤ ‖κ p - 1‖

theorem of_dense {U : Set Dom} (hU : IsOpen U) {T : Set Dom} (hT : IsClosed T) (h : ∀ p ∈ dense, p ∈ U → p ∈ T)
    {p : Dom} (hp : p ∈ U) : p ∈ T :=
  closure_minimal (fun q hq => h q hq.2 hq.1) hT (dense_dense.open_subset_closure_inter hU hp)

theorem trace_compact (d : Curve) : IsCompact d.trace ∧ d.trace.Nonempty := by
  constructor
  · have : d.trace = range d.rep := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [this]
    exact isCompact_range d.rep.continuous
  · exact ⟨d.run 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The set of disc points which the chart sends to the third curve. -/
def K (c : X → Curve) (x : X) (f : Maps) : Set ℂ := {z | z ∈ closedBall (0 : ℂ) 1 ∧ f (clamp z) ∈ (c x).trace}

theorem K_eq (c : X → Curve) (x : X) (f : Maps) :
    K c x f = Subtype.val '' ((fun w : Ball => f w) ⁻¹' (c x).trace) := by
  have e : ∀ w : Ball, clamp (w : ℂ) = w := fun w => Subtype.ext (clamp_of_mem w.2)
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    have := e ⟨z, hz⟩
    simp only at this
    rwa [this] at h
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, by rw [e]; exact hw⟩

theorem isCompact_K (c : X → Curve) (x : X) (f : Maps) : IsCompact (K c x f) := by
  rw [K_eq]
  exact (((trace_compact (c x)).1.isClosed.preimage f.continuous).isCompact).image continuous_subtype_val

theorem ringGood {x : X} {f : Maps} {κ : Code} (h : AnnGood c s x f κ) :
    ∃ ρ < 1, (∀ p ∈ K c x f, ‖p‖ ≤ ρ) ∧ RingGood (K c x f) (Real.exp (-s x)) (kfun κ (s x)) := by
  have hs := h.pos
  set r := Real.exp (-s x) with hr
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hKb : ∃ ρ < 1, ∀ p ∈ K c x f, ‖p‖ ≤ ρ := by
    rcases (K c x f).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    obtain ⟨m, hm, hmax⟩ := (isCompact_K c x f).exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖m‖, lt_of_le_of_ne (mem_closedBall_zero_iff.1 hm.1) fun h1 => ?_, fun p hp => hmax hp⟩
    refine h.apart (clamp m) ?_ hm.2
    rw [clamp_of_mem hm.1]
    exact h1
  obtain ⟨ρ, hρ, hKρ⟩ := hKb
  refine ⟨ρ, hρ, hKρ, ?_⟩
  have hplace : ∀ z ∈ ann r, place (s x) z = (proj (-Real.log ‖z‖ / s x), Circle.exp z.arg) := fun _ _ => rfl
  have hu : ∀ z ∈ ann r, ((place (s x) z).1 : ℝ) = -Real.log ‖z‖ / s x := fun z hz =>
    proj_of_mem ((mem_ann_iff hs).1 hz).2
  -- near the outer edge the first coordinate is small
  have hsmall : ∀ t : ℝ, 0 < t → ∀ z ∈ ann r, Real.exp (-(s x * t)) < ‖z‖ → ((place (s x) z).1 : ℝ) < t := by
    intro t ht z hz h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have := (Real.lt_log_iff_exp_lt hz0).2 h1
    rw [hu z hz, div_lt_iff₀ hs, mul_comm t]
    linarith
  have hδ : ∀ t : ℝ, 0 < t → 0 < 1 - Real.exp (-(s x * t)) := fun t ht =>
    sub_pos.2 (Real.exp_lt_one_iff.2 (by have := mul_pos hs ht; linarith))
  have hcirc : ∀ z0 : ℂ, z0 ≠ 0 → ‖z0‖ = 1 →
      Tendsto (fun z => ((Circle.exp z.arg : Circle) : ℂ)) (𝓝 z0) (𝓝 z0) := by
    intro z0 h0 h1
    have hc : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) z0 :=
      continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm)
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))
    have hv : z0 / (‖z0‖ : ℂ) = z0 := by rw [h1]; simp
    have ht : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) (𝓝 z0) (𝓝 z0) := by
      have := hc.tendsto
      rwa [hv] at this
    exact ht.congr' ((eventually_ne_nhds h0).mono fun z hz => (circle_arg hz).symm)
  refine ⟨h.holo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw he
    have := h.inj he
    rw [← unplace_place hs hz, ← unplace_place hs hw, this]
  · intro z hz
    obtain ⟨h1, h2⟩ := h.maps (place (s x) z)
    refine ⟨mem_ball_zero_iff.2 h1, fun hK => h2 ?_⟩
    have e : ret (κ (place (s x) z)) = clamp (κ (place (s x) z)) := by
      apply Subtype.ext
      rw [ret_of_mem h1.le, clamp_of_mem (mem_closedBall_zero_iff.2 h1.le)]
    rw [e]
    exact hK.2
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.outer m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    refine ⟨_, hδ _ hn0, fun z hz h1 => ?_⟩
    rw [sub_sub_cancel] at h1
    have h2 := hsmall _ hn0 z hz h1
    have := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2)}) (T := {p | 1 - 1 / (m + 1) ≤ ‖κ p‖})
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)
      (isClosed_le continuous_const κ.continuous.norm) hn h2
    exact lt_of_lt_of_le (by linarith) this
  · intro ε hε
    have hKc : ∃ η > 0, ∀ w : Ball, infDist (f w) (c x).trace < η → ∃ p ∈ K c x f, ‖(w : ℂ) - p‖ < ε := by
      set C : Set Ball := {w | ∀ p ∈ K c x f, ε ≤ ‖(w : ℂ) - p‖} with hC
      have hCc : IsClosed C := by
        have : C = ⋂ p ∈ K c x f, {w : Ball | ε ≤ ‖(w : ℂ) - p‖} := by
          ext w
          simp [hC]
        rw [this]
        exact isClosed_biInter fun p _ =>
          isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hg : Continuous fun w : Ball => infDist (f w) (c x).trace := (continuous_infDist_pt _).comp f.continuous
      rcases C.eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun w _ => ?_⟩
        have : w ∉ C := by rw [he]; exact notMem_empty _
        simpa [hC] using this
      obtain ⟨m, hm, hmin⟩ := hCc.isCompact.exists_isMinOn hne hg.continuousOn
      have hpos : 0 < infDist (f m) (c x).trace := by
        refine ((trace_compact (c x)).1.isClosed.notMem_iff_infDist_pos (trace_compact (c x)).2).1 fun hmt => ?_
        have hmK : (m : ℂ) ∈ K c x f := by
          refine ⟨m.2, ?_⟩
          have e : clamp (m : ℂ) = m := Subtype.ext (clamp_of_mem m.2)
          rwa [e]
        have := hm _ hmK
        simp at this
        linarith
      refine ⟨_, hpos, fun w hw => ?_⟩
      have : w ∉ C := fun hwC => absurd hw (not_lt.2 (hmin hwC))
      simpa [hC] using this
    obtain ⟨η, hη, hKη⟩ := hKc
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    obtain ⟨n, hn⟩ := h.inner m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hn1 : (1 : ℝ) / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hd : 0 < Real.exp (-(s x * (1 - 1 / (n + 2)))) - r := by
      refine sub_pos.2 (Real.exp_lt_exp.2 ?_)
      have : s x * (1 - 1 / (n + 2)) < s x * 1 := mul_lt_mul_of_pos_left (by linarith) hs
      linarith
    refine ⟨_, hd, fun z hz h1 => ?_⟩
    rw [add_sub_cancel] at h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have h2 : 1 - 1 / (n + 2) < ((place (s x) z).1 : ℝ) := by
      have := (Real.log_lt_iff_lt_exp hz0).2 h1
      rw [hu z hz, lt_div_iff₀ hs, mul_comm]
      linarith
    have h3 := of_dense (U := {p : Dom | 1 - 1 / (n + 2) < (p.1 : ℝ)})
      (T := {p | infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)})
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
      (isClosed_le ((continuous_infDist_pt _).comp (f.continuous.comp (continuous_ret.comp κ.continuous)))
        continuous_const) hn h2
    have h4 := (h.maps (place (s x) z)).1
    obtain ⟨p, hp, hpd⟩ := hKη (ret (κ (place (s x) z))) (lt_of_le_of_lt h3 hm)
    rw [ret_of_mem h4.le] at hpd
    exact ⟨p, hp, hpd⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.base m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖(1 : ℂ)‖
      rw [norm_one]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ < 1 / (n + 2) := by
      have := Metric.tendsto_nhds.1 (hcirc 1 one_ne_zero norm_one) _ hn0
      simpa only [dist_eq_norm] using this
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h1.and h2), self_mem_nhdsWithin] with z hz hzA
    have h3 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2)})
      (T := {p | ‖κ p - 1‖ ≤ 1 / (m + 1)})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm continuous_const))
      (isClosed_le (κ.continuous.sub continuous_const).norm continuous_const)
      (fun p hp h => hn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt h3 hm
  · intro c0 hc0 hne ht
    have hc00 : c0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hc0]; exact one_ne_zero)
    have hd : 0 < ‖c0 - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd
    have hj2 : (1 : ℝ) / (j + 2) < ‖c0 - 1‖ :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj
    obtain ⟨m, n, hmn⟩ := h.arc j
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hm0 : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hne' : (𝓝[{z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}] c0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      set t := min (ε / 2) ((1 - r) / 2) with htt
      have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
      have ht1 : t ≤ ε / 2 := min_le_left _ _
      have ht2 : t ≤ (1 - r) / 2 := min_le_right _ _
      have hr0 : 0 < r := Real.exp_pos _
      have hn1 : ‖((1 - t : ℝ) : ℂ) * c0‖ = 1 - t := by
        rw [norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine ⟨((1 - t : ℝ) : ℂ) * c0, ⟨by rw [hn1]; linarith, by rw [hn1]; linarith⟩, ?_⟩
      have : c0 - ((1 - t : ℝ) : ℂ) * c0 = (t : ℂ) * c0 := by push_cast; ring
      rw [dist_eq_norm, this, norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      linarith
    have h1 : ∀ᶠ z in 𝓝 c0, Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖c0‖
      rw [hc0]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 c0, 1 / (j + 2) < ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ :=
      ((hcirc c0 hc00 hc0).sub_const 1).norm.eventually (lt_mem_nhds hj2)
    have h3 : ∀ᶠ z in 𝓝[ann r] c0, ‖kfun κ (s x) z - 1‖ < 1 / (m + 1) := by
      have := Metric.tendsto_nhds.1 ht _ hm0
      simpa only [dist_eq_norm] using this
    obtain ⟨z, ⟨hz, hzA⟩, hz3⟩ :=
      (((eventually_nhdsWithin_of_eventually_nhds (h1.and h2)).and self_mem_nhdsWithin).and h3).exists
    have h4 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖})
      (T := {p | 1 / (m + 1) ≤ ‖κ p - 1‖})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm))
      (isClosed_le continuous_const (κ.continuous.sub continuous_const).norm)
      (fun p hp h => hmn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    exact absurd hz3 (not_lt.2 h4)

theorem annGood_unique {x : X} {f : Maps} {κ κ' : Code} (h : AnnGood c s x f κ) (h' : AnnGood c s x f κ') :
    κ = κ' := by
  obtain ⟨ρ, hρ, hKρ, hr⟩ := ringGood h
  obtain ⟨-, -, -, hr'⟩ := ringGood h'
  have hs := h.pos
  have he := hr.unique (isCompact_K c x f).isClosed hρ hKρ (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by linarith)) hr'
  refine ContinuousMap.ext fun p => ?_
  obtain ⟨hm, hp⟩ := unplace_spec hs p
  have := he hm
  simpa only [kfun, hp] using this

/-! ### Measurability -/

theorem measurable_dist_trace {Y : Type*} [MeasurableSpace Y] {d : Y → Curve} (hd : Measurable d) {g : Y → Sph}
    (hg : Measurable g) : Measurable fun y => infDist (g y) (d y).trace := by
  set t : ℕ → unitInterval := denseSeq unitInterval with ht
  have he : ∀ y, infDist (g y) (d y).trace = ⨅ n, dist (g y) ((d y).run (t n)) := by
    intro y
    have hcont : Continuous fun u : unitInterval => (d y).run u := by
      have : (fun u : unitInterval => (d y).run u) = (d y).rep := funext fun u => by simp [Curve.run, u.2]
      rw [this]
      exact (d y).rep.continuous
    have hbdd : BddBelow (range fun n => dist (g y) ((d y).run (t n))) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
    refine le_antisymm (le_ciInf fun n => infDist_le_dist_of_mem ⟨_, (t n).2, rfl⟩) ?_
    refine (le_infDist (trace_compact (d y)).2).2 fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := hw
    have hcl : IsClosed {u : unitInterval | (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run u)} :=
      isClosed_le continuous_const (continuous_const.dist hcont)
    have key : ∀ v : unitInterval, (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run v) := by
      intro v
      exact (denseRange_denseSeq unitInterval).induction_on v hcl fun n => ciInf_le hbdd n
    exact key ⟨u, hu⟩
  simp only [he]
  exact Measurable.iInf fun n => hg.dist
    (measurable_run.comp (hd.prodMk (measurable_const (a := (t n : ℝ)))))

variable (a b c s) in
/-- The graph of the two maps. -/
def Graph : Set (X × Maps × Code) :=
  {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1 ∧ AnnGood c s q.1 q.2.1 q.2.2}

theorem measurableSet_graph (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hs : Measurable s) :
    MeasurableSet (Graph a b c s) := by
  have : CompleteSpace Sph := complete_of_compact
  have := maps_standard
  have hf : Measurable fun q : X × Maps × Code => q.2.1 := measurable_snd.fst
  have hκ : Measurable fun q : X × Maps × Code => q.2.2 := measurable_snd.snd
  have hdisk : MeasurableSet {q : X × Maps × Code | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} :=
    (measurable_fst.prodMk hf) (measurableSet_good ha hb)
  have hκp : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.2 p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hκ
  have hfw : Measurable fun q : Maps × Ball => q.1 q.2 := continuous_eval.measurable
  have hfr : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.1 (ret (q.2.2 p)) := fun p =>
    hfw.comp (hf.prodMk (continuous_ret.measurable.comp (hκp p)))
  have hcx : Measurable fun q : X × Maps × Code => c q.1 := hc.comp measurable_fst
  have hdist : ∀ p : Dom, Measurable fun q : X × Maps × Code =>
      infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace := fun p => measurable_dist_trace hcx (hfr p)
  have hsx : Measurable fun q : X × Maps × Code => s q.1 := hs.comp measurable_fst
  have hapart : MeasurableSet {q : X × Maps × Code |
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} := by
    set S : Set Ball := {z | ‖(z : ℂ)‖ = 1} with hS
    have : CompactSpace S := isCompact_iff_compactSpace.1
      (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact
    have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := S)
      (g := fun q z => infDist (q.2.1 (z : Ball)) (c q.1).trace)
      (fun q => (continuous_infDist_pt _).comp (q.2.1.continuous.comp continuous_subtype_val))
      (fun z => measurable_dist_trace hcx
        ((ContinuousEvalConst.continuous_eval_const (z : Ball)).measurable.comp hf))
      (fun _ _ => infDist_nonneg)
    refine (congrArg MeasurableSet ?_).mp hz.compl
    ext q
    have hm : ∀ z : Ball, infDist (q.2.1 z) (c q.1).trace = 0 ↔ q.2.1 z ∈ (c q.1).trace := fun z =>
      ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
    simp only [mem_compl_iff, mem_setOf_eq, not_exists, hm]
    exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z z.2⟩
  have hholo : MeasurableSet {q : X × Maps × Code |
      0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} :=
    (hsx.prodMk hκ) measurableSet_holo
  have hcompact : ∀ n : ℕ, IsCompact {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} := by
    intro n
    have h1 : IsCompact (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3)) : Set (Ioo (0 : ℝ) 1)) := by
      refine Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun u hu => ?_
      have h0 : (0 : ℝ) < 1 / (n + 3) := by positivity
      rw [Subtype.range_coe]
      exact ⟨h0.trans_le hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩
    have : {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}
        = (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3))) ×ˢ univ := by
      ext p
      simp
    rw [this]
    exact h1.prod isCompact_univ
  have hcover : ∀ p : Dom, ∀ᶠ n : ℕ in atTop, (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
    intro p
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      refine ((tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
      push_cast
      ring_nf
    filter_upwards [h.eventually (gt_mem_nhds p.1.2.1),
      h.eventually (gt_mem_nhds (sub_pos.2 p.1.2.2))] with n h1 h2
    exact ⟨h1.le, by linarith⟩
  have hinj : MeasurableSet {q : X × Maps × Code | Function.Injective q.2.2} := by
    have hpair : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ pp : Dom × Dom,
        ((pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2) ∧
        q.2.2 pp.1 = q.2.2 pp.2} := by
      intro n
      set P : Set (Dom × Dom) := {pp | (pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2} with hP
      have : CompactSpace P := by
        refine isCompact_iff_compactSpace.1 ?_
        have : P = ({p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} ×ˢ
            {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}) ∩ {pp | 1 / (n + 1) ≤ dist pp.1 pp.2} := by
          ext pp
          simp [hP, and_assoc]
        rw [this]
        exact ((hcompact n).prod (hcompact n)).inter_right (isClosed_le continuous_const continuous_dist)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q pp => dist (q.2.2 (pp : Dom × Dom).1) (q.2.2 (pp : Dom × Dom).2))
        (fun q => (q.2.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (q.2.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun pp => (hκp _).dist (hκp _)) (fun _ _ => dist_nonneg)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      simp only [mem_setOf_eq, dist_eq_zero]
      exact ⟨fun ⟨pp, h⟩ => ⟨pp.1, pp.2, h⟩, fun ⟨pp, h1, h2⟩ => ⟨⟨pp, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hpair).compl
    ext q
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists, not_and]
    constructor
    · intro h p p' he
      by_contra hne
      have hd : 0 < dist p p' := dist_pos.2 hne
      have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ dist p p' :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)).mono fun _ h => h.le
      obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and ((hcover p).and (hcover p'))).exists
      exact h n (p, p') ⟨hn2, hn3, hn1⟩ he
    · intro h n pp hpp he
      have := h he
      rw [this, dist_self] at hpp
      exact absurd hpp.2.2 (not_le.2 (by positivity))
  have hmaps : MeasurableSet {q : X × Maps × Code |
      ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} := by
    have hbad : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ p : Dom,
        (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
        max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0} := by
      intro n
      set P : Set Dom := {p | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} with hP
      have : CompactSpace P := isCompact_iff_compactSpace.1 (hcompact n)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q p => max 0 (min (1 - ‖q.2.2 (p : Dom)‖)
          (infDist (q.2.1 (ret (q.2.2 (p : Dom)))) (c q.1).trace)))
        (fun q => continuous_const.max ((continuous_const.sub
          (q.2.2.continuous.comp continuous_subtype_val).norm).min ((continuous_infDist_pt _).comp
          (q.2.1.continuous.comp (continuous_ret.comp (q.2.2.continuous.comp continuous_subtype_val))))))
        (fun p => measurable_const.max ((measurable_const.sub (hκp _).norm).min (hdist _)))
        (fun _ _ => le_max_left _ _)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      exact ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, h1, h2⟩ => ⟨⟨p, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hbad).compl
    ext q
    have key : ∀ p : Dom, max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0 ↔
        ¬(‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace) := by
      intro p
      have hm : infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace = 0 ↔ q.2.1 (ret (q.2.2 p)) ∈ (c q.1).trace :=
        ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
      rw [max_eq_left_iff, min_le_iff, sub_nonpos, not_and_or, not_lt, not_not, ← hm]
      exact or_congr Iff.rfl ⟨fun h => le_antisymm h infDist_nonneg, fun h => h.le⟩
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists]
    constructor
    · intro h p
      obtain ⟨n, hn⟩ := (hcover p).exists
      by_contra hb
      exact h n p ⟨hn, (key p).2 hb⟩
    · intro h n p hm
      exact (key p).1 hm.2 (h p)
  have hD : ∀ {P : Dom → Set (X × Maps × Code)}, (∀ p, MeasurableSet (P p)) →
      MeasurableSet {q | ∀ p ∈ dense, q ∈ P p} := by
    intro P hP
    have : {q | ∀ p ∈ dense, q ∈ P p} = ⋂ p ∈ dense, P p := by
      ext q
      simp
    rw [this]
    exact MeasurableSet.biInter dense_countable fun p _ => hP p
  have himp : ∀ (A : Prop) (P : X × Maps × Code → Prop), MeasurableSet {q | P q} →
      MeasurableSet {q | A → P q} := by
    intro A P hP
    by_cases h : A
    · simpa [h] using hP
    · simp [h]
  have houter : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖})
        (fun p => himp _ _ (measurableSet_le measurable_const (hκp p).norm)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hinner : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)})
        (fun p => himp _ _ (measurableSet_le (hdist p) measurable_const)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hbase : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)})
        (fun p => himp _ _ (himp _ _ (measurableSet_le ((hκp p).sub measurable_const).norm measurable_const))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have harc : MeasurableSet {q : X × Maps × Code |
      ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun j : ℕ => MeasurableSet.iUnion fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖})
        (fun p => himp _ _ (himp _ _ (measurableSet_le measurable_const ((hκp p).sub measurable_const).norm))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have e : Graph a b c s =
      {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} ∩
      {q | ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} ∩
      {q | 0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} ∩
      {q | Function.Injective q.2.2} ∩
      {q | ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
        infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
        ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} ∩
      {q | ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
        1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    ext q
    simp only [Graph, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3.apart⟩, ⟨h3.pos, h3.holo⟩⟩, h3.inj⟩, h3.maps⟩, h3.outer⟩, h3.inner⟩, h3.base⟩,
        h3.arc⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
      exact ⟨h1, h2, ⟨h4, h3, h5, h6, h7, h8, h9, h10, h11⟩⟩
  rw [e]
  exact ((((((((hdisk.inter hapart).inter hholo).inter hinj).inter hmaps).inter houter).inter hinner).inter
    hbase).inter harc)

/-- The right edge of the ring map depends measurably on the curves and the modulus. -/
theorem exists_edge_code [StandardBorelSpace X] (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hs : Measurable s) : ∃ θ : X × ℝ → ℝ, Measurable θ ∧ ∀ x (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s →
      ∀ y, θ (x, y) = N79_1Edge.edgeApprox (sfun κ (s x)) (s x) y := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  have hprod := hemb.prodMap (MeasurableEmbedding.id : MeasurableEmbedding (id : ℝ → ℝ))
  have hE : Measurable fun q : Graph a b c s × ℝ =>
      N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2 := by
    have hsx : Measurable fun q : Graph a b c s × ℝ => s q.1.1.1 :=
      hs.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
    have hκ : Measurable fun q : Graph a b c s × ℝ => q.1.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hF : ∀ w : Graph a b c s × ℝ → ℂ, Measurable w →
        Measurable fun q => sfun q.1.1.2.2 (s q.1.1.1) (w q) := by
      intro w hw
      have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
      have hproj : Measurable proj := by
        classical
        have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
          (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
          measurable_id measurable_const measurableSet_Ioo
        unfold proj
        convert h
      exact hev.comp (hκ.prodMk ((hproj.comp (measurable_const.sub ((Complex.measurable_re.comp hw).div hsx))).prodMk
        (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp hw))))
    have hbase : ∀ m : ℕ, Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) m : ℂ) := fun m =>
      Complex.measurable_ofReal.comp (hsx.mul_const _)
    have hL : ∀ (m : ℕ) (w : Graph a b c s × ℝ → ℂ), Measurable w →
        Measurable fun q => N79_1Edge.Lsum (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) (w q) m := by
      intro m w hw
      unfold N79_1Edge.Lsum
      refine (Complex.measurable_log.comp (hF _ (hbase m))).add (Finset.measurable_sum _ fun j _ => ?_)
      exact Complex.measurable_log.comp
        ((hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))).div
          (hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))))
    unfold N79_1Edge.edgeApprox
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    have hw : Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) n : ℂ) + q.2 * Complex.I :=
      (hbase n).add ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)
    exact (Complex.measurable_im.comp
      (StronglyMeasurable.limUnder fun m => (hL m _ hw).stronglyMeasurable).measurable).stronglyMeasurable
  refine ⟨Function.extend (Prod.map (fun q : Graph a b c s => q.1.1) id)
    (fun q => N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2) (fun _ => 0),
    hprod.measurable_extend hE measurable_const, fun x f κ h y => ?_⟩
  exact hprod.injective.extend_apply _ _ (⟨(x, f, κ), h⟩, y)

end

end IGBlueprint.Piece.GARing

end GA_Ring

section GA_Marked
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GAMarked

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Piece.GACross
  IGBlueprint.Piece.GADisk IGBlueprint.Lib.N79_1Ring IGBlueprint.Piece.GARing IGBlueprint.Lib.N79_1Edge
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- Rational polynomials approximate any polynomial on the closed unit disc. -/
theorem exists_poly_sum (n : ℕ) : ∀ (u : ℕ → ℂ) (ε : ℝ), 0 < ε → ∃ l : List (ℚ × ℚ),
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ Finset.range n, z ^ k * u k - poly l z‖ ≤ ε := by
  induction n with
  | zero => exact fun u ε hε => ⟨[], fun z _ => by simpa [poly] using hε.le⟩
  | succ n ih =>
    intro u ε hε
    obtain ⟨l, hl⟩ := ih (fun k => u (k + 1)) (ε / 2) (half_pos hε)
    obtain ⟨q1, h1a, h1b⟩ := exists_rat_btwn (show (u 0).re - ε / 4 < (u 0).re + ε / 4 by linarith)
    obtain ⟨q2, h2a, h2b⟩ := exists_rat_btwn (show (u 0).im - ε / 4 < (u 0).im + ε / 4 by linarith)
    refine ⟨(q1, q2) :: l, fun z hz => ?_⟩
    set c : ℂ := ((q1 : ℝ) : ℂ) + ((q2 : ℝ) : ℂ) * Complex.I with hc
    have h0 : ‖u 0 - c‖ ≤ ε / 2 := by
      have h1 : |(u 0 - c).re| ≤ ε / 4 := by
        have : (u 0 - c).re = (u 0).re - q1 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      have h2 : |(u 0 - c).im| ≤ ε / 4 := by
        have : (u 0 - c).im = (u 0).im - q2 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have hs : ∑ k ∈ Finset.range (n + 1), z ^ k * u k - poly ((q1, q2) :: l) z
        = (u 0 - c) + z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z) := by
      rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum]
      have : ∑ k ∈ Finset.range n, z ^ (k + 1) * u (k + 1)
          = ∑ k ∈ Finset.range n, z * (z ^ k * u (k + 1)) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [this, poly, pow_zero, one_mul, hc]
      ring
    rw [hs]
    refine (norm_add_le _ _).trans ?_
    have : ‖z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z)‖ ≤ ε / 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hl z hz)
    linarith

/-- A function holomorphic in the unit disc is a limit of rational polynomials on each smaller closed disc. -/
theorem exists_poly_approx {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {C : Set ℂ} (hC : IsCompact C)
    (hCb : C ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) : ∃ l : List (ℚ × ℚ), ∀ z ∈ C, ‖g z - poly l z‖ ≤ ε := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], by simp⟩
  obtain ⟨z1, hz1, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  have h1 : ‖z1‖ < 1 := mem_ball_zero_iff.1 (hCb hz1)
  set ρ : NNReal := ⟨(‖z1‖ + 1) / 2, by positivity⟩ with hρ
  set ρ' : NNReal := ⟨(‖z1‖ + 3) / 4, by positivity⟩ with hρ'
  have hρv : (ρ : ℝ) = (‖z1‖ + 1) / 2 := rfl
  have hρv' : (ρ' : ℝ) = (‖z1‖ + 3) / 4 := rfl
  have hlt : ρ < ρ' := by
    rw [← NNReal.coe_lt_coe, hρv, hρv']
    linarith
  have hρ0 : 0 < ρ' := by
    rw [← NNReal.coe_pos, hρv']
    positivity
  have hd : DifferentiableOn ℂ g (closedBall 0 ρ') :=
    hg.mono fun z hz => by
      rw [mem_closedBall_zero_iff, hρv'] at hz
      rw [mem_ball_zero_iff]
      linarith
  have hp := hd.hasFPowerSeriesOnBall hρ0
  set p := cauchyPowerSeries g 0 ρ' with hpd
  have hu := hp.tendstoUniformlyOn (r' := ρ) (ENNReal.coe_lt_coe.2 hlt)
  have hev := Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨l, hl⟩ := exists_poly_sum n p.coeff (ε / 2) (half_pos hε)
  refine ⟨l, fun z hz => ?_⟩
  have hzn : ‖z‖ ≤ ‖z1‖ := hmax hz
  have hzb : z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, hρv]
    linarith
  have h2 := hn z hzb
  rw [zero_add, dist_eq_norm] at h2
  have h3 : p.partialSum n z = ∑ k ∈ Finset.range n, z ^ k * p.coeff k := by
    unfold FormalMultilinearSeries.partialSum
    exact Finset.sum_congr rfl fun k _ => by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  rw [h3] at h2
  have h4 := hl z (hzn.trans h1.le)
  have := norm_sub_le_norm_sub_add_norm_sub (g z) (∑ k ∈ Finset.range n, z ^ k * p.coeff k) (poly l z)
  linarith

/-- A continuous bijection of the ring onto the disc without a compact set, holomorphic and tending to 1 at 1,
sends the outer edge to the circle and the inner edge to the compact set. -/
theorem edges {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKb : K ⊆ ball 0 1) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ann r)) (hi : InjOn k (ann r))
    (him : k '' ann r = ball 0 1 \ K) (hbase : Tendsto k (𝓝[ann r] 1) (𝓝 1)) :
    (∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε := by
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hm1 : ‖m‖ < 1 := mem_ball_zero_iff.1 (hKb hm)
  set g := Function.invFunOn k (ann r) with hg
  have hgc : ContinuousOn g (ball 0 1 \ K) :=
    him ▸ (differentiableOn_invFunOn (isOpen_ann r) hk hi).continuousOn
  have hgk : ∀ z ∈ ann r, g (k z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hcomp : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ ball 0 1 \ K → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ z ∈ ann r, k z ∈ Q → z ∈ mid r δ := by
    intro Q hQ hQs δ₀ hδ₀
    have hc : IsCompact (g '' Q) := hQ.image_of_continuousOn (hgc.mono hQs)
    have hsub : g '' Q ⊆ ann r := by
      rintro _ ⟨w, hw, rfl⟩
      have : w ∈ k '' ann r := him ▸ hQs hw
      exact Function.invFunOn_mem this
    obtain ⟨δ, hδ, hle, h⟩ := subset_mid hr hc hsub hδ₀
    exact ⟨δ, hδ, hle, fun z hz hzQ => h ⟨k z, hzQ, hgk z hz⟩⟩
  have hsplit : ∀ η : ℝ, ‖m‖ < η → η < 1 → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ z ∈ ann r, 1 - δ < ‖z‖ → η < ‖k z‖) ∧ ∀ z ∈ ann r, ‖z‖ < r + δ → ‖k z‖ < η := by
    intro η hmη hη δ₀ hδ₀
    have hη0 : 0 < η := lt_of_le_of_lt (norm_nonneg _) hmη
    have hS : IsCompact (sphere (0 : ℂ) η) := isCompact_sphere _ _
    have hSs : sphere (0 : ℂ) η ⊆ ball 0 1 \ K := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨mem_ball_zero_iff.2 (hw ▸ hη), fun hwK => ?_⟩
      have h1 : ‖w‖ ≤ ‖m‖ := hmax hwK
      linarith
    obtain ⟨δ, hδ, hle, hmid⟩ := hcomp _ hS hSs (min δ₀ ((1 - r) / 3))
      (lt_min hδ₀ (by linarith))
    have hδr : δ ≤ (1 - r) / 3 := hle.trans (min_le_right _ _)
    refine ⟨δ, hδ, hle.trans (min_le_left _ _), ?_⟩
    set Co : Set ℂ := {z | 1 - δ < ‖z‖ ∧ ‖z‖ < 1} with hCo
    set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + δ} with hCi
    have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
    have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
    have hsplit' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ ann r → (∀ z ∈ S, z ∉ mid r δ) →
        (∀ z ∈ S, ‖k z‖ < η) ∨ ∀ z ∈ S, η < ‖k z‖ := by
      intro S hS hSA hSm
      have hc : IsPreconnected (k '' S) := hS.image k (hk.continuousOn.mono hSA)
      have hd : Disjoint {w : ℂ | ‖w‖ < η} {w : ℂ | η < ‖w‖} :=
        disjoint_left.2 fun w (h1 : ‖w‖ < η) (h2 : η < ‖w‖) => lt_irrefl _ (h1.trans h2)
      have hcov : k '' S ⊆ {w : ℂ | ‖w‖ < η} ∪ {w : ℂ | η < ‖w‖} := by
        rintro _ ⟨z, hz, rfl⟩
        rcases lt_trichotomy ‖k z‖ η with h | h | h
        · exact Or.inl h
        · exact absurd (hmid z (hSA hz) (mem_sphere_zero_iff_norm.2 h)) (hSm z hz)
        · exact Or.inr h
      rcases hc.subset_or_subset (isOpen_lt continuous_norm continuous_const)
        (isOpen_lt continuous_const continuous_norm) hd hcov with h | h
      · exact Or.inl fun z hz => h ⟨z, hz, rfl⟩
      · exact Or.inr fun z hz => h ⟨z, hz, rfl⟩
    have hout : ∀ z ∈ Co, η < ‖k z‖ := by
      rcases hsplit' Co (isPreconnected_ring (by linarith)) hCoA
        (fun z hz hzm => absurd hz.1 (not_lt.2 hzm.2)) with h | h
      · exfalso
        have := neBot_one hr
        have h1 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
          hbase.norm.eventually (lt_mem_nhds (by rw [norm_one]; exact hη))
        have h2 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - δ < ‖z‖ :=
          eventually_nhdsWithin_of_eventually_nhds
            (continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1 : ℂ)‖ by rw [norm_one]; linarith)))
        obtain ⟨z, ⟨hz1, hz2⟩, hzA⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        exact absurd hz1 (not_lt.2 (h z ⟨hz2, hzA.2⟩).le)
      · exact h
    have hin : ∀ z ∈ Ci, ‖k z‖ < η := by
      rcases hsplit' Ci (isPreconnected_ring hr0.le) hCiA
        (fun z hz hzm => absurd hz.2 (not_lt.2 hzm.1)) with h | h
      · exact h
      exfalso
      have hc : IsCompact (k '' mid r δ) :=
        (isCompact_mid r δ hδ).image_of_continuousOn (hk.continuousOn.mono (mid_subset hδ))
      have hsub : ball (0 : ℂ) η \ K ⊆ k '' mid r δ := by
        rintro w ⟨hw, hwK⟩
        rw [mem_ball_zero_iff] at hw
        have : w ∈ k '' ann r := him ▸ ⟨mem_ball_zero_iff.2 (hw.trans hη), hwK⟩
        obtain ⟨z, hz, rfl⟩ := this
        refine ⟨z, ?_, rfl⟩
        by_contra hzm
        have h1 : ¬1 - δ < ‖z‖ := fun h1 => absurd (hout z ⟨h1, hz.2⟩) (not_lt.2 hw.le)
        have h2 : ¬‖z‖ < r + δ := fun h2 => absurd (h z ⟨hz.1, h2⟩) (not_lt.2 hw.le)
        exact hzm ⟨not_lt.1 h2, not_lt.1 h1⟩
      obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hpη : ‖p‖ < η := lt_of_le_of_lt (hmax hp) hmη
      have hcl : p ∈ closure (ball (0 : ℂ) η \ K) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        set t := min (ε / 2) ((η - ‖p‖) / 2) with ht
        have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
        have ht1 : t ≤ ε / 2 := min_le_left _ _
        have ht2 : t ≤ (η - ‖p‖) / 2 := min_le_right _ _
        have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        refine ⟨p + t, ⟨?_, fun hpK => ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          have := norm_add_le p (t : ℂ)
          rw [htn] at this
          linarith
        · have : (p + (t : ℂ)).re ≤ p.re := hpmax hpK
          rw [Complex.add_re, Complex.ofReal_re] at this
          linarith
        · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, htn]
          linarith
      have := closure_minimal hsub hc.isClosed hcl
      obtain ⟨z, hz, rfl⟩ := this
      have : k z ∈ ball 0 1 \ K := him ▸ mem_image_of_mem k (mid_subset hδ hz)
      exact this.2 hp
    exact ⟨fun z hz h => hout z ⟨h, hz.2⟩, fun z hz h => hin z ⟨hz.1, h⟩⟩
  constructor
  · intro ε hε
    set η := max (1 - ε) ((‖m‖ + 1) / 2) with hη
    have h1 : ‖m‖ < η := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : η < 1 := max_lt (by linarith) (by linarith)
    obtain ⟨δ, hδ, -, ho, -⟩ := hsplit η h1 h2 1 one_pos
    exact ⟨δ, hδ, fun z hz h => lt_of_le_of_lt (le_max_left _ _) (ho z hz h)⟩
  · intro ε hε
    set η := (‖m‖ + 1) / 2 with hη
    have h1 : ‖m‖ < η := by rw [hη]; linarith
    have h2 : η < 1 := by rw [hη]; linarith
    set Q : Set ℂ := closedBall 0 η ∩ {w | ∀ p ∈ K, ε ≤ ‖w - p‖} with hQ
    have hQc : IsCompact Q := by
      refine (isCompact_closedBall _ _).inter_right ?_
      have : {w : ℂ | ∀ p ∈ K, ε ≤ ‖w - p‖} = ⋂ p ∈ K, {w : ℂ | ε ≤ ‖w - p‖} := by
        ext w
        simp
      rw [this]
      exact isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hQs : Q ⊆ ball 0 1 \ K := by
      rintro w ⟨hw, hwf⟩
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hw h2), fun hwK => ?_⟩
      have := hwf w hwK
      rw [sub_self, norm_zero] at this
      linarith
    obtain ⟨d, hd, -, hmid⟩ := hcomp Q hQc hQs 1 one_pos
    obtain ⟨δ, hδ, hle, -, hin⟩ := hsplit η h1 h2 d hd
    refine ⟨δ, hδ, fun z hz h => ?_⟩
    by_contra hcon
    have hQz : k z ∈ Q := by
      refine ⟨mem_closedBall_zero_iff.2 (hin z hz h).le, fun p hp => ?_⟩
      exact not_lt.1 fun h' => hcon ⟨p, hp, h'⟩
    exact absurd h (not_lt.2 ((add_le_add_right hle r).trans (hmid z hz hQz).1))

theorem edge_congr {F G : ℂ → ℂ} {s : ℝ} (h : EqOn F G (strip s)) (y : ℝ) : edge F s y = edge G s y := by
  have : lift F s = lift G s := by
    unfold lift
    congr 1
    funext ζ
    have : (∀ w ∈ strip s, Complex.exp (ζ w) = F w) = ∀ w ∈ strip s, Complex.exp (ζ w) = G w :=
      propext (forall₂_congr fun w hw => by rw [h hw])
    rw [this]
  unfold edge
  rw [this]

/-- The data of a marked cut give a point of the graph, and the right edge is read from its code. -/
theorem exists_code {X : Type*} (a b c : X → Curve) (s : X → ℝ) (x : X) (D m : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) (hs : 0 < s x)
    (h0 : ((connectedComponentIn (c x).traceᶜ pole)ᶜ).Nonempty)
    (hfill : (connectedComponentIn (c x).traceᶜ pole)ᶜ ⊆ region a b x)
    (hfc : IsCompact (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hm : Extended m (pt '' ann (Real.exp (-s x))) (region a b x \ (connectedComponentIn (c x).traceᶜ pole)ᶜ))
    (hbase : Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
      (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1))
    (hfits : ∀ y ∈ Ioo 0 (2 * π), ∃ a' ∈ Ioo 0 (2 * π),
      Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
        (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 (cis a'))) :
    ∃ (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s ∧ (∀ w : Ball, f w = D (pt (w : ℂ))) ∧
      (∀ z ∈ ann (Real.exp (-s x)), m (pt z) = f (clamp (kfun κ (s x) z))) ∧
      UniformContinuousOn (kfun κ (s x)) (ann (Real.exp (-s x))) := by
  set r := Real.exp (-s x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set U := connectedComponentIn (c x).traceᶜ pole with hU
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  have hstub : (c x).trace ⊆ Uᶜ := fun q hq hqU => (connectedComponentIn_subset _ _ hqU) hq
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  obtain ⟨⟨-, -, hmbij, -, hmd⟩, hmcl⟩ := hm
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  -- the ring map in disc coordinates
  set gi := Function.invFunOn g (ball (0 : ℂ) 1) with hgid
  have hgid' : DifferentiableOn ℂ gi R := hgim ▸ differentiableOn_invFunOn isOpen_ball hgd hgi
  have hgi1 : ∀ w ∈ R, gi w ∈ ball (0 : ℂ) 1 ∧ g (gi w) = w := fun w hw => by
    rw [← hgim] at hw
    exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  set mm : ℂ → ℂ := fun z => value (m (pt z)) with hmm
  set k : ℂ → ℂ := fun z => localCoord (InverseOn D disc) (value (m (pt z))) with hk
  have hmemA : ∀ z ∈ ann r, pt z ∈ pt '' ann r := fun z hz => mem_image_of_mem pt hz
  have hmR : ∀ z ∈ ann r, m (pt z) ∈ region a b x \ Uᶜ := fun z hz => hmbij.mapsTo (hmemA z hz)
  have hptm : ∀ z ∈ ann r, pt (mm z) = m (pt z) := fun z hz => hfinite _ (hmR z hz).1
  have hmmR : ∀ z ∈ ann r, mm z ∈ R := fun z hz => by
    show pt (mm z) ∈ region a b x
    rw [hptm z hz]
    exact (hmR z hz).1
  have hkg : ∀ z ∈ ann r, k z = gi (mm z) := by
    intro z hz
    obtain ⟨hw1, hw2⟩ := hgi1 _ (hmmR z hz)
    have hex : ∃ q, q ∈ disc ∧ D q = m (pt z) :=
      ⟨pt (gi (mm z)), hmemD _ hw1, by rw [← hptg _ hw1, hw2, hptm z hz]⟩
    have hsp : InverseOn D disc (m (pt z)) ∈ disc ∧ D (InverseOn D disc (m (pt z))) = m (pt z) :=
      Classical.epsilon_spec hex
    have he : InverseOn D disc (m (pt z)) = pt (gi (mm z)) :=
      hbij.injOn hsp.1 (hmemD _ hw1) (by rw [hsp.2, ← hptg _ hw1, hw2, hptm z hz])
    show value (InverseOn D disc (pt (mm z))) = gi (mm z)
    rw [hptm z hz, he]
    rfl
  have hkb : ∀ z ∈ ann r, k z ∈ ball (0 : ℂ) 1 := fun z hz => hkg z hz ▸ (hgi1 _ (hmmR z hz)).1
  have hDk : ∀ z ∈ ann r, D (pt (k z)) = m (pt z) := fun z hz => by
    rw [← hptg _ (hkb z hz), hkg z hz, (hgi1 _ (hmmR z hz)).2, hptm z hz]
  have hmmd : DifferentiableOn ℂ mm (ann r) := fun z hz =>
    (hmd z (hmemA z hz) fun h => hpr (h ▸ (hmR z hz).1)).differentiableWithinAt
  have hkd : DifferentiableOn ℂ k (ann r) := (hgid'.comp hmmd hmmR).congr hkg
  have hki : InjOn k (ann r) := by
    intro z hz w hw h
    have : m (pt z) = m (pt w) := by rw [← hDk z hz, ← hDk w hw, h]
    exact OnePoint.coe_injective (hmbij.injOn (hmemA z hz) (hmemA w hw) this)
  set K : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ D (pt z) ∈ Uᶜ} with hKd
  have hKc : IsCompact K := by
    have h1 : IsCompact (pt ⁻¹' Uᶜ) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun q hq => ?_
      exact ⟨value q, hfinite _ (hfill hq)⟩
    have h2 : K = gi '' (pt ⁻¹' Uᶜ) := by
      ext z
      constructor
      · rintro ⟨hz, hzU⟩
        refine ⟨g z, ?_, hgi.leftInvOn_invFunOn hz⟩
        show pt (g z) ∈ Uᶜ
        rwa [hptg z hz]
      · rintro ⟨w, hw, rfl⟩
        have hwR : w ∈ R := hfill hw
        obtain ⟨h3, h4⟩ := hgi1 w hwR
        refine ⟨h3, ?_⟩
        rw [← hptg _ h3, h4]
        exact hw
    rw [h2]
    exact h1.image_of_continuousOn (hgid'.continuousOn.mono fun w hw => hfill hw)
  have hKne : K.Nonempty := by
    obtain ⟨q, hq⟩ := h0
    obtain ⟨y, hy, hyq⟩ := hbij.surjOn (hfill hq)
    rw [hDisc] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, hz, by rw [hyq]; exact hq⟩
  have hKb : K ⊆ ball 0 1 := fun z hz => hz.1
  have hkim : k '' ann r = ball 0 1 \ K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hkb z hz, fun h => (hmR z hz).2 ?_⟩
      rw [← hDk z hz]
      exact h.2
    · rintro ⟨hw, hwK⟩
      have : D (pt w) ∈ region a b x \ Uᶜ := ⟨hDR w hw, fun h => hwK ⟨hw, h⟩⟩
      obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hmbij.surjOn this
      refine ⟨z, hz, ?_⟩
      have h1 : D (pt (k z)) = D (pt w) := by rw [hDk z hz, hq]
      exact OnePoint.coe_injective (hbij.injOn (hmemD _ (hkb z hz)) (hmemD w hw) h1)
  -- approach to a point of the outer circle
  have hlim : ∀ (y : ℝ) (v : ℂ),
      Tendsto (fun w : ℂ => k (Complex.exp (w - s x))) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) →
      Tendsto k (𝓝[ann r] (Complex.exp (y * Complex.I))) (𝓝 v) := by
    intro y v h
    set e := Complex.exp (y * Complex.I) with he
    have he0 : e ≠ 0 := Complex.exp_ne_zero _
    have hen : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
    set φ : ℂ → ℂ := fun z => (s x : ℂ) + y * Complex.I + Complex.log (z / e) with hφ
    have hφc : Tendsto φ (𝓝 e) (𝓝 ((s x : ℂ) + y * Complex.I)) := by
      have h1 : ContinuousAt (fun z : ℂ => Complex.log (z / e)) e :=
        (continuousAt_id.div_const e).clog (by rw [id, div_self he0]; exact Complex.one_mem_slitPlane)
      have := (h1.tendsto).const_add ((s x : ℂ) + y * Complex.I)
      rwa [div_self he0, Complex.log_one, add_zero] at this
    have hexp : ∀ z : ℂ, z ≠ 0 → Complex.exp (φ z - s x) = z := by
      intro z hz
      have : φ z - s x = y * Complex.I + Complex.log (z / e) := by rw [hφ]; ring
      rw [this, Complex.exp_add, Complex.exp_log (div_ne_zero hz he0), ← he, mul_div_cancel₀ _ he0]
    have hz0 : ∀ z ∈ ann r, z ≠ 0 := fun z hz => ne_zero_of_mem_ann hs hz
    have hφm : ∀ z ∈ ann r, φ z ∈ strip (s x) := by
      intro z hz
      have h1 : (φ z).re = s x + Real.log ‖z‖ := by
        have : ‖z / e‖ = ‖z‖ := by rw [norm_div, hen, div_one]
        simp [hφ, Complex.log_re, hen]
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 (hz0 z hz)
      have h2 : -s x < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hzn).2 hz.1
      have h3 : Real.log ‖z‖ < 0 := (Real.log_neg_iff hzn).2 hz.2
      show _ ∈ Ioo 0 (s x)
      rw [h1]
      exact ⟨by linarith, by linarith⟩
    have ht : Tendsto φ (𝓝[ann r] e) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) :=
      tendsto_nhdsWithin_iff.2 ⟨hφc.mono_left nhdsWithin_le_nhds, mem_of_superset self_mem_nhdsWithin hφm⟩
    refine (h.comp ht).congr' (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
    show k (Complex.exp (φ z - s x)) = k z
    rw [hexp z (hz0 z hz)]
  have hk1 : Tendsto k (𝓝[ann r] 1) (𝓝 1) := by
    have h := hlim 0 1 (by simpa using hbase)
    simpa using h
  obtain ⟨hout, hin⟩ := edges hr0 hr1 hKc hKne hKb hkd hki hkim hk1
  -- the code
  have hun : Continuous (unplace (s x)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)))).mul (continuous_subtype_val.comp continuous_snd)
  have hunA : ∀ p, unplace (s x) p ∈ ann r := fun p => (unplace_spec hs p).1
  set κ : Code := ⟨fun p => k (unplace (s x) p), hkd.continuousOn.comp_continuous hun hunA⟩ with hκ
  have hκv : ∀ p, κ p = k (unplace (s x) p) := fun _ => rfl
  have hkf : EqOn (kfun κ (s x)) k (ann r) := fun z hz => by
    show k (unplace (s x) (place (s x) z)) = k z
    rw [unplace_place hs hz]
  have hsmall : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, (p.1 : ℝ) < 1 / (n + 2) → 1 - δ < ‖unplace (s x) p‖ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / s x from div_pos hδ hs)
    refine ⟨n, fun p hp => ?_⟩
    rw [norm_unplace]
    have h1 : (p.1 : ℝ) < δ / s x :=
      hp.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn)
    rw [lt_div_iff₀ hs] at h1
    have := Real.add_one_le_exp (-s x * p.1)
    linarith
  have hsmall' : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, 1 - 1 / (n + 2) < (p.1 : ℝ) → ‖unplace (s x) p‖ < r + δ := by
    intro δ hδ
    have hc : Tendsto (fun t : ℝ => Real.exp (-s x * (1 - t))) (𝓝 0) (𝓝 r) := by
      have : Continuous fun t : ℝ => Real.exp (-s x * (1 - t)) := by fun_prop
      have h := this.tendsto 0
      rwa [sub_zero, mul_one] at h
    obtain ⟨d, hd, hdb⟩ := Metric.tendsto_nhds_nhds.1 hc δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    refine ⟨n, fun p hp => ?_⟩
    have h2 : (1 : ℝ) / (n + 2) < d :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
    have h3 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have := hdb (x := 1 / (n + 2)) (by rwa [Real.dist_eq, sub_zero, abs_of_pos h3])
    rw [Real.dist_eq] at this
    have h4 := (abs_lt.1 this).2
    rw [norm_unplace]
    have : Real.exp (-s x * p.1) ≤ Real.exp (-s x * (1 - 1 / (n + 2))) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hp.le hs.le
      linarith
    linarith
  have hnear : ∀ p : Dom, ∀ e : ℂ, ‖unplace (s x) p - e‖ ≤ 1 - ‖unplace (s x) p‖ + ‖(p.2 : ℂ) - e‖ := by
    intro p e
    have h1 : ‖unplace (s x) p - (p.2 : ℂ)‖ = 1 - ‖unplace (s x) p‖ := by
      have h2 : ‖unplace (s x) p‖ < 1 := (hunA p).2
      have : unplace (s x) p - (p.2 : ℂ) = ((‖unplace (s x) p‖ - 1 : ℝ) : ℂ) * (p.2 : ℂ) := by
        rw [norm_unplace, unplace]
        push_cast
        ring
      rw [this, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      ring
    have := norm_sub_le_norm_sub_add_norm_sub (unplace (s x) p) (p.2 : ℂ) e
    linarith
  have hfk : ∀ p, f (ret (κ p)) = m (pt (unplace (s x) p)) := by
    intro p
    have h1 : ‖κ p‖ < 1 := by
      rw [hκv]
      exact mem_ball_zero_iff.1 (hkb _ (hunA p))
    rw [hfv, ret_of_mem h1.le, hκv, hDk _ (hunA p)]
  have hann : AnnGood c s x f κ := by
    refine ⟨hs, fun z hz h => hedge z hz (hfill (hstub h)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hkd.congr hkf
    · intro p q h
      have := hki (hunA p) (hunA q) h
      rw [← (unplace_spec hs p).2, ← (unplace_spec hs q).2, this]
    · intro p
      refine ⟨?_, fun h => ?_⟩
      · rw [hκv]
        exact mem_ball_zero_iff.1 (hkb _ (hunA p))
      · rw [hfk] at h
        exact (hmR _ (hunA p)).2 (hstub h)
    · intro n
      obtain ⟨δ, hδ, h⟩ := hout (1 / (n + 1)) (by positivity)
      obtain ⟨j, hj⟩ := hsmall δ hδ
      exact ⟨j, fun p _ hp => (h _ (hunA p) (hj p hp)).le⟩
    · intro n
      -- near `K` the chart is near the third curve
      have hT : ∃ η > 0, ∀ z ∈ ball (0 : ℂ) 1 \ K, ∀ q ∈ K, ‖z - q‖ < η →
          infDist (D (pt z)) (c x).trace ≤ 1 / (n + 1) := by
        set T : Set Ball := {w | (w : ℂ) ∈ closure (ball (0 : ℂ) 1 \ K) ∧ 1 / (n + 1) ≤ infDist (f w) (c x).trace}
          with hTd
        have hTc : IsCompact T := by
          refine IsClosed.isCompact (IsClosed.inter (isClosed_closure.preimage continuous_subtype_val) ?_)
          exact isClosed_le continuous_const ((continuous_infDist_pt _).comp f.continuous)
        have hTK : ∀ w ∈ T, (w : ℂ) ∉ K := by
          rintro w ⟨hwcl, hwd⟩ hwK
          have hwb : (w : ℂ) ∈ ball (0 : ℂ) 1 := hwK.1
          have hfw : f w = pt (g w) := by rw [hfv, hptg _ hwb]
          have hns : f w ∉ (c x).trace := fun h => by
            rw [infDist_zero_of_mem h] at hwd
            exact absurd hwd (not_le.2 (by positivity))
          have h1 : (pt ⁻¹' (c x).traceᶜ) ∈ 𝓝 (g w) := by
            refine continuous_pt.continuousAt.preimage_mem_nhds ?_
            exact (trace_compact (c x)).1.isClosed.isOpen_compl.mem_nhds (hfw ▸ hns)
          obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.1 h1
          have h2 : ∀ᶠ z in 𝓝 (w : ℂ), g z ∈ ball (g w) d ∧ z ∈ ball (0 : ℂ) 1 := by
            refine Eventually.and ?_ (isOpen_ball.mem_nhds hwb)
            exact (hgd.differentiableAt (isOpen_ball.mem_nhds hwb)).continuousAt.eventually (ball_mem_nhds _ hd)
          obtain ⟨z, hzA, hz2, hz3⟩ := ((mem_closure_iff_frequently.1 hwcl).and_eventually h2).exists
          have hzU : D (pt z) ∈ U := by
            by_contra h
            exact hzA.2 ⟨hz3, h⟩
          have hball : IsPreconnected (pt '' ball (g w) d) :=
            (convex_ball (g w) d).isPreconnected.image _ continuous_pt.continuousOn
          have hsub : pt '' ball (g w) d ⊆ (c x).traceᶜ := by
            rintro _ ⟨v, hv, rfl⟩
            exact hdb hv
          have hzm : D (pt z) ∈ pt '' ball (g w) d := ⟨g z, hz2, hptg z hz3⟩
          have h3 := hball.subset_connectedComponentIn hzm hsub
          rw [← connectedComponentIn_eq hzU] at h3
          have : f w ∈ U := h3 ⟨g w, mem_ball_self hd, hfw.symm⟩
          rw [hfv] at this
          exact hwK.2 this
        rcases T.eq_empty_or_nonempty with he | hne
        · refine ⟨1, one_pos, fun z hz q _ _ => ?_⟩
          have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
          have : (⟨z, hzc⟩ : Ball) ∉ T := by rw [he]; exact notMem_empty _
          exact le_of_lt (not_le.1 fun h => this ⟨subset_closure hz, h⟩)
        have hTv : IsCompact (Subtype.val '' T) := hTc.image continuous_subtype_val
        obtain ⟨η, hη, hηd⟩ : ∃ η > 0, ∀ v ∈ Subtype.val '' T, ∀ q ∈ K, η ≤ ‖v - q‖ := by
          have hpos : ∀ v ∈ Subtype.val '' T, 0 < infDist v K := by
            rintro _ ⟨w, hw, rfl⟩
            exact (hKc.isClosed.notMem_iff_infDist_pos hKne).1 (hTK w hw)
          obtain ⟨v0, hv0, hmin⟩ := hTv.exists_isMinOn (hne.image _) (continuous_infDist_pt K).continuousOn
          refine ⟨_, hpos v0 hv0, fun v hv q hq => ?_⟩
          rw [← dist_eq_norm]
          exact (show infDist v0 K ≤ infDist v K from hmin hv).trans (infDist_le_dist_of_mem hq)
        refine ⟨η, hη, fun z hz q hq hzq => ?_⟩
        have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
        refine le_of_lt (not_le.1 fun h => ?_)
        have hzT : (⟨z, hzc⟩ : Ball) ∈ T := ⟨subset_closure hz, h⟩
        exact absurd hzq (not_lt.2 (hηd z ⟨_, hzT, rfl⟩ q hq))
      obtain ⟨η, hη, hηd⟩ := hT
      obtain ⟨δ, hδ, h⟩ := hin η hη
      obtain ⟨j, hj⟩ := hsmall' δ hδ
      refine ⟨j, fun p _ hp => ?_⟩
      obtain ⟨q, hq, hqd⟩ := h _ (hunA p) (hj p hp)
      have h1 := hηd (k (unplace (s x) p)) (hkim ▸ mem_image_of_mem k (hunA p)) q hq hqd
      rw [hDk _ (hunA p)] at h1
      rwa [hfk]
    · intro n
      have h1 := Metric.tendsto_nhdsWithin_nhds.1 hk1 (1 / (n + 1)) (by positivity)
      obtain ⟨δ, hδ, h⟩ := h1
      obtain ⟨j1, hj1⟩ := hsmall (δ / 2) (half_pos hδ)
      obtain ⟨j2, hj2⟩ := exists_nat_one_div_lt (half_pos hδ)
      refine ⟨max j1 j2, fun p _ hp1 hp2 => ?_⟩
      have hle : ∀ j ≤ max j1 j2, (1 : ℝ) / ((max j1 j2 : ℕ) + 2) ≤ 1 / (j + 2) := fun j hj =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 2)
      have h2 := hj1 p (hp1.trans_le (hle _ (le_max_left _ _)))
      have h3 : ‖(p.2 : ℂ) - 1‖ < δ / 2 :=
        (hp2.trans_le (hle _ (le_max_right _ _))).trans
          (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj2)
      have h4 := hnear p 1
      have h5 : dist (unplace (s x) p) 1 < δ := by
        rw [dist_eq_norm]
        linarith
      have := h (hunA p) h5
      rw [dist_eq_norm] at this
      exact this.le
    · intro j
      by_contra hcon
      push Not at hcon
      choose p _ hp1 hp2 hp3 using fun n : ℕ => hcon n n
      obtain ⟨e, -, φ, hφ, he⟩ := isCompact_univ.tendsto_subseq (x := fun n => ((p n).2 : Circle))
        fun _ => mem_univ _
      have hec : Tendsto (fun n => (((p (φ n)).2 : Circle) : ℂ)) atTop (𝓝 (e : ℂ)) :=
        (continuous_subtype_val.tendsto e).comp he
      have hen : ‖(e : ℂ)‖ = 1 := Circle.norm_coe e
      have he1 : 1 / ((j : ℝ) + 2) ≤ ‖(e : ℂ) - 1‖ :=
        ge_of_tendsto' (hec.sub_const 1).norm fun n => (hp2 (φ n)).le
      have hne1 : (e : ℂ) ≠ 1 := fun h => by
        rw [h, sub_self, norm_zero] at he1
        exact absurd he1 (not_le.2 (by positivity))
      -- the height of `e` on the right edge
      set y := toIocMod Real.two_pi_pos 0 (e : ℂ).arg with hy
      have hye : Complex.exp (y * Complex.I) = e := by
        have h1 : Circle.exp y = e := by
          have : Circle.exp y = Circle.exp (e : ℂ).arg := by
            rw [Circle.exp_eq_exp]
            refine ⟨-toIocDiv Real.two_pi_pos 0 (e : ℂ).arg, ?_⟩
            rw [hy, toIocMod, zsmul_eq_mul]
            push_cast
            ring
          rw [this, Circle.exp_arg]
        rw [← Circle.coe_exp, h1]
      have hyI : y ∈ Ioo 0 (2 * π) := by
        have h1 := toIocMod_mem_Ioc Real.two_pi_pos 0 (e : ℂ).arg
        rw [zero_add, ← hy] at h1
        refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h => hne1 ?_⟩
        rw [← hye, h]
        push_cast
        exact Complex.exp_two_pi_mul_I
      obtain ⟨a', ha', hta⟩ := hfits y hyI
      have h1 := hlim y (cis a') hta
      rw [hye] at h1
      have hsn : Tendsto (fun n : ℕ => unplace (s x) (p (φ n))) atTop (𝓝[ann r] (e : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hunA _⟩
        have hu0 : Tendsto (fun n : ℕ => ((p (φ n)).1 : ℝ)) atTop (𝓝 0) :=
          squeeze_zero (fun n => (p (φ n)).1.2.1.le) (fun n => (hp1 (φ n)).le)
            (((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).comp
              hφ.tendsto_atTop |>.congr fun n => by simp only [Function.comp]; push_cast; ring_nf)
        have hr' : Tendsto (fun n : ℕ => ((Real.exp (-s x * (p (φ n)).1) : ℝ) : ℂ)) atTop (𝓝 1) := by
          have := ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto (-s x * 0)).comp
            (hu0.const_mul (-s x))
          rw [mul_zero, Function.comp_apply, Real.exp_zero, Complex.ofReal_one] at this
          exact this
        have := hr'.mul hec
        rwa [one_mul] at this
      have h2 : Tendsto (fun n => κ (p (φ n))) atTop (𝓝 1) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => (hp3 (φ n)).le) ?_)
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).congr fun n => rfl
      have h3 : cis a' = 1 := tendsto_nhds_unique (h1.comp hsn) h2
      have h4 : Circle.exp a' = 1 := Circle.ext (by rw [Circle.coe_exp]; exact h3)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h4
      have h5 : (0 : ℝ) < n := by
        have := ha'.1
        rw [hn] at this
        exact pos_of_mul_pos_left this Real.two_pi_pos.le
      have h6 : (n : ℝ) < 1 := by
        have := ha'.2
        rw [hn] at this
        exact lt_of_mul_lt_mul_right (by rwa [one_mul]) Real.two_pi_pos.le
      have h7 : (0 : ℤ) < n := by exact_mod_cast h5
      have h8 : n < (1 : ℤ) := by exact_mod_cast h6
      omega
  have hclA : closure (ann r) ⊆ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hAb : ann r ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.2.le
  have hAc : IsCompact (closure (ann r)) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (closure_minimal hAb isClosed_closedBall)
  have hext : ∀ z0 ∈ closure (ann r), ∃ v : ℂ, Tendsto k (𝓝[ann r] z0) (𝓝 v) := by
    intro z0 hz0
    have hz0' := hclA hz0
    have hne : (𝓝[ann r] z0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz0
    by_cases hA : z0 ∈ ann r
    · exact ⟨k z0, ((hkd.differentiableAt ((isOpen_ann r).mem_nhds hA)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds⟩
    rcases hz0'.2.eq_or_lt with h1 | h1
    · -- the outer circle
      by_cases hz1 : z0 = 1
      · exact ⟨1, hz1 ▸ hk1⟩
      set y := toIocMod Real.two_pi_pos 0 z0.arg with hy
      have hye : Complex.exp (y * Complex.I) = z0 := by
        have h2 : Complex.exp (z0.arg * Complex.I) = z0 := by
          have := Complex.norm_mul_exp_arg_mul_I z0
          rwa [h1, Complex.ofReal_one, one_mul] at this
        have h3 : (y : ℂ) * Complex.I
            = z0.arg * Complex.I - (toIocDiv Real.two_pi_pos 0 z0.arg : ℤ) * (2 * π * Complex.I) := by
          rw [hy, toIocMod, zsmul_eq_mul]
          push_cast
          ring
        rw [h3, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, h2]
      have hyI : y ∈ Ioo 0 (2 * π) := by
        have h2 := toIocMod_mem_Ioc Real.two_pi_pos 0 z0.arg
        rw [zero_add, ← hy] at h2
        refine ⟨h2.1, lt_of_le_of_ne h2.2 fun h => hz1 ?_⟩
        rw [← hye, h]
        push_cast
        exact Complex.exp_two_pi_mul_I
      obtain ⟨a', -, hta⟩ := hfits y hyI
      have h2 := hlim y (cis a') hta
      rw [hye] at h2
      exact ⟨_, h2⟩
    · -- the inner circle
      have hr0' : ‖z0‖ = r := by
        refine le_antisymm (not_lt.1 fun h => hA ⟨h, h1⟩) hz0'.1
      set v0 : Sph := m (pt z0) with hv0
      have hmz : Tendsto (fun z => m (pt z)) (𝓝[ann r] z0) (𝓝 v0) := by
        have h2 : pt z0 ∈ closure (pt '' ann r) :=
          image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt hz0)
        exact (hmcl _ h2).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(continuous_pt.tendsto z0).mono_left nhdsWithin_le_nhds,
            mem_of_superset self_mem_nhdsWithin fun z hz => subset_closure (mem_image_of_mem pt hz)⟩)
      have hinK : ∀ v : ℂ, MapClusterPt v (𝓝[ann r] z0) k → v ∈ K ∧ D (pt v) = v0 := by
        intro v hv
        have hvK : v ∈ K := by
          rw [← hKc.isClosed.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨δ, hδ, h⟩ := hin (ε / 2) (half_pos hε)
          have he : ∀ᶠ z in 𝓝[ann r] z0, z ∈ ann r ∧ ‖z‖ < r + δ :=
            Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds
              ((isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z0‖ < r + δ by rw [hr0']; linarith)))
          have hf : ∃ᶠ z in 𝓝[ann r] z0, k z ∈ ball v (ε / 2) := hv.frequently (ball_mem_nhds v (half_pos hε))
          obtain ⟨z, hz1, hz2⟩ := (hf.and_eventually he).exists
          obtain ⟨p, hp, hpd⟩ := h z hz2.1 hz2.2
          refine ⟨p, hp, ?_⟩
          rw [mem_ball] at hz1
          rw [← dist_eq_norm] at hpd
          have := dist_triangle_left v p (k z)
          linarith
        have hvb : v ∈ ball (0 : ℂ) 1 := hvK.1
        refine ⟨hvK, ?_⟩
        have hc : ContinuousAt (fun w => D (pt w)) v := by
          have h2 : ContinuousOn (fun w => D (pt w)) (ball 0 1) :=
            hDc.comp continuous_pt.continuousOn (fun w hw => hmemD w hw)
          exact h2.continuousAt (isOpen_ball.mem_nhds hvb)
        have h3 : MapClusterPt (D (pt v)) (𝓝[ann r] z0) (fun z => D (pt (k z))) := by
          have h := MapClusterPt.continuousAt_comp (f := fun w => D (pt w)) hc hv
          exact h
        have h4 : MapClusterPt (D (pt v)) (𝓝[ann r] z0) (fun z => m (pt z)) := by
          refine ClusterPt.mono h3 (le_of_eq (Filter.map_congr ?_))
          exact mem_of_superset self_mem_nhdsWithin fun z hz => hDk z hz
        exact eq_of_nhds_neBot (ClusterPt.mono h4 hmz)
      have hmem : ∀ᶠ z in 𝓝[ann r] z0, k z ∈ closedBall (0 : ℂ) 1 :=
        mem_of_superset self_mem_nhdsWithin fun z hz => ball_subset_closedBall (hkb z hz)
      obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt_of_frequently hmem.frequently
      refine ⟨v, (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt hmem fun w _ hw => ?_⟩
      obtain ⟨hv1, hv2⟩ := hinK v hv
      obtain ⟨hw1, hw2⟩ := hinK w hw
      have h5 : D (pt w) = D (pt v) := by rw [hv2, hw2]
      exact OnePoint.coe_injective (hbij.injOn (hmemD w hw1.1) (hmemD v hv1.1) h5)
  have huc : UniformContinuousOn k (ann r) := by
    have h1 : ContinuousOn (extendFrom (ann r) k) (closure (ann r)) :=
      continuousOn_extendFrom Subset.rfl hext
    refine (hAc.uniformContinuousOn_of_continuous h1).mono subset_closure |>.congr fun z hz => ?_
    exact extendFrom_eq (subset_closure hz)
      ((hkd.differentiableAt ((isOpen_ann r).mem_nhds hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨f, κ, ⟨hp, hdisk, hann⟩, hfv, fun z hz => ?_, huc.congr hkf.symm⟩
  rw [hkf hz, hfc' _ (mem_ball_zero_iff.1 (hkb z hz)).le, hDk z hz]

end

theorem exists_chart {X : Type*} (a b : X → Curve) (x : X) (D : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) :
    ∃ f : Maps, DiskGood a b x f ∧ ∀ w : Ball, f w = D (pt (w : ℂ)) := by
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  exact ⟨f, hdisk, hfv⟩

end IGBlueprint.Piece.GAMarked

end GA_Marked

section GA_Uniq
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GAUniq
open Set Metric Filter Complex IGBlueprint.Lib.N79_1Ring
open scoped Topology
noncomputable section

structure RingGood (K : Set ℂ) (r : ℝ) (k : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ k (ann r)
  inj : InjOn k (ann r)
  maps : MapsTo k (ann r) (ball 0 1 \ K)
  outer : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖
  inner : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε
  base : Tendsto k (𝓝[ann r] 1) (𝓝 1)

variable {r : ℝ}

/-- The closed ring of width `δ` from both edges. -/
def mid (r δ : ℝ) : Set ℂ := {z | r + δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - δ}

theorem isCompact_mid (r δ : ℝ) (hδ : 0 < δ) : IsCompact (mid r δ) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  linarith [hz.2]

theorem mid_subset {δ : ℝ} (hδ : 0 < δ) : mid r δ ⊆ ann r := fun z hz =>
  ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- A compact part of the ring stays away from both edges. -/
theorem subset_mid (hr : r < 1) {C : Set ℂ} (hC : IsCompact C) (h : C ⊆ ann r) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ C ⊆ mid r δ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨δ₀, hδ₀, le_rfl, empty_subset _⟩
  obtain ⟨a, ha, hmin⟩ := hC.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨b, hb, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨min δ₀ (min (‖a‖ - r) (1 - ‖b‖)),
    lt_min hδ₀ (lt_min (sub_pos.2 (h ha).1) (sub_pos.2 (h hb).2)), min_le_left _ _, fun z hz => ?_⟩
  have h1 : min δ₀ (min (‖a‖ - r) (1 - ‖b‖)) ≤ ‖a‖ - r := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : min δ₀ (min (‖a‖ - r) (1 - ‖b‖)) ≤ 1 - ‖b‖ := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : ‖a‖ ≤ ‖z‖ := hmin hz
  have h4 : ‖z‖ ≤ ‖b‖ := hmax hz
  exact ⟨by linarith, by linarith⟩

/-- A connected part of the ring that misses the middle lies near one edge. -/
theorem side {r δ : ℝ} (hrδ : r + δ ≤ 1 - δ) {S : Set ℂ} (hS : IsPreconnected S) (h : ∀ z ∈ S, z ∉ mid r δ) :
    (∀ z ∈ S, ‖z‖ < r + δ) ∨ ∀ z ∈ S, 1 - δ < ‖z‖ := by
  have hd : Disjoint {z : ℂ | ‖z‖ < r + δ} {z : ℂ | 1 - δ < ‖z‖} :=
    disjoint_left.2 fun z h1 h2 => by
      have : ‖z‖ < r + δ := h1
      have : 1 - δ < ‖z‖ := h2
      linarith
  have hcov : S ⊆ {z : ℂ | ‖z‖ < r + δ} ∪ {z : ℂ | 1 - δ < ‖z‖} := fun z hz => by
    rcases lt_or_ge ‖z‖ (r + δ) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (not_le.1 fun h2 => h z hz ⟨h1, h2⟩)
  exact hS.subset_or_subset (isOpen_lt continuous_norm continuous_const)
    (isOpen_lt continuous_const continuous_norm) hd hcov

/-- Points of the ring arbitrarily close to 1. -/
theorem neBot_one (hr : r < 1) : (𝓝[ann r] (1 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  set t := min (ε / 2) (min ((1 - r) / 2) (1 / 2)) with ht
  have h0 : 0 < t := lt_min (half_pos hε) (lt_min (by linarith) (by norm_num))
  have h1 : t ≤ ε / 2 := min_le_left _ _
  have h2 : t ≤ (1 - r) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h2' : t ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : ‖((1 - t : ℝ) : ℂ)‖ = |1 - t| := by rw [norm_real, Real.norm_eq_abs]
  refine ⟨((1 - t : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · rw [h3]
    exact lt_of_lt_of_le (show r < 1 - t by linarith) (le_abs_self _)
  · rw [h3, abs_lt]
    constructor <;> linarith
  · have : (1 : ℂ) - ((1 - t : ℝ) : ℂ) = (t : ℂ) := by push_cast; ring
    rw [dist_eq_norm, this, Complex.norm_real, Real.norm_of_nonneg h0.le]
    linarith

variable {K : Set ℂ} {k k' : ℂ → ℂ} {ρ : ℝ}

/-- The image of the ring is closed in the disc without `K` and contains the outer collar. -/
theorem image_spec (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr : r < 1)
    (h : RingGood K r k) :
    closure (k '' ann r) ∩ (ball 0 1 \ K) ⊆ k '' ann r ∧ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} ⊆ k '' ann r := by
  have hcl : closure (k '' ann r) ∩ (ball 0 1 \ K) ⊆ k '' ann r := by
    rintro ζ ⟨hζ, hζ1, hζK⟩
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 hζ
    choose z hz hzw using hw
    have hzb : ∀ n, z n ∈ closedBall (0 : ℂ) 1 := fun n => mem_closedBall_zero_iff.2 (hz n).2.le
    obtain ⟨z0, -, φ, hφ, hzlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hzb
    have hkz : Tendsto (fun n => k (z (φ n))) atTop (𝓝 ζ) := by
      simp only [hzw]
      exact hlim.comp hφ.tendsto_atTop
    have hn : Tendsto (fun n => ‖z (φ n)‖) atTop (𝓝 ‖z0‖) := hzlim.norm
    have h1 : r ≤ ‖z0‖ := ge_of_tendsto' hn fun n => (hz (φ n)).1.le
    have h2 : ‖z0‖ ≤ 1 := le_of_tendsto' hn fun n => (hz (φ n)).2.le
    rw [mem_ball_zero_iff] at hζ1
    rcases h2.lt_or_eq with h2 | h2
    · rcases h1.lt_or_eq with h1 | h1
      · have hz0 : z0 ∈ ann r := ⟨h1, h2⟩
        have hc : Tendsto (fun n => k (z (φ n))) atTop (𝓝 (k z0)) :=
          ((h.holo.differentiableAt ((isOpen_ann r).mem_nhds hz0)).continuousAt.tendsto).comp hzlim
        exact ⟨z0, hz0, tendsto_nhds_unique hc hkz⟩
      · refine absurd ?_ hζK
        rw [← hK.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hin⟩ := h.inner (ε / 2) (half_pos hε)
        have he1 : ∀ᶠ n in atTop, ‖z (φ n)‖ < r + δ := hn.eventually (gt_mem_nhds (by linarith))
        have he2 : ∀ᶠ n in atTop, k (z (φ n)) ∈ ball ζ (ε / 2) := hkz.eventually (ball_mem_nhds _ (half_pos hε))
        obtain ⟨n, hn1, hn2⟩ := (he1.and he2).exists
        obtain ⟨p, hp, hpd⟩ := hin _ (hz (φ n)) hn1
        rw [mem_ball] at hn2
        rw [← dist_eq_norm] at hpd
        refine ⟨p, hp, ?_⟩
        have := dist_triangle_left ζ p (k (z (φ n)))
        linarith
    · exfalso
      obtain ⟨δ, hδ, hout⟩ := h.outer ((1 - ‖ζ‖) / 2) (by linarith)
      have he1 : ∀ᶠ n in atTop, 1 - δ < ‖z (φ n)‖ := hn.eventually (lt_mem_nhds (by linarith))
      have he2 : ∀ᶠ n in atTop, ‖k (z (φ n))‖ < 1 - (1 - ‖ζ‖) / 2 :=
        hkz.norm.eventually (gt_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2⟩ := (he1.and he2).exists
      exact absurd (hout _ (hz (φ n)) hn1) (not_lt.2 hn2.le)
  refine ⟨hcl, ?_⟩
  set U : Set ℂ := {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} with hU
  have hUB : U ⊆ ball 0 1 \ K := fun z hz =>
    ⟨mem_ball_zero_iff.2 hz.2, fun hzK => absurd hz.1 (not_lt.2 (hKρ z hzK))⟩
  have hVo : IsOpen (k '' ann r) := isOpen_image_of_injOn (isOpen_ann r) h.holo h.inj (isOpen_ann r) Subset.rfl
  have hne : (U ∩ k '' ann r).Nonempty := by
    have := neBot_one hr
    have hUev : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), k z ∈ {z : ℂ | ρ < ‖z‖} :=
      h.base.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa using hρ))
    obtain ⟨z, hz1, hz2⟩ := (hUev.and self_mem_nhdsWithin).exists
    exact ⟨k z, ⟨hz1, mem_ball_zero_iff.1 (h.maps hz2).1⟩, z, hz2, rfl⟩
  refine (isPreconnected_ring hρ0).subset_of_closure_inter_subset hVo hne ?_
  rintro ζ ⟨hζ, hζU⟩
  exact hcl ⟨hζ, hUB hζU⟩

/-- Two such maps have the same image. -/
theorem image_eq (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr0 : 0 ≤ r) (hr : r < 1)
    (h : RingGood K r k) (h' : RingGood K r k') : k '' ann r ⊆ k' '' ann r := by
  have s := image_spec hK hρ hρ0 hKρ hr h
  have s' := image_spec hK hρ hρ0 hKρ hr h'
  have hVo' : IsOpen (k' '' ann r) :=
    isOpen_image_of_injOn (isOpen_ann r) h'.holo h'.inj (isOpen_ann r) Subset.rfl
  have hV : IsPreconnected (k '' ann r) :=
    (isPreconnected_ring hr0).image k h.holo.continuousOn
  have hne : (k '' ann r ∩ k' '' ann r).Nonempty := by
    have hm : (((ρ + 1) / 2 : ℝ) : ℂ) ∈ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} := by
      have : ‖(((ρ + 1) / 2 : ℝ) : ℂ)‖ = (ρ + 1) / 2 := by
        rw [norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
    exact ⟨_, s.2 hm, s'.2 hm⟩
  refine hV.subset_of_closure_inter_subset hVo' hne ?_
  rintro ζ ⟨hζ, z, hz, rfl⟩
  exact s'.1 ⟨hζ, h.maps hz⟩

/-- The change of ring variable sends each edge to itself. -/
theorem collar (hr0 : 0 ≤ r) (hr : r < 1) (h : RingGood K r k) (h' : RingGood K r k')
    (him : k '' ann r = k' '' ann r) (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ)
    {f g : ℂ → ℂ} (hf : ∀ z ∈ ann r, f z ∈ ann r ∧ k' (f z) = k z)
    (hg : ∀ z ∈ ann r, g z ∈ ann r ∧ k (g z) = k' z)
    (hfc : ContinuousOn f (ann r)) (hgc : ContinuousOn g (ann r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ann r, (1 - δ < ‖z‖ → 1 - ε < ‖f z‖) ∧ (‖z‖ < r + δ → ‖f z‖ < r + ε) := by
  have hfg : ∀ z ∈ ann r, f (g z) = z := fun z hz =>
    h'.inj (hf _ (hg z hz).1).1 hz (by rw [(hf _ (hg z hz).1).2, (hg z hz).2])
  have hgf : ∀ z ∈ ann r, g (f z) = z := fun z hz =>
    h.inj (hg _ (hf z hz).1).1 hz (by rw [(hg _ (hf z hz).1).2, (hf z hz).2])
  set e := min ε ((1 - r) / 4) with he
  have he0 : 0 < e := lt_min hε (by linarith)
  have heε : e ≤ ε := min_le_left _ _
  have her : e ≤ (1 - r) / 4 := min_le_right _ _
  have hgm : IsCompact (g '' mid r e) := (isCompact_mid r e he0).image_of_continuousOn (hgc.mono (mid_subset he0))
  obtain ⟨d, hd0, hde, hdm⟩ := subset_mid hr hgm
    (image_subset_iff.2 fun z hz => (hg z (mid_subset he0 hz)).1) he0
  have hfm : IsCompact (f '' mid r d) := (isCompact_mid r d hd0).image_of_continuousOn (hfc.mono (mid_subset hd0))
  obtain ⟨d2, hd20, hd2e, hd2m⟩ := subset_mid hr hfm
    (image_subset_iff.2 fun z hz => (hf z (mid_subset hd0 hz)).1) he0
  -- the two collars of width `d`
  set Co : Set ℂ := {z | 1 - d < ‖z‖ ∧ ‖z‖ < 1} with hCo
  set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + d} with hCi
  have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have hmiss : ∀ z ∈ ann r, z ∉ mid r d → f z ∉ mid r e := fun z hz hzm hfz =>
    hzm (hdm ⟨f z, hfz, hgf z hz⟩)
  have hsCo : IsPreconnected (f '' Co) :=
    (isPreconnected_ring (by linarith)).image f (hfc.mono hCoA)
  have hsCi : IsPreconnected (f '' Ci) := (isPreconnected_ring hr0).image f (hfc.mono hCiA)
  -- near 1 the change of variable is near the outer edge
  have hbase : ∃ z ∈ Co, 1 - e < ‖f z‖ := by
    have hk'm : IsCompact (k' '' mid r e) :=
      (isCompact_mid r e he0).image_of_continuousOn (h'.holo.continuousOn.mono (mid_subset he0))
    obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, ρ ≤ η ∧ η < 1 ∧ ∀ w ∈ k' '' mid r e, ‖w‖ ≤ η := by
      rcases (k' '' mid r e).eq_empty_or_nonempty with hem | hne
      · exact ⟨ρ, le_rfl, hρ, by simp [hem]⟩
      obtain ⟨w0, hw0, hmax⟩ := hk'm.exists_isMaxOn hne continuous_norm.continuousOn
      have h1 : ‖w0‖ < 1 := by
        obtain ⟨x, hx, rfl⟩ := hw0
        exact mem_ball_zero_iff.1 (h'.maps (mid_subset he0 hx)).1
      exact ⟨max ρ ‖w0‖, le_max_left _ _, max_lt hρ h1, fun w hw => (hmax hw).trans (le_max_right _ _)⟩
    set U : Set ℂ := {z : ℂ | η < ‖z‖ ∧ ‖z‖ < 1} with hU
    have hUk : U ⊆ k' '' ann r := fun w hw =>
      (image_spec hK hρ hρ0 hKρ hr h').2 ⟨lt_of_le_of_lt hη0 hw.1, hw.2⟩
    set gi := Function.invFunOn k' (ann r) with hgi
    have hgic : ContinuousOn gi U :=
      (differentiableOn_invFunOn (isOpen_ann r) h'.holo h'.inj).continuousOn.mono hUk
    have hS : IsPreconnected (gi '' U) := (isPreconnected_ring (hρ0.trans hη0)).image gi hgic
    have hSm : ∀ x ∈ gi '' U, x ∉ mid r e := by
      rintro _ ⟨w, hw, rfl⟩ hm
      have hk : k' (gi w) = w := Function.invFunOn_eq (hUk hw)
      exact absurd hw.1 (not_lt.2 (hη.2 w ⟨gi w, hm, hk⟩))
    have := neBot_one hr
    have hnear : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - e < ‖z‖ ∧ z ∈ ann r := by
      refine Eventually.and (eventually_nhdsWithin_of_eventually_nhds ?_) self_mem_nhdsWithin
      exact continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1:ℂ)‖ by rw [norm_one]; linarith))
    have hk'U : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k' z‖ :=
      h'.base.norm.eventually (lt_mem_nhds (show η < ‖(1:ℂ)‖ by rw [norm_one]; exact hη.1))
    obtain ⟨x, ⟨hx1, hxA⟩, hx2⟩ := (hnear.and hk'U).exists
    have hxU : k' x ∈ U := ⟨hx2, mem_ball_zero_iff.1 (h'.maps hxA).1⟩
    have hxS : x ∈ gi '' U := ⟨k' x, hxU, h'.inj.leftInvOn_invFunOn hxA⟩
    have hout : ∀ x ∈ gi '' U, 1 - e < ‖x‖ := by
      rcases side (by linarith) hS hSm with hin | hout
      · exact absurd (hin x hxS) (not_lt.2 (by linarith))
      · exact hout
    have hkU : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
      h.base.norm.eventually (lt_mem_nhds (show η < ‖(1:ℂ)‖ by rw [norm_one]; exact hη.1))
    have hnear' : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - d < ‖z‖ ∧ z ∈ ann r := by
      refine Eventually.and (eventually_nhdsWithin_of_eventually_nhds ?_) self_mem_nhdsWithin
      exact continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1:ℂ)‖ by rw [norm_one]; linarith))
    obtain ⟨z, ⟨hz1, hzA⟩, hz2⟩ := (hnear'.and hkU).exists
    refine ⟨z, ⟨hz1, hzA.2⟩, hout _ ⟨k z, ⟨hz2, mem_ball_zero_iff.1 (h.maps hzA).1⟩, ?_⟩⟩
    rw [← (hf z hzA).2]
    exact h'.inj.leftInvOn_invFunOn (hf z hzA).1
  have hCoS : ∀ x ∈ f '' Co, 1 - e < ‖x‖ := by
    rcases side (r := r) (δ := e) (by linarith) hsCo (by
      rintro _ ⟨z, hz, rfl⟩
      exact hmiss z (hCoA hz) fun hm => absurd hz.1 (not_lt.2 hm.2)) with hin | hout
    · obtain ⟨z, hz, h1⟩ := hbase
      exact absurd (hin _ ⟨z, hz, rfl⟩) (not_lt.2 (by linarith))
    · exact hout
  have hCiS : ∀ x ∈ f '' Ci, ‖x‖ < r + e := by
    rcases side (r := r) (δ := e) (by linarith) hsCi (by
      rintro _ ⟨z, hz, rfl⟩
      exact hmiss z (hCiA hz) fun hm => absurd hz.2 (not_lt.2 hm.1)) with hin | hout
    · exact hin
    exfalso
    set t := r + d2 / 2 with ht
    have htn : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have htA : (t : ℂ) ∈ ann r := ⟨by rw [htn]; linarith, by rw [htn]; linarith⟩
    have hft := hfg _ htA
    have hgt := (hg _ htA).1
    have htl : ‖(t : ℂ)‖ < r + d2 := by rw [htn]; linarith
    by_cases hm : g t ∈ mid r d
    · exact absurd (hd2m ⟨_, hm, hft⟩).1 (not_le.2 htl)
    rcases side (r := r) (δ := d) (by linarith) (isPreconnected_singleton (x := g t))
        (by rintro x rfl; exact hm) with h1 | h1
    · have := hout _ ⟨g t, ⟨hgt.1, h1 _ rfl⟩, hft⟩
      linarith
    · have := hCoS _ ⟨g t, ⟨h1 _ rfl, hgt.2⟩, hft⟩
      linarith
  refine ⟨d, hd0, fun z hz => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · have := hCoS _ ⟨z, ⟨h1, hz.2⟩, rfl⟩
    linarith
  · have := hCiS _ ⟨z, ⟨hz.1, h1⟩, rfl⟩
    linarith

/-- A change of ring variable that keeps both edges does not increase the modulus. -/
theorem norm_le_of_edges (hr0 : 0 < r) {f : ℂ → ℂ} (hf : ∀ z ∈ ann r, f z ∈ ann r)
    (hd : DifferentiableOn ℂ f (ann r))
    (he : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, (1 - δ < ‖z‖ → 1 - ε < ‖f z‖) ∧ (‖z‖ < r + δ → ‖f z‖ < r + ε))
    {z : ℂ} (hz : z ∈ ann r) : ‖f z‖ ≤ ‖z‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := he (ε * r / 2) (by positivity)
  set s := min (min (δ / 2) ((‖z‖ - r) / 2)) (min ((1 - ‖z‖) / 2) (ε * r / 2)) with hs
  have hs0 : 0 < s := lt_min (lt_min (half_pos hδ) (by linarith [hz.1])) (lt_min (by linarith [hz.2]) (by positivity))
  have h1 : s ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : s ≤ (‖z‖ - r) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : s ≤ (1 - ‖z‖) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : s ≤ ε * r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set W : Set ℂ := {w | r + s < ‖w‖ ∧ ‖w‖ < 1 - s} with hW
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hWc : closure W ⊆ mid r s := closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hWb : Bornology.IsBounded W := (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun w hw => by
    rw [mem_closedBall_zero_iff]; linarith [hw.2]
  have hne : ∀ w ∈ ann r, w ≠ 0 := fun w hw h0 => by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hq : DifferentiableOn ℂ (fun w => f w / w) (ann r) := hd.div differentiableOn_id hne
  have hdc : DiffContOnCl ℂ (fun w => f w / w) W :=
    ⟨hq.mono ((subset_closure.trans hWc).trans (mid_subset hs0)),
      hq.continuousOn.mono (hWc.trans (mid_subset hs0))⟩
  have hfr : ∀ w ∈ frontier W, ‖f w / w‖ ≤ 1 + ε := by
    intro w hw
    rw [hWo.frontier_eq] at hw
    have hwm := hWc hw.1
    have hwA := mid_subset hs0 hwm
    have hwn : r < ‖w‖ := hwA.1
    rw [norm_div, div_le_iff₀ (hr0.trans hwn)]
    have hfw := hf w hwA
    have hed : ‖w‖ = r + s ∨ ‖w‖ = 1 - s := by
      by_contra hc
      rw [not_or] at hc
      exact hw.2 ⟨lt_of_le_of_ne hwm.1 (Ne.symm hc.1), lt_of_le_of_ne hwm.2 hc.2⟩
    have hεr : ε * r ≤ ε * ‖w‖ := mul_le_mul_of_nonneg_left hwn.le hε.le
    have : (1 + ε) * ‖w‖ = ‖w‖ + ε * ‖w‖ := by ring
    rw [this]
    rcases hed with hed | hed
    · have := (h w hwA).2 (by linarith)
      linarith
    · have := hfw.2
      linarith
  have hzW : z ∈ closure W := subset_closure ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have := Complex.norm_le_of_forall_mem_frontier_norm_le hWb hdc hfr hzW
  rw [norm_div, div_le_iff₀ (hr0.trans hz.1)] at this
  have h5 : (1 + ε) * ‖z‖ = ‖z‖ + ε * ‖z‖ := by ring
  have h6 : ε * ‖z‖ ≤ ε := mul_le_of_le_one_right hε.le hz.2.le
  linarith

/-- The normalized ring map is unique. -/
theorem RingGood.unique (hK : IsClosed K) (hρ : ρ < 1) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr0 : 0 < r) (hr : r < 1)
    (h : RingGood K r k) (h' : RingGood K r k')
    (honly : ∀ c : ℂ, ‖c‖ = 1 → c ≠ 1 → ¬Tendsto k' (𝓝[ann r] c) (𝓝 1)) : EqOn k k' (ann r) := by
  set ρ' := max ρ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hKρ' : ∀ p ∈ K, ‖p‖ ≤ ρ' := fun p hp => (hKρ p hp).trans (le_max_left _ _)
  have him : k '' ann r = k' '' ann r :=
    Subset.antisymm (image_eq hK hρ'1 hρ'0 hKρ' hr0.le hr h h') (image_eq hK hρ'1 hρ'0 hKρ' hr0.le hr h' h)
  set f := fun z => Function.invFunOn k' (ann r) (k z) with hfd
  set g := fun z => Function.invFunOn k (ann r) (k' z) with hgd
  have hf : ∀ z ∈ ann r, f z ∈ ann r ∧ k' (f z) = k z := fun z hz => by
    have : k z ∈ k' '' ann r := him ▸ mem_image_of_mem k hz
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hg : ∀ z ∈ ann r, g z ∈ ann r ∧ k (g z) = k' z := fun z hz => by
    have : k' z ∈ k '' ann r := him ▸ mem_image_of_mem k' hz
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hfdiff : DifferentiableOn ℂ f (ann r) :=
    (differentiableOn_invFunOn (isOpen_ann r) h'.holo h'.inj).comp h.holo
      (fun z hz => him ▸ mem_image_of_mem k hz)
  have hgdiff : DifferentiableOn ℂ g (ann r) :=
    (differentiableOn_invFunOn (isOpen_ann r) h.holo h.inj).comp h'.holo
      (fun z hz => him.symm ▸ mem_image_of_mem k' hz)
  have hfz : ∀ z ∈ ann r, ‖f z‖ ≤ ‖z‖ := fun z hz =>
    norm_le_of_edges hr0 (fun z hz => (hf z hz).1) hfdiff
      (fun ε hε => collar hr0.le hr h h' him hK hρ'1 hρ'0 hKρ' hf hg hfdiff.continuousOn hgdiff.continuousOn hε) hz
  have hgz : ∀ z ∈ ann r, ‖g z‖ ≤ ‖z‖ := fun z hz =>
    norm_le_of_edges hr0 (fun z hz => (hg z hz).1) hgdiff
      (fun ε hε => collar hr0.le hr h' h him.symm hK hρ'1 hρ'0 hKρ' hg hf hgdiff.continuousOn hfdiff.continuousOn hε) hz
  have hgf : ∀ z ∈ ann r, g (f z) = z := fun z hz =>
    h.inj (hg _ (hf z hz).1).1 hz (by rw [(hg _ (hf z hz).1).2, (hf z hz).2])
  have heq : ∀ z ∈ ann r, ‖f z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hfz z hz) (by simpa [hgf z hz] using hgz _ (hf z hz).1)
  have hne : ∀ w ∈ ann r, w ≠ 0 := fun w hw h0 => by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hq : DifferentiableOn ℂ (fun w => f w / w) (ann r) := hfdiff.div differentiableOn_id hne
  have hq1 : ∀ w ∈ ann r, ‖f w / w‖ = 1 := fun w hw => by
    rw [norm_div, heq w hw, div_self (norm_ne_zero_iff.2 (hne w hw))]
  set z0 : ℂ := (((r + 1) / 2 : ℝ) : ℂ) with hz0
  have hz0A : z0 ∈ ann r := by
    have : ‖z0‖ = (r + 1) / 2 := by rw [hz0, norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  have hconst : EqOn (fun w => f w / w) (Function.const ℂ (f z0 / z0)) (ann r) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_ring hr0.le) (isOpen_ann r) hq hz0A
      (fun w hw => by simp only [Function.comp, mem_setOf_eq, hq1 w hw, hq1 z0 hz0A, le_refl])
  set c := f z0 / z0 with hc
  have hc1 : ‖c‖ = 1 := hq1 z0 hz0A
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  have hfc : ∀ w ∈ ann r, f w = c * w := fun w hw => by
    have := hconst hw
    simp only [Function.const_apply] at this
    rwa [div_eq_iff (hne w hw)] at this
  have hkk : ∀ w ∈ ann r, k w = k' (c * w) := fun w hw => by rw [← hfc w hw, (hf w hw).2]
  have hc_eq : c = 1 := by
    by_contra hcne
    refine honly c hc1 hcne ?_
    have hrot : ∀ w ∈ ann r, c⁻¹ * w ∈ ann r := fun w hw => by
      have : ‖c⁻¹ * w‖ = ‖w‖ := by rw [norm_mul, norm_inv, hc1, inv_one, one_mul]
      exact ⟨by rw [this]; exact hw.1, by rw [this]; exact hw.2⟩
    have ht : Tendsto (fun w => c⁻¹ * w) (𝓝[ann r] c) (𝓝[ann r] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin hrot⟩
      have : Tendsto (fun w => c⁻¹ * w) (𝓝 c) (𝓝 (c⁻¹ * c)) := (continuous_const_mul c⁻¹).tendsto c
      rw [inv_mul_cancel₀ hc0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (h.base.comp ht).congr' (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
    show k (c⁻¹ * w) = k' w
    rw [hkk _ (hrot w hw), mul_inv_cancel_left₀ hc0]
  intro w hw
  rw [hkk w hw, hc_eq, one_mul]

end
end IGBlueprint.Piece.GAUniq

end GA_Uniq


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### Standard Borel structure of the cuts -/

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation :=
  IGBlueprint.Lib.N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace OuterObservation := outer_standard

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut :=
  IGBlueprint.Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace AnnularCut := cut_standard

theorem measurable_cut :
    Measurable (fun J : AnnularCut => (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)) :=
  comap_measurable _

theorem measurable_outer_data : Measurable
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) :=
  comap_measurable _

def ga (x : AnnularCut) : Curve := x.outer.paths.1
def gb (x : AnnularCut) : Curve := x.outer.paths.2
def gc (x : AnnularCut) : Curve := x.stub
def gs (x : AnnularCut) : ℝ := x.modulus

theorem measurable_outer : Measurable (fun J : AnnularCut => J.outer) := measurable_cut.fst
theorem measurable_gc : Measurable gc := measurable_cut.snd.fst
theorem measurable_time : Measurable (fun J : AnnularCut => J.time) := measurable_cut.snd.snd.fst
theorem measurable_gs : Measurable gs := measurable_cut.snd.snd.snd.fst
theorem measurable_driver : Measurable (fun J : AnnularCut => J.driver) := measurable_cut.snd.snd.snd.snd.fst
theorem measurable_force : Measurable (fun J : AnnularCut => J.force) := measurable_cut.snd.snd.snd.snd.snd
theorem measurable_ga : Measurable ga := (measurable_outer_data.fst.comp measurable_outer).fst
theorem measurable_gb : Measurable gb := (measurable_outer_data.fst.comp measurable_outer).snd

/-- The graph of the two ring maps over a cut. -/
abbrev Gr : Set (AnnularCut × Maps × Code) := Graph ga gb gc gs

theorem measurableSet_Gr : MeasurableSet Gr :=
  GARing.measurableSet_graph measurable_ga measurable_gb measurable_gc measurable_gs

/-! ### Curves -/

theorem finish_mem_trace (A : Curve) : A.finish ∈ A.trace := ⟨1, unitInterval.one_mem, rfl⟩

theorem start_mem_trace (A : Curve) : A.start ∈ A.trace := ⟨0, unitInterval.zero_mem, rfl⟩

theorem isPreconnected_trace (A : Curve) : IsPreconnected A.trace := by
  rw [trace_eq]
  exact isPreconnected_Icc.image _ (continuous_run A).continuousOn

theorem isClosed_trace (A : Curve) : IsClosed A.trace := (isCompact_trace A).isClosed

theorem prefix_start (e : PlaneRay) (he : e.generated) (T : ℝ) : (e.prefixTo T).start = pt 0 := by
  have hcont : ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t)))
      unitInterval := by
    intro t ht
    obtain ⟨h0, -, hη, -⟩ := he T
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have hval : (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))) 0 = pt 0 :=
        if_pos le_rfl
      unfold ContinuousWithinAt
      rw [hval]
      refine Tendsto.if ?_ ?_
      · exact tendsto_const_nhds
      · have h1 : Tendsto (fun t : ℝ => T + Real.log t) (𝓝[unitInterval] 0 ⊓ 𝓟 {t | ¬t ≤ 0}) atBot := by
          refine tendsto_atBot_add_const_left _ T (Real.tendsto_log_nhdsGT_zero.mono_left ?_)
          refine le_inf (inf_le_left.trans nhdsWithin_le_nhds) (inf_le_right.trans ?_)
          exact principal_mono.2 fun t ht => not_le.1 ht
        exact (continuous_pt.tendsto 0).comp (h0.comp h1)
    · have hmaps : MapsTo (fun u : ℝ => T + Real.log u) (unitInterval ∩ Ioi 0) (Iic T) := by
        intro u hu
        have := Real.log_nonpos (le_of_lt hu.2) hu.1.2
        simp only [mem_Iic]
        linarith
      have hl : ContinuousWithinAt (fun u : ℝ => T + Real.log u) (unitInterval ∩ Ioi 0) t :=
        (continuousAt_const.add (Real.continuousAt_log h.ne')).continuousWithinAt
      have h1 : ContinuousWithinAt (fun u : ℝ => pt (e.η (T + Real.log u))) (unitInterval ∩ Ioi 0) t :=
        continuous_pt.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (f := fun u : ℝ => T + Real.log u) (hη _ (hmaps ⟨ht, h⟩)) hl hmaps)
      have h2 : ContinuousWithinAt (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t)))
          (unitInterval ∩ Ioi 0) t :=
        h1.congr (fun u hu => if_neg (not_le.2 hu.2)) (if_neg (not_le.2 h))
      exact (continuousWithinAt_inter (isOpen_Ioi.mem_nhds h)).1 h2
  have := IGBlueprint.Lib.N4_3Rep.start_ofFun hcont
  exact this.trans (if_pos le_rfl)

/-! ### From the code to the ring map of a cut -/

theorem continuousOn_clamp : ContinuousOn clamp (closedBall (0 : ℂ) 1) := by
  rw [continuousOn_iff_continuous_restrict]
  have : (closedBall (0 : ℂ) 1).domRestrict clamp = id := by
    funext z
    exact Subtype.ext (clamp_of_mem z.2)
  rw [this]
  exact continuous_id

theorem continuousOn_G (f : Maps) : ContinuousOn (fun w => f (clamp w)) (closedBall (0 : ℂ) 1) :=
  f.continuous.comp_continuousOn continuousOn_clamp

theorem mem_closure_of_not_mem {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {F : Set X} (hF : IsOpen F) {x q : X} (h : q ∈ closure (connectedComponentIn F x))
    (hq : q ∈ F) : q ∈ connectedComponentIn F x := by
  have hN : IsOpen (connectedComponentIn F q) := hF.connectedComponentIn
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h _ hN (mem_connectedComponentIn hq)
  rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
  exact mem_connectedComponentIn hq

theorem pt_isOpenMap : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap

/-- What the code of a cut gives about the cut. -/
structure Built (x : AnnularCut) (f : Maps) (κ : Code) (m : SphereMap) : Prop where
  ext : Extended m (pt '' ann (Real.exp (-x.modulus))) x.region
  val : ∀ z ∈ ann (Real.exp (-x.modulus)), m (pt z) = f (clamp (kfun κ x.modulus z))
  out : ∀ z ∉ closure (pt '' ann (Real.exp (-x.modulus))), m z = pole

theorem ring_reverse (x : AnnularCut) (f : Maps) (κ : Code) (hG : (x, f, κ) ∈ Gr)
    (h1 : x.outer.paths.1.finish = pole) (h2 : x.outer.paths.2.finish = pole)
    (hst : x.stub.start ∈ x.outer.region) (hdisj : Disjoint x.stub.trace (cut ga gb x))
    (huc : UniformContinuousOn (kfun κ x.modulus) (ann (Real.exp (-x.modulus)))) :
    x.fill ⊆ x.outer.region ∧ IsCompact x.fill ∧ (∃ m, Built x f κ m) ∧
      x.region = (fun w => f (clamp w)) '' (kfun κ x.modulus '' ann (Real.exp (-x.modulus))) := by
  obtain ⟨hp, hdk, han⟩ := hG
  change pole ∈ cut ga gb x at hp
  change DiskGood ga gb x f at hdk
  change AnnGood gc gs x f κ at han
  have hs : 0 < x.modulus := han.pos
  set r : ℝ := Real.exp (-x.modulus) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set k : ℂ → ℂ := kfun κ x.modulus with hk
  set U := connectedComponentIn x.stub.traceᶜ pole with hU
  have hfill : x.fill = Uᶜ := rfl
  have hreg : x.outer.region = region ga gb x := rfl
  have hcutcl : IsClosed (cut ga gb x) := isClosed_cut x
  have hcutpre : IsPreconnected (cut ga gb x) :=
    IsPreconnected.union pole (h1 ▸ finish_mem_trace _) (h2 ▸ finish_mem_trace _)
      (isPreconnected_trace _) (isPreconnected_trace _)
  have hpns : pole ∉ x.stub.trace := fun h => disjoint_left.1 hdisj h hp
  have hcutU : cut ga gb x ⊆ U :=
    hcutpre.subset_connectedComponentIn hp fun q hq hqs => disjoint_left.1 hdisj hqs hq
  have hstubfill : x.stub.trace ⊆ Uᶜ := fun q hq hqU => (connectedComponentIn_subset _ _ hqU) hq
  have h0stub : x.stub.start ∈ x.stub.trace := start_mem_trace _
  have hUo : IsOpen U := (isClosed_trace _).isOpen_compl.connectedComponentIn
  have hfc : IsCompact x.fill := hfill ▸ hUo.isClosed_compl.isCompact
  have hfillconn : IsConnected Uᶜ :=
    IGBlueprint.Lib.SphereTopology.isConnected_compl_of_isComp (C := x.stub.trace) (U := U)
      (isClosed_trace _) ⟨⟨_, h0stub⟩, isPreconnected_trace _⟩ ⟨pole, hpns, rfl⟩
  have hfillsub : x.fill ⊆ x.outer.region := by
    rw [hfill, hreg]
    have h := hfillconn.isPreconnected.subset_connectedComponentIn (hstubfill h0stub)
      (fun q hq hqc => hq (hcutU hqc))
    exact h.trans_eq (connectedComponentIn_eq (show x.stub.start ∈ region ga gb x from hst)).symm
  refine ⟨hfillsub, hfc, ?_⟩
  -- the ring map `k` and its image
  obtain ⟨ρ, hρ, hKρ, hring⟩ := ringGood han
  change RingGood (K gc x f) r k at hring
  set ρ' := max ρ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hKρ' : ∀ p ∈ K gc x f, ‖p‖ ≤ ρ' := fun p hp => (hKρ p hp).trans (le_max_left _ _)
  have hKcl : IsClosed (K gc x f) := (isCompact_K gc x f).isClosed
  have hspec := image_spec hKcl hρ'1 hρ'0 hKρ' hr1 hring
  set C : Set ℂ := k '' ann r with hC
  have hCb : C ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hring.maps hz).1
  have hCK : ∀ w ∈ C, w ∉ K gc x f := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hring.maps hz).2
  set G : ℂ → Sph := fun w => f (clamp w) with hGdef
  have hGpt : ∀ w ∈ ball (0 : ℂ) 1, G w = pt (fval f w) := fun w hw => (pt_fval hp hdk hw).symm
  have hGim : G '' ball 0 1 = region ga gb x := by
    rw [← image_disc hp hdk, image_image]
    exact image_congr hGpt
  have hfd := differentiableOn_fval hp hdk
  have hfi := injOn_fval hp hdk
  have hGi : InjOn G (ball 0 1) := by
    intro a ha b hb h
    rw [hGpt a ha, hGpt b hb] at h
    exact hfi ha hb (OnePoint.coe_injective h)
  have hann : IsOpen (ann r) := isOpen_ann r
  have hkd : DifferentiableOn ℂ k (ann r) := hring.holo
  have hCo : IsOpen C := isOpen_image_of_injOn hann hkd hring.inj hann Subset.rfl
  have hGopen : ∀ W : Set ℂ, IsOpen W → W ⊆ ball 0 1 → IsOpen (G '' W) := by
    intro W hW hWb
    have : G '' W = pt '' (fval f '' W) := by
      rw [image_image]
      exact image_congr fun w hw => hGpt w (hWb hw)
    rw [this]
    exact pt_isOpenMap _ (isOpen_image_of_injOn isOpen_ball hfd hfi hW hWb)
  have hregcl : IsClosed (cut ga gb x) := hcutcl
  have hrego : IsOpen (region ga gb x) := isOpen_region hp
  have hfront : ∀ q ∈ closure (region ga gb x), q ∉ region ga gb x → q ∈ cut ga gb x := by
    intro q hq hqn
    by_contra h
    exact hqn (mem_closure_of_not_mem hcutcl.isOpen_compl hq h)
  have hGcont := continuousOn_G f
  have hGCsubR : G '' C ⊆ region ga gb x := hGim ▸ image_mono hCb
  have hGCstub : G '' C ⊆ x.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩ h
    exact hCK w hw ⟨ball_subset_closedBall (hCb hw), h⟩
  have hGCpre : IsPreconnected (G '' C) := by
    refine (IsPreconnected.image ?_ k hkd.continuousOn).image G
      (hGcont.mono (hCb.trans ball_subset_closedBall))
    exact isPreconnected_ring hr0.le
  have hGCU : G '' C ⊆ U := by
    have h1mem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h1cl : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact h1mem
    have hG1 : G 1 ∈ closure (region ga gb x) := by
      rw [← hGim]
      exact ((hGcont 1 h1mem).mono ball_subset_closedBall).mem_closure_image h1cl
    have hG1n : G 1 ∉ region ga gb x :=
      hdk.edge (clamp 1) (by rw [clamp_of_mem h1mem]; exact norm_one)
    have hG1U : G 1 ∈ U := hcutU (hfront _ hG1 hG1n)
    have hev : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] 1, G w ∈ U :=
      (hGcont 1 h1mem).preimage_mem_nhdsWithin (hUo.mem_nhds hG1U)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set t : ℝ := max (1 - ε / 2) ((ρ' + 1) / 2) with ht
    have ht1 : t < 1 := max_lt (by linarith) (by linarith)
    have htρ : ρ' < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ht0 : 0 ≤ t := hρ'0.trans htρ.le
    have htε : 1 - ε < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
    have htC : (t : ℂ) ∈ C := hspec.2 ⟨htn.symm ▸ htρ, htn.symm ▸ ht1⟩
    have htU : G t ∈ U := by
      refine hεU ⟨?_, mem_closedBall_zero_iff.2 (htn.symm ▸ ht1.le)⟩
      have : (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [mem_ball, dist_eq_norm, this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have := hGCpre.subset_connectedComponentIn (mem_image_of_mem G htC) hGCstub
    rwa [← connectedComponentIn_eq htU] at this
  have hRUG : region ga gb x ∩ U ⊆ G '' C := by
    rintro q ⟨hqR, hqU⟩
    have hRUo : IsOpen (region ga gb x ∩ U) := hrego.inter hUo
    set W := connectedComponentIn (region ga gb x ∩ U) q with hW
    have hWo : IsOpen W := hRUo.connectedComponentIn
    have hqW : q ∈ W := mem_connectedComponentIn ⟨hqR, hqU⟩
    have hWsub : W ⊆ region ga gb x ∩ U := connectedComponentIn_subset _ _
    have hpoleU : pole ∈ U := mem_connectedComponentIn hpns
    have hpoleR : pole ∉ region ga gb x := fun h => (connectedComponentIn_subset _ _ h) hp
    have hex : ∃ p ∈ U, p ∈ closure W ∧ p ∉ W := by
      by_contra h
      push Not at h
      have hcov : U ⊆ W ∪ (closure W)ᶜ := fun p hpU => by
        by_cases hc : p ∈ closure W
        · exact Or.inl (h p hpU hc)
        · exact Or.inr hc
      have := isPreconnected_connectedComponentIn.subset_left_of_subset_union (s := U) hWo
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcov
        ⟨q, hqU, hqW⟩
      exact hpoleR (hWsub (this hpoleU)).1
    obtain ⟨p, hpU, hpcl, hpW⟩ := hex
    have hpR : p ∉ region ga gb x := by
      intro hpR
      exact hpW (mem_closure_of_not_mem hRUo hpcl ⟨hpR, hpU⟩)
    have hcpt : IsCompact (G '' closedBall 0 ρ') :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (hGcont.mono (closedBall_subset_closedBall hρ'1.le))
    have hpn : p ∉ G '' closedBall 0 ρ' := fun h => by
      refine hpR (hGim ▸ ?_)
      exact image_mono (closedBall_subset_ball hρ'1) h
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hpcl _ hcpt.isClosed.isOpen_compl hpn
    have hmeet : (W ∩ G '' C).Nonempty := by
      have hzR := (hWsub hz2).1
      rw [← hGim] at hzR
      obtain ⟨w, hw, rfl⟩ := hzR
      refine ⟨_, hz2, mem_image_of_mem G (hspec.2 ⟨?_, mem_ball_zero_iff.1 hw⟩)⟩
      by_contra h
      exact hz1 (mem_image_of_mem G (mem_closedBall_zero_iff.2 (not_lt.1 h)))
    have hWGC : W ⊆ G '' C := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        (hGopen C hCo hCb) hmeet ?_
      rintro q' ⟨hq'cl, hq'W⟩
      have hq'R := (hWsub hq'W).1
      rw [← hGim] at hq'R
      obtain ⟨w0, hw0, rfl⟩ := hq'R
      refine mem_image_of_mem G (hspec.1 ⟨?_, hw0, fun hK => ?_⟩)
      · refine mem_closure_iff.2 fun N hN hw0N => ?_
        have hNo := hGopen (N ∩ ball 0 1) (hN.inter isOpen_ball) inter_subset_right
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hq'cl _ hNo
          (mem_image_of_mem G ⟨hw0N, hw0⟩)
        obtain ⟨a, ha, rfl⟩ := hy1
        obtain ⟨b, hb, hab⟩ := hy2
        have := hGi (hCb hb) ha.2 hab
        exact ⟨a, ha.1, this ▸ hb⟩
      · exact (connectedComponentIn_subset _ _ (hWsub hq'W).2) hK.2
    exact hWGC hqW
  have hxreg : x.region = G '' C := by
    have : x.region = region ga gb x ∩ U := by
      show x.outer.region \ x.fill = _
      rw [hfill, hreg, Set.sdiff_compl]
    rw [this]
    exact Subset.antisymm hRUG (subset_inter hGCsubR hGCU)
  refine ⟨?_, hxreg⟩
  -- the extension to the closed ring
  set kb : ℂ → ℂ := extendFrom (ann r) k with hkb
  have hlim : ∀ z ∈ closure (ann r), ∃ y, Tendsto k (𝓝[ann r] z) (𝓝 y) := by
    intro z hz
    have : (𝓝[ann r] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    have hc : Cauchy (𝓝[ann r] z) := cauchy_nhds.mono nhdsWithin_le_nhds
    have hm : Cauchy (map k (𝓝[ann r] z)) := hc.map_of_le huc inf_le_right
    exact CompleteSpace.complete hm
  have hkbc : ContinuousOn kb (closure (ann r)) := continuousOn_extendFrom Subset.rfl hlim
  have hkbk : ∀ z ∈ ann r, kb z = k z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hkd.continuousOn z hz)
  have hkbB : MapsTo kb (closure (ann r)) (closedBall 0 1) := by
    intro z hz
    have : (𝓝[ann r] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    obtain ⟨y, hy⟩ := hlim z hz
    have he : kb z = y := extendFrom_eq hz hy
    rw [he]
    refine isClosed_closedBall.mem_of_tendsto hy (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
    exact ball_subset_closedBall (hring.maps hw).1
  set m : SphereMap := fun q => if q ∈ pt '' closure (ann r) then f (clamp (kb (value q))) else pole
    with hm
  have hmpt : ∀ z ∈ closure (ann r), m (pt z) = G (kb z) := fun z hz => by
    show (if pt z ∈ pt '' closure (ann r) then _ else _) = _
    rw [if_pos (mem_image_of_mem pt hz)]
    rfl
  have hmann : ∀ z ∈ ann r, m (pt z) = G (k z) := fun z hz => by
    rw [hmpt z (subset_closure hz), hkbk z hz]
  have hccl : IsCompact (closure (ann r)) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => ?_) isClosed_closedBall)
    exact mem_closedBall_zero_iff.2 hz.2.le
  have hptcl : closure (pt '' ann r) ⊆ pt '' closure (ann r) :=
    closure_minimal (image_mono subset_closure) (hccl.image continuous_pt).isClosed
  have hmcont : ContinuousOn m (pt '' closure (ann r)) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 ?_
    refine (hGcont.comp hkbc hkbB).congr fun z hz => ?_
    exact hmpt z hz
  have hringne : (ann r).Nonempty := by
    refine ⟨(((r + 1) / 2 : ℝ) : ℂ), ?_⟩
    have : ‖(((r + 1) / 2 : ℝ) : ℂ)‖ = (r + 1) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  have hmim : m '' (pt '' ann r) = G '' C := by
    rw [image_image, hC, image_image]
    exact image_congr hmann
  refine ⟨m, ⟨⟨?_, ?_, ?_, hmcont.mono ((image_mono subset_closure)), ?_⟩, hmcont.mono hptcl⟩,
    hmann, ?_⟩
  · exact ⟨pt_isOpenMap _ hann, (hringne.image pt), (isPreconnected_ring hr0.le).image _
      continuous_pt.continuousOn⟩
  · rw [hxreg]
    exact ⟨hGopen C hCo hCb, (hringne.image k).image G, hGCpre⟩
  · rw [hxreg, ← hmim]
    refine InjOn.bijOn_image ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hmann a ha, hmann b hb] at h
    exact congrArg pt (hring.inj ha hb (hGi (hring.maps ha).1 (hring.maps hb).1 h))
  · intro z hz _
    have hz' : z ∈ ann r := by
      obtain ⟨a, ha, h⟩ := hz
      exact OnePoint.coe_injective h ▸ ha
    have heq : localCoord m =ᶠ[𝓝 z] fval f ∘ k := by
      filter_upwards [hann.mem_nhds hz'] with w hw
      show value (m (pt w)) = fval f (k w)
      rw [hmann w hw]
      rfl
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    exact (hfd.differentiableAt (isOpen_ball.mem_nhds (hring.maps hz').1)).comp z
      (hkd.differentiableAt (hann.mem_nhds hz'))
  · intro z hz
    exact if_neg fun h => hz (by
      obtain ⟨a, ha, rfl⟩ := h
      exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt ha))

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem pole_mem_cut {x : AnnularCut} (h : x.outer.good) : pole ∈ cut ga gb x :=
  Or.inl (h.1 ▸ finish_mem_trace x.outer.paths.1)

/-- The chart of the outer domain, read on the closed disc. -/
theorem chart_data {x : AnnularCut} (h : x.outer.good) :
    ∃ f : Maps, DiskGood ga gb x f ∧ ∀ w : Ball, f w = x.outer.diskChart (pt (w : ℂ)) :=
  GAMarked.exists_chart ga gb x x.outer.diskChart (pole_mem_cut h) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1

/-- The points of the ring which approach the tip. -/
noncomputable def tipSeq (s d : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((d : ℂ) * Complex.I + ((s / (n + 2) : ℝ) : ℂ) - (s : ℂ))

theorem measurable_tipSeq (n : ℕ) : Measurable fun q : ℝ × ℝ => tipSeq q.1 q.2 n := by
  have h : Continuous fun q : ℝ × ℝ => tipSeq q.1 q.2 n := by
    unfold tipSeq
    fun_prop
  exact h.measurable

theorem tipSeq_mem {s d : ℝ} (hs : 0 < s) (n : ℕ) : tipSeq s d n ∈ ann (Real.exp (-s)) := by
  have hn : ‖tipSeq s d n‖ = Real.exp (s / (n + 2) - s) := by
    rw [tipSeq, Complex.norm_exp]
    congr 1
    rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add,
      Complex.ofReal_re, Complex.ofReal_re]
  have h1 : 0 < s / (n + 2) := div_pos hs (by positivity)
  have h2 : s / (n + 2) < s := div_lt_self hs (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  refine ⟨?_, ?_⟩
  · rw [hn]
    exact Real.exp_lt_exp.2 (by linarith)
  · rw [hn]
    exact Real.exp_lt_one_iff.2 (by linarith)

theorem tipSeq_tendsto (s d : ℝ) :
    Tendsto (tipSeq s d) atTop (𝓝 (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))) := by
  have h0 : Tendsto (fun n : ℕ => s / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => (((s / (n + 2) : ℝ)) : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp h0
  have h2 := (((tendsto_const_nhds (x := (d : ℂ) * Complex.I)).add h1).sub
    (tendsto_const_nhds (x := (s : ℂ)))).cexp
  rw [add_zero] at h2
  exact h2

/-- A map continuous on the closed ring is read at the tip along the sequence. -/
theorem tip_limit {s d : ℝ} (hs : 0 < s) {m : SphereMap}
    (hm : ContinuousOn m (closure (pt '' ann (Real.exp (-s))))) :
    Tendsto (fun n => m (pt (tipSeq s d n))) atTop
      (𝓝 (m (pt (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))))) := by
  have h1 : Tendsto (fun n => pt (tipSeq s d n)) atTop
      (𝓝[pt '' ann (Real.exp (-s))] pt (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_pt.tendsto _).comp (tipSeq_tendsto s d),
      Eventually.of_forall fun n => mem_image_of_mem pt (tipSeq_mem hs n)⟩
  have h2 : pt (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ))) ∈ closure (pt '' ann (Real.exp (-s))) :=
    mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 h1).1 (tendsto_nhdsWithin_iff.1 h1).2
  exact ((hm _ h2).mono subset_closure).tendsto.comp h1

theorem ring_forward' (x : AnnularCut) (hgood : x.outer.good) (hfill : x.fill ⊆ x.outer.region)
    (hfc : IsCompact x.fill) (hs : 0 < x.modulus)
    (hext : Extended x.map (pt '' AnnularCut.ring x.modulus) x.region)
    (htip : x.logPoint (x.driver * Complex.I) = x.stub.finish) (hfit : x.fits) :
    ∃ (f : Maps) (κ : Code), (x, f, κ) ∈ Gr ∧
      (∀ z ∈ ann (Real.exp (-x.modulus)), x.map (pt z) = f (clamp (kfun κ x.modulus z))) ∧
      UniformContinuousOn (kfun κ x.modulus) (ann (Real.exp (-x.modulus))) ∧
      Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
        (𝓝 x.stub.finish) ∧
      x.stub.start ∈ x.outer.region ∧ Disjoint x.stub.trace (cut ga gb x) := by
  have hstub : x.stub.trace ⊆ x.fill := fun q hq h => (connectedComponentIn_subset _ _ h) hq
  have hstart : x.stub.start ∈ x.fill := hstub (start_mem_trace _)
  obtain ⟨f, κ, hG, -, hval, huc⟩ := GAMarked.exists_code ga gb gc gs x x.outer.diskChart x.map
    (pole_mem_cut hgood) hgood.2.2.1 hgood.2.2.2.1 hgood.2.2.2.2.1 hgood.2.2.2.2.2.1 hs
    ⟨_, hstart⟩ hfill hfc hext hfit.1 hfit.2.2
  refine ⟨f, κ, hG, hval, huc, ?_, hfill hstart, ?_⟩
  · have := tip_limit hs (d := x.driver) (m := x.map) hext.2
    have h2 : x.map (pt (Complex.exp ((x.driver : ℂ) * Complex.I - (x.modulus : ℂ)))) =
        x.stub.finish := htip
    rw [h2] at this
    exact this.congr fun n => hval _ (tipSeq_mem hs n)
  · refine disjoint_left.2 fun q hq hqc => ?_
    exact (connectedComponentIn_subset _ _ (hfill (hstub hq))) hqc

/-! ### The ring map chosen by `AnnularCut.map` is the one of the code -/

/-- The property which `AnnularCut.map` asks for. -/
noncomputable def mapProp (x : AnnularCut) (f : SphereMap) : Prop :=
  Extended f (pt '' AnnularCut.ring x.modulus) x.region ∧
    Tendsto (fun w : ℂ => localCoord (InverseOn x.outer.diskChart disc)
        (value (f (pt (Complex.exp (w - (x.modulus : ℂ)))))))
      (𝓝[x.openStrip] (x.modulus : ℂ)) (𝓝 1) ∧
    ∀ z ∉ closure (pt '' AnnularCut.ring x.modulus), f z = pole

theorem map_eq_epsilon (x : AnnularCut) : x.map = Classical.epsilon (mapProp x) := rfl

theorem inverse_disc {D : SphereMap} {U : Region} (hD : Extended D disc U) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : InverseOn D disc (D (pt w)) = pt w := by
  have hmem : pt w ∈ disc := by
    unfold disc
    exact mem_image_of_mem pt hw
  have h : ∃ y, y ∈ disc ∧ D y = D (pt w) := ⟨pt w, hmem, rfl⟩
  have := Classical.epsilon_spec h
  exact hD.1.2.2.1.injOn this.1 hmem this.2

theorem strip_to_ring {s y : ℝ} (hs : 0 < s) :
    Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ)))
      (𝓝[strip s] ((s : ℂ) + y * Complex.I))
      (𝓝[ann (Real.exp (-s))] Complex.exp (y * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin fun w hw => ?_⟩
  · have h : Continuous fun w : ℂ => Complex.exp (w - (s : ℂ)) := by fun_prop
    have h2 := h.tendsto ((s : ℂ) + y * Complex.I)
    rw [add_sub_cancel_left] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · rw [hn]
      exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [hn]
      exact Real.exp_lt_one_iff.2 (by linarith [hw.2])

theorem ring_to_strip {s : ℝ} (hs : 0 < s) :
    Tendsto (fun z : ℂ => (s : ℂ) + Complex.log z) (𝓝[ann (Real.exp (-s))] 1)
      (𝓝[strip s] (s : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin fun z hz => ?_⟩
  · have h : ContinuousAt (fun z : ℂ => (s : ℂ) + Complex.log z) 1 :=
      continuousAt_const.add (continuousAt_clog Complex.one_mem_slitPlane)
    have h2 := h.tendsto
    rw [Complex.log_one, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz.1
    have h1 : -s < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt h0).2 hz.1
    have h2 : Real.log ‖z‖ < 0 := Real.log_neg h0 hz.2
    have h3 : ((s : ℂ) + Complex.log z).re = s + Real.log ‖z‖ := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.log_re]
    show ((s : ℂ) + Complex.log z).re ∈ Ioo 0 s
    rw [h3]
    exact ⟨by linarith, by linarith⟩

theorem ring_marked_pre (x : AnnularCut) (f : Maps) (κ : Code) (hG : (x, f, κ) ∈ Gr)
    (hgood : x.outer.good) (hst : x.stub.start ∈ x.outer.region) (hdisj : Disjoint x.stub.trace (cut ga gb x))
    (huc : UniformContinuousOn (kfun κ x.modulus) (ann (Real.exp (-x.modulus))))
    (htip : Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
      (𝓝 x.stub.finish)) :
    x.fill ⊆ x.outer.region ∧ IsCompact x.fill ∧ 0 < x.modulus ∧
      Extended x.map (pt '' AnnularCut.ring x.modulus) x.region ∧
      x.logPoint (x.driver * Complex.I) = x.stub.finish ∧ x.fits ∧
      (∀ z ∈ ann (Real.exp (-x.modulus)), x.map (pt z) = f (clamp (kfun κ x.modulus z))) := by
  obtain ⟨hfill, hfc, ⟨m, hB⟩, hxreg⟩ := ring_reverse x f κ hG hgood.1 hgood.2.1 hst hdisj huc
  obtain ⟨hp, hdk, han⟩ := hG
  change pole ∈ cut ga gb x at hp
  change DiskGood ga gb x f at hdk
  change AnnGood gc gs x f κ at han
  have hs : 0 < x.modulus := han.pos
  set s : ℝ := x.modulus with hsx
  set r : ℝ := Real.exp (-s) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set k : ℂ → ℂ := kfun κ s with hk
  set D := x.outer.diskChart with hD
  have hDe : Extended D disc (region ga gb x) := hgood.2.2.2.1
  have hfD : ∀ w : Ball, f w = D (pt (w : ℂ)) := by
    obtain ⟨g, hg, hgD⟩ := chart_data hgood
    rw [diskGood_unique hp hdk hg]
    exact hgD
  have hGD : ∀ w ∈ ball (0 : ℂ) 1, f (clamp w) = D (pt w) := fun w hw => by
    rw [hfD, clamp_of_mem (ball_subset_closedBall hw)]
  have hGpt : ∀ w ∈ ball (0 : ℂ) 1, f (clamp w) = pt (fval f w) := fun w hw =>
    (pt_fval hp hdk hw).symm
  have hfd := differentiableOn_fval hp hdk
  have hfi := injOn_fval hp hdk
  have hGi : InjOn (fun w => f (clamp w)) (ball 0 1) := by
    intro a ha b hb h
    simp only [hGpt a ha, hGpt b hb] at h
    exact hfi ha hb (OnePoint.coe_injective h)
  obtain ⟨ρ, hρ, hKρ, hring⟩ := ringGood han
  change RingGood (K gc x f) r k at hring
  set ρ' := max ρ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hKρ' : ∀ p ∈ K gc x f, ‖p‖ ≤ ρ' := fun p hp => (hKρ p hp).trans (le_max_left _ _)
  have hspec := image_spec (isCompact_K gc x f).isClosed hρ'1 hρ'0 hKρ' hr1 hring
  set C : Set ℂ := k '' ann r with hC
  have hCb : C ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hring.maps hz).1
  have hCo : IsOpen C := isOpen_image_of_injOn (isOpen_ann _) hring.holo hring.inj (isOpen_ann _) Subset.rfl
  -- the hole of the ring map
  set H : Set ℂ := closedBall 0 ρ' \ C with hH
  have hHC : ball (0 : ℂ) 1 \ H = C := by
    refine Subset.antisymm (fun w hw => ?_) fun w hw => ⟨hCb hw, fun h => h.2 hw⟩
    by_contra hwC
    refine hw.2 ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun h => ?_), hwC⟩
    exact hwC (hspec.2 ⟨h, mem_ball_zero_iff.1 hw.1⟩)
  have hHc : IsCompact H := (isCompact_closedBall _ _).diff hCo
  have hz₀ : ∃ z₀ ∈ ball (0 : ℂ) 1, f (clamp z₀) = x.stub.start := by
    have h : x.stub.start ∈ region ga gb x := hst
    rw [← image_disc hp hdk] at h
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩, h⟩ := h
    exact ⟨z₀, hz₀, (hGpt z₀ hz₀).trans h⟩
  obtain ⟨z₀, hz₀, hfz₀⟩ := hz₀
  have h0K : z₀ ∈ K gc x f :=
    ⟨ball_subset_closedBall hz₀, by rw [hfz₀]; exact start_mem_trace _⟩
  have hHne : H.Nonempty := by
    refine ⟨z₀, mem_closedBall_zero_iff.2 (hKρ' z₀ h0K), fun h => ?_⟩
    obtain ⟨z, hz, h0⟩ := h
    exact (hring.maps hz).2 (h0 ▸ h0K)
  have hHb : H ⊆ ball 0 1 := sdiff_subset.trans (closedBall_subset_ball hρ'1)
  have hHρ : ∀ p ∈ H, ‖p‖ ≤ ρ' := fun p hp => mem_closedBall_zero_iff.1 hp.1
  have hmk : ∀ z ∈ ann r, m (pt z) = D (pt (k z)) := fun z hz => by
    rw [hB.val z hz, hGD _ (hring.maps hz).1]
  have hinv : ∀ z ∈ ann r, localCoord (InverseOn D disc) (value (m (pt z))) = k z := by
    intro z hz
    have hkz := (hring.maps hz).1
    have h1 : pt (value (m (pt z))) = D (pt (k z)) := by
      rw [hB.val z hz, hGpt _ hkz]
      show pt (fval f (k z)) = D (pt (k z))
      rw [← hGpt _ hkz, hGD _ hkz]
    show value (InverseOn D disc (pt (value (m (pt z))))) = k z
    rw [h1, inverse_disc hDe hkz]
    rfl
  have hPm : mapProp x m := by
    refine ⟨hB.ext, ?_, hB.out⟩
    have h1 := strip_to_ring (y := 0) hs
    rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero] at h1
    refine (hring.base.comp h1).congr' ?_
    refine mem_of_superset self_mem_nhdsWithin fun w hw => ?_
    have hz : Complex.exp (w - (s : ℂ)) ∈ ann r := by
      have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      have hw' : w.re ∈ Ioo 0 s := hw
      exact ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith [hw'.1]),
        by rw [hn]; exact Real.exp_lt_one_iff.2 (by linarith [hw'.2])⟩
    exact (hinv _ hz).symm
  have hmap : m = x.map := by
    have hP' : mapProp x x.map := by
      rw [map_eq_epsilon]
      exact Classical.epsilon_spec ⟨m, hPm⟩
    set m' := x.map with hm'
    obtain ⟨⟨hext', hcl'⟩, hbase', hout'⟩ := hP'
    change IsUniformization m' (pt '' ann r) x.region at hext'
    change ContinuousOn m' (closure (pt '' ann r)) at hcl'
    obtain ⟨-, -, hbij', -, hdiff'⟩ := hext'
    set k' : ℂ → ℂ := fun z => Function.invFunOn (fval f) (ball 0 1) (value (m' (pt z))) with hk'
    have hk'spec : ∀ z ∈ ann r, k' z ∈ C ∧ f (clamp (k' z)) = m' (pt z) ∧
        value (m' (pt z)) ∈ fval f '' ball 0 1 := by
      intro z hz
      have h1 : m' (pt z) ∈ x.region := hbij'.mapsTo (mem_image_of_mem pt hz)
      rw [hxreg] at h1
      obtain ⟨w, hw, hwm⟩ := h1
      have hwb := hCb hw
      have hv : value (m' (pt z)) = fval f w := by
        rw [← hwm]
        rfl
      have h2 : k' z = w := by
        show Function.invFunOn (fval f) (ball 0 1) (value (m' (pt z))) = w
        rw [hv]
        exact hfi.leftInvOn_invFunOn hwb
      rw [h2]
      exact ⟨hw, hwm, w, hwb, hv.symm⟩
    have hk'C : ∀ z ∈ ann r, k' z ∈ C := fun z hz => (hk'spec z hz).1
    have hk'holo : DifferentiableOn ℂ k' (ann r) := by
      have h1 : DifferentiableOn ℂ (localCoord m') (ann r) := by
        intro z hz
        refine (hdiff' z (mem_image_of_mem pt hz) ?_).differentiableWithinAt
        rw [← (hk'spec z hz).2.1, hGpt _ (hCb (hk'C z hz))]
        exact OnePoint.coe_ne_infty _
      exact (differentiableOn_invFunOn isOpen_ball hfd hfi).comp h1 fun z hz => (hk'spec z hz).2.2
    have hk'inj : InjOn k' (ann r) := by
      intro a ha b hb h
      have h1 : m' (pt a) = m' (pt b) := by
        rw [← (hk'spec a ha).2.1, ← (hk'spec b hb).2.1, h]
      exact OnePoint.coe_injective
        (hbij'.injOn (mem_image_of_mem pt ha) (mem_image_of_mem pt hb) h1)
    have hk'im : k' '' ann r = C := by
      refine Subset.antisymm (image_subset_iff.2 hk'C) fun w hw => ?_
      have h1 : f (clamp w) ∈ x.region := by
        rw [hxreg]
        exact mem_image_of_mem (fun w => f (clamp w)) hw
      obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := hbij'.surjOn h1
      exact ⟨z, hz, hGi (hCb (hk'C z hz)) (hCb hw) ((hk'spec z hz).2.1.trans h2)⟩
    have hk'base : Tendsto k' (𝓝[ann r] 1) (𝓝 1) := by
      refine (hbase'.comp (ring_to_strip hs)).congr' (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
      have hz0 : z ≠ 0 := norm_pos_iff.1 (hr0.trans hz.1)
      have h1 : Complex.exp ((s : ℂ) + Complex.log z - (s : ℂ)) = z := by
        rw [add_sub_cancel_left, Complex.exp_log hz0]
      show localCoord (InverseOn D disc)
        (value (m' (pt (Complex.exp ((s : ℂ) + Complex.log z - (s : ℂ)))))) = k' z
      rw [h1]
      have hkz := hCb (hk'C z hz)
      have h2 : pt (value (m' (pt z))) = D (pt (k' z)) := by
        rw [← (hk'spec z hz).2.1, hGpt _ hkz]
        show pt (fval f (k' z)) = D (pt (k' z))
        rw [← hGpt _ hkz, hGD _ hkz]
      show value (InverseOn D disc (pt (value (m' (pt z))))) = k' z
      rw [h2, inverse_disc hDe hkz]
      rfl
    have hgoodk : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ann r) → InjOn g (ann r) → g '' ann r = C →
        Tendsto g (𝓝[ann r] 1) (𝓝 1) → GAUniq.RingGood H r g := by
      intro g hgh hgi hgim hgb
      have him : g '' ann r = ball 0 1 \ H := hgim.trans hHC.symm
      obtain ⟨ho, hi⟩ := GAMarked.edges hr0 hr1 hHc hHne hHb hgh hgi him hgb
      exact ⟨hgh, hgi, fun z hz => him ▸ mem_image_of_mem g hz, ho, hi, hgb⟩
    have heq : EqOn k' k (ann r) :=
      GAUniq.RingGood.unique hHc.isClosed hρ'1 hHρ hr0 hr1 (hgoodk k' hk'holo hk'inj hk'im hk'base)
        (hgoodk k hring.holo hring.inj rfl hring.base) hring.only
    have h1 : EqOn m m' (pt '' ann r) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hB.val z hz, ← (hk'spec z hz).2.1, heq hz]
    have h2 : EqOn m m' (closure (pt '' ann r)) :=
      h1.of_subset_closure hB.ext.2 hcl' subset_closure Subset.rfl
    funext q
    by_cases hq : q ∈ closure (pt '' ann r)
    · exact h2 hq
    · rw [hB.out q hq]
      exact (hout' q hq).symm
  have hval : ∀ z ∈ ann r, x.map (pt z) = f (clamp (k z)) := fun z hz => by
    rw [← hmap]
    exact hB.val z hz
  have hP : mapProp x x.map := hmap ▸ hPm
  refine ⟨hfill, hfc, hs, hP.1, ?_, ⟨hP.2.1, hP.2.2, fun y hy => ?_⟩, hval⟩
  · show x.map (pt (Complex.exp ((x.driver : ℂ) * Complex.I - (s : ℂ)))) = x.stub.finish
    have h1 := tip_limit hs (d := x.driver) (m := x.map) hP.1.2
    exact tendsto_nhds_unique h1 (htip.congr fun n => (hval _ (tipSeq_mem hs n)).symm)
  · set c : ℂ := Complex.exp ((y : ℂ) * Complex.I) with hc
    have hcn : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I y
    have hc1 : c ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      have h2 : y = n * (2 * π) := by
        have := congrArg Complex.im hn
        simpa using this
      have h3 : (0 : ℝ) < n * (2 * π) := h2 ▸ hy.1
      have h4 : (n : ℝ) * (2 * π) < 1 * (2 * π) := by
        rw [one_mul, ← h2]
        exact hy.2
      have h5 : (0 : ℝ) < n := pos_of_mul_pos_left h3 (by positivity)
      have h6 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h4 (by positivity)
      have h7 : 0 < n := by exact_mod_cast h5
      have h8 : n < 1 := by exact_mod_cast h6
      omega
    have hccl : c ∈ closure (ann r) := by
      have h1 := strip_to_ring (y := y) hs
      have : (𝓝[strip s] ((s : ℂ) + y * Complex.I)).NeBot := by
        have h2 : (s : ℂ) + y * Complex.I ∈ closure (strip s) := by
          have h3 : strip s = Ioo 0 s ×ℂ univ := by
            ext w
            simp [Lib.N79_1Edge.strip, Complex.mem_reProdIm]
          rw [h3, Complex.closure_reProdIm, closure_Ioo hs.ne, closure_univ,
            Complex.mem_reProdIm]
          simp [hs.le]
        exact mem_closure_iff_nhdsWithin_neBot.1 h2
      exact mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 h1).1 (tendsto_nhdsWithin_iff.1 h1).2
    have : (𝓝[ann r] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hccl
    obtain ⟨u, hu⟩ : ∃ u, Tendsto k (𝓝[ann r] c) (𝓝 u) := by
      have h1 : Cauchy (𝓝[ann r] c) := cauchy_nhds.mono nhdsWithin_le_nhds
      exact CompleteSpace.complete (h1.map_of_le huc inf_le_right)
    have hun : ‖u‖ = 1 := by
      refine le_antisymm ?_ (not_lt.1 fun h => ?_)
      · refine le_of_tendsto hu.norm (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
        exact (mem_ball_zero_iff.1 (hring.maps hz).1).le
      · obtain ⟨δ, hδ, ho⟩ := hring.outer ((1 - ‖u‖) / 2) (by linarith)
        have h1 : ∀ᶠ z in 𝓝[ann r] c, z ∈ ann r ∧ 1 - δ < ‖z‖ :=
          Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds
            ((isOpen_lt continuous_const continuous_norm).mem_nhds (show 1 - δ < ‖c‖ by rw [hcn]; linarith)))
        have h2 : 1 - (1 - ‖u‖) / 2 ≤ ‖u‖ :=
          ge_of_tendsto hu.norm (h1.mono fun z hz => (ho z hz.1 hz.2).le)
        linarith
    have hu1 : u ≠ 1 := fun h => hring.only c hcn hc1 (h ▸ hu)
    have huexp : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
      have := Complex.norm_mul_exp_arg_mul_I u
      rwa [hun, Complex.ofReal_one, one_mul] at this
    have harg : u.arg ≠ 0 := fun h => by
      rw [h, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at huexp
      exact hu1 huexp.symm
    have hlim : Tendsto x.diskLog (𝓝[x.openStrip] ((x.modulus : ℂ) + y * Complex.I)) (𝓝 u) := by
      refine (hu.comp (strip_to_ring (y := y) hs)).congr'
        (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
      have hw' : w.re ∈ Ioo 0 s := hw
      have hz : Complex.exp (w - (s : ℂ)) ∈ ann r := by
        have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
          rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
        exact ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith [hw'.1]),
          by rw [hn]; exact Real.exp_lt_one_iff.2 (by linarith [hw'.2])⟩
      show k (Complex.exp (w - (s : ℂ))) =
        localCoord (InverseOn D disc) (value (x.map (pt (Complex.exp (w - (s : ℂ))))))
      rw [← hmap]
      exact (hinv _ hz).symm
    have hπ := Real.pi_pos
    have h2π : fullTurn = 2 * π := rfl
    have hlo := Complex.neg_pi_lt_arg u
    have hhi := Complex.arg_le_pi u
    rcases lt_or_gt_of_ne harg with h | h
    · refine ⟨u.arg + 2 * π, ⟨by linarith, by rw [h2π]; linarith⟩, ?_⟩
      have h1 : cis (u.arg + 2 * π) = u := by
        unfold cis
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, huexp]
        push_cast
        rw [Complex.exp_two_pi_mul_I, mul_one]
      rw [h1]
      exact hlim
    · refine ⟨u.arg, ⟨h, by rw [h2π]; linarith⟩, ?_⟩
      have h1 : cis u.arg = u := huexp
      rw [h1]
      exact hlim

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### Dense sequences -/

theorem of_denseSeq {X : Type*} [TopologicalSpace X] [SeparableSpace X] [Nonempty X] {U T : Set X}
    (hU : IsOpen U) (hT : IsClosed T) (h : ∀ n, denseSeq X n ∈ U → denseSeq X n ∈ T) : U ⊆ T := by
  refine ((denseRange_denseSeq X).open_subset_closure_inter hU).trans (closure_minimal ?_ hT)
  rintro x ⟨hx, n, rfl⟩
  exact h n hx

/-! ### The strip in coordinates -/

instance : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace

instance : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩

abbrev Dom2 := Ioo (0 : ℝ) 1 × ℝ
abbrev PhiC := C(Dom2, ℂ)

noncomputable def wOf (s : ℝ) (p : Dom2) : ℂ := (((p.1 : ℝ) * s : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I

noncomputable def qOf (s : ℝ) (w : ℂ) : Dom2 := (proj (w.re / s), w.im)

theorem wOf_re (s : ℝ) (p : Dom2) : (wOf s p).re = (p.1 : ℝ) * s := by
  simp [wOf]

theorem wOf_im (s : ℝ) (p : Dom2) : (wOf s p).im = p.2 := by
  simp [wOf]

theorem continuous_wOf (s : ℝ) : Continuous (wOf s) := by
  unfold wOf
  fun_prop

theorem wOf_mem {s : ℝ} (hs : 0 < s) (p : Dom2) : wOf s p ∈ strip s := by
  show (wOf s p).re ∈ Ioo 0 s
  rw [wOf_re]
  exact ⟨mul_pos p.1.2.1 hs, mul_lt_of_lt_one_left hs p.1.2.2⟩

theorem div_mem {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ∈ strip s) : w.re / s ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hw.1 hs, (div_lt_one hs).2 hw.2⟩

theorem wOf_qOf {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ∈ strip s) : wOf s (qOf s w) = w := by
  have h : ((qOf s w).1 : ℝ) = w.re / s := proj_of_mem (div_mem hs hw)
  apply Complex.ext
  · rw [wOf_re, h, div_mul_cancel₀ _ hs.ne']
  · rw [wOf_im]
    rfl

theorem qOf_wOf {s : ℝ} (hs : 0 < s) (p : Dom2) : qOf s (wOf s p) = p := by
  refine Prod.ext (Subtype.ext ?_) (wOf_im s p)
  have h : (wOf s p).re / s = (p.1 : ℝ) := by rw [wOf_re, mul_div_cancel_right₀ _ hs.ne']
  show (proj ((wOf s p).re / s) : ℝ) = p.1
  rw [h, proj_of_mem p.1.2]

theorem continuousOn_qOf {s : ℝ} (hs : 0 < s) : ContinuousOn (qOf s) (strip s) := by
  refine ContinuousOn.prodMk ?_ Complex.continuous_im.continuousOn
  rw [continuousOn_iff_continuous_restrict]
  have h : (strip s).domRestrict (fun w => proj (w.re / s)) =
      fun w : strip s => (⟨(w : ℂ).re / s, div_mem hs w.2⟩ : Ioo (0 : ℝ) 1) := by
    funext w
    exact Subtype.ext (proj_of_mem (div_mem hs w.2))
  rw [h]
  exact ((Complex.continuous_re.comp continuous_subtype_val).div_const s).subtype_mk _

theorem isOpen_strip (s : ℝ) : IsOpen (strip s) := isOpen_Ioo.preimage Complex.continuous_re

theorem neBot_strip {s : ℝ} (hs : 0 < s) {c : ℂ} (hc : c.re ∈ Icc 0 s) : (𝓝[strip s] c).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h : strip s = Ioo 0 s ×ℂ univ := by
    ext w
    simp [Lib.N79_1Edge.strip, Complex.mem_reProdIm]
  rw [h, Complex.closure_reProdIm, closure_Ioo hs.ne, closure_univ, Complex.mem_reProdIm]
  exact ⟨hc, mem_univ _⟩

/-! ### Limits along the strip as Borel conditions -/

noncomputable def Near (s : ℝ) (Φ : PhiC) (c g : ℂ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i : ℕ, ‖wOf s (denseSeq Dom2 i) - c‖ < 1 / (n + 1) →
    ‖Φ (denseSeq Dom2 i) - g‖ ≤ 1 / (m + 1)

theorem near_iff {s : ℝ} (hs : 0 < s) {Φ : ℂ → ℂ} {Φc : PhiC} (h : ∀ p, Φc p = Φ (wOf s p))
    (c g : ℂ) : Tendsto Φ (𝓝[strip s] c) (𝓝 g) ↔ Near s Φc c g := by
  constructor
  · intro ht m
    obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht (1 / (m + 1)) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨n, fun i hi => ?_⟩
    have := hd (wOf_mem hs (denseSeq Dom2 i)) (by rw [dist_eq_norm]; exact hi.trans hn)
    rw [h, ← dist_eq_norm]
    exact this.le
  · intro hN
    refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := hN m
    refine ⟨1 / (n + 1), by positivity, fun {w} hw hd => ?_⟩
    have hsub : {p : Dom2 | ‖wOf s p - c‖ < 1 / (n + 1)} ⊆ {p : Dom2 | ‖Φc p - g‖ ≤ 1 / (m + 1)} :=
      of_denseSeq (isOpen_lt ((continuous_wOf s).sub continuous_const).norm continuous_const)
        (isClosed_le (Φc.continuous.sub continuous_const).norm continuous_const) hn
    have h1 : qOf s w ∈ {p : Dom2 | ‖wOf s p - c‖ < 1 / (n + 1)} := by
      show ‖wOf s (qOf s w) - c‖ < 1 / (n + 1)
      rw [wOf_qOf hs hw, ← dist_eq_norm]
      exact hd
    have h2 : ‖Φc (qOf s w) - g‖ ≤ 1 / (m + 1) := hsub h1
    rw [h, wOf_qOf hs hw, ← dist_eq_norm] at h2
    exact h2.trans_lt hm

noncomputable def segd (a b : ℝ) (w : ℂ) : ℝ := ‖w - ((max a (min w.im b) : ℝ) : ℂ) * Complex.I‖

theorem continuous_segd (a b : ℝ) : Continuous (segd a b) := by
  unfold segd
  fun_prop

theorem segd_on {a b y : ℝ} (hy : y ∈ Icc a b) : segd a b ((y : ℂ) * Complex.I) = 0 := by
  have h : ((y : ℂ) * Complex.I).im = y := by simp
  rw [segd, h, min_eq_left hy.2, max_eq_right hy.1, sub_self, norm_zero]

noncomputable def SegU (s a b : ℝ) (Φ : PhiC) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i j : ℕ, segd a b (wOf s (denseSeq Dom2 i)) < 1 / (n + 1) →
    segd a b (wOf s (denseSeq Dom2 j)) < 1 / (n + 1) →
    ‖wOf s (denseSeq Dom2 i) - wOf s (denseSeq Dom2 j)‖ < 1 / (n + 1) →
    ‖Φ (denseSeq Dom2 i) - Φ (denseSeq Dom2 j)‖ ≤ 1 / (m + 1)

noncomputable def SegV (s a b : ℝ) (Φ : PhiC) (dT : Sph → ℝ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i : ℕ, segd a b (wOf s (denseSeq Dom2 i)) < 1 / (n + 1) →
    dT (pt (Φ (denseSeq Dom2 i))) ≤ 1 / (m + 1)

theorem seg_iff {s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) {Φ : ℂ → ℂ} {Φc : PhiC}
    (h : ∀ p, Φc p = Φ (wOf s p)) (hΦ : ContinuousOn Φ (strip s)) {dT : Sph → ℝ} (hdc : Continuous dT)
    {Tr : Set Sph} (h0 : ∀ q, dT q = 0 ↔ q ∈ Tr) (hle : ∀ q, ∀ q' ∈ Tr, dT q ≤ dist q q')
    (hnn : ∀ q, 0 ≤ dT q) :
    (∀ y ∈ Icc a b, ∃ z, pt z ∈ Tr ∧ Tendsto Φ (𝓝[strip s] (y * Complex.I)) (𝓝 z)) ↔
      SegU s a b Φc ∧ SegV s a b Φc dT := by
  have hΦq : ∀ w ∈ strip s, Φc (qOf s w) = Φ w := fun w hw => by rw [h, wOf_qOf hs hw]
  constructor
  · intro H
    have key : ∀ m : ℕ, ∃ n : ℕ, ∀ w ∈ strip s, segd a b w < 1 / (n + 1) →
        dT (pt (Φ w)) ≤ 1 / (m + 1) ∧ ∀ w' ∈ strip s, ‖w - w'‖ < 1 / (n + 1) →
          ‖Φ w - Φ w'‖ ≤ 1 / (m + 1) := by
      intro m
      set ε : ℝ := 1 / (m + 1) with hε
      have hε0 : 0 < ε := by positivity
      have hloc : ∀ y ∈ Icc a b, ∃ δ > 0, ∃ z, pt z ∈ Tr ∧ ∀ w ∈ strip s,
          ‖w - (y : ℂ) * Complex.I‖ < δ → ‖Φ w - z‖ < ε / 2 ∧ dist (pt (Φ w)) (pt z) < ε := by
        intro y hy
        obtain ⟨z, hz, ht⟩ := H y hy
        have h1 : ∀ᶠ w in 𝓝[strip s] ((y : ℂ) * Complex.I), dist (Φ w) z < ε / 2 :=
          Metric.tendsto_nhds.1 ht _ (half_pos hε0)
        have h2 : ∀ᶠ w in 𝓝[strip s] ((y : ℂ) * Complex.I), dist (pt (Φ w)) (pt z) < ε :=
          Metric.tendsto_nhds.1 ((continuous_pt.tendsto z).comp ht) _ hε0
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
        refine ⟨δ, hδ, z, hz, fun w hw hd => ?_⟩
        have := hsub ⟨mem_ball_iff_norm.2 hd, hw⟩
        exact ⟨by rw [← dist_eq_norm]; exact this.1, this.2⟩
      choose! δ hδ z hz hd using hloc
      obtain ⟨t, ht, hcov⟩ := isCompact_Icc.elim_nhds_subcover (fun y => ball y (δ y / 4))
        fun y hy => ball_mem_nhds y (by have := hδ y hy; linarith)
      have htne : t.Nonempty := by
        have := hcov (left_mem_Icc.2 hab)
        obtain ⟨y, hy⟩ := mem_iUnion.1 this
        obtain ⟨hyt, -⟩ := mem_iUnion.1 hy
        exact ⟨y, hyt⟩
      set δ0 := t.inf' htne (fun y => δ y / 4) with hδ0
      have hδ0pos : 0 < δ0 := (Finset.lt_inf'_iff htne).2 fun y hy => by
        have := hδ y (ht y hy)
        linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ0pos
      refine ⟨n, fun w hw hseg => ?_⟩
      set y0 := max a (min w.im b) with hy0
      have hy0m : y0 ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
      obtain ⟨y, hy⟩ := mem_iUnion.1 (hcov hy0m)
      obtain ⟨hyt, hyb⟩ := mem_iUnion.1 hy
      have hym := ht y hyt
      have hδy := hδ y hym
      have hδle : δ0 ≤ δ y / 4 := Finset.inf'_le _ hyt
      have hw1 : ‖w - (y : ℂ) * Complex.I‖ < δ y / 2 := by
        have h1 : ‖w - (y0 : ℂ) * Complex.I‖ < δ0 := hseg.trans hn
        have h2 : ‖(y0 : ℂ) * Complex.I - (y : ℂ) * Complex.I‖ < δ y / 4 := by
          rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, ← Real.dist_eq]
          exact hyb
        have h3 := norm_sub_le_norm_sub_add_norm_sub w ((y0 : ℂ) * Complex.I) ((y : ℂ) * Complex.I)
        linarith
      have h1 := hd y hym w hw (by linarith)
      refine ⟨(hle _ _ (hz y hym)).trans h1.2.le, fun w' hw' hww => ?_⟩
      have h2 : ‖w' - (y : ℂ) * Complex.I‖ < δ y := by
        have h3 := norm_sub_le_norm_sub_add_norm_sub w' w ((y : ℂ) * Complex.I)
        rw [norm_sub_rev w' w] at h3
        have h4 := hww.trans hn
        linarith
      have h3 := (hd y hym w' hw' h2).1
      have h4 := norm_sub_le_norm_sub_add_norm_sub (Φ w) (z y) (Φ w')
      rw [norm_sub_rev (z y)] at h4
      linarith [h1.1]
    constructor
    · intro m
      obtain ⟨n, hn⟩ := key m
      refine ⟨n, fun i j hi _ hij => ?_⟩
      rw [h, h]
      exact (hn _ (wOf_mem hs _) hi).2 _ (wOf_mem hs _) hij
    · intro m
      obtain ⟨n, hn⟩ := key m
      refine ⟨n, fun i hi => ?_⟩
      rw [h]
      exact (hn _ (wOf_mem hs _) hi).1
  · rintro ⟨HU, HV⟩ y hy
    set c : ℂ := (y : ℂ) * Complex.I with hc
    have : (𝓝[strip s] c).NeBot := neBot_strip hs (by simp [hc, hs.le])
    have hseg : ∀ n : ℕ, ∀ᶠ w in 𝓝[strip s] c, w ∈ strip s ∧ segd a b w < 1 / (n + 1) ∧
        ‖w - c‖ < 1 / (n + 1) / 2 := by
      intro n
      have h1 : ∀ᶠ w in 𝓝 c, segd a b w < 1 / (n + 1) := by
        refine (continuous_segd a b).continuousAt.eventually_lt_const ?_
        rw [hc, segd_on hy]
        positivity
      have h2 : ∀ᶠ w in 𝓝 c, ‖w - c‖ < 1 / (n + 1) / 2 := by
        filter_upwards [ball_mem_nhds c (show (0 : ℝ) < 1 / (n + 1) / 2 by positivity)] with w hw
        exact mem_ball_iff_norm.1 hw
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.and h2)] with w hw h12
      exact ⟨hw, h12⟩
    have hU : ∀ m n : ℕ, (∀ i j : ℕ, segd a b (wOf s (denseSeq Dom2 i)) < 1 / (n + 1) →
        segd a b (wOf s (denseSeq Dom2 j)) < 1 / (n + 1) →
        ‖wOf s (denseSeq Dom2 i) - wOf s (denseSeq Dom2 j)‖ < 1 / (n + 1) →
        ‖Φc (denseSeq Dom2 i) - Φc (denseSeq Dom2 j)‖ ≤ 1 / (m + 1)) →
        ∀ w ∈ strip s, ∀ w' ∈ strip s, segd a b w < 1 / (n + 1) → segd a b w' < 1 / (n + 1) →
          ‖w - w'‖ < 1 / (n + 1) → ‖Φ w - Φ w'‖ ≤ 1 / (m + 1) := by
      intro m n hn w hw w' hw' h1 h2 h3
      set U : Set (Dom2 × Dom2) := {p | segd a b (wOf s p.1) < 1 / (n + 1) ∧
        segd a b (wOf s p.2) < 1 / (n + 1) ∧ ‖wOf s p.1 - wOf s p.2‖ < 1 / (n + 1)} with hUd
      set T : Set (Dom2 × Dom2) := {p | ‖Φc p.1 - Φc p.2‖ ≤ 1 / (m + 1)} with hTd
      have c1 : Continuous fun p : Dom2 × Dom2 => wOf s p.1 := (continuous_wOf s).comp continuous_fst
      have c2 : Continuous fun p : Dom2 × Dom2 => wOf s p.2 := (continuous_wOf s).comp continuous_snd
      have hUo : IsOpen U :=
        (isOpen_lt ((continuous_segd a b).comp c1) continuous_const).inter
          ((isOpen_lt ((continuous_segd a b).comp c2) continuous_const).inter
            (isOpen_lt (c1.sub c2).norm continuous_const))
      have hTc : IsClosed T := isClosed_le ((Φc.continuous.comp continuous_fst).sub
        (Φc.continuous.comp continuous_snd)).norm continuous_const
      have hsub : U ⊆ T := by
        have hd := (denseRange_denseSeq Dom2).prodMap (denseRange_denseSeq Dom2)
        refine (hd.open_subset_closure_inter hUo).trans (closure_minimal ?_ hTc)
        rintro _ ⟨hx, ⟨i, j⟩, rfl⟩
        exact hn i j hx.1 hx.2.1 hx.2.2
      have hm : (qOf s w, qOf s w') ∈ U := by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [wOf_qOf hs hw, wOf_qOf hs hw'] <;> assumption
      have := hsub hm
      change ‖Φc (qOf s w) - Φc (qOf s w')‖ ≤ 1 / (m + 1) at this
      rwa [hΦq w hw, hΦq w' hw'] at this
    have hcauchy : Cauchy (map Φ (𝓝[strip s] c)) := by
      refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn⟩ := HU m
      refine ⟨_, image_mem_map (hseg n), ?_⟩
      rintro _ ⟨w, ⟨hw, h1, h1'⟩, rfl⟩ _ ⟨w', ⟨hw', h2, h2'⟩, rfl⟩
      have h3 : ‖w - w'‖ < 1 / (n + 1) := by
        have := norm_sub_le_norm_sub_add_norm_sub w c w'
        rw [norm_sub_rev c w'] at this
        linarith
      rw [dist_eq_norm]
      exact (hU m n hn w hw w' hw' h1 h2 h3).trans_lt hm
    obtain ⟨z, hz⟩ := CompleteSpace.complete hcauchy
    have hz' : Tendsto Φ (𝓝[strip s] c) (𝓝 z) := hz
    refine ⟨z, (h0 _).1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hnn _)), hz'⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := HV m
    have hsub : {p : Dom2 | segd a b (wOf s p) < 1 / (n + 1)} ⊆
        {p : Dom2 | dT (pt (Φc p)) ≤ 1 / (m + 1)} :=
      of_denseSeq (isOpen_lt ((continuous_segd a b).comp (continuous_wOf s)) continuous_const)
        (isClosed_le (hdc.comp (continuous_pt.comp Φc.continuous)) continuous_const) hn
    have hlim : Tendsto (fun w => dT (pt (Φ w))) (𝓝[strip s] c) (𝓝 (dT (pt z))) :=
      ((hdc.comp continuous_pt).tendsto z).comp hz'
    have hbound : dT (pt z) ≤ 1 / (m + 1) := by
      refine le_of_tendsto hlim ((hseg n).mono fun w hw => ?_)
      have h1 : qOf s w ∈ {p : Dom2 | segd a b (wOf s p) < 1 / (n + 1)} := by
        show segd a b (wOf s (qOf s w)) < 1 / (n + 1)
        rw [wOf_qOf hs hw.1]
        exact hw.2.1
      have h2 : dT (pt (Φc (qOf s w))) ≤ 1 / (m + 1) := hsub h1
      rwa [hΦq w hw.1] at h2
    linarith

/-! ### Traces of the two sides -/

noncomputable def dTwo (c c' : unitInterval → Sph) (q : Sph) : ℝ := min (infDist q (range c)) (infDist q (range c'))

theorem dTwo_continuous (c c' : unitInterval → Sph) : Continuous (dTwo c c') :=
  (continuous_infDist_pt _).min (continuous_infDist_pt _)

theorem dTwo_nonneg (c c' : unitInterval → Sph) (q : Sph) : 0 ≤ dTwo c c' q :=
  le_min infDist_nonneg infDist_nonneg

theorem dTwo_le (c c' : unitInterval → Sph) (q q' : Sph) (h : q' ∈ range c ∪ range c') :
    dTwo c c' q ≤ dist q q' := by
  rcases h with h | h
  · exact (min_le_left _ _).trans (infDist_le_dist_of_mem h)
  · exact (min_le_right _ _).trans (infDist_le_dist_of_mem h)

theorem dTwo_zero {c c' : unitInterval → Sph} (hc : Continuous c) (hc' : Continuous c') (q : Sph) :
    dTwo c c' q = 0 ↔ q ∈ range c ∪ range c' := by
  have h1 : q ∈ range c ↔ infDist q (range c) = 0 :=
    (isCompact_range hc).isClosed.mem_iff_infDist_zero (range_nonempty c)
  have h2 : q ∈ range c' ↔ infDist q (range c') = 0 :=
    (isCompact_range hc').isClosed.mem_iff_infDist_zero (range_nonempty c')
  rw [mem_union, h1, h2, dTwo]
  have a := infDist_nonneg (x := q) (s := range c)
  have b := infDist_nonneg (x := q) (s := range c')
  constructor
  · intro h
    rcases le_total (infDist q (range c)) (infDist q (range c')) with h3 | h3
    · exact Or.inl (by rwa [min_eq_left h3] at h)
    · exact Or.inr (by rwa [min_eq_right h3] at h)
  · rintro (h | h)
    · rw [h, min_eq_left b]
    · rw [h, min_eq_right a]

theorem infDist_range_eq {c : unitInterval → Sph} (hc : Continuous c) (q : Sph) :
    infDist q (range c) = ⨅ n : ℕ, dist q (c (denseSeq unitInterval n)) := by
  have hbdd : BddBelow (range fun n : ℕ => dist q (c (denseSeq unitInterval n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  refine le_antisymm (le_ciInf fun n => infDist_le_dist_of_mem (mem_range_self _)) ?_
  refine (le_infDist (range_nonempty c)).2 ?_
  rintro _ ⟨u, rfl⟩
  have hsub : (univ : Set unitInterval) ⊆
      {v | (⨅ n : ℕ, dist q (c (denseSeq unitInterval n))) ≤ dist q (c v)} :=
    of_denseSeq isOpen_univ (isClosed_le continuous_const (continuous_const.dist hc))
      fun n _ => ciInf_le hbdd n
  exact hsub (mem_univ u)

theorem finish_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    (Curve.ofFun F).finish = F 1 := by
  have h : Curve.ofFun F = Curve.ofRaw ⟨unitInterval.restrict F, hF.restrict⟩ :=
    IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
  rw [h, IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
  rfl

theorem finish_map (c : Curve) {g : Sph → Sph} (hg : Continuous g) : (c.map g).finish = g c.finish :=
  finish_ofFun (hg.comp (continuous_run c)).continuousOn

theorem start_map (c : Curve) {g : Sph → Sph} (hg : Continuous g) : (c.map g).start = g c.start :=
  IGBlueprint.Lib.N4_3Rep.start_ofFun (hg.comp (continuous_run c)).continuousOn

theorem trace_join {a b : Curve} (h : a.finish = b.start) : (a.join b).trace = a.trace ∪ b.trace := by
  rw [IGBlueprint.Lib.N1_1J.join_eq,
    IGBlueprint.Lib.N30_2Trace.trace_ofFun (IGBlueprint.Lib.N1_1J.continuous_joinF h).continuousOn]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨t, ht, rfl⟩
    unfold IGBlueprint.Lib.N1_1J.joinF
    split_ifs with h1
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    unfold IGBlueprint.Lib.N1_1J.joinF
    rw [if_pos (by linarith [hu.2])]
    congr 1
    ring
  · rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      unfold IGBlueprint.Lib.N1_1J.joinF
      rw [if_pos le_rfl, ← h0]
      have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h1]
      exact h
    · refine ⟨(u + 1) / 2, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
      unfold IGBlueprint.Lib.N1_1J.joinF
      rw [if_neg (by linarith)]
      congr 1
      ring

noncomputable def side1 (I : AnnularCut) (t : unitInterval) : Sph :=
  pt (((I.force + (t : ℝ) * (I.driver - I.force) : ℝ) : ℂ) * Complex.I)

noncomputable def side3 (I : AnnularCut) (t : unitInterval) : Sph :=
  pt (((I.force + (t : ℝ) * (I.driver + fullTurn - I.force) : ℝ) : ℂ) * Complex.I)

noncomputable def side2 (A : Curve) (T : ℝ) (t : unitInterval) : Sph := A.run (T * t)

noncomputable def side4 (A : Curve) (T : ℝ) (t : unitInterval) : Sph := atInfinity (deck 1) (A.run (T * t))

theorem continuous_mulI : Continuous (atInfinity fun z : ℂ => z * Complex.I) :=
  (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous

theorem continuous_deck1 : Continuous (atInfinity (deck 1)) :=
  (Homeomorph.addRight ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I)).onePointCongr.continuous

theorem continuous_side1 (I : AnnularCut) : Continuous (side1 I) := by
  refine continuous_pt.comp ?_
  fun_prop

theorem continuous_side3 (I : AnnularCut) : Continuous (side3 I) := by
  refine continuous_pt.comp ?_
  fun_prop

theorem continuous_side2 (A : Curve) (T : ℝ) : Continuous (side2 A T) :=
  (continuous_run A).comp (continuous_const.mul continuous_subtype_val)

theorem continuous_side4 (A : Curve) (T : ℝ) : Continuous (side4 A T) :=
  continuous_deck1.comp (continuous_side2 A T)

theorem line_side (x y : ℝ) :
    ((linePiece x y).map (atInfinity fun z => z * Complex.I)).trace =
      range (fun t : unitInterval => pt (((x + (t : ℝ) * (y - x) : ℝ) : ℂ) * Complex.I)) ∧
    ((linePiece x y).map (atInfinity fun z => z * Complex.I)).finish = pt ((y : ℂ) * Complex.I) := by
  have hF : ContinuousOn (fun t : ℝ => realPt (x + t * (y - x))) unitInterval := by
    refine (continuous_pt.comp ?_).continuousOn
    fun_prop
  refine ⟨?_, ?_⟩
  · rw [IGBlueprint.Lib.N30_2Trace.trace_map _ continuous_mulI, linePiece,
      IGBlueprint.Lib.N30_2Trace.trace_ofFun hF, image_image, image_eq_range]
    rfl
  · rw [finish_map _ continuous_mulI, linePiece, finish_ofFun hF]
    have h : x + 1 * (y - x) = y := by ring
    rw [h]
    rfl

theorem part_trace_side (A : Curve) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (A.part 0 T).trace = range (side2 A T) := by
  rw [IGBlueprint.Lib.N15_1.trace_part A le_rfl hT0 hT1]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hT0 with h | h
    · have : u = 0 := le_antisymm (h ▸ hu.2) hu.1
      exact ⟨0, by simp [side2, this]⟩
    · refine ⟨⟨u / T, div_nonneg hu.1 hT0, (div_le_one h).2 hu.2⟩, ?_⟩
      show A.run (T * (u / T)) = A.run u
      rw [mul_div_cancel₀ _ h.ne']
  · rintro _ ⟨t, rfl⟩
    exact ⟨T * t, ⟨mul_nonneg hT0 t.2.1, mul_le_of_le_one_right hT0 t.2.2⟩, rfl⟩

theorem piece_traces (I : AnnularCut) (A : Curve) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hA : A.start = pt ((I.driver : ℂ) * Complex.I)) :
    (I.pieces (A.part 0 T) true).1.trace = range (side1 I) ∪ range (side2 A T) ∧
      (I.pieces (A.part 0 T) true).2.trace = range (side3 I) ∪ range (side4 A T) := by
  have hstart : (A.part 0 T).start = pt ((I.driver : ℂ) * Complex.I) := by
    rw [IGBlueprint.Lib.N1_1J.part_start]
    exact hA
  have h1 := line_side I.force I.driver
  have h3 := line_side I.force (I.driver + fullTurn)
  have j1 : ((linePiece I.force I.driver).map (atInfinity fun z => z * Complex.I)).finish =
      (A.part 0 T).start := h1.2.trans hstart.symm
  have j3 : ((linePiece I.force (I.driver + fullTurn)).map
      (atInfinity fun z => z * Complex.I)).finish = (liftShift (A.part 0 T) 1).start := by
    rw [h3.2]
    show _ = ((A.part 0 T).map (atInfinity (deck 1))).start
    rw [start_map _ continuous_deck1, hstart]
    show _ = pt (deck 1 ((I.driver : ℂ) * Complex.I))
    congr 1
    unfold deck
    push_cast
    ring
  have e1 : (I.pieces (A.part 0 T) true).1 =
      ((linePiece I.force I.driver).map (atInfinity fun z => z * Complex.I)).join (A.part 0 T) := rfl
  have e2 : (I.pieces (A.part 0 T) true).2 =
      ((linePiece I.force (I.driver + fullTurn)).map (atInfinity fun z => z * Complex.I)).join
        (liftShift (A.part 0 T) 1) := rfl
  refine ⟨?_, ?_⟩
  · rw [e1, trace_join j1, h1.1, part_trace_side A hT0 hT1]
    rfl
  · rw [e2, trace_join j3, h3.1]
    congr 1
    show ((A.part 0 T).map (atInfinity (deck 1))).trace = _
    rw [IGBlueprint.Lib.N30_2Trace.trace_map _ continuous_deck1, part_trace_side A hT0 hT1,
      ← range_comp]
    rfl

/-! ### The logarithmic coordinate of a marked cut -/

noncomputable def shiftIn (s : ℝ) (w : ℂ) (m : ℕ) : ℂ := w + (((s - w.re) / (m + 2) : ℝ) : ℂ)

theorem shiftIn_tendsto (s : ℝ) (w : ℂ) : Tendsto (shiftIn s w) atTop (𝓝 w) := by
  have h0 : Tendsto (fun n : ℕ => (s - w.re) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp h0
  have h2 := (tendsto_const_nhds (x := w)).add h1
  rw [Complex.ofReal_zero, add_zero] at h2
  exact h2

theorem shiftIn_mem {s : ℝ} {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re < s) (m : ℕ) :
    shiftIn s w m ∈ strip s := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : 0 < (s - w.re) / (m + 2) := div_pos (by linarith) (by linarith)
  have h3 : (s - w.re) / (m + 2) < s - w.re := div_lt_self (by linarith) (by linarith)
  show (shiftIn s w m).re ∈ Ioo 0 s
  have h4 : (shiftIn s w m).re = w.re + (s - w.re) / (m + 2) := by
    simp only [shiftIn, Complex.add_re, Complex.ofReal_re]
  rw [h4]
  exact ⟨by linarith, by linarith⟩

theorem exp_mem_ann {s : ℝ} {w : ℂ} (hw : w ∈ strip s) :
    Complex.exp (w - (s : ℂ)) ∈ ann (Real.exp (-s)) := by
  have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  have h1 : 0 < w.re := hw.1
  have h2 : w.re < s := hw.2
  exact ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith),
    by rw [hn]; exact Real.exp_lt_one_iff.2 (by linarith)⟩

theorem exp_shift_within {s : ℝ} {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re < s) :
    Tendsto (fun m => pt (Complex.exp (shiftIn s w m - (s : ℂ)))) atTop
      (𝓝[pt '' ann (Real.exp (-s))] pt (Complex.exp (w - (s : ℂ)))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m =>
    mem_image_of_mem pt (exp_mem_ann (shiftIn_mem h0 h1 m))⟩
  have h : Continuous fun z : ℂ => pt (Complex.exp (z - (s : ℂ))) := by
    refine continuous_pt.comp ?_
    fun_prop
  exact (h.tendsto w).comp (shiftIn_tendsto s w)

theorem logPoint_facts (I : AnnularCut) (hI : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus))))) :
    ContinuousOn I.logPoint {w : ℂ | 0 ≤ w.re ∧ w.re < I.modulus} ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re < I.modulus →
        Tendsto (fun m => I.logPoint (shiftIn I.modulus w m)) atTop (𝓝 (I.logPoint w)) := by
  have hmem : ∀ w : ℂ, 0 ≤ w.re → w.re < I.modulus →
      pt (Complex.exp (w - (I.modulus : ℂ))) ∈ closure (pt '' ann (Real.exp (-I.modulus))) :=
    fun w h0 h1 => mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 (exp_shift_within h0 h1)).1
      (tendsto_nhdsWithin_iff.1 (exp_shift_within h0 h1)).2
  refine ⟨?_, fun w h0 h1 => ?_⟩
  · have h : Continuous fun z : ℂ => pt (Complex.exp (z - (I.modulus : ℂ))) := by
      refine continuous_pt.comp ?_
      fun_prop
    exact hI.comp h.continuousOn fun w hw => hmem w hw.1 hw.2
  · exact ((hI _ (hmem w h0 h1)).mono subset_closure).tendsto.comp (exp_shift_within h0 h1)

/-! ### The Borel conditions -/

noncomputable def UCk (κ : Code) (s : ℝ) : Prop :=
  ∀ n : ℕ, ∃ i : ℕ, ∀ a b : ℕ,
    ‖unplace s (denseSeq Dom a) - unplace s (denseSeq Dom b)‖ < 1 / (i + 1) →
      ‖κ (denseSeq Dom a) - κ (denseSeq Dom b)‖ ≤ 1 / (n + 1)

theorem uc_iff {κ : Code} {s : ℝ} (hs : 0 < s) :
    UniformContinuousOn (kfun κ s) (ann (Real.exp (-s))) ↔ UCk κ s := by
  have hcu : Continuous (unplace s) := by
    unfold unplace
    fun_prop
  have hk : ∀ p : Dom, kfun κ s (unplace s p) = κ p := fun p => by
    unfold kfun
    rw [(unplace_spec hs p).2]
  constructor
  · intro h n
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 h (1 / (n + 1)) (by positivity)
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
    refine ⟨i, fun a b hab => ?_⟩
    have := hd _ (unplace_spec hs (denseSeq Dom a)).1 _ (unplace_spec hs (denseSeq Dom b)).1
      (by rw [dist_eq_norm]; exact hab.trans hi)
    rw [hk, hk, dist_eq_norm] at this
    exact this.le
  · intro h
    refine Metric.uniformContinuousOn_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, hi⟩ := h n
    refine ⟨1 / (i + 1), by positivity, fun z hz z' hz' hd => ?_⟩
    set U : Set (Dom × Dom) := {p | ‖unplace s p.1 - unplace s p.2‖ < 1 / (i + 1)} with hUd
    set T : Set (Dom × Dom) := {p | ‖κ p.1 - κ p.2‖ ≤ 1 / (n + 1)} with hTd
    have hUo : IsOpen U :=
      isOpen_lt ((hcu.comp continuous_fst).sub (hcu.comp continuous_snd)).norm continuous_const
    have hTc : IsClosed T := isClosed_le
      ((κ.continuous.comp continuous_fst).sub (κ.continuous.comp continuous_snd)).norm
      continuous_const
    have hsub : U ⊆ T := by
      have hdd := (denseRange_denseSeq Dom).prodMap (denseRange_denseSeq Dom)
      refine (hdd.open_subset_closure_inter hUo).trans (closure_minimal ?_ hTc)
      rintro _ ⟨hx, ⟨a, b⟩, rfl⟩
      exact hi a b hx
    have hm : (place s z, place s z') ∈ U := by
      show ‖unplace s (place s z) - unplace s (place s z')‖ < 1 / (i + 1)
      rw [unplace_place hs hz, unplace_place hs hz', ← dist_eq_norm]
      exact hd
    have h2 : ‖κ (place s z) - κ (place s z')‖ ≤ 1 / (n + 1) := hsub hm
    rw [dist_eq_norm]
    exact h2.trans_lt hn

theorem disjoint_iff_far (x : AnnularCut) :
    Disjoint x.stub.trace (cut ga gb x) ↔ ∃ n : ℕ, ∀ i : ℕ,
      1 / ((n : ℝ) + 1) ≤ infDist ((ga x).run (denseSeq unitInterval i)) x.stub.trace ∧
      1 / ((n : ℝ) + 1) ≤ infDist ((gb x).run (denseSeq unitInterval i)) x.stub.trace := by
  have hne : x.stub.trace.Nonempty := ⟨_, start_mem_trace _⟩
  constructor
  · intro h
    have hc : IsCompact (cut ga gb x) := (isCompact_trace _).union (isCompact_trace _)
    have hcne : (cut ga gb x).Nonempty := ⟨_, Or.inl (start_mem_trace (ga x))⟩
    obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn hcne (continuous_infDist_pt x.stub.trace).continuousOn
    have hpos : 0 < infDist q x.stub.trace :=
      ((isClosed_trace x.stub).notMem_iff_infDist_pos hne).1 fun h' => disjoint_left.1 h h' hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hrun : ∀ (A : Curve) (i : ℕ), A.run (denseSeq unitInterval i) ∈ A.trace := fun A i =>
      ⟨_, (denseSeq unitInterval i).2, rfl⟩
    exact ⟨n, fun i => ⟨hn.le.trans (hmin (Or.inl (hrun _ i))), hn.le.trans (hmin (Or.inr (hrun _ i)))⟩⟩
  · rintro ⟨n, hn⟩
    have key : ∀ A : Curve, (∀ i : ℕ, 1 / ((n : ℝ) + 1) ≤
        infDist (A.run (denseSeq unitInterval i)) x.stub.trace) → ∀ q ∈ A.trace, q ∉ x.stub.trace := by
      intro A hA q hq hqs
      obtain ⟨u, hu, rfl⟩ := hq
      obtain ⟨v, rfl⟩ : ∃ v : unitInterval, (v : ℝ) = u := ⟨⟨u, hu⟩, rfl⟩
      have hsub : (univ : Set unitInterval) ⊆
          {v : unitInterval | 1 / ((n : ℝ) + 1) ≤ infDist (A.run v) x.stub.trace} :=
        of_denseSeq isOpen_univ (isClosed_le continuous_const ((continuous_infDist_pt _).comp
          ((continuous_run A).comp continuous_subtype_val))) fun i _ => hA i
      have h1 : 1 / ((n : ℝ) + 1) ≤ infDist (A.run v) x.stub.trace := by
        have := hsub (mem_univ v)
        exact this
      rw [infDist_zero_of_mem hqs] at h1
      exact absurd h1 (not_le.2 (by positivity))
    refine disjoint_left.2 fun q hqs hq => ?_
    rcases hq with hq | hq
    · exact key _ (fun i => (hn i).1) q hq hqs
    · exact key _ (fun i => (hn i).2) q hq hqs

/-- The conditions on the code of a cut under which the cut is marked, apart from the ray. -/
noncomputable def CondE (x : AnnularCut) (f : Maps) (κ : Code) : Prop :=
  x.stub.start = pt 0 ∧
  (∃ n : ℕ, ∀ i : ℕ,
    1 / ((n : ℝ) + 1) ≤ infDist ((ga x).run (denseSeq unitInterval i)) x.stub.trace ∧
    1 / ((n : ℝ) + 1) ≤ infDist ((gb x).run (denseSeq unitInterval i)) x.stub.trace) ∧
  UCk κ x.modulus ∧
  Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
    (𝓝 x.stub.finish) ∧
  x.force - x.driver ∈ Icc 0 fullTurn

/-- The logarithmic coordinate read from a code. -/
noncomputable def logCode (f : Maps) (κ : Code) (s : ℝ) (z : ℂ) : Sph :=
  f (clamp (kfun κ s (Complex.exp (z - (s : ℂ)))))

noncomputable def box (k : ℕ) : Set Dom2 :=
  {p | 1 / ((k : ℝ) + 3) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 - 1 / ((k : ℝ) + 3) ∧ |p.2| < k + 1}

/-- The stub of the new cut and the parameter at which the line is stopped. -/
noncomputable def CondG (I : AnnularCut) (A : Curve) (J : AnnularCut) (t0 T : ℝ) (G : RawCurve)
    (fI : Maps) (κI : Code) : Prop :=
  t0 ∈ Icc (0 : ℝ) 1 ∧ J.stub.part 0 t0 = I.stub ∧ I.stub ≠ J.stub ∧ T ∈ Ioo (0 : ℝ) 1 ∧
  (∀ n : ℕ, Tendsto (fun m => logCode fI κI I.modulus
      (shiftIn I.modulus (value (A.run (T * (denseSeq unitInterval n : ℝ)))) m)) atTop
    (𝓝 (G (denseSeq unitInterval n)))) ∧
  J.stub = I.stub.join (Curve.ofRaw G)

/-- The strip map. -/
noncomputable def CondP (I : AnnularCut) (A : Curve) (J : AnnularCut) (T : ℝ) (Φ : PhiC)
    (fI : Maps) (κI : Code) (fJ : Maps) (κJ : Code) : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, ∀ i : ℕ, denseSeq Dom2 i ∈ box k →
    (Φ (denseSeq Dom2 i)).re ∈ Icc (I.modulus / (n + 2)) (I.modulus - I.modulus / (n + 2))) ∧
  (∀ i : ℕ, logCode fI κI I.modulus (Φ (denseSeq Dom2 i)) =
    logCode fJ κJ J.modulus (wOf J.modulus (denseSeq Dom2 i))) ∧
  Near J.modulus Φ (J.modulus : ℂ) (I.modulus : ℂ) ∧
  Near J.modulus Φ ((J.driver : ℂ) * Complex.I) (value (A.run T)) ∧
  (SegU J.modulus J.driver J.force Φ ∧
    SegV J.modulus J.driver J.force Φ (dTwo (side1 I) (side2 A T))) ∧
  (SegU J.modulus J.force (J.driver + fullTurn) Φ ∧
    SegV J.modulus J.force (J.driver + fullTurn) Φ (dTwo (side3 I) (side4 A T)))

theorem isOpen_box (k : ℕ) : IsOpen (box k) := by
  have h1 : Continuous fun p : Dom2 => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const))

theorem exists_box (p : Dom2) : ∃ k : ℕ, p ∈ box k := by
  have h0 : 0 < min (p.1 : ℝ) (1 - p.1) := lt_min p.1.2.1 (by linarith [p.1.2.2])
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
  obtain ⟨m, hm⟩ := exists_nat_gt |p.2|
  refine ⟨max n m, ?_⟩
  have h1 : (n : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_left n m
  have h2 : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
  have h3 : 1 / (((max n m : ℕ) : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h4 := h3.trans_lt hn
  have h5 := h4.trans_le (min_le_left _ _)
  have h6 := h4.trans_le (min_le_right _ _)
  exact ⟨h5, by linarith, by linarith⟩

theorem inside_iff {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') {Φ : ℂ → ℂ} {Φc : PhiC}
    (h : ∀ p, Φc p = Φ (wOf s p)) (hΦ : ContinuousOn Φ (strip s)) :
    (∀ w ∈ strip s, Φ w ∈ strip s') ↔ ∀ k : ℕ, ∃ n : ℕ, ∀ i : ℕ, denseSeq Dom2 i ∈ box k →
      (Φc (denseSeq Dom2 i)).re ∈ Icc (s' / (n + 2)) (s' - s' / (n + 2)) := by
  constructor
  · intro H k
    set a : ℝ := 1 / ((k : ℝ) + 3) with ha
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 - a := by
      have : a ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    set C : Set ℂ := Icc (a * s) ((1 - a) * s) ×ℂ Icc (-((k : ℝ) + 1)) (k + 1) with hC
    have hCc : IsCompact C := isCompact_Icc.reProdIm isCompact_Icc
    have hCs : C ⊆ strip s := by
      intro w hw
      obtain ⟨⟨h1, h2⟩, -⟩ := hw
      have h3 : 0 < a * s := mul_pos ha0 hs
      have h4 : (1 - a) * s < s := mul_lt_of_lt_one_left hs (by linarith)
      exact ⟨h3.trans_le h1, h2.trans_lt h4⟩
    have hCne : C.Nonempty := by
      refine ⟨((a * s : ℝ) : ℂ), ?_, ?_⟩
      · rw [mem_preimage, Complex.ofReal_re]
        exact ⟨le_rfl, mul_le_mul_of_nonneg_right ha1.le hs.le⟩
      · rw [mem_preimage, Complex.ofReal_im]
        exact ⟨by linarith, by linarith⟩
    have hre : ContinuousOn (fun w => (Φ w).re) C :=
      Complex.continuous_re.comp_continuousOn (hΦ.mono hCs)
    obtain ⟨w1, hw1, hmin⟩ := hCc.exists_isMinOn hCne hre
    obtain ⟨w2, hw2, hmax⟩ := hCc.exists_isMaxOn hCne hre
    have m1 := H w1 (hCs hw1)
    have m2 := H w2 (hCs hw2)
    set δ := min (Φ w1).re (s' - (Φ w2).re) with hδ
    have hδ0 : 0 < δ := lt_min m1.1 (sub_pos.2 m2.2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hδ0 hs')
    refine ⟨n, fun i hi => ?_⟩
    have hmem : wOf s (denseSeq Dom2 i) ∈ C := by
      refine ⟨?_, ?_⟩
      · rw [mem_preimage, wOf_re]
        exact ⟨mul_le_mul_of_nonneg_right hi.1.le hs.le, mul_le_mul_of_nonneg_right hi.2.1.le hs.le⟩
      · rw [mem_preimage, wOf_im]
        exact abs_le.1 hi.2.2.le
    have hsmall : s' / (n + 2) ≤ δ := by
      have h1 : s' / ((n : ℝ) + 2) ≤ s' * (1 / ((n : ℝ) + 1)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hs'.le (by positivity) (by linarith)
      have h2 : s' * (1 / ((n : ℝ) + 1)) ≤ s' * (δ / s') := mul_le_mul_of_nonneg_left hn.le hs'.le
      rw [mul_div_cancel₀ _ hs'.ne'] at h2
      exact h1.trans h2
    have l1 : (Φ w1).re ≤ (Φ (wOf s (denseSeq Dom2 i))).re := hmin hmem
    have l2 : (Φ (wOf s (denseSeq Dom2 i))).re ≤ (Φ w2).re := hmax hmem
    have d1 : δ ≤ (Φ w1).re := min_le_left _ _
    have d2 : δ ≤ s' - (Φ w2).re := min_le_right _ _
    rw [h]
    exact ⟨by linarith, by linarith⟩
  · intro H w hw
    obtain ⟨k, hk⟩ := exists_box (qOf s w)
    obtain ⟨n, hn⟩ := H k
    have hsub : box k ⊆ {p | (Φc p).re ∈ Icc (s' / (n + 2)) (s' - s' / (n + 2))} :=
      of_denseSeq (isOpen_box k) (isClosed_Icc.preimage (Complex.continuous_re.comp Φc.continuous)) hn
    have h1 : (Φc (qOf s w)).re ∈ Icc (s' / (n + 2)) (s' - s' / (n + 2)) := hsub hk
    rw [h, wOf_qOf hs hw] at h1
    have h2 : 0 < s' / ((n : ℝ) + 2) := div_pos hs' (by positivity)
    exact ⟨h2.trans_le h1.1, lt_of_le_of_lt h1.2 (by linarith)⟩

/-! ### Measurability -/

theorem measurable_clamp : Measurable clamp := by
  have h : clamp = fun z => (⟨if z ∈ closedBall (0 : ℂ) 1 then z else 0, by
      split_ifs with hz
      · exact hz
      · exact mem_closedBall_self zero_le_one⟩ : Ball) := by
    funext z
    unfold clamp
    split_ifs <;> rfl
  rw [h]
  exact (Measurable.ite isClosed_closedBall.measurableSet measurable_id measurable_const).subtype_mk

theorem measurable_proj : Measurable proj := by
  have h : proj = fun u => (⟨if u ∈ Ioo (0 : ℝ) 1 then u else 1 / 2, by
      split_ifs with hu
      · exact hu
      · exact ⟨by norm_num, by norm_num⟩⟩ : Ioo (0 : ℝ) 1) := by
    funext u
    unfold proj
    split_ifs <;> rfl
  rw [h]
  exact (Measurable.ite measurableSet_Ioo measurable_id measurable_const).subtype_mk

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_fclamp {f : Ω → Maps} {z : Ω → ℂ} (hf : Measurable f) (hz : Measurable z) :
    Measurable fun ω => f ω (clamp (z ω)) := by
  have := maps_standard
  have h : Measurable fun p : Maps × Ball => p.1 p.2 := continuous_eval.measurable
  exact h.comp (hf.prodMk (measurable_clamp.comp hz))

theorem measurable_kfun {κ : Ω → Code} {s : Ω → ℝ} {z : Ω → ℂ} (hκ : Measurable κ)
    (hs : Measurable s) (hz : Measurable z) : Measurable fun ω => kfun (κ ω) (s ω) (z ω) := by
  have := code_standard
  have h : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
  have hp : Measurable fun ω => place (s ω) (z ω) := by
    refine Measurable.prodMk (measurable_proj.comp ?_) ?_
    · exact ((Real.measurable_log.comp hz.norm).neg).div hs
    · exact Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp hz)
  exact h.comp (hκ.prodMk hp)

theorem measurable_logCode {f : Ω → Maps} {κ : Ω → Code} {s : Ω → ℝ} {z : Ω → ℂ}
    (hf : Measurable f) (hκ : Measurable κ) (hs : Measurable s) (hz : Measurable z) :
    Measurable fun ω => logCode (f ω) (κ ω) (s ω) (z ω) :=
  measurable_fclamp hf (measurable_kfun hκ hs
    (Complex.measurable_exp.comp (hz.sub (Complex.measurable_ofReal.comp hs))))

theorem measurable_run {A : Ω → Curve} {t : Ω → ℝ} (hA : Measurable A) (ht : Measurable t) :
    Measurable fun ω => (A ω).run (t ω) := by
  have h : Measurable fun p : RawCurve × unitInterval => p.1 p.2 := continuous_eval.measurable
  have e : (fun ω => (A ω).run (t ω)) =
      fun ω => (A ω).rep (projIcc 0 1 zero_le_one (t ω)) := by
    funext ω
    rw [run_eq]
  rw [e]
  have h1 : Measurable fun ω => (A ω).rep :=
    IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp hA
  have h2 : Measurable fun ω => projIcc (0 : ℝ) 1 zero_le_one (t ω) :=
    continuous_projIcc.measurable.comp ht
  exact h.comp (h1.prodMk h2)

theorem measurable_value : Measurable value := by
  refine measurable_of_measurable_on_compl_singleton pole ?_
  refine Continuous.measurable ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨q, hq⟩
  induction q using OnePoint.rec with
  | infty => exact (hq rfl).elim
  | coe z =>
    have h : ContinuousAt value (pt z) := by
      rw [pt, OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact ContinuousAt.comp (f := Subtype.val) (x := ⟨pt z, hq⟩) h continuousAt_subtype_val

theorem measurableSet_CondE {x : Ω → AnnularCut} {f : Ω → Maps} {κ : Ω → Code} (hx : Measurable x)
    (hf : Measurable f) (hκ : Measurable κ) : MeasurableSet {ω | CondE (x ω) (f ω) (κ ω)} := by
  have := maps_standard
  have := code_standard
  have hstub : Measurable fun ω => (x ω).stub := measurable_gc.comp hx
  have hs : Measurable fun ω => (x ω).modulus := measurable_gs.comp hx
  have hd : Measurable fun ω => (x ω).driver := measurable_driver.comp hx
  have hfo : Measurable fun ω => (x ω).force := measurable_force.comp hx
  have hst : Measurable fun ω => (x ω).stub.start := measurable_run hstub measurable_const
  have hfin : Measurable fun ω => (x ω).stub.finish := measurable_run hstub measurable_const
  have h1 : MeasurableSet {ω | (x ω).stub.start = pt 0} :=
    measurableSet_eq_fun hst measurable_const
  have h2 : MeasurableSet {ω | ∃ n : ℕ, ∀ i : ℕ,
      1 / ((n : ℝ) + 1) ≤ infDist ((ga (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace ∧
      1 / ((n : ℝ) + 1) ≤ infDist ((gb (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace} := by
    have e : ∀ (g : AnnularCut → Curve), Measurable g → ∀ i : ℕ, Measurable fun ω =>
        infDist ((g (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace := fun g hg i =>
      measurable_dist_trace hstub (measurable_run (hg.comp hx) measurable_const)
    refine measurableSet_setOf.2 (Measurable.exists fun n => Measurable.forall fun i =>
      Measurable.and ?_ ?_)
    · exact measurableSet_setOf.1 (measurableSet_le measurable_const (e ga measurable_ga i))
    · exact measurableSet_setOf.1 (measurableSet_le measurable_const (e gb measurable_gb i))
  have h3 : MeasurableSet {ω | UCk (κ ω) (x ω).modulus} := by
    have hk : ∀ a : ℕ, Measurable fun ω => κ ω (denseSeq Dom a) := fun a =>
      (ContinuousEvalConst.continuous_eval_const _).measurable.comp hκ
    have hu : ∀ a : ℕ, Measurable fun ω => unplace (x ω).modulus (denseSeq Dom a) := by
      intro a
      have h : Continuous fun s : ℝ => unplace s (denseSeq Dom a) := by
        unfold unplace
        fun_prop
      exact h.measurable.comp hs
    refine measurableSet_setOf.2 (Measurable.forall fun n => Measurable.exists fun i =>
      Measurable.forall fun a => Measurable.forall fun b => Measurable.imp ?_ ?_)
    · exact measurableSet_setOf.1 (measurableSet_lt ((hu a).sub (hu b)).norm measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_le ((hk a).sub (hk b)).norm measurable_const)
  have h4 : MeasurableSet {ω | Tendsto (fun n => f ω (clamp (kfun (κ ω) (x ω).modulus
      (tipSeq (x ω).modulus (x ω).driver n)))) atTop (𝓝 (x ω).stub.finish)} := by
    have : CompleteSpace Sph := complete_of_compact
    refine measurableSet_tendsto_fun (fun n => measurable_fclamp hf (measurable_kfun hκ hs ?_)) hfin
    exact (measurable_tipSeq n).comp (hs.prodMk hd)
  have h5 : MeasurableSet {ω | (x ω).force - (x ω).driver ∈ Icc 0 fullTurn} :=
    (hfo.sub hd) measurableSet_Icc
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

noncomputable def CondF (x : AnnularCut) (f : Maps) (κ : Code) : Prop :=
  (∃ n : ℕ, ∀ i : ℕ,
    1 / ((n : ℝ) + 1) ≤ infDist ((ga x).run (denseSeq unitInterval i)) x.stub.trace ∧
    1 / ((n : ℝ) + 1) ≤ infDist ((gb x).run (denseSeq unitInterval i)) x.stub.trace) ∧
  UCk κ x.modulus ∧
  Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
    (𝓝 x.stub.finish) ∧
  x.force - x.driver ∈ Icc 0 fullTurn

theorem measurableSet_CondF {x : Ω → AnnularCut} {f : Ω → Maps} {κ : Ω → Code} (hx : Measurable x)
    (hf : Measurable f) (hκ : Measurable κ) : MeasurableSet {ω | CondF (x ω) (f ω) (κ ω)} := by
  have := maps_standard
  have := code_standard
  have hstub : Measurable fun ω => (x ω).stub := measurable_gc.comp hx
  have hs : Measurable fun ω => (x ω).modulus := measurable_gs.comp hx
  have hd : Measurable fun ω => (x ω).driver := measurable_driver.comp hx
  have hfo : Measurable fun ω => (x ω).force := measurable_force.comp hx
  have hfin : Measurable fun ω => (x ω).stub.finish := measurable_run hstub measurable_const
  have h2 : MeasurableSet {ω | ∃ n : ℕ, ∀ i : ℕ,
      1 / ((n : ℝ) + 1) ≤ infDist ((ga (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace ∧
      1 / ((n : ℝ) + 1) ≤ infDist ((gb (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace} := by
    have e : ∀ (g : AnnularCut → Curve), Measurable g → ∀ i : ℕ, Measurable fun ω =>
        infDist ((g (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace := fun g hg i =>
      measurable_dist_trace hstub (measurable_run (hg.comp hx) measurable_const)
    refine measurableSet_setOf.2 (Measurable.exists fun n => Measurable.forall fun i =>
      Measurable.and ?_ ?_)
    · exact measurableSet_setOf.1 (measurableSet_le measurable_const (e ga measurable_ga i))
    · exact measurableSet_setOf.1 (measurableSet_le measurable_const (e gb measurable_gb i))
  have h3 : MeasurableSet {ω | UCk (κ ω) (x ω).modulus} := by
    have hk : ∀ a : ℕ, Measurable fun ω => κ ω (denseSeq Dom a) := fun a =>
      (ContinuousEvalConst.continuous_eval_const _).measurable.comp hκ
    have hu : ∀ a : ℕ, Measurable fun ω => unplace (x ω).modulus (denseSeq Dom a) := by
      intro a
      have h : Continuous fun s : ℝ => unplace s (denseSeq Dom a) := by
        unfold unplace
        fun_prop
      exact h.measurable.comp hs
    refine measurableSet_setOf.2 (Measurable.forall fun n => Measurable.exists fun i =>
      Measurable.forall fun a => Measurable.forall fun b => Measurable.imp ?_ ?_)
    · exact measurableSet_setOf.1 (measurableSet_lt ((hu a).sub (hu b)).norm measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_le ((hk a).sub (hk b)).norm measurable_const)
  have h4 : MeasurableSet {ω | Tendsto (fun n => f ω (clamp (kfun (κ ω) (x ω).modulus
      (tipSeq (x ω).modulus (x ω).driver n)))) atTop (𝓝 (x ω).stub.finish)} := by
    have : CompleteSpace Sph := complete_of_compact
    refine measurableSet_tendsto_fun (fun n => measurable_fclamp hf (measurable_kfun hκ hs ?_)) hfin
    exact (measurable_tipSeq n).comp (hs.prodMk hd)
  have h5 : MeasurableSet {ω | (x ω).force - (x ω).driver ∈ Icc 0 fullTurn} :=
    (hfo.sub hd) measurableSet_Icc
  exact h2.inter (h3.inter (h4.inter h5))

theorem measurableSet_CondG {I J : Ω → AnnularCut} {A : Ω → Curve} {t0 T : Ω → ℝ}
    {G : Ω → RawCurve} {fI : Ω → Maps} {κI : Ω → Code} (hI : Measurable I) (hA : Measurable A)
    (hJ : Measurable J) (ht0 : Measurable t0) (hT : Measurable T) (hG : Measurable G)
    (hf : Measurable fI) (hκ : Measurable κI) :
    MeasurableSet {ω | CondG (I ω) (A ω) (J ω) (t0 ω) (T ω) (G ω) (fI ω) (κI ω)} := by
  have : CompleteSpace Sph := complete_of_compact
  have hIs : Measurable fun ω => (I ω).stub := measurable_gc.comp hI
  have hJs : Measurable fun ω => (J ω).stub := measurable_gc.comp hJ
  have hs : Measurable fun ω => (I ω).modulus := measurable_gs.comp hI
  have h1 : MeasurableSet {ω | t0 ω ∈ Icc (0 : ℝ) 1} := ht0 measurableSet_Icc
  have h2 : MeasurableSet {ω | (J ω).stub.part 0 (t0 ω) = (I ω).stub} :=
    measurableSet_eq_fun (IGBlueprint.Lib.CurveMeas.measurable_part.comp
      (hJs.prodMk (measurable_const.prodMk ht0))) hIs
  have h3 : MeasurableSet {ω | (I ω).stub ≠ (J ω).stub} := (measurableSet_eq_fun hIs hJs).compl
  have h4 : MeasurableSet {ω | T ω ∈ Ioo (0 : ℝ) 1} := hT measurableSet_Ioo
  have h5 : MeasurableSet {ω | ∀ n : ℕ, Tendsto (fun m => logCode (fI ω) (κI ω) (I ω).modulus
      (shiftIn (I ω).modulus (value ((A ω).run (T ω * (denseSeq unitInterval n : ℝ)))) m)) atTop
      (𝓝 (G ω (denseSeq unitInterval n)))} := by
    refine measurableSet_setOf.2 (Measurable.forall fun n => measurableSet_setOf.1 ?_)
    have hw : Measurable fun ω => value ((A ω).run (T ω * (denseSeq unitInterval n : ℝ))) :=
      measurable_value.comp (measurable_run hA (hT.mul_const _))
    refine measurableSet_tendsto_fun (fun m => measurable_logCode hf hκ hs ?_)
      ((ContinuousEvalConst.continuous_eval_const _).measurable.comp hG)
    exact hw.add (Complex.measurable_ofReal.comp
      ((hs.sub (Complex.measurable_re.comp hw)).div_const _))
  have h6 : MeasurableSet {ω | (J ω).stub = (I ω).stub.join (Curve.ofRaw (G ω))} :=
    measurableSet_eq_fun hJs (IGBlueprint.Lib.CurveMeas.measurable_join.comp
      (hIs.prodMk (IGBlueprint.Lib.CurveBorel.continuous_ofRaw.measurable.comp hG)))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

theorem measurableSet_Near {s : Ω → ℝ} {Φ : Ω → PhiC} {c g : Ω → ℂ} (hs : Measurable s)
    (hΦ : Measurable Φ) (hc : Measurable c) (hg : Measurable g) :
    MeasurableSet {ω | Near (s ω) (Φ ω) (c ω) (g ω)} := by
  have hv : ∀ p : Dom2, Measurable fun ω => Φ ω p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hΦ
  have hw : ∀ p : Dom2, Measurable fun ω => wOf (s ω) p := by
    intro p
    have h : Continuous fun s : ℝ => wOf s p := by
      unfold wOf
      fun_prop
    exact h.measurable.comp hs
  refine measurableSet_setOf.2 (Measurable.forall fun m => Measurable.exists fun n =>
    Measurable.forall fun i => Measurable.imp ?_ ?_)
  · exact measurableSet_setOf.1 (measurableSet_lt ((hw _).sub hc).norm measurable_const)
  · exact measurableSet_setOf.1 (measurableSet_le ((hv _).sub hg).norm measurable_const)

theorem measurable_segd {a b : Ω → ℝ} {w : Ω → ℂ} (ha : Measurable a) (hb : Measurable b)
    (hw : Measurable w) : Measurable fun ω => segd (a ω) (b ω) (w ω) := by
  have h : Continuous fun p : ℝ × ℝ × ℂ => segd p.1 p.2.1 p.2.2 := by
    unfold segd
    fun_prop
  exact h.measurable.comp (ha.prodMk (hb.prodMk hw))

theorem measurableSet_Seg {s a b : Ω → ℝ} {Φ : Ω → PhiC} {c c' : Ω → unitInterval → Sph}
    (hs : Measurable s) (ha : Measurable a) (hb : Measurable b) (hΦ : Measurable Φ)
    (hc : ∀ t, Measurable fun ω => c ω t) (hc' : ∀ t, Measurable fun ω => c' ω t)
    (hcc : ∀ ω, Continuous (c ω)) (hcc' : ∀ ω, Continuous (c' ω)) :
    MeasurableSet {ω | SegU (s ω) (a ω) (b ω) (Φ ω) ∧
      SegV (s ω) (a ω) (b ω) (Φ ω) (dTwo (c ω) (c' ω))} := by
  have hv : ∀ p : Dom2, Measurable fun ω => Φ ω p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hΦ
  have hw : ∀ p : Dom2, Measurable fun ω => wOf (s ω) p := by
    intro p
    have h : Continuous fun s : ℝ => wOf s p := by
      unfold wOf
      fun_prop
    exact h.measurable.comp hs
  have hsd : ∀ p : Dom2, Measurable fun ω => segd (a ω) (b ω) (wOf (s ω) p) := fun p =>
    measurable_segd ha hb (hw p)
  have hdist : ∀ (c : Ω → unitInterval → Sph), (∀ t, Measurable fun ω => c ω t) →
      (∀ ω, Continuous (c ω)) → ∀ p : Dom2,
      Measurable fun ω => infDist (pt (Φ ω p)) (range (c ω)) := by
    intro c hc hcc p
    have e : (fun ω => infDist (pt (Φ ω p)) (range (c ω))) =
        fun ω => ⨅ n : ℕ, dist (pt (Φ ω p)) (c ω (denseSeq unitInterval n)) := by
      funext ω
      exact infDist_range_eq (hcc ω) _
    rw [e]
    exact Measurable.iInf fun n => (continuous_pt.measurable.comp (hv p)).dist (hc _)
  refine measurableSet_setOf.2 (Measurable.and ?_ ?_)
  · refine Measurable.forall fun m => Measurable.exists fun n => Measurable.forall fun i =>
      Measurable.forall fun j => Measurable.imp ?_ (Measurable.imp ?_ (Measurable.imp ?_ ?_))
    · exact measurableSet_setOf.1 (measurableSet_lt (hsd _) measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_lt (hsd _) measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_lt ((hw _).sub (hw _)).norm measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_le ((hv _).sub (hv _)).norm measurable_const)
  · refine Measurable.forall fun m => Measurable.exists fun n => Measurable.forall fun i =>
      Measurable.imp ?_ ?_
    · exact measurableSet_setOf.1 (measurableSet_lt (hsd _) measurable_const)
    · exact measurableSet_setOf.1
        (measurableSet_le ((hdist c hc hcc _).min (hdist c' hc' hcc' _)) measurable_const)

theorem measurableSet_CondP {I J : Ω → AnnularCut} {A : Ω → Curve} {T : Ω → ℝ} {Φ : Ω → PhiC}
    {fI fJ : Ω → Maps} {κI κJ : Ω → Code} (hI : Measurable I) (hA : Measurable A)
    (hJ : Measurable J) (hT : Measurable T) (hΦ : Measurable Φ) (hfI : Measurable fI)
    (hκI : Measurable κI) (hfJ : Measurable fJ) (hκJ : Measurable κJ) :
    MeasurableSet {ω | CondP (I ω) (A ω) (J ω) (T ω) (Φ ω) (fI ω) (κI ω) (fJ ω) (κJ ω)} := by
  have : CompleteSpace Sph := complete_of_compact
  have hsI : Measurable fun ω => (I ω).modulus := measurable_gs.comp hI
  have hsJ : Measurable fun ω => (J ω).modulus := measurable_gs.comp hJ
  have hdI : Measurable fun ω => (I ω).driver := measurable_driver.comp hI
  have hfoI : Measurable fun ω => (I ω).force := measurable_force.comp hI
  have hdJ : Measurable fun ω => (J ω).driver := measurable_driver.comp hJ
  have hfoJ : Measurable fun ω => (J ω).force := measurable_force.comp hJ
  have hv : ∀ p : Dom2, Measurable fun ω => Φ ω p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hΦ
  have h1 : MeasurableSet {ω | ∀ k : ℕ, ∃ n : ℕ, ∀ i : ℕ, denseSeq Dom2 i ∈ box k →
      (Φ ω (denseSeq Dom2 i)).re ∈
        Icc ((I ω).modulus / (n + 2)) ((I ω).modulus - (I ω).modulus / (n + 2))} := by
    refine measurableSet_setOf.2 (Measurable.forall fun k => Measurable.exists fun n =>
      Measurable.forall fun i => Measurable.imp measurable_const (Measurable.and ?_ ?_))
    · exact measurableSet_setOf.1
        (measurableSet_le (hsI.div_const _) (Complex.measurable_re.comp (hv _)))
    · exact measurableSet_setOf.1
        (measurableSet_le (Complex.measurable_re.comp (hv _)) (hsI.sub (hsI.div_const _)))
  have hw : ∀ p : Dom2, Measurable fun ω => wOf (J ω).modulus p := by
    intro p
    have h : Continuous fun s : ℝ => wOf s p := by
      unfold wOf
      fun_prop
    exact h.measurable.comp hsJ
  have h2 : MeasurableSet {ω | ∀ i : ℕ, logCode (fI ω) (κI ω) (I ω).modulus (Φ ω (denseSeq Dom2 i)) =
      logCode (fJ ω) (κJ ω) (J ω).modulus (wOf (J ω).modulus (denseSeq Dom2 i))} := by
    refine measurableSet_setOf.2 (Measurable.forall fun i => measurableSet_setOf.1 ?_)
    exact measurableSet_eq_fun (measurable_logCode hfI hκI hsI (hv _))
      (measurable_logCode hfJ hκJ hsJ (hw _))
  have h3 := measurableSet_Near (c := fun ω => ((J ω).modulus : ℂ))
    (g := fun ω => ((I ω).modulus : ℂ)) hsJ hΦ (Complex.measurable_ofReal.comp hsJ)
    (Complex.measurable_ofReal.comp hsI)
  have h4 := measurableSet_Near (c := fun ω => ((J ω).driver : ℂ) * Complex.I)
    (g := fun ω => value ((A ω).run (T ω))) hsJ hΦ
    ((Complex.measurable_ofReal.comp hdJ).mul_const _)
    (measurable_value.comp (measurable_run hA hT))
  have hside : ∀ (e : Ω → ℝ), Measurable e → ∀ t : unitInterval, Measurable fun ω =>
      pt ((((I ω).force + (t : ℝ) * (e ω - (I ω).force) : ℝ) : ℂ) * Complex.I) := by
    intro e he t
    refine continuous_pt.measurable.comp ((Complex.measurable_ofReal.comp ?_).mul_const _)
    exact hfoI.add ((he.sub hfoI).const_mul _)
  have h5 := measurableSet_Seg (c := fun ω => side1 (I ω)) (c' := fun ω => side2 (A ω) (T ω))
    hsJ hdJ hfoJ hΦ (hside _ hdI) (fun t => measurable_run hA (hT.mul_const _))
    (fun ω => continuous_side1 _) (fun ω => continuous_side2 _ _)
  have h6 := measurableSet_Seg (c := fun ω => side3 (I ω)) (c' := fun ω => side4 (A ω) (T ω))
    (b := fun ω => (J ω).driver + fullTurn) hsJ hfoJ (hdJ.add_const _) hΦ
    (hside _ (hdI.add_const _))
    (fun t => continuous_deck1.measurable.comp (measurable_run hA (hT.mul_const _)))
    (fun ω => continuous_side3 _) (fun ω => continuous_side4 _ _)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

end IGBlueprint.Piece
end Piece


/-! ## `MapAnalytic`

Above this line: the coding of the two ring maps of a cut, from res-w7's `GrowthAnalytic.lean`, with `exists_code`, `ring_reverse`,
`ring_forward` and `ring_marked_pre` freed from `stub.start = pt 0`. -/

section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] IGBlueprint.curveTopology

/-- The clauses of `marked` other than the ray form an analytic set of cuts. -/
def MapAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Set (AnnularCut × Y)), MeasurableSet Q ∧
    ∀ I : AnnularCut, (I.outer.good ∧ I.fill ⊆ I.outer.region ∧ IsCompact I.fill ∧ 0 < I.modulus ∧
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region ∧ I.logPoint (I.driver*Complex.I) = I.stub.finish ∧
      I.force-I.driver ∈ Icc 0 fullTurn ∧ I.fits) ↔ ∃ y, (I, y) ∈ Q

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- A coded disc chart gives the clauses of `good` about `diskChart`. -/
theorem chart_of_code (x : AnnularCut) (f : Maps) (hp : pole ∈ cut ga gb x)
    (hdk : DiskGood ga gb x f) :
    x.outer.diskChart (pt 0) = pt 0 ∧ Extended x.outer.diskChart disc x.outer.region ∧
      0 < (deriv (localCoord x.outer.diskChart) 0).re ∧
      (deriv (localCoord x.outer.diskChart) 0).im = 0 ∧
      ∀ z ∉ closure disc, x.outer.diskChart z = pole := by
  set E : SphereMap := fun q => if q ∈ closure disc then f (clamp (value q)) else pole with hEdef
  refine Classical.epsilon_spec (p := fun g : SphereMap => g (pt 0) = pt 0 ∧
    Extended g disc x.outer.region ∧ 0 < (deriv (localCoord g) 0).re ∧
    (deriv (localCoord g) 0).im = 0 ∧ ∀ z ∉ closure disc, g z = pole) ⟨E, ?_⟩
  have hdisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hcl : closure disc = pt '' closedBall (0 : ℂ) 1 := by
    rw [hdisc]
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image continuous_pt).isClosed) ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image continuous_pt
  have hE : ∀ w ∈ closedBall (0 : ℂ) 1, E (pt w) = f (clamp w) := fun w hw => by
    show (if pt w ∈ closure disc then _ else _) = _
    rw [if_pos (hcl ▸ mem_image_of_mem pt hw)]
    rfl
  have hGpt : ∀ w ∈ ball (0 : ℂ) 1, f (clamp w) = pt (fval f w) := fun w hw =>
    (pt_fval hp hdk hw).symm
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hEim : E '' disc = x.outer.region := by
    rw [hdisc, image_image, show x.outer.region = region ga gb x from rfl, ← image_disc hp hdk,
      image_image]
    exact image_congr fun w hw => by rw [hE w (ball_subset_closedBall hw), hGpt w hw]
  have hInj : InjOn E disc := by
    rw [hdisc]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hE a (ball_subset_closedBall ha), hE b (ball_subset_closedBall hb), hGpt a ha,
      hGpt b hb] at h
    exact congrArg pt (injOn_fval hp hdk ha hb (OnePoint.coe_injective h))
  have hcont : ContinuousOn E (closure disc) := by
    rw [hcl]
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 ?_
    exact (continuousOn_G f).congr fun w hw => hE w hw
  have hdiscconn : IsConnected disc := by
    rw [hdisc]
    exact ((convex_ball _ _).isConnected ⟨0, h0b⟩).image _ continuous_pt.continuousOn
  have heq : ∀ z ∈ ball (0 : ℂ) 1, localCoord E =ᶠ[𝓝 z] fval f := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    show value (E (pt w)) = fval f w
    rw [hE w (ball_subset_closedBall hw)]
    rfl
  have hfd := differentiableOn_fval hp hdk
  have h00 : E (pt 0) = pt 0 := by rw [hE 0 (ball_subset_closedBall h0b), hdk.zero]
  have hext : Extended E disc x.outer.region := by
    refine ⟨⟨⟨?_, hdiscconn⟩, ⟨isOpen_region hp, ?_⟩, ?_, hcont.mono subset_closure, ?_⟩, hcont⟩
    · rw [hdisc]
      exact pt_isOpenMap _ isOpen_ball
    · rw [← hEim]
      exact hdiscconn.image _ (hcont.mono subset_closure)
    · rw [← hEim]
      exact hInj.bijOn_image
    · intro z hz _
      have hz' : z ∈ ball (0 : ℂ) 1 := by
        rw [hdisc] at hz
        obtain ⟨a, ha, h⟩ := hz
        exact OnePoint.coe_injective h ▸ ha
      exact (hfd.differentiableAt (isOpen_ball.mem_nhds hz')).congr_of_eventuallyEq (heq z hz')
  have hderiv : 0 < (deriv (localCoord E) 0).re ∧ (deriv (localCoord E) 0).im = 0 := by
    rw [(heq 0 h0b).deriv_eq]
    obtain ⟨d, hd, hre, him⟩ := hdk.deriv
    have h0 : fval f 0 = 0 := by
      unfold fval
      rw [hdk.zero]
      rfl
    have hder := (hfd.differentiableAt (isOpen_ball.mem_nhds h0b)).hasDerivAt
    have ht : Tendsto (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 2) : ℝ)) : ℂ)) atTop (𝓝 0) :=
          (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
            (tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
        exact h1.congr fun n => by push_cast; rfl
      · have h2 : ((n : ℂ) + 2) ≠ 0 := by
          have : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; rfl
          rw [this]
          exact Nat.cast_ne_zero.2 (by omega)
        exact one_div_ne_zero h2
    have hdd : deriv (fval f) 0 = d := by
      refine tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.1 hder).comp ht)
        (hd.congr fun n => ?_)
      rw [Function.comp_apply, slope_def_field, h0, sub_zero, sub_zero, one_div, div_inv_eq_mul,
        mul_comm]
    rw [hdd]
    exact ⟨hre, him⟩
  exact ⟨h00, hext, hderiv.1, hderiv.2, fun z hz => if_neg hz⟩

theorem arcs_disjoint (l0 r0 l1 r1 : ℝ) : Disjoint (cis '' Ioo l0 r0) (cis '' Ioo l1 r1) ↔
    ∀ k : ℤ, ¬ max l0 (l1 + k * (2 * π)) < min r0 (r1 + k * (2 * π)) := by
  constructor
  · intro h k hk
    obtain ⟨a, ha1, ha2⟩ := exists_between hk
    have h1 := (le_max_left _ _).trans_lt ha1
    have h2 := (le_max_right _ _).trans_lt ha1
    have h3 := ha2.trans_le (min_le_left _ _)
    have h4 := ha2.trans_le (min_le_right _ _)
    refine disjoint_left.1 h ⟨a, ⟨h1, h3⟩, rfl⟩ ⟨a - k * (2 * π), ⟨by linarith, by linarith⟩, ?_⟩
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-k, by push_cast; ring⟩
  · intro h
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    unfold cis at hab
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hab
    have hbn : b = a + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    refine h (-n) (lt_trans (max_lt ha.1 ?_) (lt_min ha.2 ?_))
    · push_cast
      linarith [hb.1]
    · push_cast
      linarith [hb.2]

theorem balls_disjoint (c0 c1 : ℂ) (r0 r1 : ℝ) :
    Disjoint (ball c0 r0) (ball c1 r1) ↔ (0 < r0 → 0 < r1 → r0 + r1 ≤ dist c0 c1) := by
  constructor
  · intro h h0 h1
    exact (disjoint_ball_ball_iff h0 h1).1 h
  · intro h
    by_cases h0 : 0 < r0
    · by_cases h1 : 0 < r1
      · exact (disjoint_ball_ball_iff h0 h1).2 (h h0 h1)
      · rw [ball_eq_empty.2 (not_lt.1 h1)]
        exact disjoint_empty _
    · rw [ball_eq_empty.2 (not_lt.1 h0)]
      exact empty_disjoint _

theorem lt_length_of_isSome {α : Type*} {l : List α} {i : ℕ} (h : l[i]?.isSome) : i < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (not_lt.1 hc)] at h
  simp at h

theorem pairwise_code (l : Marks) : (l.map Prod.fst).Pairwise (· < ·) ↔
    ∀ i j : ℕ, i < j → l[i]?.isSome → l[j]?.isSome → (l[i]?.getD 0).1 < (l[j]?.getD 0).1 := by
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  constructor
  · intro h i j hij hi hj
    have hi' := lt_length_of_isSome hi
    have hj' := lt_length_of_isSome hj
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
    exact h i j hi' hj' hij
  · intro h i j hi hj hij
    have := h i j hij (by rw [List.getElem?_eq_getElem hi]; rfl)
      (by rw [List.getElem?_eq_getElem hj]; rfl)
    rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at this

theorem forall_code (l : Marks) (P : ℝ × ℝ → Prop) :
    (∀ m ∈ l, P m) ↔ ∀ i : ℕ, l[i]?.isSome → P (l[i]?.getD 0) := by
  constructor
  · intro h i hi
    have hi' := lt_length_of_isSome hi
    rw [List.getElem?_eq_getElem hi']
    exact h _ (List.getElem_mem _)
  · intro h m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have := h i (by rw [List.getElem?_eq_getElem hi]; rfl)
    rwa [List.getElem?_eq_getElem hi] at this

theorem measurable_optGetD {α : Type} [MeasurableSpace α] (d : α) :
    Measurable (fun o : Option α => o.getD d) := by
  intro A hA
  have h : (fun o : Option α => o.getD d) ⁻¹' A = some '' A ∪ {o | o = none ∧ d ∈ A} := by
    ext o
    cases o <;> simp
  rw [h]
  refine MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)) ?_
  by_cases hd : d ∈ A
  · have : {o : Option α | o = none ∧ d ∈ A} = {none} := by
      ext o
      simp [hd]
    rw [this]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · have : {o : Option α | o = none ∧ d ∈ A} = ∅ := by
      ext o
      simp [hd]
    rw [this]
    exact MeasurableSet.empty

theorem measurableSet_optSome {α : Type} [MeasurableSpace α] :
    MeasurableSet {o : Option α | o.isSome} := by
  have : {o : Option α | o.isSome} = {none}ᶜ := by
    ext o
    cases o <;> simp
  rw [this]
  exact (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).compl

/-- The clauses of `good` which do not speak of the disc chart. -/
def Simple : Set AnnularCut :=
  {x | x.outer.paths.1.finish = pole ∧ x.outer.paths.2.finish = pole ∧
    (∀ j, (x.outer.receiverEnds j).1 < (x.outer.receiverEnds j).2) ∧
    Disjoint (cis '' x.outer.receivers false) (cis '' x.outer.receivers true) ∧
    (∀ j, x.outer.seeds j ∈ points (x.outer.auxiliary j)) ∧
    Disjoint (points (x.outer.auxiliary false)) (points (x.outer.auxiliary true)) ∧
    (x.outer.jumps.map Prod.fst).Pairwise (· < ·) ∧ ∀ m ∈ x.outer.jumps, m.1 ∈ Ico 0 fullTurn}

theorem good_iff (x : AnnularCut) : x.outer.good ↔ x ∈ Simple ∧
    (x.outer.diskChart (pt 0) = pt 0 ∧ Extended x.outer.diskChart disc x.outer.region ∧
      0 < (deriv (localCoord x.outer.diskChart) 0).re ∧
      (deriv (localCoord x.outer.diskChart) 0).im = 0 ∧
      ∀ z ∉ closure disc, x.outer.diskChart z = pole) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨⟨h1, h2, h8, h9, h10, h11, h12, h13⟩, h3, h4, h5, h6, h7⟩
  · rintro ⟨⟨h1, h2, h8, h9, h10, h11, h12, h13⟩, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

theorem measurableSet_Simple : MeasurableSet Simple := by
  have hends : ∀ j, Measurable fun x : AnnularCut => x.outer.receiverEnds j := fun j =>
    (measurable_pi_apply j).comp (measurable_outer_data.snd.fst.comp measurable_outer)
  have hjumps : Measurable fun x : AnnularCut => x.outer.jumps :=
    measurable_outer_data.snd.snd.fst.comp measurable_outer
  have hseeds : ∀ j, Measurable fun x : AnnularCut => x.outer.seeds j := fun j =>
    (measurable_pi_apply j).comp (measurable_outer_data.snd.snd.snd.snd.fst.comp measurable_outer)
  have hspots : ∀ j, Measurable fun x : AnnularCut => x.outer.spots j := fun j =>
    (measurable_pi_apply j).comp (measurable_outer_data.snd.snd.snd.snd.snd.comp measurable_outer)
  have hget : ∀ i : ℕ, Measurable fun x : AnnularCut => x.outer.jumps[i]? := fun i =>
    (measurable_pi_apply i).comp
      ((comap_measurable (fun l : List (ℝ × ℝ) => fun i : ℕ => l[i]?)).comp hjumps)
  have hsome : ∀ i : ℕ, MeasurableSet {x : AnnularCut | (x.outer.jumps[i]?).isSome} := fun i =>
    (hget i) measurableSet_optSome
  have hval : ∀ i : ℕ, Measurable fun x : AnnularCut => ((x.outer.jumps[i]?).getD 0).1 := fun i =>
    ((measurable_optGetD (0 : ℝ × ℝ)).comp (hget i)).fst
  have h1 : MeasurableSet {x : AnnularCut | x.outer.paths.1.finish = pole} :=
    measurableSet_eq_fun (measurable_run measurable_ga measurable_const) measurable_const
  have h2 : MeasurableSet {x : AnnularCut | x.outer.paths.2.finish = pole} :=
    measurableSet_eq_fun (measurable_run measurable_gb measurable_const) measurable_const
  have h3 : MeasurableSet {x : AnnularCut |
      ∀ j, (x.outer.receiverEnds j).1 < (x.outer.receiverEnds j).2} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (hends j).fst (hends j).snd
  have h4 : MeasurableSet {x : AnnularCut |
      Disjoint (cis '' x.outer.receivers false) (cis '' x.outer.receivers true)} := by
    have e : {x : AnnularCut |
          Disjoint (cis '' x.outer.receivers false) (cis '' x.outer.receivers true)} =
        ⋂ k : ℤ, {x : AnnularCut | max (x.outer.receiverEnds false).1
            ((x.outer.receiverEnds true).1 + k * (2 * π)) <
          min (x.outer.receiverEnds false).2 ((x.outer.receiverEnds true).2 + k * (2 * π))}ᶜ := by
      ext x
      rw [mem_iInter]
      exact arcs_disjoint _ _ _ _
    rw [e]
    exact MeasurableSet.iInter fun k => (measurableSet_lt
      ((hends false).fst.max ((hends true).fst.add_const _))
      ((hends false).snd.min ((hends true).snd.add_const _))).compl
  have h5 : MeasurableSet {x : AnnularCut |
      ∀ j, x.outer.seeds j ∈ points (x.outer.auxiliary j)} := by
    have e : ∀ (x : AnnularCut) (j : Bool),
        points (x.outer.auxiliary j) = ball (x.outer.spots j).1 (x.outer.spots j).2 := fun x j => by
      show interior (ball (x.outer.spots j).1 (x.outer.spots j).2) = _
      exact isOpen_ball.interior_eq
    simp only [e, mem_ball, setOf_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt ((hseeds j).dist (hspots j).fst) (hspots j).snd
  have h6 : MeasurableSet {x : AnnularCut |
      Disjoint (points (x.outer.auxiliary false)) (points (x.outer.auxiliary true))} := by
    have e : ∀ (x : AnnularCut) (j : Bool),
        points (x.outer.auxiliary j) = ball (x.outer.spots j).1 (x.outer.spots j).2 := fun x j => by
      show interior (ball (x.outer.spots j).1 (x.outer.spots j).2) = _
      exact isOpen_ball.interior_eq
    simp only [e, balls_disjoint]
    refine measurableSet_setOf.2 (Measurable.imp ?_ (Measurable.imp ?_ ?_))
    · exact measurableSet_setOf.1 (measurableSet_lt measurable_const (hspots false).snd)
    · exact measurableSet_setOf.1 (measurableSet_lt measurable_const (hspots true).snd)
    · exact measurableSet_setOf.1 (measurableSet_le ((hspots false).snd.add (hspots true).snd)
        ((hspots false).fst.dist (hspots true).fst))
  have h7 : MeasurableSet {x : AnnularCut | (x.outer.jumps.map Prod.fst).Pairwise (· < ·)} := by
    simp only [pairwise_code]
    refine measurableSet_setOf.2 (Measurable.forall fun i => Measurable.forall fun j =>
      Measurable.imp measurable_const (Measurable.imp ?_ (Measurable.imp ?_ ?_)))
    · exact measurableSet_setOf.1 (hsome i)
    · exact measurableSet_setOf.1 (hsome j)
    · exact measurableSet_setOf.1 (measurableSet_lt (hval i) (hval j))
  have h8 : MeasurableSet {x : AnnularCut | ∀ m ∈ x.outer.jumps, m.1 ∈ Ico 0 fullTurn} := by
    have e : {x : AnnularCut | ∀ m ∈ x.outer.jumps, m.1 ∈ Ico 0 fullTurn} =
        {x : AnnularCut | ∀ i : ℕ, (x.outer.jumps[i]?).isSome →
          ((x.outer.jumps[i]?).getD 0).1 ∈ Ico 0 fullTurn} := by
      ext x
      exact forall_code x.outer.jumps fun m => m.1 ∈ Ico 0 fullTurn
    rw [e]
    refine measurableSet_setOf.2 (Measurable.forall fun i => Measurable.imp ?_ ?_)
    · exact measurableSet_setOf.1 (hsome i)
    · exact measurableSet_setOf.1 ((hval i) measurableSet_Ico)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

theorem mapAnalytic : MapAnalytic := by
  have := maps_standard
  have := code_standard
  have : StandardBorelSpace Ball :=
    (measurableSet_closedBall : MeasurableSet (closedBall (0 : ℂ) 1)).standardBorel
  refine ⟨Maps × Code × Ball, inferInstance, inferInstance,
    {q | q.1 ∈ Simple ∧ (q.1, q.2.1, q.2.2.1) ∈ Gr ∧ ‖(q.2.2.2 : ℂ)‖ < 1 ∧
      q.2.1 q.2.2.2 = q.1.stub.start ∧ CondF q.1 q.2.1 q.2.2.1}, ?_, fun x => ?_⟩
  · have mx : Measurable fun q : AnnularCut × Maps × Code × Ball => q.1 := measurable_fst
    have mf : Measurable fun q : AnnularCut × Maps × Code × Ball => q.2.1 :=
      measurable_snd.fst
    have mk : Measurable fun q : AnnularCut × Maps × Code × Ball => q.2.2.1 :=
      measurable_snd.snd.fst
    have mz : Measurable fun q : AnnularCut × Maps × Code × Ball => (q.2.2.2 : ℂ) :=
      measurable_subtype_coe.comp measurable_snd.snd.snd
    have h1 : MeasurableSet {q : AnnularCut × Maps × Code × Ball | q.1 ∈ Simple} :=
      mx measurableSet_Simple
    have h2 : MeasurableSet {q : AnnularCut × Maps × Code × Ball | (q.1, q.2.1, q.2.2.1) ∈ Gr} :=
      (mx.prodMk (mf.prodMk mk)) measurableSet_Gr
    have h3 : MeasurableSet {q : AnnularCut × Maps × Code × Ball | ‖(q.2.2.2 : ℂ)‖ < 1} :=
      measurableSet_lt mz.norm measurable_const
    have h4 : MeasurableSet {q : AnnularCut × Maps × Code × Ball |
        q.2.1 q.2.2.2 = q.1.stub.start} := by
      have e : {q : AnnularCut × Maps × Code × Ball | q.2.1 q.2.2.2 = q.1.stub.start} =
          {q | q.2.1 (clamp (q.2.2.2 : ℂ)) = q.1.stub.start} := by
        ext q
        have : clamp (q.2.2.2 : ℂ) = q.2.2.2 := Subtype.ext (clamp_of_mem q.2.2.2.2)
        show _ ↔ q.2.1 (clamp (q.2.2.2 : ℂ)) = q.1.stub.start
        rw [this]
        rfl
      rw [e]
      exact measurableSet_eq_fun (measurable_fclamp mf mz)
        (measurable_run (measurable_gc.comp mx) measurable_const)
    exact h1.inter (h2.inter (h3.inter (h4.inter (measurableSet_CondF mx mf mk))))
  constructor
  · rintro ⟨hgood, hfill, hfc, hs, hext, htip, hforce, hfit⟩
    obtain ⟨f, κ, hG, -, huc, htip', hst, hdisj⟩ :=
      ring_forward' x hgood hfill hfc hs hext htip hfit
    have hG' := hG
    obtain ⟨hp, hdk, -⟩ := hG'
    change pole ∈ cut ga gb x at hp
    change DiskGood ga gb x f at hdk
    have h : x.stub.start ∈ region ga gb x := hst
    rw [← image_disc hp hdk] at h
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := h
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    refine ⟨(f, κ, ⟨z, hz'⟩), ((good_iff x).1 hgood).1, hG, mem_ball_zero_iff.1 hz, ?_,
      (disjoint_iff_far x).1 hdisj, (uc_iff hs).1 huc, htip', hforce⟩
    show f ⟨z, hz'⟩ = x.stub.start
    rw [← h, pt_fval hp hdk hz]
    exact congrArg f (Subtype.ext (clamp_of_mem hz')).symm
  · rintro ⟨⟨f, κ, z⟩, hS, hG, hz, hfz, hfar, huck, htip, hforce⟩
    dsimp only at hS hG hz hfz hfar huck htip hforce
    have hG' := hG
    obtain ⟨hp, hdk, han⟩ := hG'
    change pole ∈ cut ga gb x at hp
    change DiskGood ga gb x f at hdk
    change AnnGood gc gs x f κ at han
    have hs : 0 < x.modulus := han.pos
    have hgood : x.outer.good := (good_iff x).2 ⟨hS, chart_of_code x f hp hdk⟩
    have hzb : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
    have hst : x.stub.start ∈ x.outer.region := by
      show x.stub.start ∈ region ga gb x
      rw [← image_disc hp hdk, ← hfz]
      refine ⟨_, mem_image_of_mem _ hzb, ?_⟩
      rw [pt_fval hp hdk hzb]
      exact congrArg f (Subtype.ext (clamp_of_mem z.2))
    obtain ⟨hfill, hfc, hs', hext, hlp, hfit, -⟩ := ring_marked_pre x f κ hG hgood hst
      ((disjoint_iff_far x).2 hfar) ((uc_iff hs).2 huck) htip
    exact ⟨hgood, hfill, hfc, hs', hext, hlp, hforce, hfit⟩

end IGBlueprint.Piece
end Piece
