import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Geometry

/-!
The normalized disc chart of the complement of two curves is an analytic condition on the curves.

For curves `a x`, `b x` depending measurably on `x`, let `region x` be the component of `0` in the
complement of their traces.  When the traces reach infinity, the existence of a uniformization of the
disc onto `region x` with `0 ↦ 0` and positive derivative is the projection of a Borel set of pairs
`(x, f)` with `f` a continuous map of the closed disc into the sphere.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Disk

open MeasureTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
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
def pts (i : Disc) : Set (N79_1Cross.disc i) := Classical.choose (exists_countable_dense (N79_1Cross.disc i))

theorem pts_countable (i : Disc) : (pts i).Countable :=
  (Classical.choose_spec (exists_countable_dense (N79_1Cross.disc i))).1

theorem pts_dense (i : Disc) : Dense (pts i) :=
  (Classical.choose_spec (exists_countable_dense (N79_1Cross.disc i))).2

structure DiskGood (x : X) (f : Maps) : Prop where
  zero : f (clamp 0) = pt 0
  miss : ∀ z : Ball, ‖(z : ℂ)‖ < 1 → f z ∉ cut a b x
  edge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x
  inj : ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → f z = f w → z = w
  holo : ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ, ∃ l : List (ℚ × ℚ),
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
  have hholo : MeasurableSet {p : X × Maps | ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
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
    have e : {p : X × Maps | ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} =
        ⋂ i : Disc, ⋂ _ : N79_1Cross.disc i ⊆ Metric.ball 0 1, ⋂ m : ℕ, ⋃ l : List (ℚ × ℚ),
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
      {p : X × Maps | ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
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

end IGBlueprint.Lib.N79_1Disk
