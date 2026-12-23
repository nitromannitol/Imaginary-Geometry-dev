import IGBlueprint.Lib.N80_5FinJnExc7
import IGBlueprint.Lib.N80_5FinLvl

/-! # Node 80.5: `ExitField` from the coupled chain, the level cuts and the exterior uniqueness (8 of 8)

Taken over from the other group, `80.5/RootExitCoupled.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

section

set_option autoImplicit false

section

set_option autoImplicit false

section

set_option autoImplicit false

open IGBlueprint.Lib.N79_2

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal Real Classical

noncomputable section

set_option autoImplicit false

noncomputable section

set_option autoImplicit false

noncomputable section

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root80_5.CW

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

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

/-! ## Compact sets inside a component -/

/-- A compact set lies in the component of `w` in the complement of `F` if finitely many discs cover
it, each missing `F` and centred in that component. -/
theorem subset_component_iff {F : Set ℂ} (hF : IsClosed F) (w : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    K ⊆ connectedComponentIn Fᶜ w ↔ ∃ l : List Disc, (K ⊆ ⋃ i ∈ {i | i ∈ l}, inner i) ∧
      ∀ i ∈ l, Disjoint (disc i) F ∧ centre i ∈ connectedComponentIn Fᶜ w := by
  constructor
  · intro h
    have ho : IsOpen (connectedComponentIn Fᶜ w) := hF.isOpen_compl.connectedComponentIn
    let J := {i : Disc // disc i ⊆ connectedComponentIn Fᶜ w ∧ (inner i).Nonempty}
    have hcov : K ⊆ ⋃ i : J, inner i.1 := by
      intro z hz
      obtain ⟨i, hi, hiU⟩ := exists_disc ho (h hz)
      exact mem_iUnion.2 ⟨⟨i, hiU, z, hi⟩, hi⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : J => inner i.1) (fun _ => Metric.isOpen_ball) hcov
    refine ⟨t.toList.map Subtype.val, fun z hz => ?_, fun i hi => ?_⟩
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_biUnion (List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩) hzi
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      obtain ⟨hsub, x, hx⟩ := j.2
      have hr : (0 : ℝ) ≤ (j.1.2 : ℝ) := (dist_nonneg.trans_lt (Metric.mem_ball.1 hx)).le
      refine ⟨disjoint_left.2 fun y hy hyF => connectedComponentIn_subset _ _ (hsub hy) hyF,
        hsub (Metric.mem_closedBall_self hr)⟩
  · rintro ⟨l, hcov, hl⟩ z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hcov hz)
    obtain ⟨hd, hc⟩ := hl i hi
    have hr : (0 : ℝ) ≤ (i.2 : ℝ) := (dist_nonneg.trans_lt (Metric.mem_ball.1 hzi)).le
    have hsub : disc i ⊆ connectedComponentIn Fᶜ (centre i) :=
      (convex_closedBall (centre i) (i.2 : ℝ)).isPreconnected.subset_connectedComponentIn
        (Metric.mem_closedBall_self hr) (fun y hy hyF => disjoint_left.1 hd hy hyF)
    rw [connectedComponentIn_eq hc]
    exact hsub (Metric.ball_subset_closedBall hzi)

theorem measurableSet_subset_component {Y : Type*} [MeasurableSpace Y] {G : Y → Set ℂ} (hG : Code G)
    (w : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {y | K ⊆ connectedComponentIn (G y)ᶜ w} := by
  have e : {y | K ⊆ connectedComponentIn (G y)ᶜ w} =
      ⋃ l : List Disc, {_y : Y | K ⊆ ⋃ i ∈ {i | i ∈ l}, inner i} ∩
        ⋂ i ∈ {i | i ∈ l}, ({y | Disjoint (disc i) (G y)} ∩
          (fun y => (y, centre i)) ⁻¹' {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w}) := by
    ext y
    simp only [mem_setOf_eq, subset_component_iff (hG.closed y) w hK, mem_iUnion, mem_inter_iff,
      mem_iInter, mem_preimage]
  rw [e]
  refine MeasurableSet.iUnion fun l => (MeasurableSet.const _).inter ?_
  exact MeasurableSet.biInter (List.finite_toSet l).countable fun i _ =>
    (hG.miss _ (isCompact_closedBall _ _)).inter
      ((measurable_id.prodMk measurable_const) (measurableSet_component hG w))

/-! ## The traces of two curves, coded -/

theorem code_two {X : Type*} [MeasurableSpace X] {a b : X → Curve} (ha : Measurable a)
    (hb : Measurable b) : Code (fun x => pt ⁻¹' ((a x).trace ∪ (b x).trace)) where
  closed x := ((isCompact_trace _).isClosed.union (isCompact_trace _).isClosed).preimage continuous_pt
  mem := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {p : X × ℂ | pt p.2 ∈ (c p.1).trace} := by
      intro c hc
      have key := measurableSet_exists_zero (X := X × ℂ) (K := Icc (0:ℝ) 1)
        (g := fun p t => dist (pt p.2) ((c p.1).run (t : ℝ)))
        (fun p => continuous_const.dist ((continuous_run (c p.1)).comp continuous_subtype_val))
        (fun t => (continuous_pt.measurable.comp measurable_snd).dist
          (measurable_run.comp ((hc.comp measurable_fst).prodMk (measurable_const (a := (t : ℝ))))))
        (fun _ _ => dist_nonneg)
      have e : {p : X × ℂ | pt p.2 ∈ (c p.1).trace} =
          {p | ∃ t : Icc (0:ℝ) 1, dist (pt p.2) ((c p.1).run (t : ℝ)) = 0} := by
        ext p
        constructor
        · rintro ⟨t, ht, e⟩
          exact ⟨⟨t, ht⟩, dist_eq_zero.2 e.symm⟩
        · rintro ⟨t, ht⟩
          exact ⟨t, t.2, (dist_eq_zero.1 ht).symm⟩
      rw [e]
      exact key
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
    have e : {x | Disjoint K (pt ⁻¹' ((a x).trace ∪ (b x).trace))} =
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

/-! ## The component of infinity, read in the plane -/

theorem isPreconnected_norm_gt (n : ℝ) (hn : 0 ≤ n) : IsPreconnected {z : ℂ | n < ‖z‖} := by
  have e : {z : ℂ | n < ‖z‖} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioi n ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      have hr0 : 0 ≤ r := hn.trans (le_of_lt hr)
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr0] using hr
  rw [e]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- For a closed set `T` of the sphere that lies in a disc of radius `n`, the component of infinity in
the complement is, in the plane, the component of the point `n+1`. -/
theorem pole_component_iff {T : Set Sph} (hT : IsClosed T) (hp : pole ∉ T) {n : ℕ}
    (hn : ∀ z : ℂ, pt z ∈ T → ‖z‖ ≤ n) (z : ℂ) :
    pt z ∈ connectedComponentIn Tᶜ pole ↔ z ∈ connectedComponentIn (pt ⁻¹' T)ᶜ ((n : ℂ) + 1) := by
  set F := pt ⁻¹' T with hF
  have hFc : IsClosed F := hT.preimage continuous_pt
  have hw : ‖((n : ℂ) + 1)‖ = n + 1 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  set E := {z : ℂ | (n : ℝ) < ‖z‖} with hE
  have hEF : E ⊆ Fᶜ := fun y hy hyF => not_lt.2 (hn y hyF) hy
  have hwE : ((n : ℂ) + 1) ∈ E := by simp only [hE, mem_setOf_eq, hw]; linarith
  set C := connectedComponentIn Fᶜ ((n : ℂ) + 1) with hC
  have hEC : E ⊆ C := (isPreconnected_norm_gt n (Nat.cast_nonneg n)).subset_connectedComponentIn hwE hEF
  have hwC : ((n : ℂ) + 1) ∈ C := hEC hwE
  have hCF : C ⊆ Fᶜ := connectedComponentIn_subset _ _
  have hptC : pt '' C ⊆ Tᶜ := by rintro _ ⟨y, hy, rfl⟩; exact hCF hy
  have hinf : ∀ U : Set Sph, IsOpen (pt ⁻¹' U) → pole ∈ U → E ⊆ pt ⁻¹' U → IsOpen U := by
    intro U hU hpU hEU
    refine (OnePoint.isOpen_iff_of_mem (s := U) hpU).2 ⟨?_, ?_⟩
    · exact hU.isClosed_compl
    · refine (isCompact_closedBall (0 : ℂ) n).of_isClosed_subset hU.isClosed_compl fun y hy => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h
      exact hy (hEU (not_le.1 h))
  set u : Set Sph := pt '' C ∪ {pole} with hu
  set v : Set Sph := pt '' (Fᶜ \ C) with hv
  have hpre_u : pt ⁻¹' u = C := by
    ext y
    simp only [hu, mem_preimage, mem_union, mem_singleton_iff]
    constructor
    · rintro (⟨x, hx, e⟩ | e)
      · rwa [← OnePoint.coe_injective e]
      · exact absurd e (OnePoint.coe_ne_infty y)
    · exact fun hy => Or.inl ⟨y, hy, rfl⟩
  have huo : IsOpen u := hinf u (by rw [hpre_u]; exact hFc.isOpen_compl.connectedComponentIn)
    (Or.inr rfl) (by rw [hpre_u]; exact hEC)
  have hvo : IsOpen v := by
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_iff_forall_mem_open.2 fun y hy => ?_)
    refine ⟨connectedComponentIn Fᶜ y, fun a ha => ⟨connectedComponentIn_subset _ _ ha, fun haC => hy.2 ?_⟩,
      hFc.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hy.1⟩
    have h1 : connectedComponentIn Fᶜ y = connectedComponentIn Fᶜ a := connectedComponentIn_eq ha
    have h2 : C = connectedComponentIn Fᶜ a := connectedComponentIn_eq haC
    rw [h2, ← h1]
    exact mem_connectedComponentIn hy.1
  have huv : Disjoint u v := by
    refine disjoint_left.2 fun q hq hqv => ?_
    obtain ⟨y, hy, rfl⟩ := hqv
    have : y ∈ pt ⁻¹' u := hq
    rw [hpre_u] at this
    exact hy.2 this
  have hcov : connectedComponentIn Tᶜ pole ⊆ u ∪ v := by
    intro q hq
    have hqT : q ∈ Tᶜ := connectedComponentIn_subset _ _ hq
    induction q using OnePoint.rec with
    | infty => exact Or.inl (Or.inr rfl)
    | coe y =>
      by_cases hy : y ∈ C
      · exact Or.inl (Or.inl ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨y, ⟨hqT, hy⟩, rfl⟩
  have hsubu : connectedComponentIn Tᶜ pole ⊆ u :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union huo hvo huv hcov
      ⟨pole, mem_connectedComponentIn hp, Or.inr rfl⟩
  have hclos : pole ∈ closure (pt '' C) := by
    refine mem_closure_iff.2 fun U hU hpU => ?_
    have hc := ((OnePoint.isOpen_iff_of_mem (s := U) hpU).1 hU).2
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
    obtain ⟨m, hm⟩ := exists_nat_gt (max R n)
    have hmn : ‖(m : ℂ)‖ = m := Complex.norm_natCast m
    have hmC : (m : ℂ) ∈ C := hEC (by
      simp only [hE, mem_setOf_eq, hmn]; exact lt_of_le_of_lt (le_max_right _ _) hm)
    refine ⟨pt (m : ℂ), ?_, ⟨_, hmC, rfl⟩⟩
    by_contra h
    have := hR (show (m : ℂ) ∈ (OnePoint.some ⁻¹' U)ᶜ from h)
    rw [Metric.mem_closedBall, dist_zero_right, hmn] at this
    exact not_lt.2 this (lt_of_le_of_lt (le_max_left _ _) hm)
  have hconn : IsPreconnected u := by
    refine IsPreconnected.subset_closure
      (isPreconnected_connectedComponentIn.image pt continuous_pt.continuousOn :
        IsPreconnected (pt '' C)) subset_union_left ?_
    exact union_subset subset_closure (singleton_subset_iff.2 hclos)
  have husub : u ⊆ connectedComponentIn Tᶜ pole :=
    hconn.subset_connectedComponentIn (Or.inr rfl)
      (union_subset hptC (singleton_subset_iff.2 hp))
  have key : connectedComponentIn Tᶜ pole = u := Subset.antisymm hsubu husub
  rw [key]
  show z ∈ pt ⁻¹' u ↔ z ∈ C
  rw [hpre_u]

/-! ## The window event -/

/-- The component of `0` in the complement of the outer lines, in the plane. -/
def outerEvent (K : Set ℂ) : Set AnnularCut :=
  {J | K ⊆ connectedComponentIn (pt ⁻¹' (J.outer.paths.1.trace ∪ J.outer.paths.2.trace))ᶜ 0}

def stubFlat (J : AnnularCut) : Set ℂ := pt ⁻¹' (J.stub.trace ∪ J.stub.trace)

def stubEvent (K : Set ℂ) : Set AnnularCut :=
  ⋃ n : ℕ, {J | stubFlat J ⊆ Metric.closedBall 0 n} ∩
    {J | K ⊆ connectedComponentIn (stubFlat J)ᶜ ((n : ℂ) + 1)}

def windowEvent (K : Set ℂ) : Set AnnularCut := outerEvent K ∩ stubEvent K

theorem measurable_cut_data : Measurable (fun J : AnnularCut =>
    (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)) := comap_measurable _

theorem measurable_outer_paths : Measurable (fun M : OuterObservation => M.paths) := by
  have : Measurable (fun M : OuterObservation =>
      (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) := comap_measurable _
  exact this.fst

theorem measurableSet_windowEvent {K : Set ℂ} (hK : IsCompact K) : MeasurableSet (windowEvent K) := by
  have hstub : Measurable (fun J : AnnularCut => J.stub) := measurable_cut_data.snd.fst
  have hp : Measurable (fun J : AnnularCut => J.outer.paths) :=
    measurable_outer_paths.comp measurable_cut_data.fst
  have ho := code_two (a := fun J : AnnularCut => J.outer.paths.1)
    (b := fun J : AnnularCut => J.outer.paths.2) hp.fst hp.snd
  have hs : Code stubFlat := code_two hstub hstub
  refine (measurableSet_subset_component ho 0 hK).inter (MeasurableSet.iUnion fun n => ?_)
  refine MeasurableSet.inter ?_ (measurableSet_subset_component hs _ hK)
  have e : {J : AnnularCut | stubFlat J ⊆ Metric.closedBall 0 n} =
      ⋂ m : ℕ, {J | Disjoint (Metric.closedBall (0 : ℂ) (n + m + 2) \
        Metric.ball 0 (n + 1 / ((m : ℝ) + 1))) (stubFlat J)} := by
    ext J
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h m
      refine disjoint_left.2 fun z hz hzF => hz.2 ?_
      have h1 := h hzF
      rw [Metric.mem_closedBall] at h1
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt h1 (lt_add_of_pos_right _ (by positivity))
    · intro h z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hc
      rw [not_le] at hc
      obtain ⟨m1, hm1⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
      obtain ⟨m2, hm2⟩ := exists_nat_ge ‖z‖
      set m := max m1 m2
      refine disjoint_left.1 (h m) ⟨?_, ?_⟩ hz
      · rw [Metric.mem_closedBall, dist_zero_right]
        have : (m2 : ℝ) ≤ m := by exact_mod_cast le_max_right m1 m2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · rw [Metric.mem_ball, dist_zero_right, not_lt]
        have : 1 / ((m : ℝ) + 1) ≤ 1 / ((m1 : ℝ) + 1) :=
          Nat.one_div_le_one_div (le_max_left m1 m2)
        linarith
  rw [e]
  exact MeasurableSet.iInter fun m => hs.miss _ ((isCompact_closedBall _ _).diff Metric.isOpen_ball)

/-- On marked cuts the event says that `K` lies in the window. -/
theorem mem_windowEvent {J : AnnularCut} (hJ : J.marked) {K : Set ℂ} (hK : IsCompact K) :
    J ∈ windowEvent K ↔ K ⊆ points J.window := by
  have hgood := hJ.1
  have hfill : J.fill ⊆ J.outer.region := hJ.2.1
  set T := J.stub.trace with hT
  have hTc : IsClosed T := (isCompact_trace _).isClosed
  have hpo : pole ∈ J.outer.paths.1.trace ∪ J.outer.paths.2.trace :=
    Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hgood.1⟩
  have hpreg : pole ∉ J.outer.region := fun h => connectedComponentIn_subset _ _ h hpo
  have hpfill : pole ∉ J.fill := fun h => hpreg (hfill h)
  have hpC : pole ∈ connectedComponentIn Tᶜ pole := by
    by_contra h
    exact hpfill h
  have hpT : pole ∉ T := connectedComponentIn_nonempty_iff.1 ⟨_, hpC⟩
  have hflat : stubFlat J = pt ⁻¹' T := by rw [stubFlat, union_self]
  have hbdd : ∃ n : ℕ, ∀ z : ℂ, pt z ∈ T → ‖z‖ ≤ n := by
    have h1 := (OnePoint.isOpen_iff_of_mem (s := Tᶜ) hpT).1 hTc.isOpen_compl
    have h2 : IsCompact (pt ⁻¹' T) := by
      have := h1.2
      rwa [preimage_compl, compl_compl] at this
    obtain ⟨R, hR⟩ := h2.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine ⟨n, fun z hz => ?_⟩
    have := hR (show z ∈ pt ⁻¹' T from hz)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans hn
  set F0 := pt ⁻¹' (J.outer.paths.1.trace ∪ J.outer.paths.2.trace) with hF0
  have hF0c : IsClosed F0 :=
    ((isCompact_trace _).isClosed.union (isCompact_trace _).isClosed).preimage continuous_pt
  have houter : pt ⁻¹' J.outer.region = connectedComponentIn F0ᶜ 0 := by
    have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
    set S := J.outer.paths.1.trace ∪ J.outer.paths.2.trace with hS
    have hreg : J.outer.region = connectedComponentIn Sᶜ (pt 0) := rfl
    rw [hreg]
    by_cases h0 : pt 0 ∈ S
    · rw [connectedComponentIn_eq_empty (not_not_intro h0),
        connectedComponentIn_eq_empty (F := F0ᶜ) (not_not_intro h0), preimage_empty]
    have hC : connectedComponentIn Sᶜ (pt 0) ⊆ Sᶜ := connectedComponentIn_subset _ _
    have hsub : Sᶜ ⊆ range pt := by
      intro q hq
      induction q using OnePoint.rec with
      | infty => exact absurd hpo hq
      | coe y => exact ⟨y, rfl⟩
    have himg : pt '' (pt ⁻¹' connectedComponentIn Sᶜ (pt 0)) = connectedComponentIn Sᶜ (pt 0) :=
      image_preimage_eq_of_subset (hC.trans hsub)
    apply Subset.antisymm
    · have hpre : IsPreconnected (pt ⁻¹' connectedComponentIn Sᶜ (pt 0)) := by
        rw [← hind.isPreconnected_image, himg]
        exact isPreconnected_connectedComponentIn
      exact hpre.subset_connectedComponentIn (mem_connectedComponentIn h0) fun y hy => hC hy
    · intro y hy
      have h1 : pt '' connectedComponentIn F0ᶜ 0 ⊆ connectedComponentIn Sᶜ (pt 0) := by
        refine (isPreconnected_connectedComponentIn.image pt continuous_pt.continuousOn
          ).subset_connectedComponentIn ⟨0, mem_connectedComponentIn h0, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        exact connectedComponentIn_subset F0ᶜ 0 hx
      exact h1 ⟨y, hy, rfl⟩
  -- the window is the intersection of the two components
  have hwin : ∀ n : ℕ, (∀ z : ℂ, pt z ∈ T → ‖z‖ ≤ n) → points J.window =
      connectedComponentIn F0ᶜ 0 ∩ connectedComponentIn (pt ⁻¹' T)ᶜ ((n : ℂ) + 1) := by
    intro n hn
    have e : pt ⁻¹' J.region =
        connectedComponentIn F0ᶜ 0 ∩ connectedComponentIn (pt ⁻¹' T)ᶜ ((n : ℂ) + 1) := by
      ext z
      have h1 : pt z ∈ J.outer.region ↔ z ∈ connectedComponentIn F0ᶜ 0 := by rw [← houter]; rfl
      have h2 : pt z ∉ J.fill ↔ z ∈ connectedComponentIn (pt ⁻¹' T)ᶜ ((n : ℂ) + 1) := by
        rw [← pole_component_iff hTc hpT hn z]
        exact not_not
      exact and_congr h1 h2
    show interior (pt ⁻¹' J.region) = _
    rw [e]
    exact (hF0c.isOpen_compl.connectedComponentIn.inter
      (hTc.preimage continuous_pt).isOpen_compl.connectedComponentIn).interior_eq
  constructor
  · rintro ⟨ho, hs⟩
    obtain ⟨n, hn1, hn2⟩ := mem_iUnion.1 hs
    rw [mem_setOf_eq, hflat] at hn1 hn2
    have hn : ∀ z : ℂ, pt z ∈ T → ‖z‖ ≤ n := fun z hz => by
      have := hn1 (show z ∈ pt ⁻¹' T from hz)
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    rw [hwin n hn]
    exact subset_inter ho hn2
  · intro h
    obtain ⟨n, hn⟩ := hbdd
    rw [hwin n hn] at h
    refine ⟨h.trans inter_subset_left, mem_iUnion.2 ⟨n, ?_, ?_⟩⟩
    · rw [mem_setOf_eq, hflat]
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hn z hz
    · rw [mem_setOf_eq, hflat]
      exact h.trans inter_subset_right

end IGBlueprint.Root80_5.CW

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real

abbrev CutM.Disc := (ℚ × ℚ) × ℚ

def CutM.centre (i : CutM.Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def CutM.disc (i : CutM.Disc) : Set ℂ := Metric.closedBall (CutM.centre i) (i.2 : ℝ)

def CutM.inner (i : CutM.Disc) : Set ℂ := Metric.ball (CutM.centre i) (i.2 : ℝ)

theorem CutM.exists_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : CutM.Disc, z ∈ CutM.inner i ∧ CutM.disc i ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
  have hd : dist z (CutM.centre ((a, b), r)) < ε/4 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(z - CutM.centre ((a, b), r)).re| < ε/8 := by
      simp [CutM.centre, abs_lt]; constructor <;> linarith
    have h2 : |(z - CutM.centre ((a, b), r)).im| < ε/8 := by
      simp [CutM.centre, abs_lt]; constructor <;> linarith
    linarith
  refine ⟨((a, b), r), ?_, fun w hw => hsub ?_⟩
  · exact Metric.mem_ball.2 (lt_trans hd hr0)
  · have hw' : dist w (CutM.centre ((a, b), r)) ≤ r := Metric.mem_closedBall.1 hw
    rw [Metric.mem_ball]
    have := dist_triangle_right w z (CutM.centre ((a, b), r))
    linarith

theorem cutMeasurable_of (p : PairParameters) (hMean : MeanBorel p) (hMN : MarkedNull) :
    CutMeasurable p := by
  intro c U φ Ω _ P _ K hK hm
  -- the law of the cut is carried by the marked cuts
  have hmk : ∀ᵐ I ∂P.map K, I.marked := by
    have h0 := hMN (P.map K) inferInstance
    obtain ⟨T, hTs, hTm, hTe⟩ := h0.compl.exists_measurable_subset_ae_eq
    refine ae_iff.2 ?_
    change (P.map K) {I : AnnularCut | I.marked}ᶜ = 0
    rw [← measure_congr hTe, Measure.map_apply hK hTm]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hm)
    exact hTs hx
  obtain ⟨M, B, hM, -, hae⟩ := hMean (P.map K) hmk
  set Z : Set AnnularCut := toMeasurable (P.map K)
    {J : AnnularCut | ¬ ∀ z ∈ points J.window, M (J, z) = J.physicalMean p z} with hZ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : (P.map K) Z = 0 := by
    rw [hZ, measure_toMeasurable]
    exact ae_iff.1 (hae.mono fun I h => h.2.2)
  have hKZ : ∀ᵐ x ∂P, K x ∉ Z :=
    ae_of_ae_map hK.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hZ0)
  -- the window, read from the Borel events of discs
  set G : AnnularCut → Set ℂ := fun J =>
    ⋃ i : CutM.Disc, ⋃ _ : J ∈ CW.windowEvent (CutM.disc i), CutM.inner i with hG
  have hGo : ∀ J, IsOpen (G J) := fun J => isOpen_iUnion fun i => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hdc : ∀ i : CutM.Disc, IsCompact (CutM.disc i) := fun i => isCompact_closedBall _ _
  have hGm : ∀ C : Set ℂ, IsCompact C → MeasurableSet {J | C ⊆ G J} := by
    intro C hC
    have e : {J | C ⊆ G J} = ⋃ s : Finset CutM.Disc, ⋃ _ : C ⊆ ⋃ i ∈ s, CutM.inner i,
        ⋂ i ∈ s, CW.windowEvent (CutM.disc i) := by
      ext J
      simp only [mem_setOf_eq, mem_iUnion, mem_iInter, exists_prop]
      constructor
      · intro h
        have h' : C ⊆ ⋃ i : {i : CutM.Disc // J ∈ CW.windowEvent (CutM.disc i)},
            CutM.inner i.1 := by
          intro z hz
          have := h hz
          simp only [hG, mem_iUnion] at this
          obtain ⟨i, hi, hzi⟩ := this
          exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩
        obtain ⟨t, ht⟩ := hC.elim_finite_subcover
          (fun i : {i : CutM.Disc // J ∈ CW.windowEvent (CutM.disc i)} => CutM.inner i.1)
          (fun _ => Metric.isOpen_ball) h'
        refine ⟨t.image Subtype.val, ?_, ?_⟩
        · refine ht.trans (iUnion₂_subset fun i hi => ?_)
          exact subset_iUnion₂ (s := fun (j : CutM.Disc) (_ : j ∈ t.image Subtype.val) => CutM.inner j)
            i.1 (Finset.mem_image_of_mem _ hi)
        · intro i hi
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
          exact j.2
      · rintro ⟨s, hs, hJ⟩ z hz
        obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hs hz)
        simp only [hG, mem_iUnion]
        exact ⟨i, hJ i hi, hzi⟩
    rw [e]
    exact .iUnion fun s => .iUnion fun _ =>
      s.measurableSet_biInter fun i _ => CW.measurableSet_windowEvent (hdc i)
  have hGw : ∀ J : AnnularCut, J.marked → G J = points J.window := by
    intro J hJ
    apply Subset.antisymm
    · refine iUnion_subset fun i => iUnion_subset fun hi => ?_
      exact Metric.ball_subset_closedBall.trans ((CW.mem_windowEvent hJ (hdc i)).1 hi)
    · intro z hz
      obtain ⟨i, hzi, hiU⟩ := CutM.exists_disc J.window.isOpen hz
      simp only [hG, mem_iUnion]
      exact ⟨i, (CW.mem_windowEvent hJ (hdc i)).2 hiU, hzi⟩
  have hsc : IsCompact (tsupport φ) := φ.hasCompactSupport
  refine ⟨CW.windowEvent (tsupport φ), Z,
    fun J => charGaussian (∫ z, (M (J, z) + c * Real.log ‖z‖) * φ z) (greenCov (G J) φ φ),
    CW.measurableSet_windowEvent hsc, hZm, ?_, hKZ, ?_⟩
  · have h1 : Measurable fun J : AnnularCut => ∫ z, (M (J, z) + c * Real.log ‖z‖) * φ z := by
      have h2 : Measurable fun q : AnnularCut × ℂ => (M q + c * Real.log ‖q.2‖) * φ q.2 :=
        (hM.add ((Real.measurable_log.comp measurable_snd.norm).const_mul c)).mul
          (φ.contDiff.continuous.measurable.comp measurable_snd)
      exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have h3 : Measurable fun J : AnnularCut => greenCov (G J) φ φ :=
      N21_2Fin.measurable_greenCov_open hGo hGm _ _
    have h4 : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
      unfold charGaussian
      fun_prop
    exact h4.measurable.comp (h1.prodMk h3)
  · intro J hJ hJZ
    refine ⟨CW.mem_windowEvent hJ hsc, fun hsub => ?_⟩
    have hMJ : ∀ z ∈ points J.window, M (J, z) = J.physicalMean p z := by
      by_contra h
      exact hJZ (subset_toMeasurable _ _ h)
    have e : (∫ z, (M (J, z) + c * Real.log ‖z‖) * φ z) = levelMean p c φ J := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show (M (J, z) + c * Real.log ‖z‖) * φ z = (J.physicalMean p z + c * Real.log ‖z‖) * φ z
      by_cases hz : z ∈ points J.window
      · rw [hMJ z hz]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hsub h)), mul_zero, mul_zero]
    show charGaussian _ (greenCov (G J) φ φ) = levelChar p c φ J
    rw [e, hGw J hJ]
    rfl

end IGBlueprint.Root80_5

namespace IGBlueprint.Root80_5

open MeasureTheory

/-- `ExitField` with `ChainCoupling` replaced by nodes 79.1, 80.1 and 80.2, the proved entrance piece and
the piece `CoupledExtension`. -/
theorem exitField_of_extension (p : PairParameters) (hp : p.good) (hEdge : EdgeAngleBorel)
    (h79 : N79_1) (h801 : N80_1) (h802 : N80_2) (hEnt : Entrance) (hCE : CoupledExtension p)
    (hM0 : CutMeasurable p) (hG : LevelGrowth p) (hR : LevelReading p (TailCoupled p))
    (hUniq : ExteriorRayUnique) : ExitField p :=
  exitField_of_levels p hp hEdge (chainCoupling_of p hp h79 h801 h802 hEnt hEdge hCE) hM0 hG hR hUniq

/-- The same with `CutMeasurable` proved from the Borel mean of group L and from `MarkedNull`. -/
theorem exitField_of_mean (p : PairParameters) (hp : p.good) (hEdge : EdgeAngleBorel)
    (h79 : N79_1) (h801 : N80_1) (h802 : N80_2) (hEnt : Entrance) (hCE : CoupledExtension p)
    (hMean : MeanBorel p) (hMN : MarkedNull) (hG : LevelGrowth p)
    (hR : LevelReading p (TailCoupled p)) (hUniq : ExteriorRayUnique) : ExitField p :=
  exitField_of_extension p hp hEdge h79 h801 h802 hEnt hCE (cutMeasurable_of p hMean hMN) hG hR hUniq

end IGBlueprint.Root80_5

end

end

end

end

end

end

end

end

end
