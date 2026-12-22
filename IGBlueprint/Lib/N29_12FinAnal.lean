import IGBlueprint.Lib.N29_12FinExist
import IGBlueprint.Lib.N29_12FinSelect

/-!
# Node 29.12: Borel and analytic conditions on a path

`analytic_cover`: "every positive time is covered by a good interval" is an analytic condition.
`measurableSet_simple`, `isClosed_pace`, `measurableSet_stay`: the conditions on the path alone.
`measurable_arcOf`: the arcs of a path depend measurably on the path and the times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-! ### Projections and covers -/

theorem analytic_proj {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {S : Set (Z × Y)}
    (hS : AnalyticSet S) : AnalyticSet {z | ∃ y, (z, y) ∈ S} := by
  have h1 := hS.image_of_continuous continuous_fst
  convert h1 using 1
  ext z; constructor
  · rintro ⟨y, hy⟩; exact ⟨(z, y), hy, rfl⟩
  · rintro ⟨⟨z', y⟩, hy, rfl⟩; exact ⟨y, hy⟩

theorem analytic_inter {Z : Type*} [TopologicalSpace Z] [T2Space Z] {S T : Set Z}
    (hS : AnalyticSet S) (hT : AnalyticSet T) : AnalyticSet (S ∩ T) := by
  have h1 : AnalyticSet (⋂ b : Bool, bif b then S else T) :=
    AnalyticSet.iInter fun b => by cases b <;> assumption
  convert h1 using 1
  ext z; simp [and_comm]

theorem analytic_open {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] {S : Set Z}
    (hS : IsOpen S) : AnalyticSet S := by
  have := hS.analyticSet_image continuous_id
  rwa [image_id] at this

theorem exists_step {τ : ℕ → ℝ} {t : ℝ} : ∀ m : ℕ, τ 0 ≤ t → t ≤ τ m → 0 < m →
    ∃ i < m, τ i ≤ t ∧ t ≤ τ (i + 1) := fun m => by
  induction m with
  | zero => intro _ _ h; exact absurd h (lt_irrefl 0)
  | succ m ih =>
    intro h0 h1 _
    rcases le_or_gt (τ m) t with h | h
    · exact ⟨m, Nat.lt_succ_self m, h, h1⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd h (not_lt.2 h0)
      · obtain ⟨i, hi, h2⟩ := ih h0 h.le hm
        exact ⟨i, hi.trans (Nat.lt_succ_self m), h2⟩

/-- **Covering all positive times by good intervals is an analytic condition.** -/
theorem analytic_cover {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] {V : Set (Z × (ℝ × ℝ))}
    (hV : AnalyticSet V) :
    AnalyticSet {z | ∀ t > (0 : ℝ), ∃ s r, s < t ∧ t < r ∧ (z, (s, r)) ∈ V} := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have ha1 : ∀ n, a n ≤ (n : ℝ) + 1 := fun n => by
    have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ((div_le_one (by linarith)).2 (by linarith)).trans (by linarith)
  let A : ℕ → Set (Z × (ℕ → ℝ)) := fun i =>
    {z | ∃ q : ℝ × ℝ, (z, q) ∈ {x : (Z × (ℕ → ℝ)) × (ℝ × ℝ) |
      x.2.1 < x.1.2 i ∧ x.1.2 (i + 1) < x.2.2} ∩ (fun x => (x.1.1, x.2)) ⁻¹' V}
  have hA : ∀ i, AnalyticSet (A i) := fun i => by
    refine analytic_proj (analytic_inter ?_ (hV.preimage (by fun_prop)))
    refine analytic_open ?_
    exact IsOpen.inter (s := {x : (Z × (ℕ → ℝ)) × (ℝ × ℝ) | x.2.1 < x.1.2 i})
      (t := {x : (Z × (ℕ → ℝ)) × (ℝ × ℝ) | x.1.2 (i + 1) < x.2.2})
      (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
  let B : ℕ → ℕ → Set (Z × (ℕ → ℝ)) := fun n m =>
    {z | z.2 0 = a n ∧ z.2 m = (n : ℝ) + 1} ∩ ⋂ i : ℕ, {z | i < m → z ∈ A i}
  have hB : ∀ n m, AnalyticSet (B n m) := fun n m => by
    refine analytic_inter (IsClosed.analyticSet ?_) (AnalyticSet.iInter fun i => ?_)
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · by_cases h : i < m
      · simpa only [h, true_implies, ofPred_mem_eq] using hA i
      · simp only [h, false_implies]; exact isClosed_univ.analyticSet
  have hC := AnalyticSet.iInter fun n => AnalyticSet.iUnion fun m => analytic_proj (hB n m)
  convert hC using 1
  ext z
  simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
  constructor
  · intro h n
    let c : {q : ℝ × ℝ // (z, q) ∈ V} → Set (Icc (a n) ((n : ℝ) + 1)) := fun q =>
      {t | q.1.1 < t ∧ (t : ℝ) < q.1.2}
    have hc : ∀ q, IsOpen (c q) := fun q =>
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    obtain ⟨τ, h1, h2, ⟨m, hm⟩, h3⟩ := exists_monotone_Icc_subset_open_cover_Icc (ha1 n) hc
      fun t _ => by
        obtain ⟨s, r, h4, h5, h6⟩ := h t ((ha n).trans_le t.2.1)
        exact mem_iUnion.2 ⟨⟨(s, r), h6⟩, h4, h5⟩
    refine ⟨m, fun i => τ i, ⟨h1, hm m le_rfl⟩, mem_iInter.2 fun i _ => ?_⟩
    obtain ⟨q, hq⟩ := h3 i
    have h4 := hq ⟨le_rfl, h2 (Nat.le_succ i)⟩
    have h5 := hq ⟨h2 (Nat.le_succ i), le_rfl⟩
    exact ⟨q.1, ⟨h4.1, h5.2⟩, q.2⟩
  · intro h t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
    have h1 : t ≤ (n : ℝ) + 1 := by linarith [le_max_left t (1 / t)]
    have h2 : a n ≤ t := by
      have h3 : 1 / t < (n : ℝ) + 1 := by linarith [le_max_right t (1 / t)]
      show 1 / ((n : ℝ) + 1) ≤ t
      rw [div_le_iff₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)]
      rw [div_lt_iff₀ ht] at h3; linarith
    obtain ⟨m, τ, ⟨h3, h4⟩, h5⟩ := h n
    dsimp only at h3 h4
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · -- the case of one point
      have : a 0 = 1 := by simp [a]
      have h6 : a n = (n : ℝ) + 1 := h3.symm.trans h4
      have h7 : a n ≤ 1 := (div_le_one (by have := Nat.cast_nonneg (α := ℝ) n; linarith)).2
        (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      have h8 : (0 : ℝ) < n := (by positivity : (0:ℝ) < 1 / t).trans_le
        ((le_max_right t (1 / t)).trans hn.le)
      linarith
    · obtain ⟨i, hi, h6, h7⟩ := exists_step (τ := τ) (t := t) m (by rw [h3]; exact h2)
        (by rw [h4]; exact h1) hm
      obtain ⟨q, ⟨h8, h9⟩, h10⟩ := mem_iInter.1 h5 i hi
      exact ⟨q.1, q.2, lt_of_lt_of_le h8 h6, lt_of_le_of_lt h7 h9, h10⟩

/-! ### Conditions on the path -/

abbrev Pt := C(ℝ, ℂ)

instance : MeasurableSpace Pt := borel _
instance : BorelSpace Pt := ⟨rfl⟩

theorem measurableSet_stay {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {y : Pt | ∀ t, Complex.exp (y t) ∈ O} := by
  have h1 : {y : Pt | ∀ t, Complex.exp (y t) ∈ O} =
      ⋂ n : ℕ, {y : Pt | MapsTo y (Icc (-(n : ℝ)) n) (Complex.exp ⁻¹' O)} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n t _ => h t, fun h t => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    exact h n (abs_le.1 hn.le)
  rw [h1]
  exact MeasurableSet.iInter fun n => (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
    (hO.preimage Complex.continuous_exp)).measurableSet

theorem isClosed_start (u₀ : ℂ) : IsClosed {y : Pt | ∀ t ≤ 0, y t = u₀} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval_const t) continuous_const

theorem isClosed_pace (U : Window) : IsClosed {y : Pt | Pace U y} := by
  simp only [Pace, ofPred_forall]
  refine isClosed_iInter fun m => isClosed_le ?_ ?_
  · exact (continuous_scl.comp (Complex.continuous_exp.comp (continuous_eval_const _))).div_const _
  · exact (Complex.continuous_exp.comp (continuous_eval_const _)).dist
      (Complex.continuous_exp.comp (continuous_eval_const _))

/-- Simple near every positive time. -/
theorem measurableSet_simple :
    MeasurableSet {y : Pt | ∀ s > 0, LocArc (fun r => Complex.exp (y r)) s} := by
  let I : ℕ → Set ℝ := fun n => Icc (1 / ((n : ℝ) + 1)) (n + 1)
  let K : ℕ → ℕ → ℕ → Set (ℝ × ℝ) := fun n m l => (I n ×ˢ I n) ∩
    {q | dist q.1 q.2 ≤ 1 / ((m : ℝ) + 1) ∧ 1 / ((l : ℝ) + 1) ≤ dist q.1 q.2}
  have hK : ∀ n m l, IsCompact (K n m l) := fun n m l =>
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (IsClosed.inter (s₁ := {q : ℝ × ℝ | dist q.1 q.2 ≤ 1 / ((m : ℝ) + 1)})
        (s₂ := {q : ℝ × ℝ | 1 / ((l : ℝ) + 1) ≤ dist q.1 q.2})
        (isClosed_le (by fun_prop) (by fun_prop)) (isClosed_le (by fun_prop) (by fun_prop)))
  let Φ : Pt → C(ℝ × ℝ, ℂ × ℂ) := fun y => ⟨fun q => (y q.1, y q.2), by fun_prop⟩
  have hΦ : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous fun q : Pt × (ℝ × ℝ) => (q.1 q.2.1, q.1 q.2.2)
    fun_prop
  let O : Set (ℂ × ℂ) := {c | Complex.exp c.1 ≠ Complex.exp c.2}
  have hO : IsOpen O := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h1 : {y : Pt | ∀ s > 0, LocArc (fun r => Complex.exp (y r)) s} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ l : ℕ, Φ ⁻¹' {f | MapsTo f (K n m l) O} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage]
    constructor
    · intro h n
      have hpos : ∀ s ∈ I n, 0 < s := fun s hs => lt_of_lt_of_le (by positivity) hs.1
      let c : {q : ℝ × ℝ // InjOn (fun r => Complex.exp (y r)) (Icc (q.1 - q.2) (q.1 + q.2))} →
        Set ℝ := fun q => Metric.ball q.1.1 q.1.2
      obtain ⟨δ, hδ, h2⟩ := lebesgue_number_lemma_of_metric (s := I n) (c := c) isCompact_Icc
        (fun _ => Metric.isOpen_ball) fun s hs => by
          obtain ⟨d, hd, -, hi⟩ := h s (hpos s hs)
          exact mem_iUnion.2 ⟨⟨(s, d), hi⟩, Metric.mem_ball_self hd⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine ⟨m, fun l q hq he => ?_⟩
      obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hq
      obtain ⟨i, hi⟩ := h2 _ h3
      have e1 := hi (Metric.mem_ball_self hδ)
      have e2 := hi (show q.2 ∈ Metric.ball q.1 δ by rw [Metric.mem_ball, dist_comm]; linarith)
      have hsub : c i ⊆ Icc (i.1.1 - i.1.2) (i.1.1 + i.1.2) := by
        rw [← Real.closedBall_eq_Icc]; exact Metric.ball_subset_closedBall
      have h7 : q.1 = q.2 := i.2 (hsub e1) (hsub e2) he
      rw [h7, dist_self] at h6
      exact absurd h6 (not_le.2 (by positivity))
    · intro h s hs
      obtain ⟨n, hn⟩ := exists_nat_gt (max s (1 / s))
      have h1 : s < (n : ℝ) + 1 := by linarith [le_max_left s (1 / s)]
      have h2 : 1 / ((n : ℝ) + 1) < s := by
        have h3 : 1 / s < (n : ℝ) + 1 := by linarith [le_max_right s (1 / s)]
        rw [div_lt_iff₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)]
        rw [div_lt_iff₀ hs] at h3; linarith
      obtain ⟨m, hm⟩ := h n
      obtain ⟨ε, hε, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Icc_mem_nhds h2 h1)
      have hm0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      refine ⟨min ε (1 / ((m : ℝ) + 1) / 2), lt_min hε (half_pos hm0),
        (Complex.continuous_exp.comp y.continuous).continuousOn, fun a ha b hb hab => ?_⟩
      by_contra hne
      obtain ⟨l, hl⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      have hIn : ∀ a ∈ Icc (s - min ε (1 / ((m : ℝ) + 1) / 2)) (s + min ε (1 / ((m : ℝ) + 1) / 2)),
          a ∈ I n := fun a ha => h3 (by
        rw [Real.closedBall_eq_Icc]
        exact ⟨by linarith [ha.1, min_le_left ε (1 / ((m : ℝ) + 1) / 2)],
          by linarith [ha.2, min_le_left ε (1 / ((m : ℝ) + 1) / 2)]⟩)
      refine hm l (x := (a, b)) ⟨⟨hIn a ha, hIn b hb⟩, ?_, hl.le⟩ hab
      show dist a b ≤ _
      have h4 := min_le_right ε (1 / ((m : ℝ) + 1) / 2)
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  rw [h1]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun l =>
    ((ContinuousMap.isOpen_setOfPred_mapsTo (hK n m l) hO).preimage hΦ).measurableSet

/-! ### Arcs of the path -/

/-- The path on an interval, on the unit interval. -/
def seg (x : Pt × (ℝ × ℝ)) : C(unitInterval, ℂ) :=
  ⟨fun q => x.1 (x.2.1 + (x.2.2 - x.2.1) * q), by fun_prop⟩

theorem continuous_seg : Continuous seg := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun q : (Pt × (ℝ × ℝ)) × unitInterval =>
    q.1.1 (q.1.2.1 + (q.1.2.2 - q.1.2.1) * q.2)
  fun_prop

section Curves

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem continuous_pt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe

theorem measurable_arcOf :
    Measurable fun x : Pt × (ℝ × ℝ) => arc (fun r => Complex.exp (x.1 r)) x.2.1 x.2.2 := by
  let g : C(ℂ, Sph) := ⟨fun c => pt (Complex.exp c), continuous_pt.comp Complex.continuous_exp⟩
  have h1 : (fun x : Pt × (ℝ × ℝ) => arc (fun r => Complex.exp (x.1 r)) x.2.1 x.2.2) =
      Curve.ofRaw ∘ (fun f : C(unitInterval, ℂ) => g.comp f) ∘ seg := by
    funext x
    exact N17_2Chart.ofFun_eq fun q => rfl
  rw [h1]
  exact CurveBorel.continuous_ofRaw.measurable.comp ((ContinuousMap.continuous_postcomp g).comp
    continuous_seg).measurable

end Curves

theorem isOpen_seg {S : Set ℂ} (hS : IsOpen S) :
    IsOpen {x : Pt × (ℝ × ℝ) | ∀ q : unitInterval, seg x q ∈ S} := by
  have h1 := (ContinuousMap.isOpen_setOfPred_mapsTo (X := unitInterval) isCompact_univ hS).preimage
    continuous_seg
  convert h1 using 1
  ext x; exact ⟨fun h q _ => h q, fun h q => h (mem_univ q)⟩

end IGBlueprint.Lib.N29_12Fin
