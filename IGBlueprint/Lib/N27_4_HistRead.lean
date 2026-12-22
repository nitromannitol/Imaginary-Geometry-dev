import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N29_1Secants
import InteractingSLE.Spec.Restart.ChartMeasRandom

/-!
# Node 27.4: caps read from a random history

Measurability in a random parameter of the objects that build a cap: hits of a compact set by a random path
up to a random time, the closure of a random set, the hydrodynamic map of a random compact hull with its tip
and its inverse, limits along a grid, difference quotients, and the vertical lift of the argument.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (H Hbar)

/-! ### Random paths and random sets -/

section Sets

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A continuous random path up to a random time hits a compact set on a measurable event. -/
theorem measurableSet_path_hits {η : Ω → ℝ≥0 → ℂ} {T : Ω → ℝ≥0} (hc : ∀ K, Continuous (η K))
    (hη : ∀ t, Measurable fun K => η K t) (hT : Measurable T) {L : Set ℂ} (hL : IsCompact L) :
    MeasurableSet {K | (η K '' Icc 0 (T K) ∩ L).Nonempty} := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · simp
  have hunc : Measurable (Function.uncurry fun (t : ℝ≥0) (K : Ω) => η K t) :=
    measurable_uncurry_of_continuous_of_measurable hc hη
  have heq : {K | (η K '' Icc 0 (T K) ∩ L).Nonempty} =
      {K | ∀ m : ℕ, ∃ n : ℕ,
        Metric.infDist (η K (min (TopologicalSpace.denseSeq ℝ≥0 n) (T K))) L < 1 / ((m : ℝ) + 1)} := by
    ext K
    have hcont : Continuous fun t => Metric.infDist (η K t) L :=
      (Metric.continuous_infDist_pt L).comp (hc K)
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, htL⟩ m
      have hcm : Continuous fun s => Metric.infDist (η K (min s (T K))) L :=
        hcont.comp (continuous_id.min continuous_const)
      have ht0 : Metric.infDist (η K (min t (T K))) L < 1 / ((m : ℝ) + 1) := by
        rw [min_eq_left ht.2, Metric.infDist_zero_of_mem htL]
        positivity
      exact (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
        (isOpen_lt hcm continuous_const) ⟨t, ht0⟩
    · intro hall
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (⟨0, by simp⟩ : (Icc (0 : ℝ≥0) (T K)).Nonempty) hcont.continuousOn
      have h0 : Metric.infDist (η K t₀) L = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) Metric.infDist_nonneg
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨n, hn⟩ := hall m
        have h1 := isMinOn_iff.1 hmin (min (TopologicalSpace.denseSeq ℝ≥0 n) (T K))
          ⟨by simp, min_le_right _ _⟩
        linarith
      exact ⟨η K t₀, ⟨t₀, ht₀, rfl⟩, (hL.isClosed.mem_iff_infDist_zero hne).2 h0⟩
  rw [heq]
  refine mset_forall fun m => mset_exists fun n => measurableSet_lt ?_ measurable_const
  exact (Metric.continuous_infDist_pt L).measurable.comp
    (hunc.comp ((measurable_const.min hT).prodMk measurable_id))

/-- The closure of a random set is dyadically hit-measurable if the set hits compact sets measurably. -/
theorem isDyadicHitMeasurable_closure {Kp : Ω → Set ℂ}
    (h : ∀ C : Set ℂ, IsCompact C → MeasurableSet {K | (C ∩ Kp K).Nonempty}) :
    Restart.IsDyadicHitMeasurable fun K => closure (Kp K) := fun n k => by
  have hQ := Restart.isCompact_dyadicSquare n k
  have heq : {K | (Restart.dyadicSquare n k ∩ closure (Kp K)).Nonempty} =
      {K | ∀ r : ℕ, (Metric.cthickening (1 / ((r : ℝ) + 1)) (Restart.dyadicSquare n k) ∩ Kp K).Nonempty} := by
    ext K
    constructor
    · rintro ⟨w, hwQ, hw⟩ r
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hw (1 / ((r : ℝ) + 1)) (by positivity)
      exact ⟨y, Metric.mem_cthickening_of_dist_le y w _ _ hwQ (by rw [dist_comm]; exact hd.le), hy⟩
    · intro hall
      by_contra hne
      have hdis : Disjoint (Restart.dyadicSquare n k) (closure (Kp K)) :=
        Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne)
      obtain ⟨δ, hδ, hd⟩ := hdis.exists_cthickenings hQ isClosed_closure
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt hδ
      obtain ⟨y, hy, hyK⟩ := hall r
      exact Set.disjoint_left.1 hd (Metric.cthickening_mono hr.le _ hy)
        (Metric.self_subset_cthickening _ (subset_closure hyK))
  show MeasurableSet {K | (Restart.dyadicSquare n k ∩ closure (Kp K)).Nonempty}
  rw [heq]
  exact mset_forall fun r => h _ hQ.cthickening

/-- A fixed set together with the chart image of a random path prefix hits compact sets measurably. -/
theorem measurableSet_prefix_hits {η : Ω → ℝ≥0 → ℂ} {T : Ω → ℝ≥0} (hc : ∀ K, Continuous (η K))
    (hη : ∀ t, Measurable fun K => η K t) (hT : Measurable T) {A B : Set ℂ} (hB : IsCompact B)
    {m g : ℂ → ℂ} (hm : ContinuousOn m B) (hg : ContinuousOn g H) {C : Set ℂ} (hC : IsCompact C) :
    MeasurableSet {K | (C ∩ m '' (B ∩ (A ∪ g '' (H ∩ η K '' Icc 0 (T K))))).Nonempty} := by
  have hBC : IsClosed (B ∩ m ⁻¹' C) := hm.preimage_isClosed_of_isClosed hB.isClosed hC.isClosed
  let E : ℕ → Set ℂ := fun n => Metric.closedBall 0 (n : ℝ) ∩ {ζ | 1 / ((n : ℝ) + 1) ≤ ζ.im}
  have hE : ∀ n, IsCompact (E n) := fun n =>
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hEH : ∀ n, E n ⊆ H := fun n ζ hζ => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ ζ.im := hζ.2
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact h2.trans_le h1
  have hL : ∀ n, IsCompact (E n ∩ g ⁻¹' (B ∩ m ⁻¹' C)) := fun n =>
    (hE n).of_isClosed_subset
      ((hg.mono (hEH n)).preimage_isClosed_of_isClosed (hE n).isClosed hBC) inter_subset_left
  have heq : {K | (C ∩ m '' (B ∩ (A ∪ g '' (H ∩ η K '' Icc 0 (T K))))).Nonempty} =
      {_K | (C ∩ m '' (B ∩ A)).Nonempty} ∪
        {K | ∃ n, (η K '' Icc 0 (T K) ∩ (E n ∩ g ⁻¹' (B ∩ m ⁻¹' C))).Nonempty} := by
    ext K
    constructor
    · rintro ⟨_, hyC, z, ⟨hzB, hzA | ⟨ζ, ⟨hζH, hζ⟩, rfl⟩⟩, rfl⟩
      · exact Or.inl ⟨m z, hyC, z, ⟨hzB, hzA⟩, rfl⟩
      · obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ζ.im from hζH)
        obtain ⟨n₂, hn₂⟩ := exists_nat_gt ‖ζ‖
        refine Or.inr ⟨max n₁ n₂, ζ, hζ, ⟨?_, ?_⟩, hzB, hyC⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact hn₂.le.trans (by exact_mod_cast le_max_right n₁ n₂)
        · show 1 / (((max n₁ n₂ : ℕ) : ℝ) + 1) ≤ ζ.im
          refine (one_div_le_one_div_of_le (by positivity) ?_).trans hn₁.le
          have h3 : (n₁ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left n₁ n₂
          linarith
    · rintro (⟨_, hyC, z, ⟨hzB, hzA⟩, rfl⟩ | ⟨n, ζ, hζ, hζE, hζB, hζC⟩)
      · exact ⟨m z, hyC, z, ⟨hzB, Or.inl hzA⟩, rfl⟩
      · exact ⟨m (g ζ), hζC, g ζ, ⟨hζB, Or.inr ⟨ζ, ⟨hEH n hζE, hζ⟩, rfl⟩⟩, rfl⟩
  rw [heq]
  exact (MeasurableSet.const _).union (mset_exists fun n => measurableSet_path_hits hc hη hT (hL n))

/-! ### The map of a random hull -/

/-- The set itself if it is attached to the lower half-plane, otherwise the empty set. -/
def safeHull (K : Set ℂ) : Set ℂ := if IsPreconnected (K ∪ Restart.lowerHalf) then K else ∅

theorem safeHull_isCompact {K : Set ℂ} (hK : IsCompact K) : IsCompact (safeHull K) := by
  unfold safeHull
  split_ifs
  · exact hK
  · exact isCompact_empty

theorem safeHull_preconnected (K : Set ℂ) : IsPreconnected (safeHull K ∪ Restart.lowerHalf) := by
  unfold safeHull
  split_ifs with h
  · exact h
  · rw [empty_union]
    exact (convex_halfSpace_im_le 0).isPreconnected

theorem isDyadicHitMeasurable_safeHull {K : Ω → Set ℂ} (hd : Restart.IsDyadicHitMeasurable K)
    (hc : ∀ ω, IsCompact (K ω)) : Restart.IsDyadicHitMeasurable fun ω => safeHull (K ω) := fun n k => by
  have heq : {ω | (Restart.dyadicSquare n k ∩ safeHull (K ω)).Nonempty} =
      {ω | IsPreconnected (K ω ∪ Restart.lowerHalf)} ∩
        {ω | (Restart.dyadicSquare n k ∩ K ω).Nonempty} := by
    ext ω
    by_cases hp : IsPreconnected (K ω ∪ Restart.lowerHalf) <;> simp [safeHull, hp]
  show MeasurableSet {ω | (Restart.dyadicSquare n k ∩ safeHull (K ω)).Nonempty}
  rw [heq]
  exact (measurableSet_isPreconnected_dyadic hd hc).inter (hd n k)

/-- The hydrodynamic map of the filling of `K`, set to zero off its domain. -/
def hullMap (K : Set ℂ) (ζ : ℂ) : ℂ :=
  if ζ ∈ H \ InteractingSLE.fillH K then ConformalImage.mapOut (InteractingSLE.fillH K) ζ else 0

/-- The boundary value of the hull map at `z`, read along the dense sequence. -/
def hullTip (K : Set ℂ) (z : ℂ) : ℝ :=
  limUnder atTop fun m : ℕ =>
    if hx : ∃ idx : ℕ, ‖denseHPt idx - z‖ < 1 / ((m : ℝ) + 1) ∧ hullMap K (denseHPt idx) ≠ 0
    then (hullMap K (denseHPt (Nat.find hx))).re else 0

/-- The inverse of the hull map in the coordinate with origin `x` and scale `q`, read along the dense
sequence. -/
def hullInv (K : Set ℂ) (x : ℝ) (q z : ℂ) : ℂ :=
  limUnder atTop fun m : ℕ =>
    if hx : ∃ idx : ℕ, hullMap K (denseHPt idx) ≠ 0 ∧
        ‖hullMap K (denseHPt idx) - (q * z + (x : ℂ))‖ < 1 / ((m : ℝ) + 1)
    then denseHPt (Nat.find hx) else Complex.I

variable {K : Ω → Set ℂ}

theorem measurable_hullMap (hd : Restart.IsDyadicHitMeasurable K) (hc : ∀ ω, IsCompact (K ω))
    (hp : ∀ ω, IsPreconnected (K ω ∪ Restart.lowerHalf)) (ζ : ℂ) :
    Measurable fun ω => hullMap (K ω) ζ := by
  have h := Restart.measurable_indicator_mapOut hd hc hp ζ
  have he : (fun ω => hullMap (K ω) ζ) =
      {ω | ζ ∈ H \ InteractingSLE.fillH (K ω)}.indicator
        fun ω => ConformalImage.mapOut (InteractingSLE.fillH (K ω)) ζ := by
    funext ω
    by_cases hz : ζ ∈ H \ InteractingSLE.fillH (K ω)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ζ ∈ H \ InteractingSLE.fillH (K ω)} from hz)]
      exact if_pos hz
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ζ ∈ H \ InteractingSLE.fillH (K ω)} from hz)]
      exact if_neg hz
  rw [he]
  exact h

theorem measurable_hullTip (hd : Restart.IsDyadicHitMeasurable K) (hc : ∀ ω, IsCompact (K ω))
    (hp : ∀ ω, IsPreconnected (K ω ∪ Restart.lowerHalf)) {z : Ω → ℂ} (hz : Measurable z) :
    Measurable fun ω => hullTip (K ω) (z ω) := by
  have hm := measurable_hullMap hd hc hp
  unfold hullTip
  refine (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
  exact measurable_dite_find
    (P := fun idx ω => ‖denseHPt idx - z ω‖ < 1 / ((m : ℝ) + 1) ∧ hullMap (K ω) (denseHPt idx) ≠ 0)
    (f := fun idx ω => (hullMap (K ω) (denseHPt idx)).re) (d := 0)
    (fun idx => mset_and (measurableSet_lt (measurable_const.sub hz).norm measurable_const)
      (measurableSet_eq_fun (hm (denseHPt idx)) measurable_const).compl)
    (fun idx => Complex.measurable_re.comp (hm (denseHPt idx)))

theorem measurable_hullInv (hd : Restart.IsDyadicHitMeasurable K) (hc : ∀ ω, IsCompact (K ω))
    (hp : ∀ ω, IsPreconnected (K ω ∪ Restart.lowerHalf)) {x : Ω → ℝ} (hx : Measurable x) (q z : ℂ) :
    Measurable fun ω => hullInv (K ω) (x ω) q z := by
  have hm := measurable_hullMap hd hc hp
  unfold hullInv
  refine (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
  exact measurable_dite_find
    (P := fun idx ω => hullMap (K ω) (denseHPt idx) ≠ 0 ∧
      ‖hullMap (K ω) (denseHPt idx) - (q * z + (x ω : ℂ))‖ < 1 / ((m : ℝ) + 1))
    (f := fun idx _ => denseHPt idx) (d := Complex.I)
    (fun idx => mset_and (measurableSet_eq_fun (hm (denseHPt idx)) measurable_const).compl
      (measurableSet_lt ((hm (denseHPt idx)).sub
        (measurable_const.add (Complex.measurable_ofReal.comp hx))).norm measurable_const))
    (fun _ => measurable_const)

end Sets

/-! ### Limits along the grid -/

/-- The limit of `F` along the grid points next to `z`. -/
def gridLim (F : ℂ → ℂ) (z : ℂ) : ℂ := limUnder atTop fun m : ℕ => F (gridPt m z)

/-- The derivative as the limit of real difference quotients. -/
def gridDeriv (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder atTop fun m : ℕ =>
    (F (z + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)) - F z) / ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)

/-- Vertical-segment lift of the argument of a nonvanishing function from the real line up to `z`. -/
def vertDerivArgLift (D : ℂ → ℂ) (z : ℂ) : ℝ :=
  limUnder atTop fun N : ℕ =>
    let y₀ : ℝ := min (z.im / 2) (1 / ((N : ℝ) + 2))
    (D ((z.re : ℂ) + (y₀ : ℂ) * Complex.I)).arg +
      ∑ m ∈ Finset.range (N + 1),
        (D ((z.re : ℂ) + ((y₀ + (((m + 1 : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀)) : ℝ) : ℂ) * Complex.I) /
         D ((z.re : ℂ) + ((y₀ + (((m : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀)) : ℝ) : ℂ) * Complex.I)).arg

section Joint

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_gridLim {F : Ω → ℂ → ℂ} (h : ∀ z, Measurable fun ω => F ω z) :
    Measurable fun q : Ω × ℂ => gridLim (F q.1) q.2 := by
  unfold gridLim
  refine (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
  exact measurable_of_countable_range_comp (f := fun q : Ω × ℂ => gridPt m q.2)
    (g := fun a (q : Ω × ℂ) => F q.1 a) ((measurable_gridPt m).comp measurable_snd)
    ((countable_range_gridPt m).mono (by rintro _ ⟨q, rfl⟩; exact mem_range_self _))
    (fun a _ => (h a).comp measurable_fst)

theorem measurable_gridDeriv {F : Ω → ℂ → ℂ} (h : Measurable fun q : Ω × ℂ => F q.1 q.2) :
    Measurable fun q : Ω × ℂ => gridDeriv (F q.1) q.2 := by
  unfold gridDeriv
  refine (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
  exact ((h.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub h).div measurable_const

theorem measurable_vertDerivArgLift {D : Ω → ℂ → ℂ} (h : Measurable fun q : Ω × ℂ => D q.1 q.2) :
    Measurable fun q : Ω × ℂ => vertDerivArgLift (D q.1) q.2 := by
  unfold vertDerivArgLift
  refine (StronglyMeasurable.limUnder fun N => Measurable.stronglyMeasurable ?_).measurable
  have him : Measurable fun q : Ω × ℂ => q.2.im := Complex.measurable_im.comp measurable_snd
  have hy0 : Measurable fun q : Ω × ℂ => min (q.2.im / 2) (1 / ((N : ℝ) + 2)) :=
    (him.div_const 2).min measurable_const
  have hpt : ∀ c : Ω × ℂ → ℝ, Measurable c →
      Measurable fun q : Ω × ℂ => D q.1 ((q.2.re : ℂ) + (c q : ℂ) * Complex.I) := fun c hc =>
    h.comp (measurable_fst.prodMk
      ((Complex.measurable_ofReal.comp (Complex.measurable_re.comp measurable_snd)).add
        ((Complex.measurable_ofReal.comp hc).mul measurable_const)))
  have hc : ∀ a : ℝ, Measurable fun q : Ω × ℂ => min (q.2.im / 2) (1 / ((N : ℝ) + 2)) +
      a * (q.2.im - min (q.2.im / 2) (1 / ((N : ℝ) + 2))) := fun a =>
    hy0.add (measurable_const.mul (him.sub hy0))
  exact (Complex.measurable_arg.comp (hpt _ hy0)).add
    (Finset.measurable_sum _ fun m _ => Complex.measurable_arg.comp ((hpt _ (hc _)).div (hpt _ (hc _))))

end Joint

theorem tendsto_one_div_natCast_add_two :
    Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)

theorem gridLim_eqOn {F g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : EqOn F g U) (hg : ContinuousOn g U) :
    EqOn (gridLim F) g U := fun z hz => by
  have hc : Tendsto (fun m => g (gridPt m z)) atTop (𝓝 (g z)) :=
    (hg.continuousAt (hU.mem_nhds hz)).tendsto.comp (tendsto_gridPt z)
  refine Tendsto.limUnder_eq (hc.congr' ?_)
  filter_upwards [(tendsto_gridPt z).eventually (hU.mem_nhds hz)] with m hm
  exact (hF hm).symm

theorem gridDeriv_eqOn {F g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : EqOn F g U)
    (hg : DifferentiableOn ℂ g U) : EqOn (gridDeriv F) (deriv g) U := fun z hz => by
  have hd := ((hg z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have h1 : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
    · have h0 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_natCast_add_two
      rw [Complex.ofReal_zero] at h0
      exact h0
    · have h0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      exact Complex.ofReal_ne_zero.2 h0.ne'
  have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp h1
  have h2 : Tendsto (fun m : ℕ => z + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 z) := by
    have h3 := (tendsto_const_nhds (x := z)).add (h1.mono_right nhdsWithin_le_nhds)
    rw [add_zero] at h3
    exact h3
  refine Tendsto.limUnder_eq (hs.congr' ?_)
  filter_upwards [h2.eventually (hU.mem_nhds hz)] with m hm
  show ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)⁻¹ • (g (z + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)) - g z) =
    (F (z + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)) - F z) / ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)
  rw [hF hm, hF hz, smul_eq_mul, inv_mul_eq_div]

/-! ### The vertical lift of the argument -/

theorem arg_of_argOf {x : ℝ} {z : ℂ} (h : ArgOf x z) (hx : |x| < Real.pi) : z.arg = x := by
  have h1 : z.arg = ((‖z‖ : ℂ) * cis x).arg := congrArg Complex.arg h.2
  rw [h1, Complex.arg_real_mul _ (norm_pos_iff.2 h.1)]
  unfold cis
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨(abs_lt.1 hx).1, (abs_lt.1 hx).2.le⟩

/-- Points of the vertical segment below a point of a half disk stay in it. -/
theorem vertical_mem_halfDisk {r : ℝ} {z : ℂ} (hz : z ∈ halfDisk r) {y : ℝ} (hy : y ∈ Ioc 0 z.im) :
    (z.re : ℂ) + (y : ℂ) * Complex.I ∈ halfDisk r := by
  have hn : ‖(z.re : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖z‖ := by
    calc ‖(z.re : ℂ) + (y : ℂ) * Complex.I‖ = √(z.re ^ 2 + y ^ 2) := Complex.norm_add_mul_I _ _
      _ ≤ √(z.re ^ 2 + z.im ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hy.1, hy.2])
      _ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := (Complex.norm_add_mul_I _ _).symm
      _ = ‖z‖ := by rw [Complex.re_add_im]
  have hz2 : ‖z‖ < r := by
    have h := hz.2
    rwa [Metric.mem_ball, dist_zero_right] at h
  refine ⟨?_, ?_⟩
  · show 0 < Complex.im _
    simpa using hy.1
  · rw [Metric.mem_ball, dist_zero_right]
    exact hn.trans_lt hz2

/-- The lift only reads the function on the open vertical segment and its upper end. -/
theorem vertDerivArgLift_congr {D D' : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im)
    (h : ∀ y ∈ Ioc (0 : ℝ) z.im, D ((z.re : ℂ) + (y : ℂ) * Complex.I) = D' ((z.re : ℂ) + (y : ℂ) * Complex.I)) :
    vertDerivArgLift D z = vertDerivArgLift D' z := by
  unfold vertDerivArgLift
  refine congrArg (limUnder atTop) (funext fun N => ?_)
  have hy : min (z.im / 2) (1 / ((N : ℝ) + 2)) ∈ Ioc 0 z.im :=
    ⟨lt_min (half_pos hz) (by positivity), (min_le_left _ _).trans (by linarith)⟩
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hp : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      min (z.im / 2) (1 / ((N : ℝ) + 2)) + a * (z.im - min (z.im / 2) (1 / ((N : ℝ) + 2))) ∈ Ioc 0 z.im :=
    fun a h0 h1 => ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩
  dsimp only
  refine congrArg₂ (· + ·) (by rw [h _ hy]) (Finset.sum_congr rfl fun m hm => ?_)
  have h1 : ((m : ℝ) + 1) / ((N : ℝ) + 1) ≤ 1 :=
    (div_le_one hN).2 (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hm))
  have h2 : (m : ℝ) / ((N : ℝ) + 1) ≤ 1 :=
    (div_le_one hN).2 (by exact_mod_cast (Finset.mem_range.1 hm).le)
  rw [h _ (hp _ (by positivity) h1), h _ (hp _ (by positivity) h2)]

/-- The vertical lift agrees with any continuous lift that vanishes at the foot of the segment. -/
theorem vertDerivArgLift_eq_of_lift {D : ℂ → ℂ} {α : ℂ → ℝ} {z : ℂ}
    (hzH : 0 < z.im)
    (hα_c : ContinuousOn α ((fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I) '' Icc 0 z.im))
    (hα0 : α (z.re : ℂ) = 0)
    (harg : ∀ y ∈ Icc (0 : ℝ) z.im, ArgOf (α ((z.re : ℂ) + (y : ℂ) * Complex.I))
      (D ((z.re : ℂ) + (y : ℂ) * Complex.I))) :
    vertDerivArgLift D z = α z := by
  let φ : ℝ → ℝ := fun y => α ((z.re : ℂ) + (y : ℂ) * Complex.I)
  have hline : Continuous fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hφc : ContinuousOn φ (Icc 0 z.im) := hα_c.comp hline.continuousOn fun y hy => ⟨y, hy, rfl⟩
  have hφ0 : φ 0 = 0 := by
    show α ((z.re : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 0
    rw [Complex.ofReal_zero, zero_mul, add_zero]
    exact hα0
  have hφz : φ z.im = α z := congrArg α (Complex.re_add_im z)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hφc) Real.pi Real.pi_pos
  have hstep : ∀ u ∈ Icc (0 : ℝ) z.im, ∀ v ∈ Icc (0 : ℝ) z.im, |v - u| < δ →
      (D ((z.re : ℂ) + (v : ℂ) * Complex.I) / D ((z.re : ℂ) + (u : ℂ) * Complex.I)).arg = φ v - φ u := by
    intro u hu v hv huv
    refine arg_of_argOf ?_ ?_
    · rw [sub_eq_add_neg, div_eq_mul_inv]
      exact N29_1.argOf_product (harg v hv) (argOf_inv_neg (harg u hu))
    · have h1 := hmod v hv u hu (by rw [Real.dist_eq]; exact huv)
      rwa [Real.dist_eq] at h1
  have hYlim : Tendsto (fun N : ℕ => min (z.im / 2) (1 / ((N : ℝ) + 2))) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := z.im / 2)).min tendsto_one_div_natCast_add_two
    rw [min_eq_right (by linarith : (0 : ℝ) ≤ z.im / 2)] at h1
    exact h1
  have hstepLim : Tendsto (fun N : ℕ => z.im / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  unfold vertDerivArgLift
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [hYlim.eventually (gt_mem_nhds hδ), hstepLim.eventually (gt_mem_nhds hδ)] with N hN1 hN2
  set Y : ℝ := min (z.im / 2) (1 / ((N : ℝ) + 2)) with hYdef
  have hY : 0 < Y ∧ Y ≤ z.im :=
    ⟨lt_min (half_pos hzH) (by positivity), (min_le_left _ _).trans (by linarith)⟩
  have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let U : ℕ → ℝ := fun m => Y + ((m : ℝ) / ((N : ℝ) + 1)) * (z.im - Y)
  have hU0 : U 0 = Y := by
    show Y + (((0 : ℕ) : ℝ) / ((N : ℝ) + 1)) * (z.im - Y) = Y
    rw [Nat.cast_zero, zero_div, zero_mul, add_zero]
  have hUN : U (N + 1) = z.im := by
    show Y + (((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) * (z.im - Y) = z.im
    rw [Nat.cast_succ, div_self hNp.ne']
    ring
  have hU : ∀ m ≤ N + 1, U m ∈ Icc 0 z.im := fun m hm => by
    have h1 : (m : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one hNp).2 (by exact_mod_cast hm)
    have h0 : 0 ≤ (m : ℝ) / ((N : ℝ) + 1) := by positivity
    show 0 ≤ Y + ((m : ℝ) / ((N : ℝ) + 1)) * (z.im - Y) ∧ Y + ((m : ℝ) / ((N : ℝ) + 1)) * (z.im - Y) ≤ z.im
    constructor <;> nlinarith [hY.1, hY.2]
  have hUs : ∀ m : ℕ, U (m + 1) = Y + (((m : ℝ) + 1) / ((N : ℝ) + 1)) * (z.im - Y) := fun m => by
    show Y + (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) * (z.im - Y) = _
    rw [Nat.cast_succ]
  have hgap : ∀ m : ℕ, |U (m + 1) - U m| < δ := fun m => by
    have h1 : U (m + 1) - U m = (z.im - Y) / ((N : ℝ) + 1) := by
      rw [hUs]
      show Y + (((m : ℝ) + 1) / ((N : ℝ) + 1)) * (z.im - Y) - (Y + ((m : ℝ) / ((N : ℝ) + 1)) * (z.im - Y)) = _
      field_simp
      ring
    rw [h1, abs_of_nonneg (div_nonneg (sub_nonneg.2 hY.2) hNp.le)]
    exact (div_le_div_of_nonneg_right (by linarith [hY.1]) hNp.le).trans_lt hN2
  have hfirst : (D ((z.re : ℂ) + (Y : ℂ) * Complex.I)).arg = φ Y := by
    refine arg_of_argOf (harg Y ⟨hY.1.le, hY.2⟩) ?_
    have h1 := hmod Y ⟨hY.1.le, hY.2⟩ 0 ⟨le_rfl, hzH.le⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hY.1]; exact hN1)
    rwa [hφ0, Real.dist_eq, sub_zero] at h1
  have hsum : ∑ m ∈ Finset.range (N + 1),
      (D ((z.re : ℂ) + ((Y + (((m : ℝ) + 1) / ((N : ℝ) + 1)) * (z.im - Y) : ℝ) : ℂ) * Complex.I) /
        D ((z.re : ℂ) + ((Y + ((m : ℝ) / ((N : ℝ) + 1)) * (z.im - Y) : ℝ) : ℂ) * Complex.I)).arg =
      φ z.im - φ Y := by
    have e1 : ∀ m ∈ Finset.range (N + 1),
        (D ((z.re : ℂ) + ((Y + (((m : ℝ) + 1) / ((N : ℝ) + 1)) * (z.im - Y) : ℝ) : ℂ) * Complex.I) /
          D ((z.re : ℂ) + ((Y + ((m : ℝ) / ((N : ℝ) + 1)) * (z.im - Y) : ℝ) : ℂ) * Complex.I)).arg =
        φ (U (m + 1)) - φ (U m) := fun m hm => by
      have h1 := hstep (U m) (hU m (Finset.mem_range.1 hm).le) (U (m + 1))
        (hU (m + 1) (Nat.succ_le_of_lt (Finset.mem_range.1 hm))) (hgap m)
      rw [← hUs]
      exact h1
    rw [Finset.sum_congr rfl e1, Finset.sum_range_sub (fun m => φ (U m)) (N + 1), hUN, hU0]
  have key := congrArg₂ (fun a b : ℝ => a + b) hfirst hsum
  refine Eq.trans ?_ key.symm
  show α z = φ Y + (φ z.im - φ Y)
  rw [hφz]
  ring

end IGBlueprint.Lib.N27_4
