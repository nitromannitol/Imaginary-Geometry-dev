import IGBlueprint.Lib.N35_1BranchPlane
import IGBlueprint.Lib.N35_1BranchScaled
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.N8_2Cap
import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N61_1C

/-! Node 35.1: general facts used to read the order of two visits. The exit path of a smaller
window is the stop of any later prefix. A ray "passes" a point before another one is a Borel
property. A set of curves staying away from a point is Borel. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1

/-! ### Prefixes and exit paths -/

/-- **The exit path of a window is the stop of any later prefix.** -/
theorem prefix_through {e : PlaneRay} {V : Window} (hV : 0 ∈ points V) (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (hHit : ∃ t, e.η t ∉ points V) {T : ℝ}
    (hT : e.exitTime V ≤ T) :
    (e.prefixTo T).through (pt '' points V)ᶜ = e.exitPath V := by
  obtain ⟨hhit, hprev⟩ := first_hit hV hc h0 hHit
  set τ := e.exitTime V with hτ
  set g : ℝ → ℂ := fun t => if t ≤ 0 then 0 else e.η (T + Real.log t) with hgd
  have hg0 : g 0 = 0 := if_pos le_rfl
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine (continuousAt_const (y := (0:ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with t ht
      exact (if_pos (le_of_lt ht)).symm
    · rw [continuousAt_iff_continuous_left_right]
      refine ⟨continuousWithinAt_const.congr (fun y hy => if_pos hy) hg0, ?_⟩
      rw [← continuousWithinAt_Ioi_iff_Ici]
      change Tendsto g (𝓝[>] 0) (𝓝 (g 0))
      rw [hg0]
      have h1 : Tendsto (fun t => e.η (T + Real.log t)) (𝓝[>] 0) (𝓝 0) :=
        h0.comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (if_neg (not_le.2 ht)).symm
    · have h1 : ContinuousAt (fun t => e.η (T + Real.log t)) x :=
        hc.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hx.ne'))
      refine h1.congr ?_
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact (if_neg (not_le.2 ht)).symm
  set F : ℝ → Sph := fun t => pt (g t) with hFd
  have hF : ContinuousOn F unitInterval := (OnePoint.continuous_coe.comp hg).continuousOn
  set p : RawCurve := N1_1.rawOf hF with hpd
  have hpv : ∀ u : unitInterval, p u = F u := fun _ => rfl
  have hp : e.prefixTo T = Curve.ofRaw p := by
    unfold PlaneRay.prefixTo
    have he : (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))) = F := by
      funext t
      simp only [hFd, hgd]
      split_ifs <;> rfl
    rw [he]
    exact N1_1.ofFun_eq_rawOf hF
  set σ : unitInterval := ⟨Real.exp (τ - T), (Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (by linarith)⟩ with hσ
  have h1 : ∀ u : unitInterval, u < σ → p u ∉ (pt '' points V)ᶜ := by
    intro u hu
    rw [notMem_compl_iff, hpv]
    refine mem_image_of_mem _ ?_
    show g u ∈ points V
    by_cases h : (u:ℝ) ≤ 0
    · rw [show g u = 0 from if_pos h]
      exact hV
    · rw [show g u = e.η (T + Real.log u) from if_neg h]
      refine hprev _ ?_
      have h2 : Real.log (u:ℝ) < τ - T :=
        (Real.log_lt_iff_lt_exp (not_le.1 h)).2 (show (u:ℝ) < Real.exp (τ - T) from hu)
      linarith
  have h2 : p σ ∈ (pt '' points V)ᶜ ∨ σ = 1 := by
    refine Or.inl ?_
    rw [mem_compl_iff, hpv]
    rintro ⟨v, hv, hvv⟩
    have h3 : g σ = e.η τ := by
      have h4 : (0:ℝ) < σ := Real.exp_pos _
      rw [show g σ = e.η (T + Real.log σ) from if_neg (not_le.2 h4)]
      congr 1
      rw [show (σ:ℝ) = Real.exp (τ - T) from rfl, Real.log_exp]
      ring
    have h5 : v = g σ := OnePoint.coe_injective hvv
    exact hhit (h3 ▸ h5 ▸ hv)
  rw [hp, N6_1.through_ofRaw p (τ := σ) h1 h2]
  symm
  unfold PlaneRay.exitPath PlaneRay.prefixTo
  rw [← hτ]
  refine N17_2Chart.ofFun_eq fun u => ?_
  change F ((σ:ℝ) * u) = if (u:ℝ) ≤ 0 then pt 0 else pt (e.η (τ + Real.log u))
  by_cases h : (u:ℝ) ≤ 0
  · have hu0 : (u:ℝ) = 0 := le_antisymm h u.2.1
    rw [if_pos h, hu0, mul_zero]
    exact congrArg pt hg0
  · have hu : (0:ℝ) < u := not_le.1 h
    have hσu : (0:ℝ) < (σ:ℝ) * u := mul_pos (Real.exp_pos _) hu
    rw [if_neg h]
    refine congrArg pt ?_
    rw [show g ((σ:ℝ) * u) = e.η (T + Real.log ((σ:ℝ) * u)) from if_neg (not_le.2 hσu)]
    congr 1
    rw [Real.log_mul (Real.exp_pos _).ne' hu.ne',
      show Real.log (σ:ℝ) = τ - T from Real.log_exp _]
    ring

/-- The finite trace of a prefix of a continuous ray. -/
theorem finiteTrace_prefix {e : PlaneRay} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (s : ℝ) : (e.prefixTo s).finiteTrace = e.trace s := by
  have h1 := N25_1.finiteTrace_map_eq hc h0 0 s
  rw [N8_2Cap.finiteTrace_translate] at h1
  simpa using h1

theorem finiteTrace_dilation {k : ℝ} (hk : k ≠ 0) (c : Curve) (u : ℂ)
    (hu : u ∈ (c.map (dilation k)).finiteTrace) : ∃ v ∈ c.finiteTrace, (k:ℂ)*v = u := by
  change pt u ∈ (c.map (dilation k)).trace at hu
  rw [N30_2Trace.trace_map _ (N61_1.continuous_dilation hk)] at hu
  obtain ⟨q, hq, hqu⟩ := hu
  induction q using OnePoint.rec with
  | infty => exact absurd hqu (OnePoint.infty_ne_coe u)
  | coe v => exact ⟨v, hq, OnePoint.coe_injective hqu⟩

/-! ### Passing one point before another -/

/-- The point `p` lies on the ray before the rational time `r`. -/
def Passed (η : ℝ → ℂ) (p : ℂ) (r : ℚ) := p ∈ closure ((fun t : ℚ => η t) '' Iio r)

/-- The ray meets `p` at a rational time horizon at which it has not met `q`. -/
def Bef (η : ℝ → ℂ) (p q : ℂ) := ∃ r : ℚ, Passed η p r ∧ ¬Passed η q r

theorem passed_iff {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) {p : ℂ}
    (hp : p ≠ 0) (r : ℚ) : Passed η p r ↔ ∃ t ≤ (r:ℝ), η t = p := by
  have hcl : closure ((fun t : ℚ => η t) '' Iio r) = closure (η '' Iio (r:ℝ)) := by
    refine Subset.antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, show (t:ℝ) < r by exact_mod_cast (mem_Iio.1 ht), rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨s, hs1, hs2⟩ := Rat.denseRange_cast.exists_mem_open
        (isOpen_Iio.inter (isOpen_ball.preimage hη) :
          IsOpen (Iio (r:ℝ) ∩ η ⁻¹' ball (η t) ε))
        ⟨t, ht, mem_ball_self hε⟩
      exact ⟨η s, ⟨s, show s < r by exact_mod_cast (mem_Iio.1 hs1), rfl⟩,
        by rw [dist_comm]; exact hs2⟩
  unfold Passed
  rw [hcl]
  constructor
  · intro h
    have h' : p ∈ closure (η '' Iic (r:ℝ)) := closure_mono (image_mono Iio_subset_Iic_self) h
    have hp' : 0 < ‖p‖/2 := by
      have := norm_pos_iff.2 hp
      linarith
    obtain ⟨b, hb⟩ := eventually_atBot.1 (h0 (Metric.ball_mem_nhds (0:ℂ) hp'))
    have hsub : η '' Iic (r:ℝ) ⊆ closedBall 0 (‖p‖/2) ∪ η '' Icc b r := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases h : s ≤ b
      · exact Or.inl (ball_subset_closedBall (hb s h))
      · exact Or.inr ⟨s, ⟨(not_le.1 h).le, hs⟩, rfl⟩
    have hcl' : IsClosed (closedBall (0:ℂ) (‖p‖/2) ∪ η '' Icc b r) :=
      isClosed_closedBall.union ((isCompact_Icc.image hη).isClosed)
    rcases closure_minimal hsub hcl' h' with h1 | ⟨s, hs, hsp⟩
    · rw [mem_closedBall_zero_iff] at h1
      have := norm_pos_iff.2 hp
      linarith
    · exact ⟨s, hs.2, hsp⟩
  · rintro ⟨t, ht, rfl⟩
    have h : t ∈ closure (Iio (r:ℝ)) := by
      rw [closure_Iio]
      exact ht
    exact image_closure_subset_closure_image hη ⟨t, h, rfl⟩

theorem passed_exists {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) {p : ℂ}
    (hp : p ≠ 0) : (∃ r : ℚ, Passed η p r) ↔ ∃ t, η t = p := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨t, -, ht⟩ := (passed_iff hη h0 hp r).1 hr
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    obtain ⟨r, hr⟩ := exists_rat_gt t
    exact ⟨r, (passed_iff hη h0 hp r).2 ⟨t, hr.le, ht⟩⟩

theorem bef_iff {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) {p q : ℂ}
    (hp : p ≠ 0) (hq : q ≠ 0) : Bef η p q ↔ ∃ s, η s = p ∧ ∀ t ≤ s, η t ≠ q := by
  constructor
  · rintro ⟨r, hpr, hqr⟩
    obtain ⟨s, hs, hsp⟩ := (passed_iff hη h0 hp r).1 hpr
    refine ⟨s, hsp, fun t ht htq => hqr ?_⟩
    exact (passed_iff hη h0 hq r).2 ⟨t, ht.trans hs, htq⟩
  · rintro ⟨s, hsp, hno⟩
    have hbdd : BddBelow (η ⁻¹' {q}) := by
      have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq
      obtain ⟨b, hb⟩ := eventually_atBot.1 (h0 (Metric.ball_mem_nhds (0:ℂ) hq'))
      refine ⟨b, fun t ht => le_of_lt (lt_of_not_ge fun h => ?_)⟩
      have h1 := hb t h
      rw [show η t = q from ht, mem_ball_zero_iff] at h1
      exact lt_irrefl _ h1
    have hr : ∃ r : ℚ, s < r ∧ ∀ t ≤ (r:ℝ), η t ≠ q := by
      rcases (η ⁻¹' {q}).eq_empty_or_nonempty with he | hne
      · obtain ⟨r, hr⟩ := exists_rat_gt s
        refine ⟨r, hr, fun t _ ht => ?_⟩
        have : t ∈ η ⁻¹' {q} := ht
        rw [he] at this
        exact this
      · have hmem : sInf (η ⁻¹' {q}) ∈ η ⁻¹' {q} :=
          (isClosed_singleton.preimage hη).csInf_mem hne hbdd
        have hlt : s < sInf (η ⁻¹' {q}) := lt_of_not_ge fun h => hno _ h hmem
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
        refine ⟨r, hr1, fun t ht htq => ?_⟩
        exact absurd (csInf_le hbdd (show t ∈ η ⁻¹' {q} from htq)) (not_le.2 (ht.trans_lt hr2))
    obtain ⟨r, hsr, hrq⟩ := hr
    refine ⟨r, (passed_iff hη h0 hp r).2 ⟨s, hsr.le, hsp⟩, fun h => ?_⟩
    obtain ⟨t, ht, htq⟩ := (passed_iff hη h0 hq r).1 h
    exact hrq t ht htq

/-- Stopping a ray does not change which of two points it meets first, once it meets one. -/
theorem before_stop {η : ℝ → ℂ} {τ : ℝ} {p q : ℂ}
    (h : (∃ t, η (min τ t) = p) ∨ ∃ t, η (min τ t) = q) :
    (∃ s, η (min τ s) = p ∧ ∀ t ≤ s, η (min τ t) ≠ q) ↔
      ∃ s, η s = p ∧ ∀ t ≤ s, η t ≠ q := by
  constructor
  · rintro ⟨s, hs, hno⟩
    refine ⟨min τ s, hs, fun t ht => ?_⟩
    have h1 := hno t (ht.trans (min_le_right _ _))
    rwa [min_eq_right (ht.trans (min_le_left _ _))] at h1
  · rintro ⟨s, hs, hno⟩
    by_cases hsτ : s ≤ τ
    · refine ⟨s, by rwa [min_eq_right hsτ], fun t ht => ?_⟩
      rw [min_eq_right (ht.trans hsτ)]
      exact hno t ht
    rcases h with ⟨t0, ht0⟩ | ⟨t1, ht1⟩
    · refine ⟨min τ t0, by rw [min_eq_right (min_le_left _ _)]; exact ht0, fun t ht => ?_⟩
      have htτ : t ≤ τ := ht.trans (min_le_left _ _)
      rw [min_eq_right htτ]
      exact hno t (htτ.trans (not_le.1 hsτ).le)
    · exact absurd ht1 (hno _ ((min_le_left _ _).trans (not_le.1 hsτ).le))

theorem measurableSet_passed {α : Type} [MeasurableSpace α] {f : α → ℝ → ℂ}
    (hf : ∀ t : ℝ, Measurable fun x => f x t) (p : ℂ) (r : ℚ) :
    MeasurableSet {x | Passed (f x) p r} := by
  have e : {x | Passed (f x) p r} =
      ⋂ n : ℕ, ⋃ t : ℚ, ⋃ _ : t < r, {x | dist p (f x t) < 1/((n:ℝ)+1)} := by
    ext x
    simp only [Passed, mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop]
    rw [Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨_, ⟨t, ht, rfl⟩, hd⟩ := h (1/((n:ℝ)+1)) (by positivity)
      exact ⟨t, ht, hd⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨t, ht, hd⟩ := h n
      exact ⟨_, ⟨t, ht, rfl⟩, hd.trans hn⟩
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (measurable_const.dist (hf t)) measurable_const

theorem measurableSet_visits {α : Type} [MeasurableSpace α] {f : α → ℝ → ℂ}
    (hf : ∀ t : ℝ, Measurable fun x => f x t) (p : ℂ) :
    MeasurableSet {x | ∃ r : ℚ, Passed (f x) p r} := by
  rw [show {x | ∃ r : ℚ, Passed (f x) p r} = ⋃ r : ℚ, {x | Passed (f x) p r} by
    ext x; simp]
  exact MeasurableSet.iUnion fun r => measurableSet_passed hf p r

theorem measurableSet_bef {α : Type} [MeasurableSpace α] {f : α → ℝ → ℂ}
    (hf : ∀ t : ℝ, Measurable fun x => f x t) (p q : ℂ) :
    MeasurableSet {x | Bef (f x) p q} := by
  rw [show {x | Bef (f x) p q} =
      ⋃ r : ℚ, {x | Passed (f x) p r} ∩ {x | Passed (f x) q r}ᶜ by
    ext x; simp [Bef]]
  exact MeasurableSet.iUnion fun r =>
    (measurableSet_passed hf p r).inter (measurableSet_passed hf q r).compl

/-! ### Curves staying away from a point -/

/-- All points of all the curves are at distance at least `ρ` from `-c`. -/
def Away (B : ℕ → Curve) (c : ℂ) (ρ : ℝ) := ∀ k, ∀ u ∈ (B k).finiteTrace, ρ ≤ ‖u+c‖

theorem measurableSet_away (c : ℂ) (ρ : ℝ) : MeasurableSet {B : ℕ → Curve | Away B c ρ} := by
  set W : Set ℂ := {u | ‖u+c‖ < ρ} with hW
  have hWo : IsOpen W :=
    isOpen_lt (continuous_id.add continuous_const).norm continuous_const
  have hO : IsOpen (pt '' W) := OnePoint.isOpenMap_coe W hWo
  have e : {B : ℕ → Curve | Away B c ρ} =
      ⋂ k, {B : ℕ → Curve | ¬ Disjoint (B k).trace (pt '' W)}ᶜ := by
    ext B
    simp only [Away, mem_setOf_eq, mem_iInter, mem_compl_iff, not_not]
    refine forall_congr' fun k => ?_
    rw [disjoint_left]
    constructor
    · rintro h x hx ⟨u, hu, rfl⟩
      exact not_lt.2 (h u hx) hu
    · intro h u hu
      by_contra! hlt
      exact h hu ⟨u, hlt, rfl⟩
  rw [e]
  exact MeasurableSet.iInter fun k =>
    ((N10_7.measurableSet_trace_meets hO).preimage (measurable_pi_apply k)).compl

/-! ### Exhaustions -/

/-- A compact subset of a window lies in a late window of an increasing exhaustion. -/
theorem late_window {U : Window} {V : ℕ → Window} (hV : Exhausts U V) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ points U) : ∃ n0, ∀ n, n0 ≤ n → K ⊆ points (V n) := by
  have hmono : Monotone (fun n => points (V n)) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (hV.1 n).2.2
  obtain ⟨n0, hn0⟩ := hK.elim_directed_cover (fun n => points (V n))
    (fun n => (V n).isOpen) (hV.2 ▸ hKU) hmono.directed_le
  exact ⟨n0, fun n hn => hn0.trans (hmono hn)⟩

/-- The part of the plane, seen from `w`, outside the disk of radius `ρ` about `a`. -/
def far351 (a : ℂ) (ρ : ℝ) (w : ℂ) : Window := win {u : ℂ | ρ < ‖u+w-a‖}

theorem points_far (a : ℂ) (ρ : ℝ) (w : ℂ) : points (far351 a ρ w) = {u : ℂ | ρ < ‖u+w-a‖} :=
  (isOpen_lt continuous_const
    ((continuous_id.add continuous_const).sub continuous_const).norm).interior_eq

theorem far_exhausts {a w : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hw : ρ < ‖w-a‖) :
    Exhausts (far351 a ρ w) (exhauster (far351 a ρ w)) := by
  refine exhausts_of ?_ ?_
  · rw [points_far]
    have e : {u : ℂ | ρ < ‖u+w-a‖} =
        (fun x : ℝ × ℝ => a - w + (x.1:ℂ) * Complex.exp (x.2 * Complex.I)) ''
          (Ioi ρ ×ˢ univ) := by
      ext u
      constructor
      · intro h
        refine ⟨(‖u+w-a‖, Complex.arg (u+w-a)), ⟨h, trivial⟩, ?_⟩
        dsimp only
        rw [Complex.norm_mul_exp_arg_mul_I]
        ring
      · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
        have hr0 : 0 ≤ r := hρ.trans (le_of_lt hr)
        have h1 : a - w + (r:ℂ) * Complex.exp (t * Complex.I) + w - a
            = (r:ℂ) * Complex.exp (t * Complex.I) := by ring
        show ρ < ‖a - w + (r:ℂ) * Complex.exp (t * Complex.I) + w - a‖
        rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr0]
        exact hr
    rw [e]
    exact (isConnected_Ioi.prod isConnected_univ).image _ (by fun_prop : Continuous _).continuousOn
  · rw [points_far]
    show ρ < ‖0+w-a‖
    rwa [zero_add]

/-- A dense list of distinct seeds with the given ones at the even places. -/
theorem exists_seeds {zz : ℕ → ℂ} (hzz : Function.Injective zz) :
    ∃ zs : ℕ → ℂ, DenseRange zs ∧ Function.Injective zs ∧ ∀ n, zs (2*n) = zz n := by
  have hc : (range zz).Countable := countable_range zz
  have hd : Dense (range zz)ᶜ := hc.dense_compl ℂ
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ↥((range zz)ᶜ : Set ℂ)
  set E : Set ℂ := Subtype.val '' D with hE
  have hEc : E.Countable := hDc.image _
  have hEd : Dense E := by
    have h := hd.denseRange_val
    exact h.dense_image continuous_subtype_val hDd
  have hEr : Disjoint E (range zz) := by
    rw [disjoint_left]
    rintro _ ⟨x, -, rfl⟩ h
    exact x.2 h
  have hEi : E.Infinite := by
    intro hfin
    have h1 : E = univ := by
      rw [← hfin.isClosed.closure_eq, hEd.closure_eq]
    have h2 : zz 0 ∈ E := h1 ▸ mem_univ _
    exact disjoint_left.1 hEr h2 (mem_range_self 0)
  haveI := hEc.to_subtype
  haveI := hEi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := E)
  set zs : ℕ → ℂ := fun n => if n % 2 = 0 then zz (n/2) else (e (n/2) : ℂ) with hzs
  have heven : ∀ n, zs (2*n) = zz n := by
    intro n
    simp only [hzs]
    rw [if_pos (by omega), show 2*n/2 = n by omega]
  have hodd : ∀ n, zs (2*n+1) = (e n : ℂ) := by
    intro n
    simp only [hzs]
    rw [if_neg (by omega), show (2*n+1)/2 = n by omega]
  refine ⟨zs, ?_, ?_, heven⟩
  · refine hEd.mono ?_
    intro u hu
    obtain ⟨n, hn⟩ := e.surjective ⟨u, hu⟩
    exact ⟨2*n+1, by rw [hodd, hn]⟩
  · intro m n h
    have hcross : ∀ i j, zz i ≠ (e j : ℂ) := fun i j h =>
      disjoint_left.1 hEr (e j).2 ⟨i, h⟩
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m <;>
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [heven, heven] at h
      rw [hzz h]
    · rw [heven, hodd] at h
      exact absurd h (hcross _ _)
    · rw [hodd, heven] at h
      exact absurd h.symm (hcross _ _)
    · rw [hodd, hodd] at h
      rw [e.injective (Subtype.ext h)]

end IGBlueprint.Lib.N35_1
