import IGBlueprint.Lib.N78_TipOnce
import IGBlueprint.Lib.N29_6FinStop
import IGBlueprint.Lib.N78_TrlFinRay
import IGBlueprint.Lib.N78_1Transport

/-!
# 78.1, `boundary_steps`, `TimesOnce`: the rays of the auxiliaries

`Fine`: a measurable set of rays, written with rational times only, for the window of the seed `i`. Its rays are continuous, their stages agree, they
stay in the open half plane and visit their point at each rational time once. `flow_fine`: the law of the flow ray from any seed of height one lives on
`Fine` (the plane ray visits its tip at a fixed time once, `N78_TipOnce`; transfer to the exit laws as in 29.6).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Bon
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.E3.RayW IGBlueprint.Lib.N22_1Fin

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel

local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

/-! ### The set of rays -/

/-- What is asked of a ray, read at rational times. -/
def Fine : Set Ray :=
  {γ | (∀ i, γ i ∈ N22_1.PrefixRegular) ∧ (∀ i, exitT γ i < exitT γ (i+1)) ∧
    (∀ i, ∀ r : ℚ, (r : ℝ) ≤ exitT γ i → (γ i).η r = (γ (i+1)).η r) ∧
    (∀ i, ∃ m : ℕ, ∀ r : ℚ, (r : ℝ) ≤ exitT γ i → 1 / ((m : ℝ) + 1) ≤ ((γ i).η r).im + 1) ∧
    ∀ i, ∀ q : ℚ, (q : ℝ) ≤ exitT γ i → ∀ n : ℕ, ∃ m : ℕ, ∀ r : ℚ, (r : ℝ) ≤ exitT γ i →
      1 / ((n : ℝ) + 1) ≤ |(r : ℝ) - q| → 1 / ((m : ℝ) + 1) ≤ ‖(γ i).η r - (γ i).η q‖}

theorem meas_imp {α : Type*} [MeasurableSpace α] {p q : α → Prop} (hp : MeasurableSet {a | p a}) (hq : MeasurableSet {a | q a}) :
    MeasurableSet {a | p a → q a} := by
  have e : {a | p a → q a} = {a | p a}ᶜ ∪ {a | q a} := by ext a; exact imp_iff_not_or
  rw [e]; exact hp.compl.union hq

theorem meas_eta (i : ℕ) (t : ℝ) : Measurable fun γ : Ray => (γ i).η t :=
  (N22_1Fin.measurable_rayη t).comp (measurable_pi_apply i)

theorem meas_le (i : ℕ) (t : ℝ) : MeasurableSet {γ : Ray | t ≤ exitT γ i} := measurableSet_le measurable_const (measurable_exitT i)

theorem meas_and {α : Type*} [MeasurableSpace α] {p q : α → Prop} (hp : MeasurableSet {a | p a}) (hq : MeasurableSet {a | q a}) :
    MeasurableSet {a | p a ∧ q a} := hp.inter hq

theorem meas_all {α ι : Type*} [MeasurableSpace α] [Countable ι] {p : ι → α → Prop} (h : ∀ i, MeasurableSet {a | p i a}) :
    MeasurableSet {a | ∀ i, p i a} := by
  have e : {a | ∀ i, p i a} = ⋂ i, {a | p i a} := by ext a; simp
  rw [e]; exact MeasurableSet.iInter h

theorem meas_ex {α ι : Type*} [MeasurableSpace α] [Countable ι] {p : ι → α → Prop} (h : ∀ i, MeasurableSet {a | p i a}) :
    MeasurableSet {a | ∃ i, p i a} := by
  have e : {a | ∃ i, p i a} = ⋃ i, {a | p i a} := by ext a; simp
  rw [e]; exact MeasurableSet.iUnion h

theorem measurableSet_fine : MeasurableSet Fine := by
  refine meas_and measurableSet_regular (meas_and measurableSet_increase (meas_and ?_ (meas_and ?_ ?_)))
  · exact meas_all fun i => meas_all fun r => meas_imp (meas_le i r) (measurableSet_eq_fun (meas_eta i r) (meas_eta (i+1) r))
  · exact meas_all fun i => meas_ex fun m => meas_all fun r => meas_imp (meas_le i r)
      (measurableSet_le measurable_const ((Complex.measurable_im.comp (meas_eta i r)).add_const 1))
  · exact meas_all fun i => meas_all fun q => meas_imp (meas_le i q) (meas_all fun n => meas_ex fun m => meas_all fun r =>
      meas_imp (meas_le i r) (meas_imp (MeasurableSet.const _)
        (measurableSet_le measurable_const ((meas_eta i r).sub (meas_eta i q)).norm)))

/-! ### From real times to rational times -/

/-- A positive continuous function on the times up to `T`, bounded below near `-∞`, is bounded below. -/
theorem low {F : ℝ → ℝ} (hF : Continuous F) {K : Set ℝ} (hK : IsClosed K) {T c : ℝ} (hc : 0 < c) (hb : ∀ᶠ t in atBot, c ≤ F t)
    (hp : ∀ t ∈ K, t ≤ T → 0 < F t) : ∃ m : ℕ, ∀ t ∈ K, t ≤ T → 1 / ((m : ℝ) + 1) ≤ F t := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 hb
  have hcp : IsCompact (K ∩ Icc N T) := isCompact_Icc.inter_left hK
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ t ∈ K ∩ Icc N T, δ ≤ F t := by
    rcases (K ∩ Icc N T).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; simp⟩
    · obtain ⟨t, ht, hm⟩ := hcp.exists_isMinOn h hF.continuousOn
      exact ⟨F t, hp t ht.1 ht.2.2, fun s hs => hm hs⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ hc)
  refine ⟨m, fun t ht htT => hm.le.trans ?_⟩
  rcases le_total t N with h | h
  · exact (min_le_right _ _).trans (hN t h)
  · exact (min_le_left _ _).trans (hδ' t ⟨ht, h, htT⟩)

/-- **A regular ray which visits its point once at each rational time is in the set.** -/
theorem fine_of {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : N78_1.GoodRay γ)
    (h : ∀ i, ∀ q : ℚ, (q : ℝ) ≤ exitT γ i → ∀ u ≤ exitT γ i, (γ i).η u = (γ i).η q → u = q) : γ ∈ Fine := by
  have hT : ∀ i, exitT γ i = N78_1.sS γ i := fun i => exitT_eq hg.reg i
  have hc : ∀ i, Continuous (γ i).η := fun i => (N78_1.ray_cont hex hg i).1
  have hz : ∀ i, Tendsto (γ i).η atBot (𝓝 0) := fun i => (N78_1.ray_cont hex hg i).2
  have hinc : ∀ i, exitT γ i < exitT γ (i+1) := fun i => by rw [hT, hT]; exact N78_1.sS_strict hex hg i
  refine ⟨hg.reg, hinc, fun i r hr => ?_, fun i => ?_, fun i q hq n => ?_⟩
  · have h1 := N78_1.path_eq hex hg (n := i) (t := r) (by rw [← hT]; exact hr)
    have h2 := N78_1.path_eq hex hg (n := i+1) (t := r) (by rw [← hT]; exact hr.trans (hinc i).le)
    exact add_right_cancel (h1.symm.trans h2)
  · obtain ⟨m, hm⟩ := low (F := fun t => ((γ i).η t).im + 1) (T := exitT γ i) (c := 1/2) (K := univ)
      ((Complex.continuous_im.comp (hc i)).add continuous_const) isClosed_univ (by norm_num) (by
        have h1 := ((Complex.continuous_im.tendsto (0 : ℂ)).comp (hz i)).add_const (1 : ℝ)
        rw [Complex.zero_im, zero_add] at h1
        exact h1.eventually (le_mem_nhds (by norm_num))) (fun t _ ht => by
        have h1 := N78_1.path_H hex hg (t := t) ⟨i, by rw [← hT]; exact ht⟩
        rw [N78_1.path_eq hex hg (n := i) (by rw [← hT]; exact ht)] at h1
        have h2 : 0 < ((γ i).η t + Complex.I).im := h1
        rwa [Complex.add_im, Complex.I_im] at h2)
    exact ⟨m, fun r hr => hm r (mem_univ _) hr⟩
  · have h0 : (γ i).η q ≠ 0 := by
      obtain ⟨l, -, -, hl⟩ := hg.simple i
      rw [← hl q (by rw [exitT_eq hg.reg] at hq; exact hq)]; exact Complex.exp_ne_zero _
    have h0' : 0 < ‖(γ i).η q‖ := norm_pos_iff.2 h0
    obtain ⟨m, hm⟩ := low (F := fun t => ‖(γ i).η t - (γ i).η q‖) (T := exitT γ i) (c := ‖(γ i).η q‖ / 2)
      (K := {t : ℝ | 1 / ((n : ℝ) + 1) ≤ |t - q|}) ((hc i).sub continuous_const).norm
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs) (half_pos h0') (by
        have h1 := ((hz i).sub_const ((γ i).η q)).norm
        rw [zero_sub, norm_neg] at h1
        exact h1.eventually (le_mem_nhds (half_lt_self h0'))) (fun t ht htT => by
        refine norm_pos_iff.2 (sub_ne_zero.2 fun he => ?_)
        have h1 : 1 / ((n : ℝ) + 1) ≤ |t - q| := ht
        rw [h i q hq t htT he, sub_self, abs_zero] at h1
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    exact ⟨m, fun r hr hrn => hm r hrn hr⟩

/-! ### The law -/

/-- The stopped ray visits its point at a rational time once. -/
def OnceTo (V : Window) (e : PlaneRay) : Prop := ∀ q : ℚ, (q : ℝ) ≤ e.exitTime V → ∀ u ≤ e.exitTime V, e.η u = e.η q → u = q

theorem bare_once {V : Window} {e : PlaneRay} (hl : Leaves V e) : OnceTo V (N26_1Fin.bare V e) ↔ OnceTo V e := by
  unfold OnceTo
  rw [N26_1Fin.bare_exit hl]
  have hη : ∀ u ≤ e.exitTime V, (N26_1Fin.bare V e).η u = e.η u := fun u hu => by
    show e.η (min (e.exitTime V) u) = _
    rw [min_eq_right hu]
  refine forall_congr' fun q => forall_congr' fun hq => forall_congr' fun u => forall_congr' fun hu => ?_
  rw [hη u hu, hη q hq]

theorem maximal_fine {q : ℝ} (hk : flowing q) {m : ℂ → ℝ} (hU : properData Vw m) :
    ∀ᵐ x ∂maximal (Seed.flow q 0 0) Vw m, x.1 ∈ Fine := by
  have hp : (Seed.flow q 0 0).good := N27_1.flow_good' hk
  obtain ⟨hloc, -, -, -⟩ := n22_1 _ Vw m hp hU
  obtain ⟨hex, -, -, -⟩ := N27_5.maximal_exit_law hp hU
  obtain ⟨-, -, hlaw⟩ := N27_1.maximal_spec N30_2Fin.h22 hp hU
  have h1 : ∀ i, ∀ᵐ x ∂maximal (Seed.flow q 0 0) Vw m, OnceTo (exhauster Vw i) (x.1 i) := fun i => by
    have hV := (hex.1 i).1
    have h2 : ∀ᵐ x ∂exitJoint (Seed.flow q 0 0) m (exhauster Vw i) Vw, OnceTo (exhauster Vw i) x.1 := by
      refine N29_6Fin.transfer hp hU hV (fun _ _ a b => (hloc _ hV).1.unique a b) (fun e he => bare_once he) ?_
      have h3 : ∀ᵐ e ∂(Seed.flow q 0 0).rayLaw, ∀ s : ℚ, e.generated ∧ e.η s ≠ 0 ∧ ∀ u : ℝ, e.η u = e.η s → u = s :=
        ae_all_iff.2 fun s => N78_TipOnce.ae_tip_once _ hp hk.2 s
      filter_upwards [h3] with e he s _ u _ hu
      exact (he s).2.2 u hu
    rw [← (hlaw i).2] at h2
    exact ae_of_ae_map (hlaw i).1 h2
  filter_upwards [N78_1.good_ae q hk m hU, ae_all_iff.2 h1] with x hg h2
  refine fine_of hex hg fun i s hs u hu he => ?_
  rw [exitT_eq hg.reg] at hs hu
  exact h2 i s hs u hu he

/-- **The law of a flow ray from a seed of height one.** -/
theorem flow_both {p : PairParameters} (hp : p.good) {e : Exp} {x : DirectedPair} {j : Bool} (h : ∃ l, lensProp e x j l) :
    IsProbabilityMeasure (flowRayLaw p e x j) ∧ ∀ᵐ γ ∂flowRayLaw p e x j, γ ∈ Fine := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hu := seed_height h
  have huH : chartSeed e x j ∈ H := by show 0 < (chartSeed e x j).im; rw [hu]; exact one_pos
  set c := rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ with hc
  set M : ℂ → ℝ := fun w => lensMean (bankL p (e.side j)) (bankR p (e.side j)) w + c with hM
  have hH : Harmonic H M := fun z hz => (lens_harmonicAt _ _ hz).add (InnerProductSpace.harmonicAt_const c)
  have hU := N25_6Fin.proper_around hH huH
  have key : ∀ V : Window, V = Vw → properData V (fun w => M (w + chartSeed e x j)) →
      IsProbabilityMeasure ((maximal (Seed.flow p.q 0 0) V (fun w => M (w + chartSeed e x j))).map Prod.fst) ∧
        ∀ᵐ γ ∂(maximal (Seed.flow p.q 0 0) V (fun w => M (w + chartSeed e x j))).map Prod.fst, γ ∈ Fine := by
    rintro _ rfl hV
    have h1 := N27_1.isProb_maximal N30_2Fin.h22 (N27_1.flow_good' hk) hV
    exact ⟨(Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 h1,
      (ae_map_iff measurable_fst.aemeasurable measurableSet_fine).2 (maximal_fine hk hV)⟩
  exact key _ (around_height hu) hU

theorem flow_prob {p : PairParameters} (hp : p.good) {e : Exp} {x : DirectedPair} {j : Bool} (h : ∃ l, lensProp e x j l) :
    IsProbabilityMeasure (flowRayLaw p e x j) := (flow_both hp h).1

theorem flow_fine {p : PairParameters} (hp : p.good) {e : Exp} {x : DirectedPair} {j : Bool} (h : ∃ l, lensProp e x j l) :
    ∀ᵐ γ ∂flowRayLaw p e x j, γ ∈ Fine := (flow_both hp h).2

end IGBlueprint.Lib.N78_Bon
