import IGBlueprint.Lib.N34_4Read44Meas
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4Secant

/-!
# The argument of the chart of a slot of node 34.4

The lifted argument of a calibrated chart is a function of the chart on a compact set, of the
incoming curve and of the landing time. Also the two elementary facts used to build the chart
record: a path inside a simple arc is followed by a continuous time, and a ray of the chart starting
on an arc reaches every nearby point of the arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_4 IGBlueprint.N27_4CapBoundary

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N24_5.sph_borel'

/-! ### Following a path inside a simple arc -/

theorem exists_time44 {A : ℝ → ℂ} {l u : ℝ} (hAc : ContinuousOn A (Icc l u))
    (hAi : InjOn A (Icc l u)) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hsub : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ A '' Icc l u) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, h r ∈ Icc l u ∧ A (h r) = γ r := by
  haveI : CompactSpace (Icc l u) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hg : IsClosedEmbedding ((Icc l u).restrict A) :=
    hAc.restrict.isClosedEmbedding hAi.injective
  have h0 : ∀ r : Icc (0 : ℝ) 1, ∃ t : Icc l u, (Icc l u).restrict A t = γ r := fun r => by
    obtain ⟨t, ht, e⟩ := hsub r r.2
    exact ⟨⟨t, ht⟩, e⟩
  choose h hh using h0
  have hc : Continuous h := by
    refine hg.isInducing.continuous_iff.2 ?_
    have he : (Icc l u).restrict A ∘ h = (Icc (0 : ℝ) 1).restrict γ := funext hh
    rw [he]
    exact hγ.restrict
  refine ⟨fun r => if hr : r ∈ Icc (0 : ℝ) 1 then (h ⟨r, hr⟩ : ℝ) else 0, ?_, fun r hr => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtype_val.comp hc).congr fun r => ?_
    simp only [restrict_apply, Function.comp_apply, dif_pos r.2, Subtype.coe_eta]
  · simp only [dif_pos hr]
    exact ⟨(h _).2, hh ⟨r, hr⟩⟩

theorem real_mem_closedHalf44 {x ρ : ℝ} (h : |x| ≤ ρ) : (x : ℂ) ∈ closedHalf ρ :=
  ⟨by simp, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩

theorem abs_sign44 (s : Side) : |s.sign| = 1 := by
  cases s <;> simp [Side.sign]

theorem sign_mul_sign44 (s : Side) : s.sign * s.sign = 1 := by
  cases s <;> simp [Side.sign]

theorem sign_mem_ray44 (s : Side) {r : ℝ} (hr : 0 < r) : s.sign * r ∈ s.ray := by
  show 0 < s.sign * (s.sign * r)
  rw [← mul_assoc, sign_mul_sign44, one_mul]
  exact hr

theorem abs_sign_mul44 (s : Side) {r : ℝ} (hr : 0 ≤ r) : |s.sign * r| = r := by
  rw [abs_mul, abs_sign44, one_mul, abs_of_nonneg hr]

/-- A ray of a chart which starts on a simple arc and stays on it reaches every point of the arc
near its start. -/
theorem ray_hits44 {f : ℂ → ℂ} (hfc : ContinuousOn f (closedHalf 2))
    (hfi : InjOn f (closedHalf 2)) (s : Side) {A : ℝ → ℂ} {l u t0 : ℝ}
    (hAc : ContinuousOn A (Icc l u)) (hAi : InjOn A (Icc l u)) (ht0 : t0 ∈ Icc l u)
    (h0 : f 0 = A t0)
    (hsub : ∀ r ∈ Ioc (0 : ℝ) 1, f ((s.sign * (2 * r) : ℝ) : ℂ) ∈ A '' Icc l u) :
    ∃ t1 ∈ Icc l u, t1 ≠ t0 ∧
      ∀ t ∈ uIcc t0 t1, t ≠ t0 → ∃ y ∈ s.ray ∩ Icc (-2 : ℝ) 2, f y = A t := by
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ((s.sign * (2 * r) : ℝ) : ℂ) ∈ closedHalf 2 := by
    intro r hr
    refine real_mem_closedHalf44 ?_
    rw [abs_sign_mul44 s (by linarith [hr.1])]
    linarith [hr.2]
  have h00 : ((s.sign * (2 * (0 : ℝ)) : ℝ) : ℂ) = 0 := by simp
  have hγ : ContinuousOn (fun r : ℝ => f ((s.sign * (2 * r) : ℝ) : ℂ)) (Icc 0 1) :=
    hfc.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.mul continuous_id))).continuousOn hmem
  obtain ⟨h, hhc, hh⟩ := exists_time44 hAc hAi hγ (fun r hr => by
    rcases hr.1.eq_or_lt with e | e
    · refine ⟨t0, ht0, ?_⟩
      rw [← e, h00, h0]
    · exact hsub r ⟨e, hr.2⟩)
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hh0 : h 0 = t0 := hAi (hh 0 hz).1 ht0 (by rw [(hh 0 hz).2, h00, h0])
  refine ⟨h 1, (hh 1 ho).1, fun e => ?_, fun t ht hne => ?_⟩
  · have h1 : f ((s.sign * (2 * (1 : ℝ)) : ℝ) : ℂ) = f 0 := by
      rw [← (hh 1 ho).2, e, h0]
    have h2 := hfi (hmem 1 ho) (by simpa using real_mem_closedHalf44 (x := 0) (ρ := 2) (by simp)) h1
    rw [Complex.ofReal_eq_zero] at h2
    have h3 := abs_sign_mul44 s (r := 2 * 1) (by norm_num)
    rw [h2, abs_zero] at h3
    norm_num at h3
  · have h1 : uIcc (h 0) (h 1) ⊆ h '' uIcc 0 1 :=
      intermediate_value_uIcc (by rwa [uIcc_of_le zero_le_one])
    rw [hh0, uIcc_of_le (zero_le_one' ℝ)] at h1
    obtain ⟨r, hr, hrt⟩ := h1 ht
    have hr0 : 0 < r := by
      refine lt_of_le_of_ne hr.1 fun e => hne ?_
      rw [← hrt, ← e, hh0]
    refine ⟨s.sign * (2 * r), ⟨sign_mem_ray44 s (by positivity), ?_⟩, ?_⟩
    · have h2 := abs_sign_mul44 s (r := 2 * r) (by positivity)
      exact abs_le.1 (by rw [h2]; linarith [hr.2])
    · rw [← (hh r hr).2, hrt]

/-! ### The argument formula -/

/-- The straight path from `p` to `q`. -/
def seg44 (p q : ℂ) (τ : ℝ) : ℂ := (1 - (τ : ℂ)) * p + (τ : ℂ) * q

/-- The derivative of `f` at `w` read on a fixed sequence of difference quotients. -/
def dq44 (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => ((n : ℂ) + 1) * (f (w + 1 / ((n : ℂ) + 1)) - f w)

theorem dq44_eq {f : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ f w) : dq44 f w = deriv f w := by
  have h1 := h.hasDerivAt.tendsto_slope_zero
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => ?_⟩
    exact one_div_ne_zero (Nat.cast_add_one_ne_zero n)
  refine Tendsto.limUnder_eq ((h1.comp h2).congr fun n => ?_)
  simp only [Function.comp_apply, one_div, inv_inv, smul_eq_mul]

theorem measurable_dq44 {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℂ → ℂ}
    (hf : ∀ w, Measurable fun ω => f ω w) (w : ℂ) : Measurable fun ω => dq44 (f ω) w :=
  (StronglyMeasurable.limUnder fun _ =>
    (measurable_const.mul ((hf _).sub (hf _))).stronglyMeasurable).measurable

/-- The lifted argument of the chart `f` at `z`, read from the incoming curve `c` and the landing
time `inc`. -/
def argForm44 (e : Side) (f : ℂ → ℂ) (c : Curve) (inc : ℝ) (z : ℂ) : ℝ :=
  let y0 : ℂ := (e.sign : ℂ)
  let v0 := firstZero44 (fun t => dist (c.run t) (pt (f y0))) 0
  (pos44 c inc - pos44 c 0).arg + windArg44 (fun τ => pos44 c inc - pos44 c (τ * v0))
    - e.select 0 π
  + windArg44 (fun τ => (f (seg44 y0 Complex.I τ) - f 0) / seg44 y0 Complex.I τ)
  + windArg44 (fun τ => if τ < 1 then
      (f ((τ : ℂ) * Complex.I) - f Complex.I) / ((τ : ℂ) * Complex.I - Complex.I)
    else dq44 f Complex.I)
  + windArg44 (fun τ => dq44 f (seg44 Complex.I z τ))

theorem measurable_argForm44 {Ω : Type*} [MeasurableSpace Ω] (e : Side) {f : Ω → ℂ → ℂ}
    {c : Ω → Curve} {inc : Ω → ℝ} (hf : ∀ w, Measurable fun ω => f ω w) (hc : Measurable c)
    (hi : Measurable inc) (z : ℂ) : Measurable fun ω => argForm44 e (f ω) (c ω) (inc ω) z := by
  have hpt : Measurable pt := (OnePoint.continuous_coe : Continuous pt).measurable
  have hv : Measurable fun ω =>
      firstZero44 (fun t => dist ((c ω).run t) (pt (f ω (e.sign : ℂ)))) 0 := by
    refine measurable_firstZero44 (l := fun _ => (0 : ℝ)) measurable_const
      (fun ω => (N17_2Window.continuous_run (c ω)).dist continuous_const)
      (fun _ _ => dist_nonneg) fun g hg => ?_
    exact (N27_4.measurable_curve_run_uncurry.comp (hg.prodMk hc)).dist (hpt.comp (hf _))
  have hpi := measurable_pos44 hc hi
  have hp0 : Measurable fun ω => pos44 (c ω) 0 := measurable_pos44 hc measurable_const
  unfold argForm44
  refine ((((Complex.measurable_arg.comp (hpi.sub hp0)).add
    (measurable_windArg44 fun τ => ?_)).sub measurable_const).add
    (measurable_windArg44 fun τ => ?_)).add (measurable_windArg44 fun τ => ?_) |>.add
    (measurable_windArg44 fun τ => ?_)
  · exact hpi.sub (measurable_pos44 hc (measurable_const.mul hv))
  · exact ((hf _).sub (hf _)).div measurable_const
  · by_cases h : τ < 1
    · simp only [if_pos h]
      exact ((hf _).sub (hf _)).div measurable_const
    · simp only [if_neg h]
      exact measurable_dq44 hf _
  · exact measurable_dq44 hf _

theorem const_of_int44 {S : Set ℝ} (hS : IsPreconnected S) {F : ℝ → ℝ} (hF : ContinuousOn F S)
    (h : ∀ r ∈ S, ∃ n : ℤ, F r = n) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : F a = F b := by
  have key : ∀ a ∈ S, ∀ b ∈ S, F a < F b → False := by
    intro a ha b hb hab
    obtain ⟨m, hm⟩ := h a ha
    obtain ⟨n, hn⟩ := h b hb
    have h1 : m + 1 ≤ n := by
      rw [hm, hn] at hab
      exact_mod_cast hab
    have h2 : (m : ℝ) + 1 / 2 ∈ Icc (F a) (F b) := by
      have h3 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h1
      exact ⟨by rw [hm]; linarith, by rw [hn]; linarith⟩
    obtain ⟨r, hr, hrm⟩ := hS.intermediate_value ha hb hF h2
    obtain ⟨j, hj⟩ := h r hr
    rw [hj] at hrm
    have h4 : (2 : ℝ) * j = 2 * m + 1 := by linarith
    have h5 : (2 : ℤ) * j = 2 * m + 1 := by exact_mod_cast h4
    omega
  rcases lt_trichotomy (F a) (F b) with h1 | h1 | h1
  · exact (key a ha b hb h1).elim
  · exact h1
  · exact (key b hb a ha h1).elim

theorem argOf_sub_int44 {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) :
    ∃ n : ℤ, a = b + n * (2 * π) := by
  have hz : (‖z‖ : ℂ) ≠ 0 := by simpa using ha.1
  have h1 : cis a = cis b := mul_left_cancel₀ hz (ha.2.symm.trans hb.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have h2 : (a : ℂ) * Complex.I = ((b + n * (2 * π) : ℝ) : ℂ) * Complex.I := by
    rw [hn]
    push_cast
    ring
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2

theorem argOf_mul44 {a b : ℝ} {z w : ℂ} (ha : ArgOf a z) (hb : ArgOf b w) :
    ArgOf (a + b) (z * w) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
  have h : cis (a + b) = cis a * cis b := by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [norm_mul, h]
  push_cast
  calc z * w = ((‖z‖ : ℂ) * cis a) * ((‖w‖ : ℂ) * cis b) := by rw [← ha.2, ← hb.2]
    _ = _ := by ring

theorem argOf_neg_ray44 (e : Side) {r : ℝ} (hr : 0 < r) :
    ArgOf (e.select 0 π) (0 - ((e.sign * r : ℝ) : ℂ)) := by
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  cases e
  · have h1 : (0 : ℂ) - ((Side.left.sign * r : ℝ) : ℂ) = r := by simp [Side.sign]
    have h2 : Side.left.select (0 : ℝ) π = 0 := rfl
    rw [h1, h2]
    exact ⟨hr', by rw [hn]; simp [cis]⟩
  · have h1 : (0 : ℂ) - ((Side.right.sign * r : ℝ) : ℂ) = -r := by simp [Side.sign]
    have h2 : Side.right.select (0 : ℝ) π = π := rfl
    rw [h1, h2]
    exact ⟨neg_ne_zero.2 hr', by rw [norm_neg, hn]; simp [cis, Complex.exp_pi_mul_I]⟩

/-- A calibrated chart at a landing has the argument given by the formula. -/
theorem argForm44_eq {k θ : ℝ} {c : Curve} (hc : c ∈ tameSet44) (e : Side) (V : Sector)
    (α : ℂ → ℝ) {inc : ℝ} {y : ℝ → ℝ} (hr : V.r = 2)
    (hfc : ContinuousOn V.f (closedHalf 2)) (hfi : InjOn V.f (closedHalf 2))
    (hfd : DifferentiableOn ℂ V.f (halfDisk 2)) (hL : PairLift (closedHalf 2) V.f V.turn)
    (hW : V.withLift α) (h0 : V.f 0 = pos44 c inc) (hinc : inc ∈ Ioo (0 : ℝ) 1)
    (hy0 : Tendsto y (𝓝[<] inc) (𝓝 0))
    (hy : ∀ᶠ v in 𝓝[<] inc, y v ∈ e.ray ∧ V.f (y v) = pos44 c v)
    (hcal : ∀ᶠ v in 𝓝[<] inc,
      (boundaryPassage k θ c).arg v inc - V.turn (y v) 0 = e.select 0 π)
    (hray : ∀ r ∈ Ioc (0 : ℝ) 1, V.f ((e.sign * r : ℝ) : ℂ) ∈ pos44 c '' Ico 0 inc) :
    ∀ z ∈ halfDisk 2, α z = argForm44 e V.f c inc z := by
  intro z hz
  obtain ⟨hfin, hinj, hmap, him⟩ := hc
  have hrun : InjOn c.run (Ico 0 1) := fun a ha b hb h => hinj ha hb (congrArg value h)
  have hspec := boundaryPassage_spec (k := k) (θ := θ) hfin hrun him
    (fun t ht => le_of_lt (hmap ht))
  obtain ⟨hlift, harg0, -⟩ := hspec
  set b := boundaryPassage k θ c with hb
  have hpos : b.pos = pos44 c := rfl
  rw [hpos] at hlift harg0
  unfold Sector.withLift at hW
  rw [hr] at hW
  obtain ⟨hW1, hW2⟩ := hW
  -- points of the chart disk
  have h0K : (0 : ℂ) ∈ closedHalf 2 := ⟨by simp, by simp⟩
  have hsubK : halfDisk 2 ⊆ closedHalf 2 := fun w hw =>
    ⟨le_of_lt hw.1, (mem_ball_zero_iff.1 hw.2).le⟩
  have hI : Complex.I ∈ halfDisk 2 :=
    ⟨show 0 < Complex.I.im by norm_num, mem_ball_zero_iff.2 (by norm_num)⟩
  have hmemK : ∀ r ∈ Icc (0 : ℝ) 1, ((e.sign * r : ℝ) : ℂ) ∈ closedHalf 2 := by
    intro r hr'
    refine real_mem_closedHalf44 ?_
    rw [abs_sign_mul44 e hr'.1]
    linarith [hr'.2]
  have hz0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1I : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have h00 : ((e.sign * (0 : ℝ) : ℝ) : ℂ) = 0 := by simp
  have hne0 : ∀ r ∈ Ioc (0 : ℝ) 1, ((e.sign * r : ℝ) : ℂ) ≠ 0 := by
    intro r hr' h
    have h2 := abs_sign_mul44 e hr'.1.le
    rw [Complex.ofReal_eq_zero.1 h, abs_zero] at h2
    exact hr'.1.ne h2
  -- the time of the incoming curve at a point of the ray
  have hAc : ContinuousOn (pos44 c) (Icc 0 inc) :=
    (continuousOn_pos44 hfin).mono fun t ht => ht.2.trans_lt hinc.2
  have hAi : InjOn (pos44 c) (Icc 0 inc) :=
    hinj.mono (show Icc 0 inc ⊆ Ico 0 1 from fun t ht => ⟨ht.1, ht.2.trans_lt hinc.2⟩)
  have hγc : ContinuousOn (fun r : ℝ => V.f ((e.sign * r : ℝ) : ℂ)) (Icc 0 1) :=
    hfc.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).continuousOn hmemK
  obtain ⟨h, hhc, hh⟩ := exists_time44 hAc hAi hγc (fun r hr' => by
    rcases hr'.1.eq_or_lt with e' | e'
    · refine ⟨inc, ⟨hinc.1.le, le_rfl⟩, ?_⟩
      rw [← e', h00, h0]
    · exact image_mono Ico_subset_Icc_self (hray r ⟨e', hr'.2⟩))
  have hh0 : h 0 = inc :=
    hAi (hh 0 hz0).1 ⟨hinc.1.le, le_rfl⟩ (by rw [(hh 0 hz0).2, h00, h0])
  have hlt : ∀ r ∈ Ioc (0 : ℝ) 1, h r < inc := by
    intro r hr'
    have hr'' : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hr'
    refine lt_of_le_of_ne (hh r hr'').1.2 fun he => hne0 r hr' ?_
    have h2 : V.f ((e.sign * r : ℝ) : ℂ) = V.f 0 := by rw [← (hh r hr'').2, he, h0]
    exact hfi (hmemK r hr'') h0K h2
  have hsec : ∀ t, 0 ≤ t → t < inc → ((t, inc) : ℝ × ℝ) ∈ secantDomain (Ico 0 1) :=
    fun t h1 h2 => by
      have h3 : t ∈ Ico (0 : ℝ) 1 := ⟨h1, h2.trans hinc.2⟩
      have h4 : inc ∈ Ico (0 : ℝ) 1 := ⟨hinc.1.le, hinc.2⟩
      exact ⟨h3, h4, h2⟩
  -- the calibration does not change along the ray
  let D : ℝ → ℝ := fun r => b.arg (h r) inc - V.turn ((e.sign * r : ℝ) : ℂ) 0
  have hDc : ContinuousOn D (Ioc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact hlift.1.comp ((hhc.mono Ioc_subset_Icc_self).prodMk continuousOn_const) fun r hr' =>
        hsec _ (hh r (Ioc_subset_Icc_self hr')).1.1 (hlt r hr')
    · exact hL.1.comp (((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).continuousOn).prodMk continuousOn_const)
        fun r hr' => ⟨hmemK r (Ioc_subset_Icc_self hr'), h0K, hne0 r hr'⟩
  have hDint : ∀ r ∈ Ioc (0 : ℝ) 1, ∃ n : ℤ, (D r - e.select 0 π) / (2 * π) = n := by
    intro r hr'
    have hr'' : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hr'
    have h1 : ArgOf (b.arg (h r) inc) (pos44 c inc - pos44 c (h r)) :=
      hlift.2 (h r, inc) (hsec _ (hh r hr'').1.1 (hlt r hr'))
    have h2 := (hL.2 _ (hmemK r hr'') 0 h0K (hne0 r hr')).1
    have h3 := argOf_mul44 h2 (argOf_neg_ray44 e hr'.1)
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 (hne0 r hr').symm), h0] at h3
    rw [(hh r hr'').2] at h1
    obtain ⟨n, hn⟩ := argOf_sub_int44 h1 h3
    refine ⟨n, ?_⟩
    rw [div_eq_iff Real.two_pi_pos.ne']
    show b.arg (h r) inc - V.turn ((e.sign * r : ℝ) : ℂ) 0 - e.select 0 π = _
    linarith
  have hDnear : ∀ᶠ r in 𝓝[Ioc (0 : ℝ) 1] 0, D r = e.select 0 π := by
    have h1 : Tendsto h (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝[<] inc) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hlt⟩
      have h2 := (hhc 0 hz0).mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1))
      unfold ContinuousWithinAt at h2
      rwa [hh0] at h2
    have h2 : ∀ᶠ v in 𝓝[<] inc, |y v| < 1 := by
      have h3 := hy0.abs
      rw [abs_zero] at h3
      exact h3.eventually (eventually_lt_nhds zero_lt_one)
    filter_upwards [h1.eventually hcal, h1.eventually hy, h1.eventually h2,
      self_mem_nhdsWithin] with r hc1 hc2 hc3 hr'
    have hr'' : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hr'
    have h4 : ((y (h r) : ℝ) : ℂ) = ((e.sign * r : ℝ) : ℂ) :=
      hfi (real_mem_closedHalf44 (by linarith)) (hmemK r hr'')
        (by rw [hc2.2, (hh r hr'').2])
    show b.arg (h r) inc - V.turn ((e.sign * r : ℝ) : ℂ) 0 = _
    rw [← h4]
    exact hc1
  have hD1 : D 1 = e.select 0 π := by
    haveI : (𝓝[Ioc (0 : ℝ) 1] (0 : ℝ)).NeBot := left_nhdsWithin_Ioc_neBot zero_lt_one
    obtain ⟨r, hr1, hr2⟩ := (hDnear.and self_mem_nhdsWithin).exists
    have h1 : (D r - e.select 0 π) / (2 * π) = (D 1 - e.select 0 π) / (2 * π) :=
      const_of_int44 (F := fun r => (D r - e.select 0 π) / (2 * π)) isPreconnected_Ioc
        ((hDc.sub continuousOn_const).div_const (2 * π)) hDint hr2 h1I
    rw [hr1, sub_self, zero_div, eq_comm, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact sub_eq_zero.1 h1
    · exact absurd h1 Real.two_pi_pos.ne'
  have hσ1 : ((e.sign * (1 : ℝ) : ℝ) : ℂ) = (e.sign : ℂ) := by rw [mul_one]
  have hσK : (e.sign : ℂ) ∈ closedHalf 2 := hσ1 ▸ hmemK 1 ho1
  have hσ0 : (e.sign : ℂ) ≠ 0 := hσ1 ▸ hne0 1 h1I
  have hturn : V.turn (e.sign : ℂ) 0 = b.arg (h 1) inc - e.select 0 π := by
    have h1 : b.arg (h 1) inc - V.turn ((e.sign * (1 : ℝ) : ℝ) : ℂ) 0 = e.select 0 π := hD1
    rw [hσ1] at h1
    linarith
  -- the first time is found by the formula
  have hv : firstZero44 (fun t => dist (c.run t) (pt (V.f (e.sign : ℂ)))) 0 = h 1 := by
    have h1lt : h 1 < 1 := (hlt 1 h1I).trans hinc.2
    have hval : pos44 c (h 1) = V.f (e.sign : ℂ) := by rw [(hh 1 ho1).2, hσ1]
    refine firstZero44_eq ⟨(hh 1 ho1).1.1, h1lt.le⟩ ?_ fun t ht h2 => ?_
    · show dist (c.run (h 1)) (pt (V.f (e.sign : ℂ))) = 0
      rw [← hval]
      unfold pos44
      rw [pt_value44 (Fin44.ne hfin h1lt), dist_self]
    · have h3 : c.run t = pt (V.f (e.sign : ℂ)) := dist_eq_zero.1 h2
      have h4 : pos44 c t = pos44 c (h 1) := by
        rw [hval]
        unfold pos44
        rw [h3]
        rfl
      exact ht.2.ne (hinj ⟨ht.1, ht.2.trans h1lt⟩ ⟨(hh 1 ho1).1.1, h1lt⟩ h4)
  have hW0 : windArg44 (fun τ => pos44 c inc - pos44 c (τ * h 1))
      = b.arg (h 1) inc - (pos44 c inc - pos44 c 0).arg := by
    have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ τ * h 1 ∧ τ * h 1 < inc := by
      intro τ hτ
      have h1 := (hh 1 ho1).1.1
      exact ⟨mul_nonneg hτ.1 h1, (mul_le_of_le_one_left h1 hτ.2).trans_lt (hlt 1 h1I)⟩
    have h1 := windArg44_eq (a := fun τ => b.arg (τ * h 1) inc)
      (γ := fun τ => pos44 c inc - pos44 c (τ * h 1))
      (hlift.1.comp ((continuous_id.mul continuous_const).continuousOn.prodMk continuousOn_const)
        fun τ hτ => hsec _ (hmem τ hτ).1 (hmem τ hτ).2)
      (fun τ hτ => hlift.2 (τ * h 1, inc) (hsec _ (hmem τ hτ).1 (hmem τ hτ).2))
    rw [h1, one_mul, zero_mul, harg0 inc hinc]
  -- the increment along the segment from the end of the ray to `I`
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, seg44 (e.sign : ℂ) Complex.I τ ∈ closedHalf 2 ∧
      seg44 (e.sign : ℂ) Complex.I τ ≠ 0 := by
    intro τ hτ
    have him' : (seg44 (e.sign : ℂ) Complex.I τ).im = τ := by simp [seg44]
    have hre : (seg44 (e.sign : ℂ) Complex.I τ).re = (1 - τ) * e.sign := by simp [seg44]
    refine ⟨⟨by rw [him']; exact hτ.1, ?_⟩, fun h => ?_⟩
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [him', hre, abs_mul, abs_sign44, mul_one, abs_of_nonneg hτ.1,
        abs_of_nonneg (sub_nonneg.2 hτ.2)]
      linarith
    · have h1 : τ = 0 := by rw [← him', h, Complex.zero_im]
      rw [h1] at h
      exact hσ0 (by simpa [seg44] using h)
  have hW1' : windArg44 (fun τ => (V.f (seg44 (e.sign : ℂ) Complex.I τ) - V.f 0)
        / seg44 (e.sign : ℂ) Complex.I τ)
      = V.turn 0 Complex.I - V.turn 0 (e.sign : ℂ) := by
    have hcs : Continuous (seg44 (e.sign : ℂ) Complex.I) := by
      unfold seg44
      exact ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have h1 := windArg44_eq (a := fun τ => V.turn 0 (seg44 (e.sign : ℂ) Complex.I τ))
      (γ := fun τ => (V.f (seg44 (e.sign : ℂ) Complex.I τ) - V.f 0)
        / seg44 (e.sign : ℂ) Complex.I τ)
      (hL.1.comp (continuousOn_const.prodMk hcs.continuousOn)
        fun τ hτ => ⟨h0K, (hseg τ hτ).1, (hseg τ hτ).2.symm⟩)
      (fun τ hτ => by
        have h2 := (hL.2 0 h0K _ (hseg τ hτ).1 (hseg τ hτ).2.symm).1
        rwa [sub_zero] at h2)
    have e1 : seg44 (e.sign : ℂ) Complex.I 1 = Complex.I := by simp [seg44]
    have e0 : seg44 (e.sign : ℂ) Complex.I 0 = (e.sign : ℂ) := by simp [seg44]
    rw [h1, e1, e0]
  -- the increment from `(I, 0)` to the diagonal at `I`
  have hτI : ∀ τ ∈ Icc (0 : ℝ) 1, τ < 1 → (τ : ℂ) * Complex.I ∈ closedHalf 2 ∧
      Complex.I ≠ (τ : ℂ) * Complex.I := by
    intro τ hτ h1
    refine ⟨⟨by simpa using hτ.1, ?_⟩, fun h => ?_⟩
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      linarith [hτ.2]
    · have h2 := congrArg Complex.im h
      simp at h2
      exact h1.ne h2.symm
  have hfI : DifferentiableAt ℂ V.f Complex.I :=
    hfd.differentiableAt ((N26_2.isOpen_halfDisk 2).mem_nhds hI)
  have hW2' : windArg44 (fun τ => if τ < 1 then
        (V.f ((τ : ℂ) * Complex.I) - V.f Complex.I) / ((τ : ℂ) * Complex.I - Complex.I)
      else dq44 V.f Complex.I) = α Complex.I - V.turn Complex.I 0 := by
    let a2 : ℝ → ℝ := fun τ => if τ < 1 then V.turn Complex.I ((τ : ℂ) * Complex.I) else α Complex.I
    have hct : Continuous fun τ : ℝ => (τ : ℂ) * Complex.I :=
      Complex.continuous_ofReal.mul continuous_const
    have hc1 : ContinuousOn (fun τ : ℝ => V.turn Complex.I ((τ : ℂ) * Complex.I))
        (Icc 0 1 ∩ Iio 1) :=
      hL.1.comp (continuousOn_const.prodMk hct.continuousOn)
        fun τ hτ => ⟨hsubK hI, (hτI τ hτ.1 hτ.2).1, (hτI τ hτ.1 hτ.2).2⟩
    have hac : ContinuousOn a2 (Icc 0 1) := by
      intro τ hτ
      rcases hτ.2.lt_or_eq with h1 | h1
      · have h2 : ContinuousWithinAt a2 (Icc 0 1 ∩ Iio 1) τ := by
          refine (hc1 τ ⟨hτ, h1⟩).congr (fun s hs => ?_) ?_
          · exact if_pos hs.2
          · exact if_pos h1
        exact (continuousWithinAt_inter (Iio_mem_nhds h1)).1 h2
      · subst h1
        rw [← continuousWithinAt_diff_self]
        have h2 : a2 1 = α Complex.I := if_neg (lt_irrefl _)
        unfold ContinuousWithinAt
        rw [h2]
        have h3 : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) (𝓝[Icc 0 1 \ {1}] 1)
            (𝓝[≠] Complex.I) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h4 := (hct.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1 \ {1}))
            simpa using h4
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact (hτI s hs.1 (lt_of_le_of_ne hs.1.2 hs.2)).2.symm
        refine ((hW2 _ hI).comp h3).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (if_pos (lt_of_le_of_ne hs.1.2 hs.2)).symm
    have h1 := windArg44_eq (a := a2)
      (γ := fun τ => if τ < 1 then
        (V.f ((τ : ℂ) * Complex.I) - V.f Complex.I) / ((τ : ℂ) * Complex.I - Complex.I)
      else dq44 V.f Complex.I) hac (fun τ hτ => by
        by_cases h2 : τ < 1
        · simp only [a2, if_pos h2]
          exact (hL.2 _ (hsubK hI) _ (hτI τ hτ h2).1 (hτI τ hτ h2).2).1
        · simp only [a2, if_neg h2, dq44_eq hfI]
          exact hW1.2 _ hI)
    have e1 : a2 1 = α Complex.I := if_neg (lt_irrefl _)
    have e0 : a2 0 = V.turn Complex.I 0 := by
      show (if (0 : ℝ) < 1 then V.turn Complex.I (((0 : ℝ) : ℂ) * Complex.I) else α Complex.I) = _
      rw [if_pos zero_lt_one, Complex.ofReal_zero, zero_mul]
    rw [h1, e1, e0]
  -- the increment along the diagonal
  have hconv : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 2)
  have hseg3 : ∀ τ ∈ Icc (0 : ℝ) 1, seg44 Complex.I z τ ∈ halfDisk 2 := by
    intro τ hτ
    have h1 := hconv hI hz (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    simpa [seg44, Complex.real_smul] using h1
  have hW3 : windArg44 (fun τ => dq44 V.f (seg44 Complex.I z τ)) = α z - α Complex.I := by
    have hcs : Continuous (seg44 Complex.I z) := by
      unfold seg44
      exact ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have h1 := windArg44_eq (a := fun τ => α (seg44 Complex.I z τ))
      (γ := fun τ => dq44 V.f (seg44 Complex.I z τ))
      (hW1.1.comp hcs.continuousOn hseg3)
      (fun τ hτ => by
        rw [dq44_eq (hfd.differentiableAt ((N26_2.isOpen_halfDisk 2).mem_nhds (hseg3 τ hτ)))]
        exact hW1.2 _ (hseg3 τ hτ))
    have e1 : seg44 Complex.I z 1 = z := by simp [seg44]
    have e0 : seg44 Complex.I z 0 = Complex.I := by simp [seg44]
    rw [h1, e1, e0]
  have hs1 : V.turn (e.sign : ℂ) 0 = V.turn 0 (e.sign : ℂ) := (hL.2 _ hσK 0 h0K hσ0).2
  have hs2 : V.turn Complex.I 0 = V.turn 0 Complex.I :=
    (hL.2 _ (hsubK hI) 0 h0K Complex.I_ne_zero).2
  simp only [argForm44]
  rw [hv, hW0, hW1', hW2', hW3]
  linarith

end IGBlueprint.Lib.N34_4
