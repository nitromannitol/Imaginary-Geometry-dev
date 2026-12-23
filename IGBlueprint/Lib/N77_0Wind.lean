import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N10_9FinOcc
import IGBlueprint.Lib.ExtWangWuLevelEqui

/-! Node 77.0, winding of a curve between two times: a measurable reading of a continuous argument
lift, and its behaviour under a dilation (IG.tex, conclusion of the ordered mixture theorem). -/

open MeasureTheory Set Filter Topology
open scoped unitInterval Real

namespace IGBlueprint.Lib.N77_0

open IGBlueprint IGBlueprint.Lib

/-- The curve scaled by `a`. -/
noncomputable def dilC (a : ℝ) (A : Curve) : Curve := A.map (dilation a)

/-- The ordered pair scaled by `a`. -/
noncomputable def dil (a : ℝ) (x : DirectedPair) : DirectedPair := (dilC a x.1, dilC a x.2)

theorem measurable_dilC {a : ℝ} (ha : 0 < a) : Measurable (dilC a) := by
  have e : Real.exp (-(-Real.log a)) = a := by rw [neg_neg, Real.exp_log ha]
  have h := ExtWangWuLevel.measurable_map_dilation_exp.comp
    (measurable_const.prodMk measurable_id : Measurable fun c : Curve => (-Real.log a, c))
  simp only [Function.comp_def, e, id_eq] at h
  exact h

theorem measurable_dil {a : ℝ} (ha : 0 < a) : Measurable (dil a) :=
  ((measurable_dilC ha).comp measurable_fst).prodMk ((measurable_dilC ha).comp measurable_snd)

/-! ### The winding between two times -/

/-- The sum of the principal angles of a polygon inscribed in the curve between two times. -/
noncomputable def wind (c : Curve) (s t : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => ∑ k ∈ Finset.range (n+1),
    Complex.arg (value (c.run (s + (k+1 : ℕ) * (t-s) / (n+1))) /
      value (c.run (s + (k : ℕ) * (t-s) / (n+1))))

theorem measurable_value : Measurable value := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  refine measurable_of_continuousOn_compl_singleton pole fun y hy => ?_
  refine ContinuousAt.continuousWithinAt ?_
  induction y using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem continuousAt_value {y : Sph} (hy : y ≠ pole) : ContinuousAt value y := by
  induction y using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem run_proj (c : Curve) (q : ℝ) : c.run q = c.rep (projIcc (0 : ℝ) 1 zero_le_one q) := by
  unfold Curve.run
  by_cases h : q ∈ I
  · rw [dif_pos h, projIcc_of_mem zero_le_one h]
  · rw [dif_neg h]
    split_ifs with h0
    · rw [projIcc_of_le_left zero_le_one h0.le]; rfl
    · have h1 : (1 : ℝ) ≤ q := by
        by_contra h1
        exact h ⟨not_lt.1 h0, (not_le.1 h1).le⟩
      rw [projIcc_of_right_le zero_le_one h1]; rfl

theorem measurable_value_run {τ : Curve → ℝ} (hτ : Measurable τ) :
    Measurable fun c : Curve => value (c.run (τ c)) := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  have h : Measurable fun c : Curve => (c.rep, projIcc (0 : ℝ) 1 zero_le_one (τ c)) :=
    CurveRepMeasurable.measurable_rep.prodMk (continuous_projIcc.measurable.comp hτ)
  have he : Measurable fun q : RawCurve × I => q.1 q.2 := continuous_eval.measurable
  have h2 := measurable_value.comp (he.comp h)
  simpa only [Function.comp_def, ← run_proj] using h2

theorem measurable_wind {s t : Curve → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable fun c : Curve => wind c (s c) (t c) := by
  refine (StronglyMeasurable.limUnder fun n : ℕ => ?_).measurable
  refine (Finset.measurable_sum _ fun k _ => ?_).stronglyMeasurable
  refine Complex.measurable_arg.comp (Measurable.div ?_ ?_)
  · exact measurable_value_run (hs.add ((measurable_const.mul (ht.sub hs)).div_const _))
  · exact measurable_value_run (hs.add ((measurable_const.mul (ht.sub hs)).div_const _))

theorem wind_eq {c : Curve} {θ : ℝ → ℝ} (hθ : c.argLift θ) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : wind c s t = θ t - θ s := by
  have hsub : uIcc s t ⊆ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset hs ht
  have hu := isCompact_uIcc.uniformContinuousOn_of_continuous (hθ.1.mono hsub)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  have hmem : ∀ n k : ℕ, k ≤ n+1 → s + (k : ℕ) * (t-s) / (n+1) ∈ uIcc s t := by
    intro n k hk
    have hn : (0 : ℝ) < n+1 := by positivity
    have h1 : (k : ℝ) / (n+1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast hk)⟩
    have h2 := (convex_uIcc s t).add_smul_sub_mem (left_mem_uIcc) (right_mem_uIcc) h1
    rw [smul_eq_mul] at h2
    convert h2 using 2; ring
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  have hsmall : ∀ᶠ n : ℕ in atTop, |t-s| / (n+1) < δ := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |t-s|
    rw [mul_zero] at h
    filter_upwards [h.eventually_lt_const hδ] with n hn
    rwa [mul_one_div] at hn
  filter_upwards [hsmall] with n hn
  set u : ℕ → ℝ := fun k => s + (k : ℕ) * (t-s) / (n+1) with hudef
  have hterm : ∀ k ∈ Finset.range (n+1),
      Complex.arg (value (c.run (u (k+1))) / value (c.run (u k))) = θ (u (k+1)) - θ (u k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h0 : u k ∈ uIcc s t := hmem n k (by omega)
    have h1 : u (k+1) ∈ uIcc s t := hmem n (k+1) (by omega)
    have hstep : dist (u (k+1)) (u k) < δ := by
      have e : u (k+1) - u k = (t-s) / (n+1) := by
        simp only [hudef]; push_cast; ring
      rw [Real.dist_eq, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n+1)]
      exact hn
    have hsmallθ := hd _ h1 _ h0 hstep
    rw [Real.dist_eq, abs_lt] at hsmallθ
    have hval : ∀ v ∈ uIcc s t, value (c.run v) ≠ 0 ∧
        value (c.run v) = (‖value (c.run v)‖ : ℂ) * cis (θ v) := by
      intro v hv
      obtain ⟨hp, h0', hc⟩ := hθ.2 v (hsub hv)
      have hne : value (c.run v) ≠ 0 := by
        intro hz
        apply h0'
        revert hz hp
        induction c.run v using OnePoint.rec with
        | infty => exact fun hp _ => absurd rfl hp
        | coe z => exact fun _ (hz : z = 0) => by rw [hz]; rfl
      refine ⟨hne, ?_⟩
      rw [hc, mul_div_cancel₀]
      exact_mod_cast (norm_pos_iff.2 hne).ne'
    obtain ⟨n0, e0⟩ := hval _ h0
    obtain ⟨n1, e1⟩ := hval _ h1
    have hq : value (c.run (u (k+1))) / value (c.run (u k))
        = ((‖value (c.run (u (k+1)))‖ / ‖value (c.run (u k))‖ : ℝ) : ℂ) *
          (Complex.cos ((θ (u (k+1)) - θ (u k) : ℝ) : ℂ) +
            Complex.sin ((θ (u (k+1)) - θ (u k) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_mul_I]
      conv_lhs => rw [e1, e0]
      have e2 : Complex.exp (((θ (u (k+1)) - θ (u k) : ℝ) : ℂ) * Complex.I)
          = cis (θ (u (k+1))) / cis (θ (u k)) := by
        unfold cis
        rw [← Complex.exp_sub]; congr 1; push_cast; ring
      rw [e2, Complex.ofReal_div, div_mul_div_comm]
    rw [hq, Complex.arg_mul_cos_add_sin_mul_I
      (div_pos (norm_pos_iff.2 n1) (norm_pos_iff.2 n0)) ⟨hsmallθ.1, hsmallθ.2.le⟩]
  have h := Finset.sum_range_sub (fun k => θ (u k)) (n+1)
  rw [← Finset.sum_congr rfl hterm] at h
  have e0 : u 0 = s := by simp [hudef]
  have e1 : u (n+1) = t := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [hudef]; push_cast; field_simp; ring
  rw [e0, e1] at h
  exact h.symm

/-! ### The first and the last time at a radius -/

/-- The times at which the curve has modulus `r`. -/
def radTimes (A : Curve) (r : ℝ) : Set ℝ := {t ∈ unitInterval | A.run t ∈ radiusSet r}

theorem mem_radiusSet {y : Sph} {r : ℝ} : y ∈ radiusSet r ↔ y ≠ pole ∧ ‖value y‖ = r := by
  induction y using OnePoint.rec with
  | infty =>
    constructor
    · rintro ⟨z, -, hz⟩
      exact absurd hz (OnePoint.coe_ne_infty z)
    · exact fun h => absurd rfl h.1
  | coe z =>
    constructor
    · rintro ⟨w, hw, he⟩
      obtain rfl : w = z := OnePoint.coe_injective he
      exact ⟨OnePoint.coe_ne_infty _, hw⟩
    · exact fun h => ⟨z, h.2, rfl⟩

theorem isClosed_radiusSet (r : ℝ) : IsClosed (radiusSet r : Set Sph) := by
  have h : IsCompact {z : ℂ | ‖z‖ = r} := by
    have e : {z : ℂ | ‖z‖ = r} = Metric.sphere 0 r := by ext z; simp
    rw [e]; exact isCompact_sphere _ _
  exact (h.image OnePoint.continuous_coe).isClosed

theorem compact_radTimes (A : Curve) (r : ℝ) : IsCompact (radTimes A r) := by
  have h : IsClosed (unitInterval ∩ A.run ⁻¹' radiusSet r) :=
    (N1_2.continuousOn_run A).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_radiusSet r)
  exact isCompact_Icc.of_isClosed_subset h inter_subset_left

theorem proper_run {A : Curve} (hA : A ∈ properCurves) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    A.run t ≠ pt 0 ∧ A.run t ≠ pole := by
  have h : A.run t ∈ A.openTrace := ⟨t, ht, rfl⟩
  have h2 := disjoint_left.1 hA.2.2 h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h2
  exact h2

theorem radTimes_facts {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    (radTimes A r).Nonempty ∧ radTimes A r ⊆ Ioo (0 : ℝ) 1 := by
  have h0 : A.run 0 = pt 0 := hA.1
  have h1 : A.run 1 = pole := hA.2.1
  refine ⟨?_, fun t ht => ?_⟩
  · have hO : IsOpen ((((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) r)ᶜ) :=
      OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    have hpole : A.run 1 ∈ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) r)ᶜ := by
      rw [h1]; exact OnePoint.infty_notMem_image_coe
    have hnear : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        t ∈ Ioo (0 : ℝ) 1 ∧ A.run t ∈ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) r)ᶜ := by
      have hI : 𝓝[<] (1 : ℝ) ≤ 𝓝[unitInterval] 1 := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one' ℝ)]
        exact nhdsWithin_mono _ Ioo_subset_Icc_self
      refine Filter.Eventually.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ)) (hI ?_)
      exact (N1_2.continuousOn_run A 1 (right_mem_Icc.2 zero_le_one)).preimage_mem_nhdsWithin
        (hO.mem_nhds hpole)
    obtain ⟨t1, ht1, hout⟩ := hnear.exists
    have hfin : ∀ t ∈ Icc 0 t1, A.run t ≠ pole := by
      intro t ht
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, h0]; exact OnePoint.coe_ne_infty _
      · exact (proper_run hA ⟨h, ht.2.trans_lt ht1.2⟩).2
    have hcont : ContinuousOn (fun t => ‖value (A.run t)‖) (Icc 0 t1) := by
      intro t ht
      have hsub : Icc (0 : ℝ) t1 ⊆ unitInterval := Icc_subset_Icc_right ht1.2.le
      exact ((continuousAt_value (hfin t ht)).comp_continuousWithinAt
        ((N1_2.continuousOn_run A t (hsub ht)).mono hsub)).norm
    have hbig : r ≤ ‖value (A.run t1)‖ := by
      have hp := hfin t1 (right_mem_Icc.2 ht1.1.le)
      revert hp hout
      induction A.run t1 using OnePoint.rec with
      | infty => exact fun _ hp => absurd rfl hp
      | coe z =>
        intro hout _
        by_contra h
        have h' : ‖z‖ < r := not_le.1 h
        exact hout ⟨z, mem_closedBall_zero_iff.2 h'.le, rfl⟩
    have hz : ‖value (A.run 0)‖ = 0 := by
      rw [h0]; exact norm_zero
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc ht1.1.le hcont
      (show r ∈ Icc ‖value (A.run 0)‖ ‖value (A.run t1)‖ from ⟨le_of_eq_of_le hz hr.le, hbig⟩)
    exact ⟨t, ⟨ht.1, ht.2.trans ht1.2.le⟩, mem_radiusSet.2 ⟨hfin t ht, he⟩⟩
  · obtain ⟨htI, htr⟩ := ht
    obtain ⟨hp, hn⟩ := mem_radiusSet.1 htr
    refine ⟨htI.1.lt_of_ne fun h => ?_, htI.2.lt_of_ne fun h => ?_⟩
    · rw [← h, h0] at hn
      have hz : ‖value (pt 0)‖ = 0 := norm_zero
      exact hr.ne (hz.symm.trans hn)
    · rw [h, h1] at hp
      exact hp rfl

theorem firstRadius_eq {A : Curve} {r : ℝ} (h : (radTimes A r).Nonempty) :
    A.firstRadius r = sInf (radTimes A r) := by
  have hb : BddBelow (radTimes A r) := (compact_radTimes A r).bddBelow
  have h1 : sInf (radTimes A r) ≤ 1 := by
    obtain ⟨t, ht⟩ := h
    exact (csInf_le hb ht).trans ht.1.2
  show sInf (insert 1 (radTimes A r)) = _
  rw [csInf_insert hb h, inf_eq_right.2 h1]

theorem first_mem {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    A.firstRadius r ∈ radTimes A r ∧ A.firstRadius r ∈ Ioo (0 : ℝ) 1 := by
  have h := radTimes_facts hA hr
  have hm := (compact_radTimes A r).sInf_mem h.1
  rw [← firstRadius_eq h.1] at hm
  exact ⟨hm, h.2 hm⟩

theorem last_mem {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    A.lastRadius r ∈ radTimes A r ∧ A.lastRadius r ∈ Ioo (0 : ℝ) 1 := by
  have h := radTimes_facts hA hr
  have hm := (compact_radTimes A r).sSup_mem h.1
  exact ⟨hm, h.2 hm⟩

/-! ### Measurability of these times -/

/-- A continuous function on the sphere which vanishes exactly on the circle of radius `r`. -/
noncomputable def hitFn (r : ℝ) (y : Sph) : ℝ := OnePoint.rec 1 (fun z => min 1 |‖z‖ - r|) y

theorem hitFn_nonneg (r : ℝ) (y : Sph) : 0 ≤ hitFn r y := by
  induction y using OnePoint.rec with
  | infty => exact zero_le_one
  | coe z => exact le_min zero_le_one (abs_nonneg _)

theorem hitFn_eq_zero {r : ℝ} {y : Sph} : hitFn r y = 0 ↔ y ∈ radiusSet r := by
  rw [mem_radiusSet]
  induction y using OnePoint.rec with
  | infty =>
    exact ⟨fun h => absurd h one_ne_zero, fun h => absurd rfl h.1⟩
  | coe z =>
    change min 1 |‖z‖ - r| = 0 ↔ (OnePoint.some z : Sph) ≠ pole ∧ ‖z‖ = r
    constructor
    · intro h
      refine ⟨OnePoint.coe_ne_infty _, ?_⟩
      rcases le_total 1 |‖z‖ - r| with h1 | h1
      · rw [min_eq_left h1] at h
        exact absurd h one_ne_zero
      · rw [min_eq_right h1, abs_eq_zero, sub_eq_zero] at h
        exact h
    · rintro ⟨-, h⟩
      rw [h, sub_self, abs_zero, min_eq_right zero_le_one]

theorem continuous_hitFn (r : ℝ) : Continuous (hitFn r) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  induction y using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 (tendsto_const_nhds.congr' ?_)
    have h : (Metric.closedBall (0 : ℂ) (r+1))ᶜ ∈ coclosedCompact ℂ :=
      compl_mem_coclosedCompact.2 (by
        rw [Metric.isClosed_closedBall.closure_eq]; exact isCompact_closedBall _ _)
    filter_upwards [h] with z hz
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
    change (1 : ℝ) = min 1 |‖z‖ - r|
    rw [min_eq_left]
    rw [abs_of_pos (by linarith)]; linarith
  | coe z =>
    refine OnePoint.continuousAt_coe.2 (Continuous.continuousAt ?_)
    exact continuous_const.min (continuous_norm.sub continuous_const).abs

theorem measurableSet_hit (r : ℝ) {u v : ℚ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    MeasurableSet {c : Curve | ∃ t ∈ Icc (u : ℝ) v, c.run t ∈ radiusSet r} := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  let Q := {p : ℚ // p ∈ Icc u v}
  haveI : Nonempty Q := ⟨⟨u, le_rfl, huv⟩⟩
  let m : Curve → ℝ := fun c => ⨅ p : Q, hitFn r (c.run (p.1 : ℝ))
  have hm : Measurable m := Measurable.iInf fun p =>
    (continuous_hitFn r).measurable.comp (N1_1.measurable_run _)
  have hsub : Icc (u : ℝ) v ⊆ unitInterval :=
    Icc_subset_Icc (by exact_mod_cast hu) (by exact_mod_cast hv)
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have e : {c : Curve | ∃ t ∈ Icc (u : ℝ) v, c.run t ∈ radiusSet r} = m ⁻¹' {0} := by
    ext c
    have hg : ContinuousOn (fun t => hitFn r (c.run t)) (Icc (u : ℝ) v) :=
      (continuous_hitFn r).comp_continuousOn ((N1_2.continuousOn_run c).mono hsub)
    have hb : BddBelow (range fun p : Q => hitFn r (c.run (p.1 : ℝ))) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; exact hitFn_nonneg _ _⟩
    have hm0 : 0 ≤ m c := le_ciInf fun p => hitFn_nonneg _ _
    constructor
    · rintro ⟨t, ht, htr⟩
      have h0 : hitFn r (c.run t) = 0 := hitFn_eq_zero.2 htr
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) hm0
      obtain ⟨δ, hδ, hd⟩ := Metric.continuousOn_iff.1 hg t ht ε hε
      have hq : ∃ p : ℚ, p ∈ Icc u v ∧ dist (p : ℝ) t < δ := by
        rcases huv.eq_or_lt with h | h
        · have ht' : t = u := le_antisymm (by rw [h]; exact ht.2) ht.1
          exact ⟨u, ⟨le_rfl, huv⟩, by rw [ht', dist_self]; exact hδ⟩
        · have huv'' : (u : ℝ) < v := by exact_mod_cast h
          have hlt : max (u : ℝ) (t-δ) < min (v : ℝ) (t+δ) :=
            max_lt (lt_min huv'' (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
          obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt
          rw [max_lt_iff] at hp1
          rw [lt_min_iff] at hp2
          refine ⟨p, ⟨by exact_mod_cast hp1.1.le, by exact_mod_cast hp2.1.le⟩, ?_⟩
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hp1.2, hp2.2]
      obtain ⟨p, hp, hpt⟩ := hq
      have hp' : (p : ℝ) ∈ Icc (u : ℝ) v := ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
      have h1 := hd _ hp' hpt
      rw [Real.dist_eq, h0, sub_zero] at h1
      have h2 : m c ≤ hitFn r (c.run (p : ℝ)) := ciInf_le hb (⟨p, hp⟩ : Q)
      linarith [(le_abs_self (hitFn r (c.run (p : ℝ))))]
    · intro h
      have h' : m c = 0 := h
      obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv') hg
      refine ⟨t, ht, hitFn_eq_zero.1 (le_antisymm ?_ (hitFn_nonneg _ _))⟩
      rw [← h']
      refine le_ciInf fun p => hmin ?_
      exact ⟨by exact_mod_cast p.2.1, by exact_mod_cast p.2.2⟩
  rw [e]
  exact hm (measurableSet_singleton 0)

theorem measurable_firstRadius (r : ℝ) : Measurable fun c : Curve => c.firstRadius r := by
  refine measurable_of_Iio fun a => ?_
  have hlt : ∀ c : Curve, c.firstRadius r < a ↔ 1 < a ∨ ∃ t ∈ radTimes c r, t < a := by
    intro c
    have hb : BddBelow (insert 1 (radTimes c r)) :=
      ((compact_radTimes c r).insert 1).bddBelow
    show sInf (insert 1 (radTimes c r)) < a ↔ _
    rw [csInf_lt_iff hb (insert_nonempty _ _)]
    simp only [mem_insert_iff, exists_eq_or_imp]
  by_cases ha : 1 < a
  · have e : (fun c : Curve => c.firstRadius r) ⁻¹' Iio a = univ :=
      eq_univ_of_forall fun c => (hlt c).2 (Or.inl ha)
    rw [e]; exact MeasurableSet.univ
  have e : (fun c : Curve => c.firstRadius r) ⁻¹' Iio a
      = ⋃ q : ℚ, ⋃ (_ : 0 ≤ q ∧ (q : ℝ) < a),
        {c : Curve | ∃ t ∈ Icc ((0 : ℚ) : ℝ) q, c.run t ∈ radiusSet r} := by
    ext c
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_setOf_eq, exists_prop, Rat.cast_zero]
    rw [hlt, or_iff_right ha]
    constructor
    · rintro ⟨t, ht, hta⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hta
      have h0 : (0 : ℝ) ≤ q := ht.1.1.trans hq1.le
      exact ⟨q, ⟨by exact_mod_cast h0, hq2⟩, t, ⟨ht.1.1, hq1.le⟩, ht.2⟩
    · rintro ⟨q, ⟨-, hqa⟩, t, ht, htr⟩
      have hq1 : (q : ℝ) ≤ 1 := hqa.le.trans (not_lt.1 ha)
      exact ⟨t, ⟨⟨ht.1, ht.2.trans hq1⟩, htr⟩, ht.2.trans_lt hqa⟩
  rw [e]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
  have hq1 : (q : ℝ) ≤ 1 := hq.2.le.trans (not_lt.1 ha)
  exact measurableSet_hit r le_rfl hq.1 (by exact_mod_cast hq1)

theorem measurable_lastRadius (r : ℝ) : Measurable fun c : Curve => c.lastRadius r := by
  refine measurable_of_Ioi fun a => ?_
  have hS : ∀ c : Curve, c.lastRadius r = sSup (radTimes c r) := fun c => rfl
  by_cases ha : a < 0
  · have e : (fun c : Curve => c.lastRadius r) ⁻¹' Ioi a = univ :=
      eq_univ_of_forall fun c => by
        show a < c.lastRadius r
        rw [hS]
        exact ha.trans_le (Real.sSup_nonneg fun t ht => ht.1.1)
    rw [e]; exact MeasurableSet.univ
  have ha0 : 0 ≤ a := not_lt.1 ha
  have e : (fun c : Curve => c.lastRadius r) ⁻¹' Ioi a
      = ⋃ q : ℚ, ⋃ (_ : a < (q : ℝ) ∧ q ≤ 1),
        {c : Curve | ∃ t ∈ Icc (q : ℝ) ((1 : ℚ) : ℝ), c.run t ∈ radiusSet r} := by
    ext c
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_setOf_eq, exists_prop, Rat.cast_one]
    rw [hS]
    constructor
    · intro h
      have hne : (radTimes c r).Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty.1 h0, Real.sSup_empty] at h
        exact ha h
      obtain ⟨t, ht, hat⟩ := exists_lt_of_lt_csSup hne h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hat
      have h1 : (q : ℝ) ≤ 1 := hq2.le.trans ht.1.2
      exact ⟨q, ⟨hq1, by exact_mod_cast h1⟩, t, ⟨hq2.le, ht.1.2⟩, ht.2⟩
    · rintro ⟨q, ⟨haq, -⟩, t, ht, htr⟩
      have h0 : (0 : ℝ) ≤ t := (ha0.trans haq.le).trans ht.1
      exact haq.trans_le (ht.1.trans
        (le_csSup (compact_radTimes c r).bddAbove ⟨⟨h0, ht.2⟩, htr⟩))
  rw [e]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
  have h0 : (0 : ℝ) ≤ q := ha0.trans hq.1.le
  exact measurableSet_hit r (by exact_mod_cast h0) hq.2 le_rfl

/-! ### Under a dilation -/

theorem dil_eq_pt0 {a : ℝ} (ha : a ≠ 0) (y : Sph) : dilation a y = pt 0 ↔ y = pt 0 := by
  induction y using OnePoint.rec with
  | infty => exact ⟨fun h => absurd h.symm (OnePoint.coe_ne_infty _),
      fun h => absurd h.symm (OnePoint.coe_ne_infty _)⟩
  | coe z =>
    change (OnePoint.some ((a : ℂ) * z) : Sph) = OnePoint.some 0 ↔ (OnePoint.some z : Sph)
      = OnePoint.some 0
    rw [OnePoint.coe_eq_coe, OnePoint.coe_eq_coe, mul_eq_zero, Complex.ofReal_eq_zero]
    exact or_iff_right ha

theorem dil_eq_pole (a : ℝ) (y : Sph) : dilation a y = pole ↔ y = pole := by
  induction y using OnePoint.rec with
  | infty => exact Iff.rfl
  | coe z => exact ⟨fun h => absurd h (OnePoint.coe_ne_infty _),
      fun h => absurd h (OnePoint.coe_ne_infty _)⟩

theorem value_dil (a : ℝ) (y : Sph) : value (dilation a y) = (a : ℂ) * value y := by
  induction y using OnePoint.rec with
  | infty => exact (mul_zero (a : ℂ)).symm
  | coe z => rfl

theorem dil_mem_radiusSet {a : ℝ} (ha : 0 < a) (r : ℝ) (y : Sph) :
    dilation a y ∈ radiusSet (a * r) ↔ y ∈ radiusSet r := by
  rw [mem_radiusSet, mem_radiusSet, ne_eq, dil_eq_pole, value_dil, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ha.le, mul_right_inj' ha.ne']

/-- A clock change from the curve `A` to its dilation. -/
structure Clock (a : ℝ) (A : Curve) where
  φ : I → I
  mono : Monotone φ
  surj : Function.Surjective φ
  run : ∀ x : I, (dilC a A).run (φ x) = dilation a (A.run x)

theorem exists_clock {a : ℝ} (ha : a ≠ 0) (A : Curve) : Nonempty (Clock a A) := by
  have hc : Continuous (dilation a) := N61_1.continuous_dilation ha
  have e := N17_2Chart.map_eq (c := A) (g := dilation a) isCompact_univ (subset_univ _)
    hc.continuousOn
  obtain ⟨φ, h1, h2, h3⟩ := N10_9Fin.raw_time
    (N17_2Chart.comp (dilation a) A.rep hc.continuousOn fun _ => mem_univ _)
  refine ⟨⟨φ, h1, h2, fun x => ?_⟩⟩
  rw [N17_2Chart.run_coe, N17_2Chart.run_coe, dilC, e, h3]
  rfl

namespace Clock

variable {a : ℝ} {A : Curve} (k : Clock a A)

theorem zero : k.φ 0 = 0 := by
  obtain ⟨x, hx⟩ := k.surj 0
  exact le_antisymm (le_of_le_of_eq (k.mono (show (0 : I) ≤ x from x.2.1)) hx) (k.φ 0).2.1

theorem one : k.φ 1 = 1 := by
  obtain ⟨x, hx⟩ := k.surj 1
  exact le_antisymm (k.φ 1).2.2 (le_of_eq_of_le hx.symm (k.mono (show x ≤ (1 : I) from x.2.2)))

theorem interior_of {x : I} (h : (k.φ x : ℝ) ∈ Ioo (0 : ℝ) 1) : (x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨x.2.1.lt_of_ne fun h0 => ?_, x.2.2.lt_of_ne fun h1 => ?_⟩
  · have : x = 0 := Subtype.ext h0.symm
    rw [this, k.zero] at h
    exact lt_irrefl _ h.1
  · have : x = 1 := Subtype.ext h1
    rw [this, k.one] at h
    exact lt_irrefl _ h.2

theorem interior (ha : a ≠ 0) (hA : A ∈ properCurves) {x : I} (hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (k.φ x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := proper_run hA hx
  refine ⟨(k.φ x).2.1.lt_of_ne fun h => ?_, (k.φ x).2.2.lt_of_ne fun h => ?_⟩
  · have e : k.φ x = 0 := Subtype.ext h.symm
    have r := k.run x
    have r0 := k.run 0
    rw [e] at r
    rw [k.zero] at r0
    rw [r0] at r
    have hA0 : A.run ((0 : I) : ℝ) = pt 0 := hA.1
    rw [hA0, (dil_eq_pt0 ha _).2 rfl] at r
    exact h0 ((dil_eq_pt0 ha _).1 r.symm)
  · have e : k.φ x = 1 := Subtype.ext h
    have r := k.run x
    have r1 := k.run 1
    rw [e] at r
    rw [k.one] at r1
    rw [r1] at r
    have hA1 : A.run ((1 : I) : ℝ) = pole := hA.2.1
    rw [hA1, (dil_eq_pole a _).2 rfl] at r
    exact h1 ((dil_eq_pole a _).1 r.symm)

theorem radTimes_iff (ha : 0 < a) (r : ℝ) (x : I) :
    (k.φ x : ℝ) ∈ radTimes (dilC a A) (a * r) ↔ (x : ℝ) ∈ radTimes A r := by
  unfold radTimes
  simp only [mem_setOf_eq, (k.φ x).2, x.2, true_and, k.run x]
  exact dil_mem_radiusSet ha r _

theorem first (ha : 0 < a) (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) (x : I)
    (hx : (x : ℝ) = A.firstRadius r) : (dilC a A).firstRadius (a * r) = k.φ x := by
  have hm := (first_mem hA hr).1
  rw [← hx] at hm
  have hmem := (k.radTimes_iff ha r x).2 hm
  rw [firstRadius_eq ⟨_, hmem⟩]
  refine IsLeast.csInf_eq ⟨hmem, fun t ht => ?_⟩
  obtain ⟨y, hy⟩ := k.surj ⟨t, ht.1⟩
  have e : (k.φ y : ℝ) = t := congrArg Subtype.val hy
  have hy' := (k.radTimes_iff ha r y).1 (e ▸ ht)
  have hle : x ≤ y := by
    show (x : ℝ) ≤ y
    rw [hx, firstRadius_eq ⟨_, hy'⟩]
    exact csInf_le (compact_radTimes A r).bddBelow hy'
  rw [← e]
  exact k.mono hle

theorem last (ha : 0 < a) (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) (x : I)
    (hx : (x : ℝ) = A.lastRadius r) : (dilC a A).lastRadius (a * r) = k.φ x := by
  have hm := (last_mem hA hr).1
  rw [← hx] at hm
  have hmem := (k.radTimes_iff ha r x).2 hm
  refine IsGreatest.csSup_eq (s := radTimes (dilC a A) (a * r)) ⟨hmem, fun t ht => ?_⟩
  obtain ⟨y, hy⟩ := k.surj ⟨t, ht.1⟩
  have e : (k.φ y : ℝ) = t := congrArg Subtype.val hy
  have hy' := (k.radTimes_iff ha r y).1 (e ▸ ht)
  have hle : y ≤ x := by
    show (y : ℝ) ≤ x
    rw [hx]
    exact le_csSup (compact_radTimes A r).bddAbove hy'
  rw [← e]
  exact k.mono hle

/-- The argument lift of the dilated curve. -/
theorem lift (ha : 0 < a) (hA : A ∈ properCurves) {θ : ℝ → ℝ} (hθ : A.argLift θ) :
    ∃ θ' : ℝ → ℝ, (dilC a A).argLift θ' ∧
      ∀ x : I, (x : ℝ) ∈ Ioo (0 : ℝ) 1 → θ' (k.φ x) = θ x := by
  have hcis : ∀ x y : I, (x : ℝ) ∈ Ioo (0 : ℝ) 1 → x ≤ y → (y : ℝ) ∈ Ioo (0 : ℝ) 1 →
      k.φ x = k.φ y → θ x = θ y := by
    intro x y hx hxy hy h
    have hsub : Icc (x : ℝ) y ⊆ Ioo (0 : ℝ) 1 := fun z hz =>
      ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    have hconst : ∀ z ∈ Icc (x : ℝ) y, cis (θ z) = cis (θ x) := by
      intro z hz
      have hzI : z ∈ unitInterval := Ioo_subset_Icc_self (hsub hz)
      have e : k.φ ⟨z, hzI⟩ = k.φ x :=
        le_antisymm (h ▸ k.mono (show (⟨z, hzI⟩ : I) ≤ y from hz.2))
          (k.mono (show x ≤ (⟨z, hzI⟩ : I) from hz.1))
      have r := k.run ⟨z, hzI⟩
      rw [e, k.run x] at r
      have r' := congrArg value r
      rw [value_dil, value_dil] at r'
      have r'' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') r'
      rw [(hθ.2 z (hsub hz)).2.2, (hθ.2 x hx).2.2]
      change value (A.run (x : ℝ)) = value (A.run z) at r''
      rw [r'']
    by_contra hne
    have hxy' : (x : ℝ) ≤ y := hxy
    have h1 := hconst y (right_mem_Icc.2 hxy')
    unfold cis at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have hn' : θ y = θ x + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_mul, add_zero] at hn'
      exact hne hn'.symm
    have hπ := Real.pi_pos
    have hmid : ∃ w ∈ uIcc (θ x) (θ y), w = θ x + π ∨ w = θ x - π := by
      rcases lt_or_gt_of_ne hn0 with h | h
      · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        have hb : θ y ≤ θ x - π := by rw [hn']; nlinarith
        exact ⟨θ x - π, mem_uIcc_of_ge hb (by linarith), Or.inr rfl⟩
      · have h' : (1 : ℝ) ≤ n := by exact_mod_cast h
        have hb : θ x + π ≤ θ y := by rw [hn']; nlinarith
        exact ⟨θ x + π, mem_uIcc_of_le (by linarith) hb, Or.inl rfl⟩
    obtain ⟨w, hw, hw'⟩ := hmid
    have hc : ContinuousOn θ (uIcc (x : ℝ) y) := by
      rw [uIcc_of_le hxy']; exact hθ.1.mono hsub
    obtain ⟨z, hz, hzw⟩ := intermediate_value_uIcc hc hw
    rw [uIcc_of_le hxy'] at hz
    have h2 := hconst z hz
    rw [hzw] at h2
    have h3 : cis w = -cis (θ x) := by
      unfold cis
      rcases hw' with rfl | rfl
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      · push_cast
        rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    rw [h3] at h2
    exact Complex.exp_ne_zero _ (neg_eq_self.1 h2)
  have hfib : ∀ x y : I, (x : ℝ) ∈ Ioo (0 : ℝ) 1 → (y : ℝ) ∈ Ioo (0 : ℝ) 1 →
      k.φ x = k.φ y → θ x = θ y := by
    intro x y hx hy h
    rcases le_total x y with h' | h'
    · exact hcis x y hx h' hy h
    · exact (hcis y x hy h' hx h.symm).symm
  let g := Function.surjInv k.surj
  have hg : ∀ u, k.φ (g u) = u := Function.surjInv_eq k.surj
  let θ' : ℝ → ℝ := fun t => if h : t ∈ unitInterval then θ (g ⟨t, h⟩) else 0
  have hθ' : ∀ u : I, θ' u = θ (g u) := fun u => dif_pos u.2
  have hval : ∀ x : I, (x : ℝ) ∈ Ioo (0 : ℝ) 1 → θ' (k.φ x) = θ x := by
    intro x hx
    rw [hθ']
    have hφx := k.interior ha.ne' hA hx
    exact hfib _ x (k.interior_of (by rw [hg]; exact hφx)) hx (hg _)
  refine ⟨θ', ⟨?_, fun t ht => ?_⟩, hval⟩
  · let J : Set I := {u | (u : ℝ) ∈ Ioo (0 : ℝ) 1}
    have hφc : Continuous k.φ := k.mono.continuous_of_surjective k.surj
    have hq : IsQuotientMap (J.restrictPreimage k.φ) :=
      (hφc.isClosedMap.restrictPreimage J).isQuotientMap hφc.restrictPreimage
        (Set.restrictPreimage_surjective J k.surj)
    have hF : Continuous fun u : J => θ' ((u : I) : ℝ) := by
      rw [hq.continuous_iff]
      have e : ((fun u : J => θ' ((u : I) : ℝ)) ∘ J.restrictPreimage k.φ)
          = fun w : k.φ ⁻¹' J => θ ((w : I) : ℝ) :=
        funext fun w => hval _ (k.interior_of w.2)
      rw [e]
      exact hθ.1.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun w => k.interior_of w.2
    rw [continuousOn_iff_continuous_restrict]
    have hi : Continuous fun t : Ioo (0 : ℝ) 1 =>
        (⟨⟨t.1, Ioo_subset_Icc_self t.2⟩, t.2⟩ : J) :=
      (continuous_subtype_val.subtype_mk _).subtype_mk _
    exact hF.comp hi
  · obtain ⟨x, hx⟩ := k.surj ⟨t, ht.1.le, ht.2.le⟩
    have e : (k.φ x : ℝ) = t := congrArg Subtype.val hx
    have hxi : (x : ℝ) ∈ Ioo (0 : ℝ) 1 := k.interior_of (by rw [e]; exact ht)
    have r := k.run x
    rw [e] at r
    obtain ⟨hp, h0, hc⟩ := hθ.2 x hxi
    rw [r]
    refine ⟨fun h => hp ((dil_eq_pole a _).1 h), fun h => h0 ((dil_eq_pt0 ha.ne' _).1 h), ?_⟩
    rw [← e, hval x hxi, hc, value_dil, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 ha.ne')]

end Clock

end IGBlueprint.Lib.N77_0
