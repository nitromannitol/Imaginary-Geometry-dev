import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S81Ends
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N74_1Access
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData













/-!
# Root of `Two common winding statistics` (node 81.1)

The node is proved from the pieces `ResamplingReversal`, `FirstEndExists`, `FirstEndCommon`,
`EndReversal`, `WindingMeasurable`, `Resample`, `CanonicalFirstEnd`.

The second statistic is the first statistic of the inverted reversed pair, so only first ends are
asked for.  Measurability of the statistic and the preservation of the two conditional laws under
disintegration are proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### Winding of a curve: the facts behind piece `WindingMeasurable`

The argument change between two times is a limit of sums of principal angles, and the first and last times on a circle
are measurable in the curve. So the two statistics are limits of measurable functions along sequences of radii. -/

namespace IGBlueprint.Piece

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped unitInterval Real

/-! ### The winding between two times -/

/-- The sum of the principal angles of a polygon inscribed in the curve between two times. -/
noncomputable def wind (c : Curve) (s t : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => ∑ k ∈ Finset.range (n+1),
    Complex.arg (value (c.run (s + (k+1 : ℕ) * (t-s) / (n+1))) /
      value (c.run (s + (k : ℕ) * (t-s) / (n+1))))

theorem continuousOn_run (c : Curve) : ContinuousOn c.run unitInterval := by
  have h : Continuous fun q : ℝ => c.rep (projIcc (0 : ℝ) 1 zero_le_one q) := c.rep.continuous.comp continuous_projIcc
  refine h.continuousOn.congr fun q hq => ?_
  unfold Curve.run
  simp only [dif_pos hq, projIcc_of_mem zero_le_one hq]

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
    (continuousOn_run A).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_radiusSet r)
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
      exact (continuousOn_run A 1 (right_mem_Icc.2 zero_le_one)).preimage_mem_nhdsWithin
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
        ((continuousOn_run A t (hsub ht)).mono hsub)).norm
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
      (continuous_hitFn r).comp_continuousOn ((continuousOn_run c).mono hsub)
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

/-! ### The statistic as a measurable function of the curve -/

theorem winding_measurable_fun (g : ℝ) :
    ∃ f : Curve → ℝ × ℝ, Measurable f ∧ ∀ A ∈ properCurves, ∀ j₀ j₁ : ℝ, ∀ θ : ℝ → ℝ, A.argLift θ →
      Tendsto (fun r => -g*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 j₀) →
      Tendsto (fun r => -g*θ (A.lastRadius r)/Real.log r) atTop (𝓝 j₁) → f A = (j₀, j₁) := by
  set r0 : ℕ → ℝ := fun n => 1/((n:ℝ)+2) with hr0
  set r1 : ℕ → ℝ := fun n => (n:ℝ)+2 with hr1
  refine ⟨fun c => (limUnder atTop fun n => -g * wind c (1/2) (c.firstRadius (r0 n)) / Real.log (r0 n),
    limUnder atTop fun n => -g * wind c (1/2) (c.lastRadius (r1 n)) / Real.log (r1 n)), ?_, ?_⟩
  · have h : ∀ (τ : ℕ → Curve → ℝ) (a : ℕ → ℝ), (∀ n, Measurable (τ n)) →
        Measurable fun c : Curve => limUnder atTop fun n => -g * wind c (1/2) (τ n c) / a n := by
      intro τ a hτ
      refine (StronglyMeasurable.limUnder fun n => ?_).measurable
      exact ((measurable_const.mul (measurable_wind measurable_const (hτ n))).div_const _).stronglyMeasurable
    exact (h _ _ fun n => measurable_firstRadius _).prodMk (h _ _ fun n => measurable_lastRadius _)
  intro A hA j₀ j₁ θ hθ h0 h1
  have h2 : Tendsto r1 atTop atTop := tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have h3 : Tendsto r0 atTop (𝓝[>] 0) := by
    have : r0 = fun n => (r1 n)⁻¹ := by
      funext n; simp only [hr0, hr1, one_div]
    rw [this]
    exact tendsto_inv_atTop_nhdsGT_zero.comp h2
  have hhalf : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have key : ∀ (s t : ℕ → ℝ) (j : ℝ), (∀ n, s n ∈ Ioo (0 : ℝ) 1) →
      Tendsto (fun n => -g * θ (s n) / Real.log (t n)) atTop (𝓝 j) →
      Tendsto (fun n => (Real.log (t n))⁻¹) atTop (𝓝 0) →
      (limUnder atTop fun n => -g * wind A (1/2) (s n) / Real.log (t n)) = j := by
    intro s t j hs h hl
    refine Tendsto.limUnder_eq ?_
    have h' := h.add (hl.const_mul (g * θ (1/2)))
    rw [mul_zero, add_zero] at h'
    refine h'.congr fun n => ?_
    rw [wind_eq hθ hhalf (hs n)]
    ring
  have hl1 : Tendsto (fun n => (Real.log (r1 n))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp h2).inv_tendsto_atTop
  have hl0 : Tendsto (fun n => (Real.log (r0 n))⁻¹) atTop (𝓝 0) := by
    have : (fun n => (Real.log (r0 n))⁻¹) = fun n => -(Real.log (r1 n))⁻¹ := by
      funext n
      simp only [hr0, hr1, one_div, Real.log_inv, inv_neg]
    rw [this]
    simpa using hl1.neg
  refine Prod.ext (key _ _ _ (fun n => (first_mem hA ?_).2) (h0.comp h3) hl0)
    (key _ _ _ (fun n => (last_mem hA ?_).2) (h1.comp h2) hl1)
  · exact div_pos one_pos (by positivity)
  · change (0:ℝ) < (n:ℝ)+2
    positivity

end IGBlueprint.Piece

namespace IGBlueprint.Root811

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology


/-! ### Node text, word for word -/

def T81_1 : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
    OrderedResampling p P →
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧ windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse)

example : T81_1 := n81_1

/-! ### Pieces -/

/-- The statistic of the end at the start of the curve. -/
def firstEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c)

/-- The statistic of the end at infinity. -/
def lastEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.lastRadius r)/Real.log r) atTop (𝓝 c)

/-- Inversion with reversal keeps the two resampling rules, with the sides exchanged. -/
def ResamplingReversal : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → OrderedResampling p.swap (P.map directedReverse)

def FirstEndExists : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ᵐ x ∂P, ∃ c : ℝ, firstEnd p x.1 c

/-- The two ordered lines have the same winding. -/
def FirstEndCommon : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ᵐ x ∂P, ∀ c : ℝ, firstEnd p x.1 c → firstEnd p x.2 c

/-- The first end of the inverted reversed curve is the last end of the curve. -/
def EndReversal : Prop := ∀ (p : PairParameters) (A : Curve), A ∈ properCurves → ∀ c : ℝ,
  firstEnd p.swap (invertedReverse A) c → lastEnd p A c

def WindingMeasurable : Prop := ∀ (p : PairParameters), p.good →
  ∃ f : Curve → ℝ × ℝ, Measurable f ∧
    ∀ A ∈ properCurves, ∀ j : ℝ × ℝ, A.windingEnds p j.1 j.2 → f A = j

/-! The piece (ig-general, 23 December 2026). Replace the sorry; not a word of the statement changes. -/

theorem windingMeasurable : WindingMeasurable := by
  intro p _
  obtain ⟨f, hf, h⟩ := IGBlueprint.Piece.winding_measurable_fun (AnnularCut.γ p)
  refine ⟨f, hf, fun A hA j hj => ?_⟩
  obtain ⟨θ, hθ, h0, h1⟩ := hj
  exact h A hA j.1 j.2 θ hθ h0 h1

end IGBlueprint.Root811

#print axioms IGBlueprint.Root811.windingMeasurable
