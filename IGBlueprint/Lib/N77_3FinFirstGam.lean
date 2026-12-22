import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N9_4FinBtw

/-!
# Node 77.3, first clause: paths close to one side of the half-plane

`gam s ε` is a simple path from the origin to infinity in the closed half-plane which is given by the distance to the
origin. It runs on the real ray of the side `s` near both ends and close to the ray of the side `s.opp` in between.
`near_side`: a continuous map that takes the ray of the side `s.opp` and the two ends into an open set takes all points
between this ray and `gam s ε` into the open set, for small `ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (closed_cases sign_sq mem_opp)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {s : Side} {ε : ℝ}

/-- The cosine of the angle with the ray of the side `s`, at the time `t`. -/
def cf (ε t : ℝ) : ℝ := max (-1 + ε) (min 1 (3 - 4 * min t (1 - t) / ε))

theorem cf_cont (ε : ℝ) : Continuous (cf ε) := by unfold cf; fun_prop

theorem cf_low (ε t : ℝ) : -1 + ε ≤ cf ε t := le_max_left _ _

theorem cf_up (hε : ε < 1) (t : ℝ) : cf ε t ≤ 1 := max_le (by linarith) (min_le_left _ _)

theorem cf_mid (hε : 0 < ε) {t : ℝ} (h1 : ε ≤ t) (h2 : t ≤ 1 - ε) : cf ε t = -1 + ε := by
  have h3 : ε ≤ min t (1 - t) := le_min h1 (by linarith)
  have h4 : 4 ≤ 4 * min t (1 - t) / ε := by rw [le_div_iff₀ hε]; linarith
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem cf_end (hε : 0 < ε) (hε1 : ε < 1) {t : ℝ} (h : t ≤ ε / 2 ∨ 1 - ε / 2 ≤ t) : cf ε t = 1 := by
  have h3 : min t (1 - t) ≤ ε / 2 := by
    rcases h with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have h4 : 4 * min t (1 - t) / ε ≤ 2 := by rw [div_le_iff₀ hε]; linarith
  unfold cf
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The unit vector whose angle with the ray of the side `s` has cosine `c`. -/
def dir (s : Side) (c : ℝ) : ℂ := ⟨s.sign * c, √(1 - c ^ 2)⟩

theorem dir_cont (s : Side) : Continuous (dir s) := by
  have : dir s = fun c => ((s.sign * c : ℝ) : ℂ) + (√(1 - c ^ 2) : ℝ) * Complex.I := by
    funext c
    apply Complex.ext <;> simp [dir]
  rw [this]
  fun_prop

theorem norm_dir (s : Side) {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) : ‖dir s c‖ = 1 := by
  have h3 : 0 ≤ 1 - c ^ 2 := by nlinarith
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [dir]
  rw [Real.sq_sqrt h3, mul_pow, show s.sign ^ 2 = 1 by rw [sq]; exact sign_sq s]
  norm_num

/-- The path at the time `t < 1`. -/
def gp (s : Side) (ε t : ℝ) : ℂ := (t / (1 - t) : ℝ) * dir s (cf ε t)

theorem norm_gp (hε : 0 < ε) (hε1 : ε < 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : ‖gp s ε t‖ = t / (1 - t) := by
  have h2 : 0 ≤ t / (1 - t) := div_nonneg h0 (by linarith)
  rw [gp, norm_mul, norm_dir s (by linarith [cf_low ε t]) (cf_up hε1 t), mul_one, Complex.norm_real,
    Real.norm_of_nonneg h2]

/-- The path. -/
def gam (s : Side) (ε : ℝ) (t : unitInterval) : Sph := if (t : ℝ) = 1 then pole else pt (gp s ε t)

theorem gam_cont (s : Side) (hε : 0 < ε) (hε1 : ε < 1) : Continuous (gam s ε) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : (t : ℝ) = 1
  · have e : gam s ε t = OnePoint.infty := by unfold gam; rw [ite_eq_left ht]; rfl
    rw [ContinuousAt, e, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
    have h1 : ∀ᶠ u : unitInterval in 𝓝 t, |M| / (1 + |M|) < (u : ℝ) := by
      refine continuous_subtype_val.continuousAt.eventually (lt_mem_nhds ?_)
      rw [ht, div_lt_one (by positivity)]
      linarith
    filter_upwards [h1] with u hu
    unfold gam
    by_cases hu1 : (u : ℝ) = 1
    · exact .inr (by rw [ite_eq_left hu1]; rfl)
    · refine .inl ⟨_, fun h2 => ?_, by rw [ite_eq_right hu1]; rfl⟩
      have h3 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
      have h4 := hM h2
      rw [mem_closedBall_zero_iff, norm_gp hε hε1 u.2.1 h3, div_le_iff₀ (by linarith)] at h4
      rw [div_lt_iff₀ (by positivity)] at hu
      have h5 : M * (1 - u) ≤ |M| * (1 - u) := mul_le_mul_of_nonneg_right (le_abs_self M) (by linarith)
      nlinarith
  · have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
    have h2 : ContinuousAt (gp s ε) (t : ℝ) := by
      unfold gp
      refine ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
        ((dir_cont s).comp (cf_cont ε)).continuousAt
      exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by show (1 : ℝ) - t ≠ 0; linarith)
    have h3 : ContinuousAt (fun u : unitInterval => pt (gp s ε u)) t :=
      (OnePoint.continuous_coe.continuousAt.comp h2).comp continuous_subtype_val.continuousAt
    refine h3.congr ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually (gt_mem_nhds h1)] with u hu
    unfold gam
    rw [ite_eq_right hu.ne]

/-- The path as a raw curve. -/
def rg (s : Side) (hε : 0 < ε) (hε1 : ε < 1) : RawCurve := ⟨gam s ε, gam_cont s hε hε1⟩

theorem ratio_inj {t u : ℝ} (ht : t < 1) (hu : u < 1) (h : t / (1 - t) = u / (1 - u)) : t = u := by
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  linarith

theorem gam_inj (hε : 0 < ε) (hε1 : ε < 1) : Function.Injective (gam s ε) := by
  intro t u h
  unfold gam at h
  by_cases ht : (t : ℝ) = 1 <;> by_cases hu : (u : ℝ) = 1
  · exact Subtype.ext (ht.trans hu.symm)
  · rw [ite_eq_left ht, ite_eq_right hu] at h
    exact absurd h.symm (OnePoint.coe_ne_infty _)
  · rw [ite_eq_right ht, ite_eq_left hu] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  · rw [ite_eq_right ht, ite_eq_right hu] at h
    have h1 := congrArg norm (OnePoint.coe_injective h)
    have ht1 := lt_of_le_of_ne t.2.2 ht
    have hu1 := lt_of_le_of_ne u.2.2 hu
    rw [norm_gp hε hε1 t.2.1 ht1, norm_gp hε hε1 u.2.1 hu1] at h1
    exact Subtype.ext (ratio_inj ht1 hu1 h1)

theorem im_dir_nonneg (c : ℝ) : 0 ≤ (dir s c).im := Real.sqrt_nonneg _

theorem mem_shut {w : ℂ} (h : 0 ≤ w.im) : pt w ∈ closure half := by
  rcases h.eq_or_lt with h | h
  · have : pt w = realPt w.re := congrArg pt (Complex.ext rfl (by simp [← h]))
    rw [this]; exact N7_3Fin.realPt_mem _
  · exact subset_closure ⟨w, h, rfl⟩

theorem gam_mem (t : unitInterval) : gam s ε t ∈ closure half := by
  unfold gam
  split_ifs with h
  · exact N17_2Chart.pole_mem
  · refine mem_shut ?_
    have h1 : (0 : ℝ) ≤ t / (1 - t) := div_nonneg t.2.1 (by linarith [t.2.2])
    rw [gp, Complex.im_ofReal_mul]
    exact mul_nonneg h1 (im_dir_nonneg _)

theorem gam_zero : gam s ε 0 = pt 0 := by
  unfold gam
  rw [ite_eq_right (by simp)]
  simp [gp]

theorem gam_one : gam s ε 1 = pole := by
  unfold gam
  rw [ite_eq_left (by simp)]

/-- The points between the ray of the side `s.opp` and the path. -/
def Ez (s : Side) (ε : ℝ) : Set Sph := {z | z = pt 0 ∨ z = pole ∨ ∃ w : ℂ, w ≠ 0 ∧ 0 ≤ w.im ∧ z = pt w ∧
  s.sign * w.re ≤ cf ε (‖w‖ / (1 + ‖w‖)) * ‖w‖}

theorem time_ratio {t : ℝ} (ht : t < 1) : t / (1 - t) / (1 + t / (1 - t)) = t := by
  have : 1 - t ≠ 0 := by linarith
  field_simp
  ring

theorem gam_sub (hε : 0 < ε) (hε1 : ε < 1) (t : unitInterval) : gam s ε t ∈ Ez s ε := by
  by_cases h : (t : ℝ) = 1
  · exact .inr (.inl (by unfold gam; rw [ite_eq_left h]))
  by_cases h0 : (t : ℝ) = 0
  · exact .inl (by rw [show t = 0 from Subtype.ext h0]; exact gam_zero)
  have h1 := lt_of_le_of_ne t.2.2 h
  have h2 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
  have h3 : 0 < (t : ℝ) / (1 - t) := div_pos h2 (by linarith)
  have h4 := norm_gp (s := s) hε hε1 t.2.1 h1
  refine .inr (.inr ⟨gp s ε t, by rw [← norm_pos_iff, h4]; exact h3, ?_, by unfold gam; rw [ite_eq_right h], ?_⟩)
  · rw [gp, Complex.im_ofReal_mul]
    exact mul_nonneg h3.le (im_dir_nonneg _)
  · rw [h4, time_ratio h1, gp, Complex.re_ofReal_mul]
    simp only [dir]
    have := sign_sq s
    refine le_of_eq ?_
    linear_combination (t : ℝ) / (1 - t) * cf ε t * this

/-- **All points between the ray and the path are near the ray or the ends.** -/
theorem near_side {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) {V : Set Sph} (hV : IsOpen V)
    (h0 : φ (pt 0) ∈ V) (h1 : φ pole ∈ V) (h2 : ∀ x : ℝ, s.sign * x < 0 → φ (realPt x) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ z ∈ Ez s ε, φ z ∈ V := by
  by_contra hcon
  push Not at hcon
  have hεp : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 3) := fun n => by positivity
  have hεl : ∀ n : ℕ, (1 : ℝ) / (n + 3) < 1 / 2 := fun n => by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  choose z hz hzV using fun n : ℕ => hcon _ (hεp n) (hεl n)
  have hw : ∀ n, ∃ w : ℂ, w ≠ 0 ∧ 0 ≤ w.im ∧ z n = pt w ∧
      s.sign * w.re ≤ cf (1 / (n + 3)) (‖w‖ / (1 + ‖w‖)) * ‖w‖ := fun n => by
    rcases hz n with h | h | h
    · exact absurd (h ▸ h0) (hzV n)
    · exact absurd (h ▸ h1) (hzV n)
    · exact h
  choose w w0 wi we wc using hw
  obtain ⟨p, hp, ψ, hψ, hlim⟩ := half_compact.tendsto_subseq (x := z) fun n => by
    rw [we n]; exact mem_shut (wi n)
  have hpV : φ p ∉ V := fun h => by
    have h3 : Tendsto (fun n => z (ψ n)) atTop (𝓝[closure half] p) := tendsto_nhdsWithin_iff.2
      ⟨hlim, .of_forall fun n => by rw [we]; exact mem_shut (wi _)⟩
    obtain ⟨n, hn⟩ := (((hφ p hp).tendsto.comp h3).eventually (hV.mem_nhds h)).exists
    exact hzV _ hn
  obtain ⟨v, rfl⟩ : ∃ v : ℂ, pt v = p := OnePoint.ne_infty_iff_exists.1 fun h => hpV (h ▸ h1)
  have hv0 : v ≠ 0 := fun h => hpV (h ▸ h0)
  have t1 : Tendsto (fun n => w (ψ n)) atTop (𝓝 v) := by
    refine OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 ?_
    refine hlim.congr fun n => ?_
    exact we _
  have t2 := t1.norm
  have hv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set u := ‖v‖ / (1 + ‖v‖) with hu
  have u0 : 0 < u := by positivity
  have u1 : u < 1 := by rw [hu, div_lt_one (by positivity)]; linarith
  have t3 : Tendsto (fun n => ‖w (ψ n)‖ / (1 + ‖w (ψ n)‖)) atTop (𝓝 u) :=
    t2.div (t2.const_add 1) (by positivity)
  have t4 : Tendsto (fun n => (1 : ℝ) / ((ψ n : ℕ) + 3)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp
      hψ.tendsto_atTop
  have t5 : ∀ᶠ n in atTop, s.sign * (w (ψ n)).re ≤ (-1 + 1 / ((ψ n : ℕ) + 3)) * ‖w (ψ n)‖ := by
    have hm : 0 < min u (1 - u) / 2 := by have := lt_min u0 (show 0 < 1 - u by linarith); linarith
    filter_upwards [t4.eventually (gt_mem_nhds hm), t3.eventually (lt_mem_nhds (show u / 2 < u by linarith)),
      t3.eventually (gt_mem_nhds (show u < (1 + u) / 2 by linarith))] with n a1 a2 a3
    have b1 := min_le_left u (1 - u)
    have b2 := min_le_right u (1 - u)
    have := wc (ψ n)
    rwa [cf_mid (hεp _) (by linarith) (by linarith)] at this
  have t6 : s.sign * v.re ≤ (-1 + 0) * ‖v‖ :=
    le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto v |>.comp t1).const_mul _)
      ((t4.const_add _).mul t2) t5
  have h5 : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
  have h6 : |s.sign * v.re| = |v.re| := by cases s <;> simp [Side.sign]
  have h7 : ‖v‖ ≤ |v.re| := by
    rw [← h6]
    exact (by linarith : ‖v‖ ≤ -(s.sign * v.re)).trans (neg_le_abs _)
  have h8 : v.im = 0 := Complex.abs_re_eq_norm.1 (le_antisymm h5 h7)
  refine hpV ?_
  have h9 : pt v = realPt v.re := congrArg pt (Complex.ext rfl (by simp [h8]))
  rw [h9]
  exact h2 _ (by linarith)

/-- **Beyond the path**: a point beyond the path is joined to the ray of the side `s` off the path and the ends. -/
theorem beyond (hε : 0 < ε) (hε1 : ε < 1) {z : Sph} (hz : z ∈ half) (hzE : z ∉ Ez s ε) :
    ∃ S : Set Sph, IsPreconnected S ∧ z ∈ S ∧ S ⊆ closure half ∧ (∃ x ∈ s.ray, realPt x ∈ S) ∧
      pt 0 ∉ S ∧ pole ∉ S ∧ ∀ t, gam s ε t ∉ S := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : 0 < w.im := hw
  have w0 : w ≠ 0 := fun h => by rw [h] at hw'; exact lt_irrefl _ hw'
  have hr : 0 < ‖w‖ := norm_pos_iff.2 w0
  have hc : cf ε (‖w‖ / (1 + ‖w‖)) * ‖w‖ < s.sign * w.re := by
    by_contra h
    exact hzE (.inr (.inr ⟨w, w0, hw'.le, rfl, not_lt.1 h⟩))
  set r := ‖w‖ with hrd
  set x₀ := s.sign * w.re / r with hx₀
  have hx1 : cf ε (r / (1 + r)) < x₀ := by rw [hx₀, lt_div_iff₀ hr]; exact hc
  have hsq := sign_sq s
  have hx₀1 : x₀ ^ 2 ≤ 1 := by
    rw [hx₀, div_pow, div_le_one (by positivity), mul_pow, sq s.sign, hsq, one_mul]
    exact sq_le_sq' (by linarith [neg_abs_le w.re, Complex.abs_re_le_norm w])
      ((le_abs_self _).trans (Complex.abs_re_le_norm w))
  have hx₀2 : x₀ ≤ 1 := by nlinarith
  have hx₀3 : -1 ≤ x₀ := by linarith [cf_low ε (r / (1 + r))]
  set f : ℝ → Sph := fun x => pt ((r : ℂ) * dir s x) with hf
  have hfc : Continuous f := OnePoint.continuous_coe.comp (continuous_const.mul (dir_cont s))
  have hne : ∀ x ∈ Icc x₀ 1, ‖(r : ℂ) * dir s x‖ = r := fun x hx => by
    rw [norm_mul, norm_dir s (hx₀3.trans hx.1) hx.2, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨f '' Icc x₀ 1, isPreconnected_Icc.image f hfc.continuousOn, ⟨x₀, ⟨le_rfl, hx₀2⟩, ?_⟩, ?_,
    ⟨s.sign * r, ?_, 1, ⟨hx₀2, le_rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · refine congrArg pt (Complex.ext ?_ ?_)
    · rw [Complex.re_ofReal_mul]
      simp only [dir]
      rw [hx₀]
      field_simp
      linear_combination w.re * hsq
    · rw [Complex.im_ofReal_mul]
      simp only [dir]
      have h1 : 1 - x₀ ^ 2 = (w.im / r) ^ 2 := by
        have h2 : r ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [hrd, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hx₀]
        field_simp
        rw [h2]
        linear_combination (- w.re ^ 2) * hsq
      rw [h1, Real.sqrt_sq (by positivity)]
      field_simp
  · rintro _ ⟨x, -, rfl⟩
    refine mem_shut ?_
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg hr.le (im_dir_nonneg _)
  · show 0 < s.sign * (s.sign * r)
    rw [← mul_assoc, hsq, one_mul]; exact hr
  · refine congrArg pt (Complex.ext ?_ ?_)
    · rw [Complex.re_ofReal_mul]; simp [dir, mul_comm]
    · rw [Complex.im_ofReal_mul]; simp [dir]
  · rintro ⟨x, hx, h⟩
    have h1 := hne x hx
    rw [show (r : ℂ) * dir s x = 0 from OnePoint.coe_injective h, norm_zero] at h1
    exact hr.ne h1
  · rintro ⟨x, -, h⟩
    exact OnePoint.coe_ne_infty _ h
  · rintro t ⟨x, hx, h⟩
    unfold gam at h
    split_ifs at h with ht
    · exact OnePoint.coe_ne_infty _ h
    have h1 := OnePoint.coe_injective h
    have ht1 := lt_of_le_of_ne t.2.2 ht
    have h2 := congrArg norm h1
    rw [hne x hx, norm_gp hε hε1 t.2.1 ht1] at h2
    have h3 : r / (1 + r) = t := by rw [h2]; exact time_ratio ht1
    rw [gp, ← h2] at h1
    have h4 : dir s x = dir s (cf ε t) := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h1
    have h5 := congrArg Complex.re h4
    simp only [dir] at h5
    have h6 : x = cf ε t := by
      have := congrArg (fun y => s.sign * y) h5
      simp only [← mul_assoc, hsq, one_mul] at this
      exact this
    rw [h3] at hx1
    linarith [hx.1]

end IGBlueprint.Lib.N77_3Fin.Sup
