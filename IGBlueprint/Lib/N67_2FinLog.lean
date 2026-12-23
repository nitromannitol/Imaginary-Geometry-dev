import IGBlueprint.Lib.N64_8FinRad
import IGBlueprint.Lib.N60_2FinTurn
import IGBlueprint.Lib.N29_13FinGap
import IGBlueprint.Lib.N41_1FinWind

/-!
# Node 67.2: a logarithm on everything except the region of the target

While the region of the target touches the point `1` of the circle (the closing), there is a logarithm on the closed disc without this region and without a
ball about `1` (`full_log`). Along the path it is the lift (`tip_log`); so the lift of a point of the circle is on the first sheet (`real_lap`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Topo
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N57_2Fin (wp lc lc_exp lc_cont lc_zero)

/-- The region of the target reaches the closing through the ball of radius `ε`. -/
structure Reach (r : Radial) (s : ℝ≥0) (ε : ℝ) : Prop where
  pos : 0 < ε
  off : Disjoint (ball (1 : ℂ) ε) (r.trace s)
  meet : (ball (1 : ℂ) ε ∩ r.dom s).Nonempty

/-- The closed disc without the region and the ball. -/
def Rem (r : Radial) (s : ℝ≥0) (ε : ℝ) : Set ℂ := closedBall 0 1 \ (r.dom s ∪ ball 1 ε)

variable {u : ℂ} {r : Radial} {s : ℝ≥0} {ε : ℝ}

theorem dom_sub (hw : Whole r) (s : ℝ≥0) : r.dom s ⊆ D \ r.trace s := by
  rw [N64_8Fin.dom_comp hw]; exact connectedComponentIn_subset _ _

theorem dom_open (hw : Whole r) (s : ℝ≥0) : IsOpen (r.dom s) := by
  rw [N64_8Fin.dom_comp hw]; exact (isOpen_ball.sdiff (N64_8Fin.trace_closed hw s).isClosed).connectedComponentIn

theorem dom_pre (hw : Whole r) (s : ℝ≥0) : IsPreconnected (r.dom s) := by
  rw [N64_8Fin.dom_comp hw]; exact isPreconnected_connectedComponentIn

theorem trace_rem (hw : Whole r) (hR : Reach r s ε) : r.trace s ⊆ Rem r s ε := fun _ hz =>
  ⟨mem_closedBall_zero_iff.2 (N47_2Fin.trace_norm hw s hz), fun h => h.elim (fun h1 => (dom_sub hw s h1).2 hz) fun h1 => disjoint_left.1 hR.off h1 hz⟩

theorem two_arg (hu : u ∈ H) : 2 * u.arg ∈ Ioo 0 (2 * π) := by
  have hi : (0 : ℝ) < u.im := hu
  have h1 : 0 ≤ u.arg := Complex.arg_nonneg_iff.2 hi.le
  have h2 : u.arg ≠ 0 := fun h => hi.ne' (Complex.arg_eq_zero_iff.1 h).2
  have h3 : u.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr hi.ne')
  exact ⟨by linarith [h1.lt_of_ne' h2], by linarith⟩

theorem cis_dist (θ : ℝ) : ‖cis θ - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have h1 : cis θ - 1 = cis (θ / 2) * (2 * Real.sin (θ / 2) * Complex.I) := by
    unfold cis
    have h2 : Complex.exp (θ * Complex.I) = Complex.exp ((θ / 2 : ℝ) * Complex.I) * Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : (2 : ℂ) * Real.sin (θ / 2) * Complex.I = Complex.exp ((θ / 2 : ℝ) * Complex.I) - Complex.exp (-((θ / 2 : ℝ) * Complex.I)) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have := Complex.I_sq
      rw [neg_mul]; linear_combination (Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) - Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) * this
    rw [h3, h2, mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h1, norm_mul, N41_1Fin.norm_cis, one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp

/-- The angles of the points which are not close to `1` form an interval. -/
theorem far_conv (ε : ℝ) : Convex ℝ {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ ε / 2 ≤ Real.sin (θ / 2)} := by
  have h1 : ConcaveOn ℝ (Icc 0 (2 * π)) fun θ : ℝ => Real.sin (θ / 2) := by
    have h2 := strictConcaveOn_sin_Icc.concaveOn.comp_linearMap (LinearMap.lsmul ℝ ℝ (1 / 2 : ℝ))
    refine (h2.congr ?_).subset ?_ (convex_Icc _ _)
    · intro θ _
      show Real.sin (1 / 2 * θ) = _
      congr 1; ring
    · intro θ hθ
      show 1 / 2 * θ ∈ Icc 0 π
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  exact h1.convex_ge _

/-- **A logarithm off the region of the target.** -/
theorem full_log (hw : Whole r) (hR : Reach r s ε) : ∃ L : ℂ → ℂ, ContinuousOn L (Rem r s ε) ∧ (∀ z ∈ Rem r s ε, Complex.exp (L z) = z) ∧
    ∀ θ ∈ Ioo 0 (2 * π), cis θ ∈ Rem r s ε → L (cis θ) = θ * Complex.I := by
  have hKc : IsCompact (Rem r s ε) := (isCompact_closedBall _ _).diff ((dom_open hw s).union isOpen_ball)
  have h2 : (2 : ℂ) ∈ connectedComponentIn (Rem r s ε)ᶜ 0 := by
    obtain ⟨p, hp1, hp2⟩ := hR.meet
    have h3 : IsPreconnected (r.dom s ∪ ball 1 ε ∪ segment ℝ (1 : ℂ) 2) := by
      refine IsPreconnected.union 1 (Or.inr (mem_ball_self hR.pos)) (left_mem_segment _ _ _) ?_ (convex_segment _ _).isPreconnected
      exact (dom_pre hw s).union p hp2 hp1 (convex_ball _ _).isPreconnected
    refine h3.subset_connectedComponentIn (Or.inl (Or.inl (N64_8Fin.zero_dom hw s))) ?_ (Or.inr (right_mem_segment _ _ _))
    rintro z (hz | hz) hz'
    · exact hz'.2 hz
    · rw [segment_eq_image] at hz
      obtain ⟨t, ht, e⟩ := hz
      have e' : z = ((1 + t : ℝ) : ℂ) := by
        rw [← e]; simp only [Complex.real_smul]; push_cast; ring
      have h4 := mem_closedBall_zero_iff.1 hz'.1
      rw [e', Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])] at h4
      have h5 : t = 0 := le_antisymm (by linarith) ht.1
      refine hz'.2 (Or.inr ?_)
      rw [e', h5]; simpa using hR.pos
  obtain ⟨L, hL, hL'⟩ := N60_2Fin.log_of_far hKc (fun z hz => mem_closedBall_zero_iff.1 hz.1) h2
  set P : Set ℝ := {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ ε / 2 ≤ Real.sin (θ / 2)} with hP
  have hPK : ∀ θ ∈ P, cis θ ∈ Rem r s ε := fun θ hθ => by
    refine ⟨N41_1Fin.cis_mem θ, fun h => h.elim (fun h1 => ?_) fun h1 => ?_⟩
    · have := (dom_sub hw s h1).1
      rw [show D = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff, N41_1Fin.norm_cis] at this
      exact lt_irrefl _ this
    · rw [mem_ball, dist_eq_norm, cis_dist] at h1
      linarith [le_abs_self (Real.sin (θ / 2)), hθ.2]
  have hKP : ∀ θ ∈ Ioo 0 (2 * π), cis θ ∈ Rem r s ε → θ ∈ P := fun θ hθ h => by
    refine ⟨Ioo_subset_Icc_self hθ, ?_⟩
    have h1 : ¬ ‖cis θ - 1‖ < ε := fun h1 => h.2 (Or.inr (by rwa [mem_ball, dist_eq_norm]))
    rw [cis_dist, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])), not_lt] at h1
    linarith
  -- the logarithm along the circle
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ θ ∈ P, (L (cis θ)).im = θ + fullTurn * k := by
    rcases P.eq_empty_or_nonempty with h | h
    · exact ⟨0, fun θ hθ => by rw [h] at hθ; exact absurd hθ (notMem_empty _)⟩
    · refine N29_13Fin.lift_const (B := cis) (far_conv ε).isPreconnected h (Complex.continuous_im.comp_continuousOn
        (hL.comp N41_1Fin.continuous_cis.continuousOn hPK)) continuousOn_id (fun θ hθ => ?_) fun θ hθ => ⟨Complex.exp_ne_zero _, by
          rw [N41_1Fin.norm_cis]; simp⟩
      have := N41_1Fin.argOf_exp (L (cis θ))
      rwa [hL' _ (hPK θ hθ)] at this
  refine ⟨fun z => L z - k * (2 * π * Complex.I), hL.sub continuousOn_const, fun z hz => ?_, fun θ hθ hθK => ?_⟩
  · rw [Complex.exp_sub, hL' z hz, Complex.exp_int_mul_two_pi_mul_I, div_one]
  · have h3 := hk θ (hKP θ hθ hθK)
    have h4 : (L (cis θ)).re = 0 := by
      have h5 := congrArg norm (hL' _ hθK)
      rw [Complex.norm_exp, N41_1Fin.norm_cis] at h5
      exact Real.exp_eq_one_iff _ |>.1 h5
    apply Complex.ext
    · simp [h4]
    · simp only [Complex.sub_im, h3]
      simp [fullTurn]; ring

/-- **Along the path the logarithm is the lift.** -/
theorem tip_log (hw : Whole r) (hA : AllGen r.W) (hu : u ∈ H) (h0 : r.W 0 = 2 * u.arg) (hR : Reach r s ε) {L : ℂ → ℂ}
    (hL : ContinuousOn L (Rem r s ε)) (hL' : ∀ z ∈ Rem r s ε, Complex.exp (L z) = z)
    (hc : ∀ θ ∈ Ioo 0 (2 * π), cis θ ∈ Rem r s ε → L (cis θ) = θ * Complex.I) {t : ℝ≥0} (ht : t ≤ s) :
    L (r.tip t) = Complex.I * lc r t + (2 * u.arg : ℝ) * Complex.I := by
  have hK := trace_rem hw hR
  have hm : ∀ x ∈ Icc (0 : ℝ) s, r.tip x.toNNReal ∈ Rem r s ε := fun x hx =>
    hK ⟨_, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hx.2⟩, rfl⟩
  have h1 := N49_3Fin.lift_const (s := s) (t := t) (θ := fun x => L (r.tip x.toNNReal))
    (θ' := fun x => Complex.I * lc r x.toNNReal + (2 * u.arg : ℝ) * Complex.I) s.coe_nonneg
    (hL.comp (hw.tip_cont.comp continuous_real_toNNReal).continuousOn hm)
    ((continuous_const.mul ((lc_cont hA).comp continuous_real_toNNReal)).add continuous_const).continuousOn
    (fun x hx => by
      show Complex.exp (L _) = _
      rw [hL' _ (hm x hx), Complex.exp_add, ← lc_exp hA u h0, mul_comm]; rfl) ⟨t.coe_nonneg, ht⟩
  have h2 : r.tip 0 = cis (2 * u.arg) := by
    rw [← lc_exp hA u h0, lc_zero hA, mul_zero, Complex.exp_zero, mul_one]
  have harg := two_arg hu
  have h3 := hc _ harg (h2 ▸ hK ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  simp only [Real.toNNReal_coe, Real.toNNReal_zero, lc_zero hA, mul_zero, zero_add, h2, h3] at h1
  linear_combination -h1

/-- **The lift of a point of the circle is on the first sheet.** -/
theorem real_lap (hw : Whole r) (hA : AllGen r.W) (hu : u ∈ H) (h0 : r.W 0 = 2 * u.arg) (hR : Reach r s ε) {t : ℝ≥0} (ht : t ≤ s) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (2 * π)) (e : r.tip t = cis θ) : lc r t = ((θ - 2 * u.arg : ℝ) : ℂ) := by
  obtain ⟨L, hL, hL', hc⟩ := full_log hw hR
  have h1 := tip_log hw hA hu h0 hR hL hL' hc ht
  rw [e, hc θ hθ (e ▸ trace_rem hw hR ⟨t, ⟨zero_le, ht⟩, rfl⟩)] at h1
  have h2 : Complex.I * (lc r t - ((θ - 2 * u.arg : ℝ) : ℂ)) = 0 := by push_cast at h1 ⊢; linear_combination -h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero)

end IGBlueprint.Lib.N67_2Fin
