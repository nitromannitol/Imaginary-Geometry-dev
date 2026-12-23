import IGBlueprint.Lib.N79_1FedBas
import IGBlueprint.Lib.N29_2Opening
import IGBlueprint.Lib.N24_1FinPlane

/-!
# `follows_edge` of node 79.1: the caps

`exists_open`: an opening for each legal word of one force, with one radius and two targets.
`cap_near`: points of the cover near the driver are read in the cap, with one bound for all these openings.
`cap_heights`: the data of the word of the opening, in the coordinate of the cover.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines

/-- The openings which are used. -/
structure Opn (o : Opening) : Prop where
  valid : o.valid
  rad : o.R = 1/16
  tgt : o.z = Complex.I ∨ o.z = -1 + Complex.I

theorem exists_open {p : PairParameters} (hp : p.good) {w v : ℝ} (hl : (CircleWord.reciprocal w v p.ρ).legal) :
    ∃ o : Opening, o.a = CircleWord.reciprocal w v p.ρ ∧ Opn o ∧ o.calibration p.q 0 (refC p) = 0 := by
  obtain ⟨z, hz, x, -, hv, hu⟩ := N29_2.exists_small_unforced_opening hl
  refine ⟨_, rfl, ⟨hv, rfl, hz⟩, ?_⟩
  obtain ⟨U, X, hX, h⟩ := N24_1Fin.reciprocal_form (a := (PlaneTurn.before w v p.ρ z (1/16) x).a) rfl hv.1.1
  have h1 := N24_1Fin.calibration_zero (p := ⟨p.q, p.ρ, 0⟩) ⟨hp.1.1, rho_gt hp⟩ hv hu hX h
  have e : Seed.C ⟨p.q, p.ρ, 0⟩ = refC p := by
    unfold Seed.C Seed.σ refC lam InteractingSLE.sleLambda
    simp only
    ring
  rwa [e] at h1

variable {o : Opening}

theorem Opn.im (h : Opn o) : o.z.im = 1 := by rcases h.tgt with e | e <;> rw [e] <;> simp

theorem Opn.rpos (h : Opn o) : 0 < o.R := by rw [h.rad]; norm_num

theorem Opn.big (h : Opn o) : 8 * o.R < o.z.im := by rw [h.rad, h.im]; norm_num

theorem norm_cis' (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; rw [Complex.norm_exp]; simp

/-- The sign of the height is the sign of `1 - |f|`. -/
theorem norm_f_iff (hz : 0 < o.z.im) {z : ℂ} (hne : z - star o.z ≠ 0) :
    (‖o.f z‖ < 1 → 0 < z.im) ∧ (‖o.f z‖ = 1 → z.im = 0) := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h1 : ‖o.f z‖ = ‖z - o.z‖ / ‖z - star o.z‖ := by
    unfold Opening.f Opening.poleImage
    rw [norm_div, norm_mul, norm_div, norm_mul, norm_cis', norm_star, one_mul, div_self (norm_ne_zero_iff.2 hz0), one_mul]
  have h2 : 0 < ‖z - star o.z‖ := norm_pos_iff.2 hne
  have h3 : ‖z - star o.z‖ ^ 2 - ‖z - o.z‖ ^ 2 = 4 * o.z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [h1]
  constructor
  · intro h
    rw [div_lt_one h2] at h
    have : ‖z - o.z‖ ^ 2 < ‖z - star o.z‖ ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    have h4 : 0 < 4 * o.z.im * z.im := by rw [← h3]; linarith
    exact pos_of_mul_pos_right h4 (by linarith)
  · intro h
    rw [div_eq_one_iff_eq h2.ne'] at h
    rw [h, sub_self] at h3
    rcases mul_eq_zero.1 h3.symm with h4 | h4
    · linarith
    · exact h4

/-- **Points of the cover near the driver.** -/
theorem cap_near : ∃ κ : ℝ, 0 < κ ∧ ∀ o : Opening, Opn o → ∀ T : ℂ, 0 ≤ T.im → ‖T - o.a.w‖ < κ →
    ‖o.inv (Complex.exp (Complex.I * T))‖ < o.R ∧ 0 ≤ (o.inv (Complex.exp (Complex.I * T))).im ∧
      (T.im = 0 → (o.inv (Complex.exp (Complex.I * T))).im = 0) ∧ o.f (o.inv (Complex.exp (Complex.I * T))) = Complex.exp (Complex.I * T) ∧
      capT o (o.inv (Complex.exp (Complex.I * T))) = T := by
  -- the inverse in the turned coordinate
  have key : ∀ z₀ : ℂ, z₀.im = 1 → ∃ κ : ℝ, 0 < κ ∧ ∀ S : ℂ, ‖S‖ < κ → Complex.exp (Complex.I * S) - star z₀ / z₀ ≠ 0 ∧
      ‖star z₀ * (Complex.exp (Complex.I * S) - 1) / (Complex.exp (Complex.I * S) - star z₀ / z₀)‖ < 1/16 := by
    intro z₀ hz
    have hz0 : z₀ ≠ 0 := fun h => by rw [h] at hz; simp at hz
    have h1 : (1 : ℂ) - star z₀ / z₀ ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      rw [eq_div_iff hz0, one_mul] at h
      have := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hc : Continuous fun S : ℂ => Complex.exp (Complex.I * S) := by fun_prop
    have h2 : ∀ᶠ S : ℂ in 𝓝 0, Complex.exp (Complex.I * S) - star z₀ / z₀ ≠ 0 :=
      (hc.sub continuous_const).continuousAt.eventually_ne (by simpa using h1)
    have h3 : ContinuousAt (fun S : ℂ => star z₀ * (Complex.exp (Complex.I * S) - 1) / (Complex.exp (Complex.I * S) - star z₀ / z₀)) 0 :=
      ContinuousAt.div (by fun_prop) (hc.sub continuous_const).continuousAt (by simpa using h1)
    have h4 : ∀ᶠ S : ℂ in 𝓝 0, ‖star z₀ * (Complex.exp (Complex.I * S) - 1) / (Complex.exp (Complex.I * S) - star z₀ / z₀)‖ < 1/16 :=
      h3.norm.eventually_lt_const (by simp)
    obtain ⟨κ, hκ, h⟩ := Metric.eventually_nhds_iff.1 (h2.and h4)
    exact ⟨κ, hκ, fun S hS => h (by rwa [dist_zero_right])⟩
  obtain ⟨κ₁, hκ₁, h₁⟩ := key Complex.I (by simp)
  obtain ⟨κ₂, hκ₂, h₂⟩ := key (-1 + Complex.I) (by simp)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun o ho T hT hTw => ?_⟩
  have hz := ho.im
  have hzp : 0 < o.z.im := by rw [hz]; norm_num
  have hz0 : o.z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hcw : cis o.a.w ≠ 0 := Complex.exp_ne_zero _
  have hs : ∀ S : ℂ, ‖S - o.a.w‖ < min κ₁ κ₂ → Complex.exp (Complex.I * (S - o.a.w)) - star o.z / o.z ≠ 0 ∧
      ‖star o.z * (Complex.exp (Complex.I * (S - o.a.w)) - 1) / (Complex.exp (Complex.I * (S - o.a.w)) - star o.z / o.z)‖ < 1/16 := by
    intro S hS
    rcases ho.tgt with e | e <;> rw [e]
    · exact h₁ _ (hS.trans_le (min_le_left _ _))
    · exact h₂ _ (hS.trans_le (min_le_right _ _))
  have hexp : ∀ S : ℂ, Complex.exp (Complex.I * S) = cis o.a.w * Complex.exp (Complex.I * (S - o.a.w)) := fun S => by
    unfold cis; rw [← Complex.exp_add]; congr 1; ring
  have hinv : ∀ S : ℂ, ‖S - o.a.w‖ < min κ₁ κ₂ → o.inv (Complex.exp (Complex.I * S)) =
      star o.z * (Complex.exp (Complex.I * (S - o.a.w)) - 1) / (Complex.exp (Complex.I * (S - o.a.w)) - star o.z / o.z) := by
    intro S hS
    unfold Opening.inv Opening.poleImage
    rw [hexp S]
    have e1 : cis o.a.w * Complex.exp (Complex.I * (S - o.a.w)) * star o.z - cis o.a.w * star o.z / o.z * o.z =
        cis o.a.w * (star o.z * (Complex.exp (Complex.I * (S - o.a.w)) - 1)) := by field_simp
    have e2 : cis o.a.w * Complex.exp (Complex.I * (S - o.a.w)) - cis o.a.w * star o.z / o.z =
        cis o.a.w * (Complex.exp (Complex.I * (S - o.a.w)) - star o.z / o.z) := by ring
    rw [e1, e2, mul_div_mul_left _ _ hcw]
  have hpole : ∀ S : ℂ, ‖S - o.a.w‖ < min κ₁ κ₂ → Complex.exp (Complex.I * S) - o.poleImage ≠ 0 := by
    intro S hS h
    refine (hs S hS).1 ?_
    unfold Opening.poleImage at h
    rw [hexp S, show cis o.a.w * Complex.exp (Complex.I * (S - o.a.w)) - cis o.a.w * star o.z / o.z =
      cis o.a.w * (Complex.exp (Complex.I * (S - o.a.w)) - star o.z / o.z) by ring] at h
    exact (mul_eq_zero.1 h).resolve_left hcw
  have hp0 : o.poleImage ≠ 0 := by
    unfold Opening.poleImage; exact div_ne_zero (mul_ne_zero hcw (star_ne_zero.2 hz0)) hz0
  have hzz : star o.z - o.z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  -- the direct map undoes the inverse
  have hfi : ∀ v : ℂ, v - o.poleImage ≠ 0 → o.inv v - star o.z ≠ 0 ∧ o.f (o.inv v) = v := by
    intro v hv
    have e1 : o.inv v - star o.z = o.poleImage * (star o.z - o.z) / (v - o.poleImage) := by
      unfold Opening.inv; field_simp; ring
    have e2 : o.inv v - o.z = v * (star o.z - o.z) / (v - o.poleImage) := by
      unfold Opening.inv; field_simp; ring
    refine ⟨by rw [e1]; exact div_ne_zero (mul_ne_zero hp0 hzz) hv, ?_⟩
    unfold Opening.f
    rw [e1, e2]
    field_simp
  have hnorm : ∀ S : ℂ, ‖Complex.exp (Complex.I * S)‖ = Real.exp (-S.im) := fun S => by rw [Complex.norm_exp]; simp
  have hball : ∀ S : ℂ, ‖S - o.a.w‖ < min κ₁ κ₂ → ‖o.inv (Complex.exp (Complex.I * S))‖ < o.R := fun S hS => by
    rw [hinv S hS, ho.rad]; exact (hs S hS).2
  obtain ⟨⟨hld, hl0, hle⟩, -⟩ := N24_1.opening_log_specs o ho.rpos ho.big
  -- the branch
  have hbr : capT o (o.inv (Complex.exp (Complex.I * T))) = T := by
    set K : Set ℂ := {S | 0 ≤ S.im} ∩ ball (o.a.w : ℂ) (min κ₁ κ₂) with hK
    have hKc : IsPreconnected K := ((convex_halfSpace_im_ge 0).inter (convex_ball _ _)).isPreconnected
    have hmem : ∀ S ∈ K, ‖S - o.a.w‖ < min κ₁ κ₂ := fun S hS => by rw [← dist_eq_norm]; exact hS.2
    have hwK : (o.a.w : ℂ) ∈ K := ⟨by simp, mem_ball_self (lt_min hκ₁ hκ₂)⟩
    have hTK : T ∈ K := ⟨hT, by rw [mem_ball, dist_eq_norm]; exact hTw⟩
    have h3R : ∀ S ∈ K, o.inv (Complex.exp (Complex.I * S)) ∈ ball (0 : ℂ) (3 * o.R) := fun S hS => by
      rw [mem_ball_zero_iff]; exact (hball S (hmem S hS)).trans (by linarith [ho.rpos])
    have hci : ContinuousOn (fun S => o.inv (Complex.exp (Complex.I * S))) K := by
      unfold Opening.inv
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun S hS => hpole S (hmem S hS)
    have hcd : ContinuousOn (fun S => (capT o (o.inv (Complex.exp (Complex.I * S))) - S) / (2 * π)) K := by
      unfold capT
      exact ((continuousOn_const.mul (hld.continuousOn.comp hci h3R)).sub continuousOn_id).div_const _
    have hint : ∀ S ∈ K, ∃ n : ℤ, (capT o (o.inv (Complex.exp (Complex.I * S))) - S) / (2 * π) = n := by
      intro S hS
      have h1 : Complex.exp (Complex.I * capT o (o.inv (Complex.exp (Complex.I * S)))) = Complex.exp (Complex.I * S) := by
        unfold capT
        rw [show Complex.I * (-Complex.I * o.lift (o.inv (Complex.exp (Complex.I * S)))) = o.lift (o.inv (Complex.exp (Complex.I * S))) by
          rw [← mul_assoc]; simp, hle _ (h3R S hS), (hfi _ (hpole S (hmem S hS))).2]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      refine ⟨n, ?_⟩
      have h2 : capT o (o.inv (Complex.exp (Complex.I * S))) - S = n * (2 * π) := by
        apply mul_left_cancel₀ Complex.I_ne_zero
        rw [mul_sub, hn]; ring
      rw [h2, mul_div_assoc, div_self (by exact_mod_cast Real.two_pi_pos.ne'), mul_one]
    have hw0 : (capT o (o.inv (Complex.exp (Complex.I * (o.a.w : ℂ)))) - o.a.w) / (2 * π) = 0 := by
      have e : o.inv (Complex.exp (Complex.I * (o.a.w : ℂ))) = 0 := by
        rw [hinv _ (hmem _ hwK)]; simp
      rw [e]
      unfold capT
      rw [hl0, show -Complex.I * ((o.a.w : ℂ) * Complex.I) = o.a.w by linear_combination (-(o.a.w : ℂ)) * Complex.I_mul_I, sub_self, zero_div]
    have hr : ContinuousOn (fun S => ((capT o (o.inv (Complex.exp (Complex.I * S))) - S) / (2 * π)).re) K :=
      Complex.continuous_re.comp_continuousOn hcd
    have hconst : ∀ S ∈ K, ((capT o (o.inv (Complex.exp (Complex.I * S))) - S) / (2 * π)).re = 0 := by
      intro S hS
      by_contra hne
      obtain ⟨n, hn⟩ := hint S hS
      have himg := (hKc.image _ hr).ordConnected
      have h0 : (0 : ℝ) ∈ (fun S => ((capT o (o.inv (Complex.exp (Complex.I * S))) - S) / (2 * π)).re) '' K := ⟨_, hwK, by beta_reduce; rw [hw0]; rfl⟩
      have h1 : (n : ℝ) ∈ (fun S => ((capT o (o.inv (Complex.exp (Complex.I * S))) - S) / (2 * π)).re) '' K := ⟨S, hS, by beta_reduce; rw [hn]; simp⟩
      have hn0 : n ≠ 0 := fun h => hne (by rw [hn, h]; simp)
      rcases lt_or_gt_of_ne hn0 with h | h
      · obtain ⟨S', hS', e⟩ := himg.out h1 h0 (show (-1/2 : ℝ) ∈ Icc (n : ℝ) 0 from
          ⟨by have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
              linarith, by norm_num⟩)
        obtain ⟨m, hm⟩ := hint S' hS'
        beta_reduce at e
        rw [hm, Complex.intCast_re] at e
        have : (2 * m : ℤ) = -1 := by exact_mod_cast (show (2 : ℝ) * m = -1 by linarith)
        omega
      · obtain ⟨S', hS', e⟩ := himg.out h0 h1 (show (1/2 : ℝ) ∈ Icc 0 (n : ℝ) from
          ⟨by norm_num, by have : (1 : ℝ) ≤ n := by exact_mod_cast h
                           linarith⟩)
        obtain ⟨m, hm⟩ := hint S' hS'
        beta_reduce at e
        rw [hm, Complex.intCast_re] at e
        have : (2 * m : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * m = 1 by linarith)
        omega
    obtain ⟨n, hn⟩ := hint T hTK
    have h1 := hconst T hTK
    rw [hn, Complex.intCast_re] at h1
    have h1' : n = 0 := by exact_mod_cast h1
    rw [h1', Int.cast_zero, div_eq_zero_iff] at hn
    exact sub_eq_zero.1 (hn.resolve_right (by exact_mod_cast Real.two_pi_pos.ne'))
  have hT' := hTw
  have hne := (hfi _ (hpole T hT')).1
  have hff := (hfi _ (hpole T hT')).2
  have hsgn := norm_f_iff hzp hne
  rw [hff, hnorm] at hsgn
  refine ⟨hball T hT', ?_, fun h => hsgn.2 (by rw [h]; simp), hff, hbr⟩
  rcases hT.eq_or_lt with h | h
  · exact (hsgn.2 (by rw [← h]; simp)).ge
  · exact (hsgn.1 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))).le

end IGBlueprint.Lib.N79_1Fed
