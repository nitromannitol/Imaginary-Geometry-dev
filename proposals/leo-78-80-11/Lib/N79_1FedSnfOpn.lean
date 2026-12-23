import IGBlueprint.Lib.N79_1FedCap
import IGBlueprint.Lib.N24_1FinCalB
import IGBlueprint.Lib.N7_1Heights

/-!
# Second line of node 79.1: the openings

`exists_open`: an opening for each legal word of at most three forces, with one radius and four targets. `calib_force`: its calibration is 0 for the constant of the word of the
second line. `cap_near'`: points of the cover near the driver are read in the cap, with one bound for all these openings (`N79_1Fed.cap_near` with four targets).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed

/-- The openings which are used. -/
structure Opg (o : Opening) : Prop where
  valid : o.valid
  rad : o.R = 1/16
  tgt : ∃ t : Fin 4, o.z = ((t : ℕ) : ℝ) + Complex.I

variable {o : Opening}

theorem Opg.im (h : Opg o) : o.z.im = 1 := by obtain ⟨t, e⟩ := h.tgt; rw [e]; simp

theorem Opg.rpos (h : Opg o) : 0 < o.R := by rw [h.rad]; norm_num

theorem Opg.big (h : Opg o) : 8 * o.R < o.z.im := by rw [h.rad, h.im]; norm_num

theorem exists_open {a : CircleWord} (hl : a.legal) (hn : a.data.length ≤ 3) : ∃ o : Opening, o.a = a ∧ Opg o := by
  -- a target off the marks
  have h1 : ∃ t : Fin 4, ∀ i : a.Idx, cis (a.v i) ≠ cis a.w * star ((((t : ℕ) : ℝ) : ℂ) + Complex.I) / ((((t : ℕ) : ℝ) : ℂ) + Complex.I) := by
    by_contra hcon
    push Not at hcon
    choose f hf using hcon
    have hz : ∀ t : Fin 4, ((((t : ℕ) : ℝ) : ℂ) + Complex.I) ≠ 0 := fun t h => by have := congrArg Complex.im h; simp at this
    have hinj : Function.Injective f := fun t s e => by
      have h2 := (hf t).symm.trans ((congrArg (fun i => cis (a.v i)) e).trans (hf s))
      rw [mul_div_assoc, mul_div_assoc] at h2
      have h3 := mul_left_cancel₀ (show cis a.w ≠ 0 from Complex.exp_ne_zero _) h2
      rw [div_eq_div_iff (hz t) (hz s)] at h3
      have h4 := congrArg Complex.im h3
      simp at h4
      have h5 : ((t : ℕ) : ℝ) = (s : ℕ) := by linarith
      exact Fin.ext (by exact_mod_cast h5)
    have := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨t, ht⟩ := h1
  set z : ℂ := (((t : ℕ) : ℝ) : ℂ) + Complex.I with hzd
  -- an anchor off the marks
  have h2 : ((⟨a, z, 1/16, 0⟩ : Opening).word.marks).Finite := N7_1H.finite_marks _
  obtain ⟨x, hx, hxm⟩ := ((Ioo_infinite (show (3/32 : ℝ) < 1/8 by norm_num)).sdiff h2).nonempty
  refine ⟨⟨a, z, 1/16, x⟩, rfl, ⟨hl, by norm_num, ?_, ht, ?_, hxm⟩, rfl, t, rfl⟩
  · show 8 * (1/16 : ℝ) < z.im
    rw [hzd]; simp; norm_num
  · show |x| ∈ Ioo (3 * (1/16 : ℝ) / 2) (2 * (1/16))
    rw [abs_of_pos (by linarith [hx.1])]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The angle of the pole of an opening. -/
theorem pole_arg (hz : 0 < o.z.im) : (1 - o.z / (starRingEnd ℂ) o.z).arg = π / 2 - o.pivot / 2 := by
  obtain ⟨he, hp⟩ := N24_1Fin.pivot_spec o hz
  set e := o.pivot with hed
  have hw0 : cis o.a.w ≠ 0 := Complex.exp_ne_zero _
  have hp' : cis e = star o.z / o.z := by
    have h : cis o.a.w * cis e = cis o.a.w * (star o.z / o.z) := by
      rw [← mul_div_assoc]
      refine Eq.trans ?_ hp
      unfold cis N24_1Fin.th0; rw [← Complex.exp_add]; congr 1; push_cast; ring
    exact mul_left_cancel₀ hw0 h
  have h1 : o.z / (starRingEnd ℂ) o.z = cis (-e) := by
    have h2 : cis (-e) = (cis e)⁻¹ := by
      unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [h2, hp', inv_div]; rfl
  have h3 : 1 - o.z / (starRingEnd ℂ) o.z = ((2 * Real.sin (e / 2) : ℝ) : ℂ) * (Complex.cos ((π / 2 - e / 2 : ℝ) : ℂ) + Complex.sin ((π / 2 - e / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [h1, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    unfold cis
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    have h4 : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
      rw [show e = 2 * (e / 2) by ring, Real.cos_two_mul, show 2 * (e / 2) / 2 = e / 2 by ring]
      linarith [Real.sin_sq_add_cos_sq (e / 2)]
    have h5 : Real.sin e = 2 * Real.sin (e / 2) * Real.cos (e / 2) := by
      rw [show e = 2 * (e / 2) by ring, Real.sin_two_mul, show 2 * (e / 2) / 2 = e / 2 by ring]
    rw [h4, h5]
    push_cast
    ring
  rw [h3]
  exact Complex.arg_mul_cos_add_sin_mul_I (by
    have := Real.sin_pos_of_pos_of_lt_pi (x := e / 2) (by linarith [he.1]) (by linarith [he.2])
    positivity) ⟨by linarith [he.2, Real.pi_pos], by linarith [he.1, Real.pi_pos]⟩

/-- **The calibration** of a word of three forces with the turns 0, 0, 1. -/
theorem calib_force {q w v₀ v₁ v₂ α β : ℝ} (hq : 0 < q) (hv : o.valid) (ha : o.a = ⟨w, [(v₀, α, 0), (v₁, 2, 0), (v₂, β, 1)]⟩) :
    o.calibration q 0 (π * chi q / 2 + lam q * (1 + (α - β) / 2)) = 0 := by
  rw [N24_1Fin.calibration_eq hv]
  unfold N24_1Fin.calC
  rw [pole_arg (N24_1Fin.geo_of_valid hv).z_pos]
  obtain ⟨a, z, R, x⟩ := o
  subst ha
  set o : Opening := ⟨⟨w, [(v₀, α, 0), (v₁, 2, 0), (v₂, β, 1)]⟩, z, R, x⟩
  have e1 : ∑ i, o.a.ρ i * o.a.offset i = β * (2 * π) := by
    refine (Fin.sum_univ_three (fun i : Fin 3 => (⟨w, [(v₀, α, 0), (v₁, 2, 0), (v₂, β, 1)]⟩ : CircleWord).ρ i *
      (⟨w, [(v₀, α, 0), (v₁, 2, 0), (v₂, β, 1)]⟩ : CircleWord).offset i)).trans ?_
    show α * (2 * π * ((0 : ℤ) : ℝ)) + 2 * (2 * π * ((0 : ℤ) : ℝ)) + β * (2 * π * ((1 : ℤ) : ℝ)) = _
    push_cast; ring
  have e2 : ∑ i, o.a.ρ i = α + 2 + β :=
    (Fin.sum_univ_three (fun i : Fin 3 => (⟨w, [(v₀, α, 0), (v₁, 2, 0), (v₂, β, 1)]⟩ : CircleWord).ρ i)).trans rfl
  have e3 : o.a.strength q = chi q + (2 + (α + 2 + β)) / (2 * Real.sqrt q) := by rw [← e2]; rfl
  have e4 : N24_1Fin.th0 o = w + o.pivot := rfl
  have e5 : o.a.w = w := rfl
  have hs := Real.sqrt_pos.2 hq
  have e6 : lam q = π / Real.sqrt q := rfl
  rw [e1, e2, e3, e4, e5, e6]
  field_simp
  ring

/-- **Points of the cover near the driver.** -/
theorem cap_near' : ∃ κ : ℝ, 0 < κ ∧ ∀ o : Opening, Opg o → ∀ T : ℂ, 0 ≤ T.im → ‖T - o.a.w‖ < κ →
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
  choose κf hκf hf using fun t : Fin 4 => key (((t : ℕ) : ℝ) + Complex.I) (by simp)
  have hne : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne κf, (Finset.lt_inf'_iff hne).2 fun t _ => hκf t, fun o ho T hT hTw => ?_⟩
  have hz := ho.im
  have hzp : 0 < o.z.im := by rw [hz]; norm_num
  have hz0 : o.z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hcw : cis o.a.w ≠ 0 := Complex.exp_ne_zero _
  have hs : ∀ S : ℂ, ‖S - o.a.w‖ < (Finset.univ.inf' hne κf) → Complex.exp (Complex.I * (S - o.a.w)) - star o.z / o.z ≠ 0 ∧
      ‖star o.z * (Complex.exp (Complex.I * (S - o.a.w)) - 1) / (Complex.exp (Complex.I * (S - o.a.w)) - star o.z / o.z)‖ < 1/16 := by
    intro S hS
    obtain ⟨t, e⟩ := ho.tgt
    rw [e]
    exact hf t _ (hS.trans_le (Finset.inf'_le _ (Finset.mem_univ t)))
  have hexp : ∀ S : ℂ, Complex.exp (Complex.I * S) = cis o.a.w * Complex.exp (Complex.I * (S - o.a.w)) := fun S => by
    unfold cis; rw [← Complex.exp_add]; congr 1; ring
  have hinv : ∀ S : ℂ, ‖S - o.a.w‖ < (Finset.univ.inf' hne κf) → o.inv (Complex.exp (Complex.I * S)) =
      star o.z * (Complex.exp (Complex.I * (S - o.a.w)) - 1) / (Complex.exp (Complex.I * (S - o.a.w)) - star o.z / o.z) := by
    intro S hS
    unfold Opening.inv Opening.poleImage
    rw [hexp S]
    have e1 : cis o.a.w * Complex.exp (Complex.I * (S - o.a.w)) * star o.z - cis o.a.w * star o.z / o.z * o.z =
        cis o.a.w * (star o.z * (Complex.exp (Complex.I * (S - o.a.w)) - 1)) := by field_simp
    have e2 : cis o.a.w * Complex.exp (Complex.I * (S - o.a.w)) - cis o.a.w * star o.z / o.z =
        cis o.a.w * (Complex.exp (Complex.I * (S - o.a.w)) - star o.z / o.z) := by ring
    rw [e1, e2, mul_div_mul_left _ _ hcw]
  have hpole : ∀ S : ℂ, ‖S - o.a.w‖ < (Finset.univ.inf' hne κf) → Complex.exp (Complex.I * S) - o.poleImage ≠ 0 := by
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
  have hball : ∀ S : ℂ, ‖S - o.a.w‖ < (Finset.univ.inf' hne κf) → ‖o.inv (Complex.exp (Complex.I * S))‖ < o.R := fun S hS => by
    rw [hinv S hS, ho.rad]; exact (hs S hS).2
  obtain ⟨⟨hld, hl0, hle⟩, -⟩ := N24_1.opening_log_specs o ho.rpos ho.big
  -- the branch
  have hbr : capT o (o.inv (Complex.exp (Complex.I * T))) = T := by
    set K : Set ℂ := {S | 0 ≤ S.im} ∩ ball (o.a.w : ℂ) ((Finset.univ.inf' hne κf)) with hK
    have hKc : IsPreconnected K := ((convex_halfSpace_im_ge 0).inter (convex_ball _ _)).isPreconnected
    have hmem : ∀ S ∈ K, ‖S - o.a.w‖ < (Finset.univ.inf' hne κf) := fun S hS => by rw [← dist_eq_norm]; exact hS.2
    have hwK : (o.a.w : ℂ) ∈ K := ⟨by simp, mem_ball_self ((Finset.lt_inf'_iff hne).2 fun t _ => hκf t)⟩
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

end IGBlueprint.Lib.N79_1FedSnf
