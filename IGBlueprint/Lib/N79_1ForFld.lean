import IGBlueprint.Lib.N79_1ForLoc

/-!
# Node 79.1, second line: the field of the disc near one point of the second line, continued

`exists_local`, from the arguments of `N79_1ForLoc` and the constants of `N79_1ForSca`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1For

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay
open IGBlueprint.Lib.N79_1ForP (pull_restrict)

variable {p : PairParameters} {v : ℝ} {k : Smp p}

/-- The argument of a point of the disc off the origin, near the time of the second line, in terms of the point of the chart. -/
theorem half_ball {x₀ : ℂ} {θ : ℝ} (hθ : x₀ = (‖x₀‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) {x : ℂ} (hx : x ∈ ball x₀ (‖x₀‖ / 2)) :
    0 < (x * Complex.exp (-(θ : ℂ) * Complex.I)).re :=
  re_pos_near hθ (by norm_num) (by rwa [mem_ball, dist_eq_norm] at hx)

/-- **The arguments**: with a branch `lg` of the logarithm of the plane and the argument `argAt β` of the point of the chart, the constants of `mean_eq` hold on a ball. -/
theorem exists_turns (hf : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1)) {N : ℤ} {R : ℕ} (hR : 0 < R) {c0 : ℂ} {r0 : ℝ}
    (hU : ball c0 r0 ⊆ D \ {0}) {ℓ1 ℓ2 : ℂ → ℂ} (hd1 : DifferentiableOn ℂ ℓ1 (ball c0 r0)) (hd2 : DifferentiableOn ℂ ℓ2 (ball c0 r0))
    (e1 : ∀ u ∈ ball c0 r0, Complex.exp (ℓ1 u) = u / (chart p v k u / (R : ℂ)))
    (e2 : ∀ u ∈ ball c0 r0, deriv (fun x => chart p v k x / (R : ℂ)) u = Complex.exp (-(ℓ2 u)))
    {u₀ : ℂ} {S : Set ℂ} {F : ℂ → ℂ} (hS : IsPreconnected S) (hF : ContinuousOn F S) (hFU : MapsTo F S (ball c0 r0)) {x₀ : ℂ} (hx₀ : x₀ ∈ S)
    (hF₀ : F x₀ = u₀) {β : ℝ} (hβ : ∀ x ∈ S, 0 < (chart p v k (F x) / (R : ℂ) * Complex.exp (-(β : ℂ) * Complex.I)).re)
    {g : ℂ → ℝ} (hg : ContinuousOn g S) (hga : ∀ x ∈ S, (g x : Real.Angle) = ang (chart p v k (F x)))
    (h0 : g x₀ = (outLog p k (chart p v k u₀)).im - (argAt β (chart p v k u₀ / (R : ℂ)) + (ℓ1 u₀).im + rot p v k) + 2 * π * N) :
    ∃ j : ℤ, ∀ x ∈ S, (p.d - (one p k).chartTerm (ps p) 1 (chart p v k (F x)) + (rot p v k / (2 * π) - N) * (ps p).r) -
        (chi p.q * (ℓ2 (F x)).im - (ps p).a * (ℓ1 (F x)).im) + (ps p).a * argAt β (chart p v k (F x) / (R : ℂ)) =
      -(ps p).A * g x + (j : ℝ) * (2 * π * chi p.q) + p.d := by
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hm : MapsTo F S (D \ {0}) := fun x hx => hU (hFU hx)
  have cF : ContinuousOn (fun x => chart p v k (F x)) S := (chart_diff hf (v := v)).continuousOn.comp hF hm
  have cA : ContinuousOn (fun x => argAt β (chart p v k (F x) / (R : ℂ))) S := continuousOn_argAt (cF.div_const _) hβ
  have cE : MapsTo (fun x => chart p v k (F x)) S ((one p k).exterior 1) := fun x hx => chart_ext hf (hm hx)
  have cQ : ContinuousOn (fun x => (outLog p k (chart p v k (F x))).im) S :=
    Complex.continuous_im.comp_continuousOn ((N21_3.extLog_Q_spec hf).1.continuousOn.comp cF cE)
  set Lg : ℂ → ℂ := (one p k).extLog 1 fun x => -x ^ 2 * deriv ((one p k).jCoord 1) x / Real.exp 1 with hLg
  have cL : ContinuousOn (fun x => (Lg (chart p v k (F x))).im) S :=
    Complex.continuous_im.comp_continuousOn ((N21_3.extLog_L_spec hf).1.continuousOn.comp cF cE)
  have c1 : ContinuousOn (fun x => (ℓ1 (F x)).im) S := Complex.continuous_im.comp_continuousOn (hd1.continuousOn.comp hF hFU)
  have c2 : ContinuousOn (fun x => (ℓ2 (F x)).im) S := Complex.continuous_im.comp_continuousOn (hd2.continuousOn.comp hF hFU)
  have aR : ang (R : ℂ) = 0 := by simpa using ang_pos (x := (R : ℝ)) (Nat.cast_pos.2 hR)
  -- the argument of the point of the disc
  have aα : ∀ x ∈ S, ((argAt β (chart p v k (F x) / (R : ℂ)) + (ℓ1 (F x)).im : ℝ) : Real.Angle) = ang (F x) := fun x hx => by
    have hc := chart_ne hf (v := v) (hm hx)
    rw [Real.Angle.coe_add, ang_argAt β (div_ne_zero hc hRc), ← ang_exp, e1 _ (hFU hx), ang_div (hm hx).2 (div_ne_zero hc hRc)]
    abel
  obtain ⟨n, hn⟩ := whole_const hS
    (h := fun x => g x - ((outLog p k (chart p v k (F x))).im - (argAt β (chart p v k (F x) / (R : ℂ)) + (ℓ1 (F x)).im + rot p v k) + 2 * π * N))
    (hg.sub ((cQ.sub ((cA.add c1).add continuousOn_const)).add continuousOn_const)) (fun x hx => by
      have hN : ((2 * π * (N : ℝ) : ℝ) : Real.Angle) = 0 := Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨N, by ring⟩
      rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_sub, Real.Angle.coe_add, aα x hx, hN, hga x hx, ang_Q hf (hm hx)]
      abel) hx₀
  have hn0 : 2 * π * (n : ℝ) = 0 := by
    have := hn x₀ hx₀
    simp only [hF₀, h0] at this
    linarith
  obtain ⟨j, hj⟩ := whole_const hS (h := fun x => (Lg (chart p v k (F x))).im - (π + 2 * g x + rot p v k + (ℓ2 (F x)).im))
    (cL.sub (((continuousOn_const.add (hg.const_mul 2)).add continuousOn_const).add c2)) (fun x hx => by
      rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_add, two_mul, Real.Angle.coe_add, hga x hx,
        hLg, ang_L hf (hm hx) hR (e2 _ (hFU hx))]
      abel) hx₀
  refine ⟨N + j + 1, fun x hx => ?_⟩
  have h1 := hn x hx
  have h2 := hj x hx
  simp only [hn0] at h1
  have key := mean_eq (ps p) (q := (outLog p k (chart p v k (F x))).im) (l := (Lg (chart p v k (F x))).im) (g := g x)
    (α := argAt β (chart p v k (F x) / (R : ℂ)) + (ℓ1 (F x)).im) (c := rot p v k) (m := (ℓ2 (F x)).im) (x := (ℓ1 (F x)).im)
    (N := N) (j := j) (d := p.d) (by linarith) (by linarith)
  have ht : (one p k).chartTerm (ps p) 1 (chart p v k (F x)) =
      (ps p).a * (outLog p k (chart p v k (F x))).im - (ps p).σ * (Lg (chart p v k (F x))).im - π * (ps p).σ := by
    change _ - _ + 0 * _ + 0 * _ - _ = _
    rw [zero_mul, zero_mul, add_zero, add_zero]
    rfl
  have hσ : chi p.q = (ps p).σ := rfl
  rw [ht, hσ]
  push_cast
  linarith [key]

/-- **The field near one point.** `φ'` is the field of the piece `ball c0 r0` of the chart divided by `R`; `θ` is an argument of the point `u₀`, `w₀` the logarithm of its
image which belongs to the second line. -/
theorem exists_local (hf : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1)) {N : ℤ} {φ φ' : DiskField}
    (hH : restrictField punctured φ = pullAdd punctured (chart p v k)
      (fun u => p.d - (one p k).chartTerm (ps p) 1 (chart p v k u) + (rot p v k / (2 * π) - N) * (ps p).r) k.rep)
    (hq : 0 < p.q) {R : ℕ} (hR : 0 < R) {c0 : ℂ} {r0 : ℝ}
    (hU : ball c0 r0 ⊆ D \ {0}) (hbd : ∀ u ∈ ball c0 r0, ‖chart p v k u‖ < R) {ℓ1 ℓ2 : ℂ → ℂ} (hd1 : DifferentiableOn ℂ ℓ1 (ball c0 r0))
    (hd2 : DifferentiableOn ℂ ℓ2 (ball c0 r0)) (e1 : ∀ u ∈ ball c0 r0, Complex.exp (ℓ1 u) = u / (chart p v k u / (R : ℂ)))
    (e2 : ∀ u ∈ ball c0 r0, deriv (fun x => chart p v k x / (R : ℂ)) u = Complex.exp (-(ℓ2 u)))
    (hφ' : restrictField (win (ball c0 r0)) φ = pullAdd (win (ball c0 r0)) (fun x => chart p v k x / (R : ℂ))
      (fun u => chi p.q * (ℓ2 u).im - (ps p).a * (ℓ1 u).im) φ')
    {u₀ : ℂ} (hu₀ : u₀ ∈ ball c0 r0) {θ : ℝ} (hθ : u₀ = (‖u₀‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) {w₀ : ℂ}
    (hw : Complex.exp w₀ = chart p v k u₀) (hw' : w₀.im = (outLog p k (chart p v k u₀)).im - (θ + rot p v k) + 2 * π * N) :
    ∃ (ρ0 : ℝ) (lg : ℂ → ℂ) (j : ℤ) (ψ : DiskField), 0 < ρ0 ∧ ball (chart p v k u₀ / (R : ℂ)) ρ0 ⊆ (fun x => chart p v k x / (R : ℂ)) '' ball c0 r0 ∧
      ball (chart p v k u₀ / (R : ℂ)) ρ0 ⊆ D \ {0} ∧ DifferentiableOn ℂ lg (ball ((R : ℂ) * (chart p v k u₀ / (R : ℂ))) (R * ρ0)) ∧
      (∀ z ∈ ball ((R : ℂ) * (chart p v k u₀ / (R : ℂ))) (R * ρ0), Complex.exp (lg z) = z) ∧ lg (chart p v k u₀) = w₀ ∧
      ∀ (c : ℂ) (ρ : ℝ), ball c ρ ⊆ ball (chart p v k u₀ / (R : ℂ)) ρ0 →
        restrictField (win (ball c ρ)) ψ = pullAdd (win (ball c ρ)) (fun ζ => (R : ℂ) * ζ)
          (fun ζ => -(ps p).A * (lg ((R : ℂ) * ζ)).im + j * (Seed.flow p.q 0 0).r + p.d) k.rep ∧
        pullAdd (win (ball c ρ)) id (fun ζ => (ps p).a * argAt (θ - (ℓ1 u₀).im) ζ) φ' = restrictField (win (ball c ρ)) ψ := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  set U := ball c0 r0 with hUd
  set G : ℂ → ℂ := fun x => chart p v k x / (R : ℂ) with hG
  set x₀ : ℂ := G u₀ with hx₀
  have hUo : IsOpen U := isOpen_ball
  have hGd : DifferentiableOn ℂ G U := ((chart_diff hf (v := v)).mono hU).div_const _
  have hGi : InjOn G U := fun x hx y hy e => chart_inj hf (v := v) (hU hx) (hU hy) ((div_left_inj' hRc).1 e)
  have hGne : ∀ u ∈ U, G u ≠ 0 := fun u hu => div_ne_zero (chart_ne hf (hU hu)) hRc
  have hGD : MapsTo G U D := fun u hu => by
    show G u ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, hG]
    simp only [norm_div, Complex.norm_natCast]
    rw [div_lt_one hR']; exact hbd u hu
  have hGo : IsOpen (G '' U) := SmallGammaGeodesics.CC.isOpen_image_conf hUo hGd hGi
  set F : ℂ → ℂ := Function.invFunOn G U with hF
  have hFG : ∀ u ∈ U, F (G u) = u := fun u hu => hGi.leftInvOn_invFunOn hu
  have hFm : MapsTo F (G '' U) U := fun x hx => Function.invFunOn_mem hx
  have hGF : ∀ x ∈ G '' U, G (F x) = x := fun x hx => Function.invFunOn_eq hx
  have hFd : DifferentiableOn ℂ F (G '' U) := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hx
    exact (SmallGammaGeodesics.CC.hasDerivAt_leftInv hUo hGd hGi hFG ⟨u, hu, rfl⟩).differentiableAt.differentiableWithinAt
  have hFi : InjOn F (G '' U) := fun x hx y hy e => by rw [← hGF x hx, ← hGF y hy, e]
  have hx0 : x₀ ≠ 0 := hGne _ hu₀
  -- the argument of the point of the chart
  set β : ℝ := θ - (ℓ1 u₀).im with hβd
  have hu00 : u₀ ≠ 0 := (hU hu₀).2
  have haβ : x₀ = (‖x₀‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
    have h1 : ((argAt β x₀ - β : ℝ) : Real.Angle) = 0 := by
      have h2 : ang u₀ = (θ : Real.Angle) := by
        rw [hθ, ang_mul (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu00)) (Complex.exp_ne_zero _), ang_pos (norm_pos_iff.2 hu00), zero_add, ang_exp]
        simp
      have h3 : ((ℓ1 u₀).im : Real.Angle) = ang u₀ - ang x₀ := by
        rw [← ang_exp, e1 u₀ hu₀]; exact ang_div hu00 hx0
      rw [hβd, Real.Angle.coe_sub, ang_argAt _ hx0, Real.Angle.coe_sub, ← h2, h3]
      abel
    have h4 := exp_of_ang h1
    have h5 := exp_argAt β x₀
    conv_lhs => rw [← h5]
    congr 1
    rw [show ((argAt β x₀ : ℝ) : ℂ) * Complex.I = ((argAt β x₀ - β : ℝ) : ℂ) * Complex.I + (β : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, h4, one_mul]
  have haβ' : argAt β x₀ = β := argAt_eq hx0 haβ (by norm_num)
  -- the ball
  obtain ⟨ρ1, hρ1, hb1⟩ := Metric.isOpen_iff.1 hGo x₀ ⟨u₀, hu₀, rfl⟩
  obtain ⟨ρ2, hρ2, hb2⟩ := Metric.isOpen_iff.1 (isOpen_ball : IsOpen (ball (0 : ℂ) 1)) x₀ (hGD hu₀)
  set ρ3 : ℝ := min (min ρ1 ρ2) (‖x₀‖ / 2) with hρ3
  have hρ30 : 0 < ρ3 := lt_min (lt_min hρ1 hρ2) (half_pos (norm_pos_iff.2 hx0))
  have s1 : ball x₀ ρ3 ⊆ G '' U := (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hb1
  have s2 : ball x₀ ρ3 ⊆ D := (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hb2
  have s3 : ∀ x ∈ ball x₀ ρ3, 0 < (x * Complex.exp (-(β : ℂ) * Complex.I)).re := fun x hx =>
    half_ball haβ (ball_subset_ball (min_le_right _ _) hx)
  have s4 : ∀ x ∈ ball x₀ ρ3, x ≠ 0 := fun x hx h => by
    have := s3 x hx; rw [h, zero_mul] at this; exact lt_irrefl _ this
  set ρ0 : ℝ := ρ3 / 2 with hρ0
  have hρ00 : 0 < ρ0 := half_pos hρ30
  have hsub : ball x₀ ρ0 ⊆ ball x₀ ρ3 := ball_subset_ball (by linarith)
  have hRx : (R : ℂ) * x₀ = chart p v k u₀ := by rw [hx₀, hG]; field_simp
  have hscale : ∀ z ∈ ball ((R : ℂ) * x₀) (R * ρ0), z / (R : ℂ) ∈ ball x₀ ρ0 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [show z / (R : ℂ) - x₀ = (z - R * x₀) / R by field_simp, norm_div, Complex.norm_natCast, div_lt_iff₀ hR', mul_comm ρ0]; exact hz
  have hscale' : ∀ x ∈ ball x₀ ρ0, (R : ℂ) * x ∈ ball ((R : ℂ) * x₀) (R * ρ0) := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    rw [← mul_sub, norm_mul, Complex.norm_natCast]; exact mul_lt_mul_of_pos_left hx hR'
  -- the branch of the logarithm
  obtain ⟨l, hl, hle⟩ := N79_1DiskCharts.exists_log_of_ball (h := fun z => z) (c := (R : ℂ) * x₀) (mul_pos hR' hρ00) differentiableOn_id
    fun z hz h => s4 _ (hsub (hscale z hz)) (by rw [h, zero_div])
  have hc₀ : (R : ℂ) * x₀ ∈ ball ((R : ℂ) * x₀) (R * ρ0) := mem_ball_self (mul_pos hR' hρ00)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hw.trans hRx.symm).trans (hle _ hc₀).symm)
  set lg : ℂ → ℂ := fun z => l z + n * (2 * π * Complex.I) with hlg
  have hlgd : DifferentiableOn ℂ lg (ball ((R : ℂ) * x₀) (R * ρ0)) := hl.add_const _
  have hlge : ∀ z ∈ ball ((R : ℂ) * x₀) (R * ρ0), Complex.exp (lg z) = z := fun z hz => by
    rw [hlg]; simp only
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; exact hle z hz
  have hlg0 : lg (chart p v k u₀) = w₀ := by rw [← hRx, hn]
  -- the constants
  have hcF : ∀ x ∈ ball x₀ ρ0, chart p v k (F x) = R * x := fun x hx => by
    have h := hGF x (s1 (hsub hx))
    rw [← h, hG]; simp only
    rw [show F (chart p v k (F x) / (R : ℂ)) = F x from congrArg F h]; field_simp
  obtain ⟨j, hj⟩ := exists_turns hf (N := N) hR hU hd1 hd2 e1 e2 (u₀ := u₀) (S := ball x₀ ρ0) (F := F) (convex_ball _ _).isPreconnected
    (hFd.continuousOn.mono (hsub.trans s1)) (fun x hx => hFm (s1 (hsub hx))) (mem_ball_self hρ00) (hFG _ hu₀) (β := β)
    (fun x hx => by
      rw [hcF x hx, mul_div_cancel_left₀ _ hRc]; exact s3 x (hsub hx)) (g := fun x => (lg (R * x)).im)
    (Complex.continuous_im.comp_continuousOn (hlgd.continuousOn.comp (by fun_prop) hscale')) (fun x hx => by
      rw [hcF x hx, ← ang_exp, hlge _ (hscale' x hx)]) (by
      show (lg (R * x₀)).im = _
      rw [hRx, hlg0, hw', show argAt β (chart p v k u₀ / (R : ℂ)) = β from haβ', hβd]; ring)
  -- the field
  have hgc : ContinuousOn (fun x => -((ps p).a * argAt β x)) (ball x₀ ρ3) := ((continuousOn_argAt continuousOn_id s3).const_smul (ps p).a).neg
  obtain ⟨ψ, hψ⟩ := N79_1DiskCharts.exists_rel (G := id) hρ00 (show ρ0 < ρ3 by linarith) s2 differentiableOn_id (injOn_id _) s2 hgc φ'
  refine ⟨ρ0, lg, j, ψ, hρ00, hsub.trans s1, fun x hx => ⟨s2 (hsub hx), s4 x (hsub hx)⟩, hlgd, hlge, hlg0, fun c ρ hcρ => ?_⟩
  set Y := win (ball c ρ) with hY
  have hYp : points Y = ball c ρ := points_ball c ρ
  have hYD : Y ≤ dWin := fun x hx => by
    have : x ∈ points Y := hx
    rw [hYp] at this
    show x ∈ points dWin
    rw [points_dW]; exact s2 (hsub (hcρ this))
  have hcA : ContinuousOn (fun x => (ps p).a * argAt β x) (points Y) := by
    rw [hYp]; exact ((continuousOn_argAt continuousOn_id s3).const_smul (ps p).a).mono (hcρ.trans hsub)
  have hcA' : ContinuousOn (fun x => -((ps p).a * argAt β x)) (points Y) := hcA.neg
  have b1 : pullAdd Y id (fun ζ => (ps p).a * argAt β ζ) φ' = restrictField Y ψ := by
    rw [← pull_restrict hYD differentiableOn_id (injOn_id _) (mapsTo_id _) hcA φ', hψ c ρ hcρ,
      N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hYD hcA' differentiableOn_id (injOn_id _) (mapsTo_id _) hcA,
      ← N21_2.pullAdd_id_restrict hYD]
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun x _ => by simp) ψ
  refine ⟨?_, b1⟩
  rw [← b1]
  have hYG : points Y ⊆ G '' U := by rw [hYp]; exact (hcρ.trans hsub).trans s1
  have hUp : points (win U) = U := points_ball c0 r0
  have mF : MapsTo F (points Y) (points (win U)) := by rw [hUp]; exact fun x hx => hFm (hYG hx)
  have cC : ContinuousOn (fun u => chi p.q * (ℓ2 u).im - (ps p).a * (ℓ1 u).im) U :=
    ((Complex.continuous_im.comp_continuousOn hd2.continuousOn).const_smul (chi p.q)).sub
      ((Complex.continuous_im.comp_continuousOn hd1.continuousOn).const_smul (ps p).a)
  set h : ℂ → ℝ := fun x => -(chi p.q * (ℓ2 (F x)).im - (ps p).a * (ℓ1 (F x)).im) + (ps p).a * argAt β x with hh
  have ch : ContinuousOn h (points Y) := ((cC.comp (hFd.continuousOn.mono hYG) fun x hx => hFm (hYG hx)).neg).add hcA
  have hUD : win U ≤ punctured := fun x hx => by
    have : x ∈ points (win U) := hx
    rw [hUp] at this
    show x ∈ points punctured
    rw [points_punct]; exact hU this
  have hPD : punctured ≤ dWin := fun x hx => by
    have : x ∈ points punctured := hx
    rw [points_punct] at this
    show x ∈ points dWin
    rw [points_dW]; exact this.1
  have c1 : pullAdd Y F h (restrictField (win U) φ) = pullAdd Y id (fun ζ => (ps p).a * argAt β ζ) φ' := by
    rw [hφ', N4_6FieldCompose.pullAdd_comp (by rw [hUp]; exact hGd) (by rw [hUp]; exact hGi) (by rw [hUp, points_dW]; exact hGD) (by rw [hUp]; exact cC)
      (hFd.mono hYG) (hFi.mono hYG) mF ch]
    exact N14_1.pullAdd_congrOn (fun x hx => hGF x (hYG hx)) (fun x _ => by simp only [hh]; ring) φ'
  have cT : ContinuousOn (fun u => p.d - (one p k).chartTerm (ps p) 1 (chart p v k u) + (rot p v k / (2 * π) - N) * (ps p).r) (points punctured) := by
    rw [points_punct]; exact (continuousOn_const.sub (term_cont hf)).add continuousOn_const
  have c2 : restrictField (win U) φ = pullAdd (win U) (chart p v k)
      (fun u => p.d - (one p k).chartTerm (ps p) 1 (chart p v k u) + (rot p v k / (2 * π) - N) * (ps p).r) k.rep := by
    rw [← restrict_twice hPD hUD, hH]
    exact N21_2.restrictField_pullAdd (U := ⊤) hUD (by rw [points_punct]; exact chart_diff hf) (by rw [points_punct]; exact chart_inj hf) (fun _ _ => mem_univ _) cT _
  rw [← c1, c2, N4_6FieldCompose.pullAdd_comp (U := ⊤) (by rw [hUp]; exact (chart_diff hf).mono hU) (by rw [hUp]; exact (chart_inj hf).mono hU) (fun _ _ => mem_univ _)
    (cT.mono hUD) (hFd.mono hYG) (hFi.mono hYG) mF ch]
  refine N14_1.pullAdd_congrOn (fun x hx => ?_) (fun x hx => ?_) k.rep
  · rw [hYp] at hx; exact hcF x (hcρ hx)
  · rw [hYp] at hx
    have h1 := hj x (hcρ hx)
    have h2 : chart p v k (F x) / (R : ℂ) = x := hGF x (s1 (hsub (hcρ hx)))
    rw [h2] at h1
    simp only [hh]
    rw [flow_r hq, ← h1]; ring

end IGBlueprint.Lib.N79_1For
