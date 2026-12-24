import IGBlueprint.Lib.N72_8FinDryCst
import IGBlueprint.Lib.N72_8FinDryAsm

/-!
# Node 72.8, `DiskRay`: `FieldFit`

`fit_one`: the field of a sheet on a disc of the plane is `dfl` in the inverse chart; the constant is known up to `lat p m n`. `fieldFit`: for almost every field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Dry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (sheetWin sheetAt sheetAt_over)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N72_4Fin

/-- The argument of the derivative of a branch of the logarithm on a disc. -/
theorem arg_log {L : ℂ → ℂ} {w c : ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableAt ℂ L w) (he : (fun w => Complex.exp (L w)) =ᶠ[𝓝 w] fun w => c + r * (w - 2 * Complex.I)) :
    ArgOf (-(L w).im) (deriv L w) := by
  have h1 : HasDerivAt (fun w => Complex.exp (L w)) (Complex.exp (L w) * deriv L w) w := hd.hasDerivAt.cexp
  have h2 : HasDerivAt (fun w : ℂ => c + r * (w - 2 * Complex.I)) (r : ℂ) w := by
    simpa using (((hasDerivAt_id w).sub_const (2 * Complex.I)).const_mul (r : ℂ)).const_add c
  have h3 : Complex.exp (L w) * deriv L w = r := h1.unique (h2.congr_of_eventuallyEq he)
  have h4 : deriv L w = ((r * Real.exp (-(L w).re) : ℝ) : ℂ) * cis (-(L w).im) := by
    have h5 : Complex.exp (L w) ≠ 0 := Complex.exp_ne_zero _
    refine mul_left_cancel₀ h5 (h3.trans ?_)
    unfold cis
    push_cast
    rw [mul_comm (Complex.exp (L w)), mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    rw [show -((L w).re : ℂ) + (-((L w).im : ℂ) * Complex.I + L w) = 0 by
      conv_lhs => rw [← Complex.re_add_im (L w)]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      push_cast; ring, Complex.exp_zero, mul_one]
  have h6 : 0 < r * Real.exp (-(L w).re) := mul_pos hr (Real.exp_pos _)
  have h7 : ‖cis (-(L w).im)‖ = 1 := N34_5FinDsk.norm_cis _
  refine ⟨?_, ?_⟩
  · intro h0; rw [h0, mul_zero] at h3; exact hr.ne (by exact_mod_cast h3)
  · conv_lhs => rw [h4]
    rw [h4, norm_mul, h7, mul_one, Complex.norm_real, Real.norm_of_nonneg h6.le]

/-- **One field, one chart.** -/
theorem fit_one {p : ConeProfile} (hp : Fit p) {x : WPField (srcP p).r} {u : DiskPair} {t : ℝ} (a : AtTurn p x u t) (he : (ry p x).generated)
    (hx : inversionPair (xs p) (reduceField (xs p).r x.rep).rep (Classical.epsilon (inversionPair (xs p) (reduceField (xs p).r x.rep).rep)))
    (s : Side) {j : Dsc} (hj : j.ok) {z₀ : ℂ} {r : ℝ} (hr2 : r < 1/2) (hB : ball z₀ r ⊆ H) {F : ℂ → ℂ} {A : ℂ → ℝ} (d : DifferentiableOn ℂ F uB) (i : InjOn F uB)
    (m : MapsTo F uB (ball z₀ r)) (l : Lift uB F A) (hpl : ∀ w ∈ uB, pl p x u t (F w) = j.to w) :
    ∃ m n : ℤ, sfl p j x = coordField (win uB) F A (chi (dual p.K)) (shift (dfl p (u.1.W 0) u.2 s (win (ball z₀ r))) (lat p m n - chi (dual p.K) * (s.θ + π))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := src_facts hp
  have hK := hK0 hp
  have hfl := a.fld
  unfold xs at hx hfl
  set q := (srcP p).exteriorSeed p.K with hq
  have hr : 0 < q.r := N21_2.seed_r_pos (N46_3Fin.ext_good h4)
  have hrr : q.r = p.r := (N46_3Fin.ext_r h4).trans h5
  have hσ : q.σ = -chi (dual p.K) := by
    show chi q.q = _; rw [h1, chi_neg hK]; ring
  have hσp : (srcP p).σ = chi (dual p.K) := rfl
  have hqA : q.a - q.σ = p.r / fullTurn := by
    show 2 * q.σ + (q.r / fullTurn - q.σ) - q.σ = _; rw [hrr]; ring
  have hpA : chi (srcP p).q + (srcP p).A = p.r / fullTurn := by
    show chi (srcP p).q + ((srcP p).r / fullTurn - chi (srcP p).q) = _; rw [h5]; ring
  have hpb : (srcP p).b = -p.b := by
    show -(p.b / Real.sqrt p.K) * Real.sqrt p.K = -p.b
    have := (Real.sqrt_pos.2 hK).ne'
    field_simp
  have hst : chi (dual p.K) + p.circular.strength p.K = p.r / fullTurn := by
    have e3 : p.circular.strength p.K = -chi (dual p.K) + (2 + p.c) / (2 * Real.sqrt p.K) := by
      unfold CircleWord.strength; rw [circular_total, chi_neg hK]; ring
    have hl : lam p.K = π / Real.sqrt p.K := rfl
    have hs := (Real.sqrt_pos.2 hK).ne'
    rw [e3, ← h5, show (srcP p).r = (p.c + 2) * lam p.K from N55_1Fin.par_r hp.1.1, hl]
    unfold fullTurn; field_simp; ring
  set e := ry p x with hed
  set θ := u.1.W 0 with hθ
  set χ := chi (dual p.K) with hχ
  set f : PlaneField := x.rep with hf
  set lg := (sheetAt j.1.1 j.1.2).log with hlg
  obtain ⟨o1, o2⟩ := sheetAt_over j.1.1 j.1.2
  have o3 : ∀ y ∈ points (sheetWin j.1.1), Complex.exp (lg y) = y := fun y hy => (o2 y hy).trans (sub_zero y)
  have hu : points (win uB) = uB := Rid.ball_pts _ _
  have hVp : points (win (ball z₀ r)) = ball z₀ r := Rid.ball_pts _ _
  have hO : IsOpen (F '' uB) := SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball d i
  set V := win (F '' uB) with hV
  have hVq : points V = F '' uB := hO.interior_eq
  have sB : F '' uB ⊆ ball z₀ r := by rintro _ ⟨w, hw, rfl⟩; exact m hw
  have hVH : points V ⊆ H := by rw [hVq]; exact sB.trans hB
  have hle : V ≤ win (ball z₀ r) := by show points V ⊆ points (win (ball z₀ r)); rw [hVq, hVp]; exact sB
  have hci : InjOn (crc θ) (points V) := by rw [hVq]; exact (Slr.crc_inj_any _ hr2).mono sB
  have hcB : InjOn (crc θ) (points (win (ball z₀ r))) := by rw [hVp]; exact Slr.crc_inj_any _ hr2
  have hVc : IsPreconnected (points V) := by rw [hVq]; exact (convex_ball _ _).isPreconnected.image _ d.continuousOn
  have hto : ∀ w ∈ uB, j.to w ∈ points (sheetWin j.1.1) := fun w hw => hj.2 (ball_subset_closedBall (to_mem hj hw))
  -- the logarithm
  set P : ℂ → ℂ := fun z => (xc e t θ z)⁻¹ with hP
  have hPl : ∀ w ∈ uB, P (F w) = j.to w := hpl
  have hPs : MapsTo P (points V) (points (sheetWin j.1.1)) := fun z hz => by
    rw [hVq] at hz; obtain ⟨w, hw, rfl⟩ := hz; rw [hPl w hw]; exact hto w hw
  have hPd : DifferentiableOn ℂ P (points V) := (xc_diff he hVH).inv fun z hz => xc_ne he hVH hz
  set Φ : ℂ → ℂ := fun z => lg (P z) with hΦ
  have hΦd : DifferentiableOn ℂ Φ (points V) := o1.comp hPd hPs
  have hΦe : ∀ z ∈ points V, Complex.exp (Φ z) = (xc e t θ z)⁻¹ := fun z hz => o3 _ (hPs hz)
  obtain ⟨α, a1, N1, n, a2⟩ := field_read' (q := q) (θ := θ) he hVH hci hr hx hfl hVc hΦd hΦe
  have a3 := a2 (χ * (s.θ + π) - χ * (π/2 + θ) - p.circular.strength p.K * θ)
  set cs : ℝ := N1 * q.r + (χ * (s.θ + π) - χ * (π/2 + θ) - p.circular.strength p.K * θ + (q.a * (θ + 2 * π * n) - q.σ * (π / 2 + θ) - π * q.σ) - q.σ * π) with hcs
  have a4 : dfl p θ u.2 s V = shift (pullAdd V (fun z => Complex.exp (Φ z)) (fun z => q.σ * α z - (q.a - q.σ) * (Φ z).im - q.b * (Φ z).re) f) cs := by
    refine Eq.trans (N21_2Fin.pullAdd_congr_window _ (fun _ _ => rfl) fun z _ => ?_) a3
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, Complex.mul_re, Complex.mul_im]
    rw [hqA, h3, ← hst]; ring
  have a5 : restrictField V (dfl p θ u.2 s (win (ball z₀ r))) = dfl p θ u.2 s V :=
    N21_2.restrictField_pullAdd hle (crc_diff θ).differentiableOn hcB (crc_maps (by rw [hVp]; exact hB)) (aff_cont p θ s).continuousOn _
  -- the two lifts on the disc
  set L : ℂ → ℂ := fun w => lg (j.to w) with hL
  have dto : Differentiable ℂ j.to := by unfold Dsc.to; fun_prop
  have hLd : DifferentiableOn ℂ L uB := o1.comp dto.differentiableOn hto
  have hLe : ∀ w ∈ uB, Complex.exp (L w) = j.to w := fun w hw => o3 _ (hto w hw)
  have hLΦ : ∀ w ∈ uB, Φ (F w) = L w := fun w hw => by show lg (P (F w)) = _; rw [hPl w hw]
  have hFm : MapsTo F uB (points V) := fun w hw => by rw [hVq]; exact ⟨w, hw, rfl⟩
  have b1 : ∀ w ∈ uB, ArgOf (α (F w) + A w) (deriv L w) := fun w hw => by
    have k1 : HasDerivAt F (deriv F w) w := (d.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have k2 : HasDerivAt Φ (deriv Φ (F w)) (F w) := (hΦd.differentiableAt (V.isOpen.mem_nhds (hFm hw))).hasDerivAt
    have k3 : HasDerivAt L (deriv Φ (F w) * deriv F w) w := (k2.comp w k1).congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun v hv => (hLΦ v hv).symm)
    rw [k3.deriv]
    exact arg_mul (a1.2 _ (hFm hw)) (l.2 w hw)
  have b2 : ∀ w ∈ uB, ArgOf (-(L w).im) (deriv L w) := fun w hw =>
    arg_log hj.1 (hLd.differentiableAt (isOpen_ball.mem_nhds hw)) (eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun v hv => hLe v hv)
  have c1 : ContinuousOn (fun w => α (F w) + A w) uB := (a1.1.comp d.continuousOn hFm).add l.1
  have c2 : ContinuousOn (fun w => -(L w).im) uB := (Complex.continuous_im.comp_continuousOn hLd.continuousOn).neg
  have hc0 : (2 * Complex.I : ℂ) ∈ uB := mem_ball_self one_pos
  obtain ⟨N, hN⟩ := N4_1Gap.argOf_turns (b1 _ hc0) (b2 _ hc0)
  have b3 : ∀ w ∈ uB, α (F w) + A w = -(L w).im + N * (2 * π) := fun w hw => by
    have h4 := N4_1Gap.lifts_sub_const (convex_ball _ _).isPreconnected c1 c2 (fun z hz => ⟨b1 z hz, b2 z hz⟩) hw hc0
    rw [hN] at h4; linarith
  have hins : ContinuousOn ((sheetAt j.1.1 j.1.2).insertion (srcP p)) (points (sheetWin j.1.1)) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn o1.continuousOn)).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn o1.continuousOn))
  have ti : InjOn j.to (points (win uB)) := fun v _ w _ h => by rw [← back_to hj v, ← back_to hj w, h]
  have tm : MapsTo j.to (points (win uB)) (points (sheetWin j.1.1)) := by rw [hu]; exact hto
  have gc : ContinuousOn (fun w => -χ * 0 + (sheetAt j.1.1 j.1.2).insertion (srcP p) (j.to w)) (points (win uB)) := continuousOn_const.add (hins.comp dto.continuous.continuousOn tm)
  have e1 : sfl p j x = pullAdd (win uB) j.to (fun w => -χ * 0 + (sheetAt j.1.1 j.1.2).insertion (srcP p) (j.to w)) f :=
    pull_reg le_top dto.differentiableOn ti tm continuousOn_const hins f
  have d' : DifferentiableOn ℂ F (points (win uB)) := by rw [hu]; exact d
  have i' : InjOn F (points (win uB)) := by rw [hu]; exact i
  have m' : MapsTo F (points (win uB)) (points V) := by rw [hu]; exact hFm
  have lc : ContinuousOn (fun w => -χ * A w) (points (win uB)) := by rw [hu]; exact continuousOn_const.mul l.1
  have Ed : DifferentiableOn ℂ (fun z => Complex.exp (Φ z)) (points V) := hΦd.cexp
  have Ei : InjOn (fun z => Complex.exp (Φ z)) (points V) := fun z hz z' hz' h => by
    rw [hVq] at hz hz'
    obtain ⟨w, hw, rfl⟩ := hz; obtain ⟨w', hw', rfl⟩ := hz'
    have h' : Complex.exp (Φ (F w)) = Complex.exp (Φ (F w')) := h
    rw [hLΦ w hw, hLΦ w' hw', hLe w hw, hLe w' hw'] at h'
    rw [← back_to hj w, ← back_to hj w', h']
  have Ec : ContinuousOn (fun z => q.σ * α z - (q.a - q.σ) * (Φ z).im - q.b * (Φ z).re) (points V) :=
    ((continuousOn_const.mul a1.1).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hΦd.continuousOn))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hΦd.continuousOn))
  have hsum : cs + (lat p (N1 + n) (N + n - 1) - χ * (s.θ + π)) = N * (2 * π) * χ := by
    have t1 : q.a = p.r / fullTurn - χ := by linarith [hqA, hσ]
    have t2 : p.circular.strength p.K = p.r / fullTurn - χ := by linarith [hst]
    have t3 : p.r / fullTurn * (2 * π) = p.r := by unfold fullTurn; field_simp
    have t5 : lat p (N1 + n) (N + n - 1) = -((N1 + n : ℤ) : ℝ) * p.r + ((N + n - 1 : ℤ) : ℝ) * (2 * π * χ) := rfl
    rw [hcs, hrr, t1, t2, hσ, t5]
    push_cast
    linear_combination (n : ℝ) * t3
  refine ⟨N1 + n, N + n - 1, ?_⟩
  rw [e1]
  symm
  unfold coordField
  have r1 : shift (dfl p θ u.2 s V) (lat p (N1 + n) (N + n - 1) - χ * (s.θ + π)) =
      restrictField V (shift (dfl p θ u.2 s (win (ball z₀ r))) (lat p (N1 + n) (N + n - 1) - χ * (s.θ + π))) := by rw [N29_12Fin.restrict_shift hle, a5]
  rw [← N25_6Fin.pullAdd_restr d' i' m' hle lc, ← r1, a4, N21_2Fin.shift_shift, N21_2.pullAdd_shift_window d' i' m' lc, N4_6FieldCompose.pullAdd_comp Ed Ei (fun _ _ => mem_univ _) Ec d' i' m' lc]
  have r2 := N21_2Fin.pullAdd_shift (U := ⊤) dto.differentiableOn ti (fun _ _ => mem_univ _) gc 0 (N * (2 * π) * χ)
    (g' := fun w => (-χ * 0 + (sheetAt j.1.1 j.1.2).insertion (srcP p) (j.to w)) - N * (2 * π) * χ) (fun _ _ => rfl) f
  rw [N25_2Pin.shift_zero] at r2
  have r3 : pullAdd (win uB) ((fun z => Complex.exp (Φ z)) ∘ F) (fun w => (q.σ * α (F w) - (q.a - q.σ) * (Φ (F w)).im - q.b * (Φ (F w)).re) + -χ * A w) f =
      pullAdd (win uB) j.to (fun w => (-χ * 0 + (sheetAt j.1.1 j.1.2).insertion (srcP p) (j.to w)) - N * (2 * π) * χ) f := by
    refine N21_2Fin.pullAdd_congr_window _ (fun w hw => ?_) fun w hw => ?_
    · rw [hu] at hw
      show Complex.exp (Φ (F w)) = _
      rw [hLΦ w hw, hLe w hw]
    · rw [hu] at hw
      have r4 : (sheetAt j.1.1 j.1.2).insertion (srcP p) (j.to w) = -(srcP p).A * (L w).im - (srcP p).b * (L w).re := rfl
      have r5 : (srcP p).A = p.r / fullTurn - χ := by linarith [hpA, show chi (srcP p).q = χ from rfl]
      rw [r4, hLΦ w hw, hqA, h3, hσ, r5, hpb]
      linear_combination (-χ) * b3 w hw
  refine (congrArg (fun G => shift G _) (r3.trans r2)).trans ?_
  rw [N21_2Fin.shift_shift]
  have r6 : 0 - N * (2 * π) * χ + (cs + (lat p (N1 + n) (N + n - 1) - χ * (s.θ + π))) = 0 := by rw [hsum]; ring
  rw [r6]; exact N21_2Fin.shift_zero _

/-- **`FieldFit`.** `StripLaw` gives that the ray of the plane is a function of its field. -/
theorem fieldFit (hS : StripLaw) : FieldFit := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := src_facts hp
  have hin := inw_of hS h4
  have hq := N46_3Fin.ext_good h4
  obtain ⟨-, -, -, -, -, -, -, hX, -, -⟩ := hin
  have hpr := N42_4Fin.prob_wp h4
  have hr0 : 0 < (srcP p).r := N21_2.seed_r_pos h4.2.2.1
  have hrq : 0 < ((srcP p).exteriorSeed p.K).r := N21_2.seed_r_pos hq
  obtain ⟨hcpl, -, -, -⟩ := N24_1Fin.isEntrance_entrance hq hq.1
  have hf1 : (entrance ((srcP p).exteriorSeed p.K)).map Prod.fst = ((srcP p).exteriorSeed p.K).rayLaw := hcpl.1
  have hf2 : (entrance ((srcP p).exteriorSeed p.K)).map Prod.snd = wpField ((srcP p).exteriorSeed p.K).r := hcpl.2
  have hG : ∀ᵐ x ∂entrance ((srcP p).exteriorSeed p.K), x.1 ∈ N22_1Fin.Good ∧ x.1.generated := by
    have := (N22_1Fin.ae_rayLaw_starts hq).mono fun e he => (⟨he.1.1, he.2.1⟩ : e ∈ N22_1Fin.Good ∧ e.generated)
    rw [← hf1] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have hG' := hG
  rw [← hX.2] at hG'
  have hG'' := ae_of_ae_map hX.1 hG'
  have hsnd : HasLawOn (wpField (srcP p).r) (fun x => invertedField ((srcP p).exteriorSeed p.K) (reduceField ((srcP p).exteriorSeed p.K).r x.rep))
      (wpField ((srcP p).exteriorSeed p.K).r) := by
    refine ⟨measurable_snd.comp_aemeasurable hX.1, ?_⟩
    rw [← hf2, ← hX.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hX.1]; rfl
  have hI := N48_4Fin.ae_pair _ hrq hsnd
  filter_upwards [hG'', hI] with x k3 k4 u t a s j hj z₀ r _ hr2 hB F A d i m l hpl
  exact fit_one hp a k3.2 k4 s hj hr2 hB d i m l hpl

end IGBlueprint.Lib.N72_8Fin.Dry
