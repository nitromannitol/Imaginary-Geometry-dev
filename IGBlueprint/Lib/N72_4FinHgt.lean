import IGBlueprint.Lib.N72_4FinFld
import IGBlueprint.Lib.N72_4FinGeo
import IGBlueprint.Lib.N72_5FinFld
import IGBlueprint.Lib.N46_1NoiEvt
import IGBlueprint.Lib.N53_3FinRdA
import IGBlueprint.Lib.N24_1FinGau
import IGBlueprint.Lib.N53_3FinRlH

/-!
# Node 72.4: the heights of the field of the collision disk

`dfl_height`: for almost every pair, on each interval between two integers the field in turns has a constant boundary value, `hgt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec hK0)
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts)
open IGBlueprint.Lib.N46_1Noise (inAtlas)

/-- **The zero boundary part has the boundary value zero in both charts.** -/
theorem zero_ae {J : Measure DiskPair} {a : CircleWord} {q C : ℝ} (hJ : J.map Prod.snd = gffLaw dWin (a.harmonic q C)) :
    ∀ᵐ x ∂J, ∀ i, boundaryValue (inAtlas i (x.2 - regular dWin (a.harmonic q C))) univ 0 := by
  obtain ⟨E, hEm, hEa, hE⟩ := N28_3.exists_boundary_good_set
  have hm := N24_1Fin.harm_locInt a q C
  have := N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible hm
  have h1 := N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible hm
  have h2 : ∀ᵐ T ∂gffLaw dWin (a.harmonic q C), ∀ i : Fin 2,
      boundaryValue (inAtlas i (T - regular dWin (a.harmonic q C))) univ 0 := ae_all_iff.2 fun i => by
    filter_upwards [hEa (SupercriticalConformalCovariance.ZBConformal.isZeroBoundaryGFF_distPullback (N28_3.boundaryAtlas_conformal i) h1)] with T hT
    rw [N46_1Noise.inAtlas_eq]
    exact N46_1Noise.bv_good (hE _ hT)
  rw [← hJ] at h2
  exact ae_of_ae_map measurable_snd.aemeasurable h2

theorem crc_eq {w : ℝ} {z z' : ℂ} (h : crc w z = crc w z') : ∃ n : ℤ, z = z' + n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h2 : (2 * π * Complex.I) * z = (2 * π * Complex.I) * (z' + n) := by
    have : (fullTurn : ℂ) = 2 * π := by unfold fullTurn; push_cast; ring
    rw [this] at hn; linear_combination hn
  exact mul_left_cancel₀ h1 h2

theorem crc_inj_ball (w x : ℝ) : InjOn (crc w) (ball (x : ℂ) (1/2)) := fun z hz z' hz' e => by
  obtain ⟨n, hn⟩ := crc_eq e
  have h1 : ‖(n : ℂ)‖ < 1 := by
    rw [show (n : ℂ) = (z - x) - (z' - x) by rw [hn]; ring]
    rw [mem_ball, dist_eq_norm] at hz hz'
    exact (norm_sub_le _ _).trans_lt (by linarith)
  rw [Complex.norm_intCast] at h1
  have h2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hn, h2]; simp

theorem crc_H {w : ℝ} {z : ℂ} (hz : 0 < z.im) : crc w z ∈ D := by
  refine mem_ball_zero_iff.2 ?_
  rw [crc_norm, Real.exp_lt_one_iff]
  have : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
  nlinarith

theorem crc_real {w : ℝ} {z : ℂ} (hz : z.im = 0) : ‖crc w z‖ = 1 := by rw [crc_norm, hz]; simp

/-- **The zero boundary part in turns.** -/
theorem zero_crc {g : DiskField} (hg : ∀ i, boundaryValue (inAtlas i g) univ 0) (w x : ℝ) : RdAt g (crc w) (fun _ => 0) x 0 := by
  obtain ⟨i, hP⟩ : ∃ i, crc w x ≠ (N28_3.boundaryAtlas i).poleImage := by
    by_contra hc
    push Not at hc
    have h1 := (hc 0).symm.trans (hc 1)
    rw [N28_3.boundaryAtlas_pole_zero, N28_3.boundaryAtlas_pole_one] at h1
    norm_num at h1
  have hd := crc_diff w
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff_ball.1 ((hd.continuous.continuousAt.eventually_ne hP).and
    (ball_mem_nhds (x : ℂ) (show (0:ℝ) < 1/2 by norm_num)))
  set B : ℂ → ℂ := fun z => (N28_3.boundaryAtlas i).inv (crc w z) with hB
  obtain ⟨p, r', hxp, hsub, hbv⟩ := N46_1Noise.bv_through (B := B) hs
    (fun z hz => ((N46_1Noise.atlas_inv_diff (hsb z hz).1).comp z hd.differentiableAt).differentiableWithinAt)
    (fun z hz z' hz' e => crc_inj_ball w x (hsb z hz).2 (hsb z' hz').2 (N46_1Noise.atlas_inv_inj (hsb z hz).1 (hsb z' hz').1 e))
    (fun z hz h0 => N46_1Noise.atlas_inv_real (crc_real h0) (hsb z hz).1)
    (fun z hz h0 => (N46_1Noise.atlas_f_inv (crc_H h0)).1) (hg i)
  set U := win (ball (p : ℂ) r' ∩ H)
  have hU : points U = ball (p : ℂ) r' ∩ H := N59_2Fin.points_half p r'
  have hUs : ∀ z ∈ points U, crc w z ≠ (N28_3.boundaryAtlas i).poleImage ∧ z ∈ ball (x : ℂ) (1/2) ∧ 0 < z.im := fun z hz => by
    rw [hU] at hz; exact ⟨(hsb z (hsub hz.1)).1, (hsb z (hsub hz.1)).2, hz.2⟩
  have hBH : MapsTo B (points U) (points hWin) := fun z hz => (N46_1Noise.atlas_f_inv (crc_H (hUs z hz).2.2)).1
  have hBd : DifferentiableOn ℂ B (points U) := fun z hz =>
    ((N46_1Noise.atlas_inv_diff (hUs z hz).1).comp z hd.differentiableAt).differentiableWithinAt
  have hBi : InjOn B (points U) := fun z hz z' hz' e =>
    crc_inj_ball w x (hUs z hz).2.1 (hUs z' hz').2.1 (N46_1Noise.atlas_inv_inj (hUs z hz).1 (hUs z' hz').1 e)
  have hfc := N28_3.boundaryAtlas_conformal i
  have key : pullAdd U B (fun _ => 0) (inAtlas i g) = pullAdd U (crc w) (fun _ => 0) g := by
    unfold inAtlas
    rw [N4_6FieldCompose.pullAdd_comp hfc.1 hfc.2.injOn hfc.2.mapsTo continuousOn_const hBd hBi hBH continuousOn_const]
    exact N14_1.pullAdd_congrOn (fun z hz => (N46_1Noise.atlas_f_inv (crc_H (hUs z hz).2.2)).2) (fun z _ => add_zero (0 : ℝ)) g
  rw [key] at hbv
  -- a half disc at `x`
  obtain ⟨ε₀, hε₀, hεs₀⟩ := Metric.isOpen_iff.1 (isOpen_ball (x := (p : ℂ)) (ε := r')) (x : ℂ) (by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h1 := hxp.1; have h2 := hxp.2
    exact ⟨by linarith, by linarith⟩)
  set ε := min ε₀ (x - p) with hεd
  have hε : 0 < ε := lt_min hε₀ (sub_pos.2 hxp.1)
  have hεs : ball (x : ℂ) ε ⊆ ball (p : ℂ) r' := (ball_subset_ball (min_le_left _ _)).trans hεs₀
  have hεp : ε ≤ x - p := min_le_right _ _
  have hle : HB x ε ≤ U := fun z hz => by
    have h1 : z ∈ points (HB x ε) := hz
    show z ∈ points U
    rw [HB_pts] at h1; rw [hU]; exact ⟨hεs h1.1, h1.2⟩
  have hle' : points (HB x ε) ⊆ points U := hle
  have hU2 : MapsTo (crc w) (points U) (points dWin) := fun z hz => by rw [N46_1Noise.dpts]; exact crc_H (hUs z hz).2.2
  have hU3 : InjOn (crc w) (points U) := fun z hz z' hz' e => crc_inj_ball w x (hUs z hz).2.1 (hUs z' hz').2.1 e
  refine ⟨ε, hε, hd.differentiableOn, ?_, ?_, continuousOn_const, ?_⟩
  · rw [← HB_pts]; exact hU3.mono hle'
  · rw [← HB_pts]; exact hU2.mono_left hle'
  · rw [← N53_3Fin.Rd.restr (T := g) hle hd.differentiableOn hU3 hU2 continuousOn_const]
    refine N62_8Fin.bv_restrict hle (HB_pts x ε) hbv (fun y hy => ?_) fun y hy => hy
    have h1 : (y : ℂ) ∈ ball (p : ℂ) r' := hεs (by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    exact ⟨by linarith [hy.1], by linarith [h1.2]⟩

/-- A summand which is constant on the real line. -/
theorem rd_add {U : Window} {T : Fld U} {f : ℂ → ℂ} {g γ : ℂ → ℝ} {x b c R : ℝ} (h : RdAt T f g x b) (hR : 0 < R)
    (hγ : ContinuousOn γ (ball (x : ℂ) R ∩ {z | 0 ≤ z.im})) (hc : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) R → γ t = c) :
    RdAt T f (fun z => g z + γ z) x (b + c) := by
  have := h.germ (κ := fun z => z) hR ⟨differentiableOn_id, fun t _ => Complex.ofReal_im t⟩ (fun z hz => hz.2) (fun z _ h => h)
    (by simp) rfl hγ hc
  exact this

theorem rd_neg {U : Window} {T : Fld U} {f : ℂ → ℂ} {x b : ℝ} (h : RdAt T f (fun _ => 0) x b) : RdAt (-T) f (fun _ => 0) x (-b) := by
  obtain ⟨ε, hε, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ε, hε, h1, h2, h3, h4, ?_⟩
  rw [N34_5FinDsk.pull_neg (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts]) continuousOn_const, neg_zero]
  exact N53_3Fin.Fk.bv_neg (by rwa [neg_neg])

/-- A regular summand goes to the added term. -/
theorem pa_mean {U V : Window} {f : ℂ → ℂ} {b m : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) (hmc : ContinuousOn m (points U)) (T : Fld U) :
    pullAdd V f (fun z => b z - m (f z)) (-(T - regular U m)) = pullAdd V f b (-T) := by
  have hc : ContinuousOn (fun z => m (f z)) (points V) := hmc.comp hd.continuousOn hm
  obtain ⟨P, hPs, hP, hPi, hPv⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  obtain ⟨Q, hQs, hQ, -, hQv⟩ := N4_6FieldCompose.pullAdd_rule (b := fun z => b z - m (f z)) hd hi hm (hb.sub hc)
  refine N25_2.fld_ext fun φ => ?_
  have e : Q φ = P φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have h0 : ‖deriv f z‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz))
      exact mul_right_cancel₀ h0 ((hQv φ z hz).trans (hPv φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hPs φ h), image_eq_zero_of_notMem_tsupport fun h => hy (hQs φ h)]
  rw [hP, hQ, e]
  have h1 : (-(T - regular U m)) (P φ) = -(T (P φ)) + regular U m (P φ) := by
    show -(T (P φ) - regular U m (P φ)) = _; ring
  rw [h1, N25_2.regular_apply (hmc.locallyIntegrableOn U.isOpen.measurableSet), hPi m φ]
  have h2 : ∫ z, (b z - m (f z)) * φ z = (∫ z, b z * φ z) - ∫ z, m (f z) * φ z := by
    rw [← integral_sub (N4_6FieldCompose.integrable_mul_test hb φ) (N4_6FieldCompose.integrable_mul_test hc φ)]
    simp only [sub_mul]
  rw [h2]
  show _ = -(T (P φ)) + _
  ring

theorem chi_neg {K : ℝ} (hK : 0 < K) : chi (dual K) = -chi K := by
  have h := N17_1Fin.chi_crit hK
  have h2 := N17_1Fin.lam_pos hK
  have hs := Real.sqrt_pos.2 hK
  have h3 := Real.mul_self_sqrt hK.le
  unfold crit InteractingSLE.sleLambda at h
  show QuantumZipper.chiC (dual K) = -QuantumZipper.chiC K
  have h4 : QuantumZipper.chiC (dual K) = (K / 2 - 2) / Real.sqrt K := by
    refine mul_left_cancel₀ Real.pi_pos.ne' (h.trans ?_); ring
  rw [h4]
  unfold QuantumZipper.chiC
  field_simp
  nlinarith

/-- The argument at the circle. -/
theorem arg_turn {x : ℝ} {j : ℤ} (hx : x ∈ Ioo ((j : ℝ) - 1) j) : (1 - Complex.exp (Complex.I * (fullTurn * x))).arg = π * (x - j + 1) - π / 2 := by
  set t : ℝ := π * (x - j + 1) with ht
  have h1 : 0 < t := mul_pos Real.pi_pos (by linarith [hx.1])
  have h2 : t < π := by rw [ht]; nlinarith [Real.pi_pos, hx.2]
  have h3 : Complex.exp (Complex.I * (fullTurn * x)) = Complex.exp ((2 * t : ℝ) * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j - 1, ?_⟩
    rw [ht]; unfold fullTurn; push_cast; ring
  have h4 : 1 - Complex.exp (Complex.I * (fullTurn * x)) = ((2 * Real.sin t : ℝ) : ℂ) * Complex.exp ((t - π / 2 : ℝ) * Complex.I) := by
    rw [h3, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_two_mul, Real.sin_two_mul]
    have h5 : ((Real.sin t : ℝ) : ℂ) ^ 2 + ((Real.cos t : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq t
    push_cast
    push_cast at h5
    linear_combination (-2 : ℂ) * h5
  rw [h4, Complex.arg_real_mul _ (by have := Real.sin_pos_of_pos_of_lt_pi h1 h2; positivity), Complex.arg_exp_mul_I]
  exact toIocMod_eq_self Real.two_pi_pos |>.2 ⟨by linarith [Real.pi_pos], by linarith⟩

/-- The summand of the field in turns. -/
def aff (p : ConeProfile) (w : ℝ) (s : Side) (z : ℂ) : ℝ := chi (dual p.K) * (s.θ + π) - chi (dual p.K) * (π/2 + ((w : ℂ) + fullTurn * z).re) -
      p.circular.strength p.K * ((w : ℂ) + fullTurn * z).re - p.b * ((w : ℂ) + fullTurn * z).im

theorem aff_cont (p : ConeProfile) (w : ℝ) (s : Side) : Continuous (aff p w s) := by unfold aff; fun_prop

/-- **The boundary values.** -/
def hgt (p : ConeProfile) (s : Side) (j : ℤ) : ℝ := chi (dual p.K) * (s.θ + π / 2) - 3 / 4 * period (dual p.K) + lam p.K - j * p.r

theorem harm_one (q C w c : ℝ) (z : ℂ) : (CircleWord.one w w c).harmonic q C z =
    C - (w + c * w / 2) / Real.sqrt q - (2 + c) / Real.sqrt q * (1 - z * cis (-w)).arg := by
  unfold CircleWord.harmonic
  have h1 : (∑ i, (CircleWord.one w w c).ρ i * (CircleWord.one w w c).v i) = c * w :=
    Fin.sum_univ_one (fun i : Fin 1 => (CircleWord.one w w c).ρ i * (CircleWord.one w w c).v i)
  have h2 : (∑ i, (CircleWord.one w w c).ρ i / Real.sqrt q * (1 - z * cis (-(CircleWord.one w w c).v i)).arg) =
      c / Real.sqrt q * (1 - z * cis (-w)).arg :=
    Fin.sum_univ_one (fun i : Fin 1 => (CircleWord.one w w c).ρ i / Real.sqrt q * (1 - z * cis (-(CircleWord.one w w c).v i)).arg)
  rw [h1, h2]
  show C - (w + c * w / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg - _ = _
  ring

theorem crc_cis (w : ℝ) (z : ℂ) : crc w z * cis (-w) = Complex.exp (Complex.I * (fullTurn * z)) := by
  unfold crc cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem sum_ρ (a : CircleWord) : a.total = (a.data.map fun q => q.2.1).sum := by
  unfold CircleWord.total CircleWord.ρ
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get <;> simp

theorem sum_side (w : Word) (s : Side) : w.total s = ((w.atSide s).map Prod.snd).sum := by
  unfold Word.total
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get <;> simp

theorem circular_total (p : ConeProfile) : p.circular.total = p.c := by
  rw [sum_ρ]
  have hL : p.word.total .left = (p.word.left.map Prod.snd).sum := sum_side _ _
  have hR : p.word.total .right = (p.word.right.map Prod.snd).sum := sum_side _ _
  have e (l : List (ℝ × ℝ)) (c : ℝ) :
      ((l.map fun z => ((c+z.1,z.2,(0:ℤ)) : ℝ × ℝ × ℤ)).map fun q => q.2.1) = l.map Prod.snd := by
    simp [Function.comp_def]
  have e' (l : List (ℝ × ℝ)) :
      ((l.map fun z => ((z.1,z.2,(0:ℤ)) : ℝ × ℝ × ℤ)).map fun q => q.2.1) = l.map Prod.snd := by
    simp [Function.comp_def]
  unfold ConeProfile.circular
  simp only [List.map_append, List.sum_append]
  rw [e', e, List.map_reverse, List.sum_reverse, hL, hR]
  simp

/-- **The heights in turns.** -/
theorem dfl_height {p : ConeProfile} (hp : Fit p) (w : ℝ) : ∀ᵐ u ∂one p w, ∀ (s : Side) (j : ℤ), ∀ x ∈ Ioo ((j : ℝ) - 1) j,
    RdAt (-u.2) (crc w) (aff p w s) x (hgt p s j) := by
  have hK := hK0 hp
  have ho : (CircleWord.one w w p.c).ordered := by
    have := (N35_2Fin.one_legal (w := w) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ (N72_3Fin.low hp)).1
    rwa [add_zero] at this
  filter_upwards [zero_ae ((N35_2Fin.diskK_spec p.K (-p.b) p.C hK).2 _ ho).1.2] with u hu s j x hx
  set m := (CircleWord.one w w p.c).harmonic p.K p.C with hm
  have h1 := rd_neg (zero_crc hu w x)
  obtain ⟨R, hR, hR1⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
  have hre : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) R → t ∈ Ioo ((j : ℝ) - 1) j := fun t ht => hR1 (by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at ht
    rwa [mem_ball, dist_eq_norm])
  have hcont : ContinuousOn (fun z => aff p w s z - m (crc w z)) (ball (x : ℂ) R ∩ {z | 0 ≤ z.im}) := by
    refine (aff_cont p w s).continuousOn.sub ?_
    rw [show (fun z => m (crc w z)) = fun z => p.C - (w + p.c * w / 2) / Real.sqrt p.K -
      (2 + p.c) / Real.sqrt p.K * (1 - Complex.exp (Complex.I * (fullTurn * z))).arg from funext fun z => by rw [hm, harm_one, crc_cis]]
    refine continuousOn_const.sub (continuousOn_const.mul fun z hz => ContinuousAt.continuousWithinAt ?_)
    refine (Complex.continuousAt_arg ?_).comp (f := fun z : ℂ => 1 - Complex.exp (Complex.I * (fullTurn * z))) (by fun_prop)
    have hn : 1 - Complex.exp (Complex.I * (fullTurn * z)) ∈ Complex.slitPlane := by
      left
      set e := Complex.exp (Complex.I * (fullTurn * z)) with he
      have hz0 : 0 ≤ z.im := hz.2
      have hF : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      have h3 : ‖e‖ = Real.exp (-(fullTurn * z.im)) := by rw [he, Complex.norm_exp]; congr 1; simp
      have h4 := Complex.re_le_norm e
      rw [Complex.sub_re, Complex.one_re, sub_pos]
      rcases hz0.eq_or_lt with h0 | h0
      · have h5 : ‖e‖ = 1 := by rw [h3, ← h0]; simp
        refine lt_of_le_of_ne (h4.trans h5.le) fun h6 => ?_
        have h7 : e = 1 := by
          have h8 := Complex.sq_norm e
          rw [h5, Complex.normSq_apply, h6] at h8
          exact Complex.ext h6 (by simpa using (by nlinarith : e.im = 0))
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h7
        have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
        have h9 := hre z.re (hzr ▸ hz.1)
        have h10 : z = n := by
          have : (fullTurn : ℂ) = 2 * π := by unfold fullTurn; push_cast; ring
          rw [this] at hn
          exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn)
        have h11 : z.re = n := by rw [h10]; simp
        rw [h11] at h9
        have a1 : j - 1 < n := by exact_mod_cast h9.1
        have a2 : n < j := by exact_mod_cast h9.2
        omega
      · refine h4.trans_lt ?_
        rw [h3, Real.exp_lt_one_iff]; nlinarith
    exact hn
  have h2 := rd_add h1 hR hcont (c := hgt p s j) fun t ht => ?_
  · obtain ⟨ε, hε, a1, a2, a3, a4, a5⟩ := h2
    refine ⟨ε, hε, a1, a2, a3, (aff_cont p w s).continuousOn, ?_⟩
    rw [neg_zero, zero_add] at a5
    rw [← pa_mean (m := m) (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts]) (aff_cont p w s).continuousOn (by
      rw [N46_1Noise.dpts]; exact fun z hz => (((N21_1.harmonic_harmonic _ _ _) z hz).1.continuousAt).continuousWithinAt)]
    simpa only [zero_add] using a5
  · have ht' := hre t ht
    show aff p w s t - m (crc w t) = _
    rw [hm, harm_one, crc_cis, arg_turn ht']
    have hs := Real.sqrt_pos.2 hK
    have e1 : ((w : ℂ) + fullTurn * (t : ℂ)).re = w + fullTurn * t := by simp
    have e2 : ((w : ℂ) + fullTurn * (t : ℂ)).im = 0 := by simp
    have e3 : p.circular.strength p.K = -chi (dual p.K) + (2 + p.c) / (2 * Real.sqrt p.K) := by
      unfold CircleWord.strength; rw [circular_total, chi_neg hK]; ring
    have e4 : p.r = (p.c + 2) * (π / Real.sqrt p.K) := by
      have h0 : lam p.K ≠ 0 := (N17_1Fin.lam_pos hK).ne'
      show _ = (p.r / lam p.K - 2 + 2) * lam p.K
      field_simp; ring
    unfold aff hgt ConeProfile.C
    rw [e1, e2, e3, e4]
    rw [show lam p.K = π / Real.sqrt p.K from rfl]
    unfold fullTurn
    field_simp
    ring

end IGBlueprint.Lib.N72_4Fin
