import MoT.S06O3Def
import MoT.S06O2M

/-!
# O3, part A: translated tests, the coefficients of a translated field, the rule which reads them from the past
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S06O3

open Anc6
open S06O2 (Hor test_ext mem_strip)

/-! ## Translated tests -/

theorem mem_shift {z : ℂ} (x : ℝ) : z - x ∈ points quantumStrip ↔ z ∈ points quantumStrip := by
  rw [mem_strip, mem_strip]; simp

theorem exists_shiftTest (φ : Test quantumStrip) (x : ℝ) : ∃ ψ : Test quantumStrip, ∀ z, ψ z = φ (z - x) := by
  have hc : HasCompactSupport fun z : ℂ => φ (z - x) :=
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (x : ℂ))
  refine ⟨⟨fun z => φ (z - x), φ.contDiff.comp (contDiff_id.sub contDiff_const), hc, fun z hz => ?_⟩, fun z => rfl⟩
  have h1 : z - x ∈ tsupport φ :=
    closure_minimal (s := Function.support fun z : ℂ => φ (z - x)) (t := (fun z : ℂ => z - x) ⁻¹' tsupport φ)
      (fun w hw => subset_tsupport _ hw)
      ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const)) hz
  exact (mem_shift x).1 (φ.tsupport_subset h1)

/-- `φ(· - x)`. -/
def shiftTest (φ : Test quantumStrip) (x : ℝ) : Test quantumStrip := (exists_shiftTest φ x).choose

theorem shiftTest_apply (φ : Test quantumStrip) (x : ℝ) (z : ℂ) : shiftTest φ x z = φ (z - x) :=
  (exists_shiftTest φ x).choose_spec z

theorem slide_apply (x₀ : ℝ) (H : Fld quantumStrip) (φ : Test quantumStrip) :
    slide x₀ H φ = H (shiftTest φ x₀) := by
  obtain ⟨P, hP1, hP2, -, hP4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := quantumStrip) (V := quantumStrip)
    (f := fun z : ℂ => z + x₀) (b := fun _ => 0) (by fun_prop) (fun a _ b _ hab => add_right_cancel hab)
    (S06O2.points_shift x₀) continuousOn_const
  have h1 : slide x₀ H φ = H (P φ) := by
    show pullAdd quantumStrip _ _ H _ = _
    rw [hP2]; simp
  rw [h1]
  congr 1
  refine test_ext fun z => ?_
  rw [shiftTest_apply]
  have h2 : z = (z - x₀) + x₀ := by ring
  by_cases hz : z ∈ points quantumStrip
  · have h4 := hP4 φ (z - x₀) ((mem_shift x₀).2 hz)
    have h5 : deriv (fun z : ℂ => z + x₀) (z - x₀) = 1 := by simp
    rw [h5, norm_one, one_pow, mul_one] at h4
    rw [← h2] at h4
    exact h4
  · have h3 : P φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
      obtain ⟨w, hw, rfl⟩ := hP1 _ h'
      exact hz (S06O2.points_shift x₀ hw)
    rw [h3]
    exact (image_eq_zero_of_notMem_tsupport fun h' => hz ((mem_shift x₀).1 (φ.tsupport_subset h'))).symm

theorem slide_slide (x y : ℝ) (H : Fld quantumStrip) : slide x (slide y H) = slide (x + y) H :=
  DFunLike.ext _ _ fun φ => by
    simp only [slide_apply]
    congr 1
    refine test_ext fun z => ?_
    simp only [shiftTest_apply]; congr 1; push_cast; ring

theorem slide_zero (H : Fld quantumStrip) : slide 0 H = H := DFunLike.ext _ _ fun φ => by
  rw [slide_apply]; congr 1; exact test_ext fun z => by simp [shiftTest_apply]

theorem slide_moveX (x₀ : ℝ) (H : Fld quantumStrip) : slide x₀ H = S06O2.moveX x₀ H := rfl

theorem continuous_slide' (H : Fld quantumStrip) (φ : Test quantumStrip) :
    Continuous fun x₀ => slide x₀ H φ := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  obtain ⟨θ, h1, h2⟩ := S06O2.exists_cutoff 1 one_pos
  let k : ℂ → ℂ → ℝ := fun ξ x => θ (ξ.re - s₀) * φ (x - (ξ.re : ℂ))
  let K : TopologicalSpace.Compacts ℂ := ⟨(fun p : ℂ × ℝ => p.1 + (p.2 : ℂ)) '' (tsupport φ ×ˢ Icc (s₀ - 2) (s₀ + 2)),
    (φ.hasCompactSupport.isCompact.prod isCompact_Icc).image (by fun_prop)⟩
  have hK : (K : Set ℂ) ⊆ quantumStrip := by
    rintro _ ⟨p, hp, rfl⟩
    refine (mem_shift p.2).1 ?_
    rw [add_sub_cancel_right]; exact φ.tsupport_subset hp.1
  have hre : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hk : ContDiff ℝ ∞ (Function.uncurry k) :=
    (θ.contDiff.comp (hre.sub contDiff_const)).mul
      (φ.contDiff.comp (contDiff_snd.sub (Complex.ofRealCLM.contDiff.comp hre)))
  have hz : ∀ ξ x, x ∉ K → k ξ x = 0 := fun ξ x hx => by
    by_contra h0
    refine hx ⟨(x - (ξ.re : ℂ), ξ.re), ⟨subset_tsupport _ (right_ne_zero_of_mul h0), ?_⟩, by simp⟩
    by_contra h3
    refine left_ne_zero_of_mul h0 (θ.zero_of_le_dist ?_)
    rw [Real.dist_eq, sub_zero, h2]
    by_contra h4
    rw [not_le, abs_lt] at h4
    exact h3 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  let T : ℂ → ℝ := fun ξ => H (TestFunction.ofSupportedIn hK (InteractingSLE.Sobolev.kernelIn hk hz ξ))
  have hT : Continuous T := (InteractingSLE.Sobolev.restrictIn H hK).continuous.comp
    (InteractingSLE.Sobolev.continuous_kernelIn hk hz)
  refine (hT.comp Complex.continuous_ofReal).continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds s₀ one_pos] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  rw [slide_apply]
  show H _ = H _
  congr 1
  refine test_ext fun z => ?_
  rw [shiftTest_apply]
  show θ ((s : ℂ).re - s₀) * φ (z - ((s : ℂ).re : ℂ)) = _
  rw [Complex.ofReal_re, θ.one_of_mem_closedBall (by simpa [h1] using hs.le), one_mul]

/-! ## The two words for the coefficients -/

theorem test_eq (n l : ℕ) (ψ : ℝ → ℝ) : S06O2.bandTest n l ψ = asTest quantumStrip (modeTest n l ψ) := by
  unfold S06O2.bandTest S06O2.prodTest
  congr 1; ext z
  simp only [modeTest, vCut, S06O2.chi, S06O2.step, S06O2.wave]; ring

theorem isMode_unique {n : ℕ} {H : Fld quantumStrip} {a b : ℝ → ℝ} (ha : IsMode n H a) (hb : IsMode n H b) :
    a = b := by
  refine (Continuous.ae_eq_iff_eq volume ha.1 hb.1).1
    (ae_eq_of_integral_contDiff_smul_eq ha.1.locallyIntegrable hb.1.locallyIntegrable fun g hg hc => ?_)
  simpa [smul_eq_mul, mul_comm] using tendsto_nhds_unique (ha.2 g hg hc) (hb.2 g hg hc)

theorem isMode_mode {n : ℕ} {H : Fld quantumStrip} {a : ℝ → ℝ} (ha : IsMode n H a) : mode n H = a := by
  have h : ∃ a, IsMode n H a := ⟨a, ha⟩
  unfold mode; rw [dite_eq_left h]; exact isMode_unique h.choose_spec ha

theorem isMode_of_good {H : Fld quantumStrip} (hH : S06O2.ModeGood H) (n : ℕ) : IsMode n H (S06O2.mode n H) :=
  ⟨S06O2.tame_continuous (hH.tame n), fun ψ hψ hc => by
    simpa only [test_eq] using S06O2.tame_pairing (hH.tame n) ⟨hψ, hc⟩⟩

theorem mode_eq' {H : Fld quantumStrip} (hH : S06O2.ModeGood H) (n : ℕ) : mode n H = S06O2.mode n H :=
  isMode_mode (isMode_of_good hH n)

/-! ## Translation of the coefficients -/

theorem hor_shift {ψ : ℝ → ℝ} (h : Hor ψ) (x₀ : ℝ) : Hor fun x => ψ (x - x₀) :=
  ⟨h.smooth.comp (contDiff_id.sub contDiff_const), h.cpt.comp_homeomorph (Homeomorph.subRight x₀)⟩

theorem slide_modeTest (n l : ℕ) {ψ : ℝ → ℝ} (h : Hor ψ) (x₀ : ℝ) (H : Fld quantumStrip) :
    slide x₀ H (asTest quantumStrip (modeTest n l ψ)) =
      H (asTest quantumStrip (modeTest n l fun x => ψ (x - x₀))) := by
  rw [← test_eq, ← test_eq]
  exact S06O2.moveX_prodTest x₀ H h (S06O2.ver_chi l n) (hor_shift h x₀)

theorem isMode_slide {n : ℕ} {H : Fld quantumStrip} {a : ℝ → ℝ} (ha : IsMode n H a) (x₀ : ℝ) :
    IsMode n (slide x₀ H) fun x => a (x + x₀) := by
  refine ⟨ha.1.comp (continuous_id.add continuous_const), fun ψ hψ hc => ?_⟩
  have h := hor_shift ⟨hψ, hc⟩ x₀
  simp only [slide_modeTest n _ ⟨hψ, hc⟩ x₀ H]
  have e : ∫ x, a (x + x₀) * ψ x = ∫ x, a x * ψ (x - x₀) := by
    rw [← integral_add_right_eq_self (fun x => a x * ψ (x - x₀)) x₀]; simp
  rw [e]
  exact ha.2 _ h.smooth h.cpt

theorem mode_slide' (n : ℕ) (H : Fld quantumStrip) (x₀ x : ℝ) : mode n (slide x₀ H) x = mode n H (x + x₀) := by
  by_cases h : ∃ a, IsMode n H a
  · obtain ⟨a, ha⟩ := h
    rw [isMode_mode ha, isMode_mode (isMode_slide ha x₀)]
  · have h' : ¬ ∃ a, IsMode n (slide x₀ H) a := fun ⟨a, ha⟩ => h ⟨_, by
      have := isMode_slide ha (-x₀)
      rwa [slide_slide, neg_add_cancel, slide_zero] at this⟩
    unfold mode; rw [dite_eq_right h, dite_eq_right h']; rfl

theorem decay_slide' (H : Fld quantumStrip) (x₀ u : ℝ) (z : ℂ) :
    decay (slide x₀ H) u z = decay H (u + x₀) (z + x₀) := by
  unfold decay
  refine tsum_congr fun n => ?_
  rw [mode_slide']
  have e1 : (z + x₀).re - (u + x₀) = z.re - u := by simp
  have e2 : (z + x₀).im = z.im := by simp
  rw [e1, e2]

/-! ## The rule -/

theorem open_left : IsOpen {z : ℂ | z ∈ stripArea ∧ z.re < 0} :=
  ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem points_left : points leftStrip = {z | z ∈ stripArea ∧ z.re < 0} := open_left.interior_eq

theorem left_le : leftStrip ≤ quantumStrip := by
  show points leftStrip ⊆ points quantumStrip
  rw [points_left, S06O2.points_strip]; exact fun z hz => hz.1

theorem cutTest_apply (n k l : ℕ) (z : ℂ) :
    cutTest n k l z = modeTest n l (fun t => S06O2.rho k (0 - t)) z := by
  set f := modeTest n l fun t => S06O2.rho k (0 - t)
  have hf : ∀ z, S06O2.bandTest n l (fun t => S06O2.rho k (0 - t)) z = f z := fun z => by
    rw [S06O2.bandTest, S06O2.prodTest_apply ((S06O2.fam_rho k).hor 0) (S06O2.ver_chi l n)]
    simp only [f, modeTest, vCut, S06O2.chi, S06O2.step, S06O2.wave]; ring
  set T := S06O2.bandTest n l fun t => S06O2.rho k (0 - t)
  have e : f = T := funext fun z => (hf z).symm
  have h0 : tsupport f ⊆ {z | z.re ≤ -((1 / 2) ^ k / 8)} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le Complex.continuous_re continuous_const)
    have h1 : S06O2.rho k (0 - z.re) ≠ 0 := fun h0 => hz (by simp only [f, modeTest, h0]; ring)
    have h2 : 2 ^ k * (0 - z.re) ∈ Function.support (S06O2.bump.normed volume) := right_ne_zero_of_mul h1
    rw [S06O2.bump.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h2
    have h3 : S06O2.bump.rOut = 1 / 4 := rfl
    rw [h3] at h2
    have h4 : (0 : ℝ) < 2 ^ k := by positivity
    have h5 : (1 / 2 : ℝ) ^ k / 8 ≤ 0 - z.re := by
      rw [one_div, inv_pow, div_le_iff₀ (by norm_num), inv_le_iff_one_le_mul₀ h4]; linarith [h2.1]
    show z.re ≤ _; linarith
  refine Lib.N4_7Inv.asTest_apply_of f (e ▸ T.contDiff) (e ▸ T.hasCompactSupport) (fun z hz => ?_) z
  rw [points_left]
  have h1 : z.re ≤ -((1 / 2) ^ k / 8) := h0 hz
  have h2 : (0 : ℝ) < (1 / 2) ^ k / 8 := by positivity
  rw [e] at hz
  exact ⟨mem_strip.1 (T.tsupport_subset hz), by linarith⟩

theorem past_cutTest (n k l : ℕ) (H : Fld quantumStrip) (x₀ : ℝ) :
    past H x₀ (cutTest n k l) = H (asTest quantumStrip (modeTest n l fun t => S06O2.rho k (x₀ - t))) := by
  have h1 : asTest quantumStrip (cutTest n k l) = asTest quantumStrip (modeTest n l fun t => S06O2.rho k (0 - t)) := by
    congr 1; exact funext (cutTest_apply n k l)
  rw [past, Lib.N2_3R.restrictField_apply left_le, h1, slide_modeTest n l ((S06O2.fam_rho k).hor 0)]
  congr 3
  funext t; congr 1; ring

theorem eq_rule {n : ℕ} {H : Fld quantumStrip} {a : ℝ → ℝ} (ha : IsMode n H a) (x₀ : ℝ) :
    a x₀ = rule n (past H x₀) := by
  have h1 : ∀ k, limUnder atTop (fun l => past H x₀ (cutTest n k l)) = ∫ s, S06O2.rho k s * a (x₀ - s) := fun k => by
    have h := (S06O2.fam_rho k).hor x₀
    refine Tendsto.limUnder_eq ?_
    simp only [past_cutTest]
    have e : ∫ s, S06O2.rho k s * a (x₀ - s) = ∫ x, a x * S06O2.rho k (x₀ - x) := by
      rw [← integral_sub_left_eq_self (fun x => a x * S06O2.rho k (x₀ - x)) volume x₀]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [sub_sub_cancel]; ring
    rw [e]
    exact ha.2 _ h.smooth h.cpt
  unfold rule
  simp only [h1]
  refine (Tendsto.limUnder_eq ?_).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc : Continuous fun s => a (x₀ - s) := ha.1.comp (continuous_const.sub continuous_id)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hc 0 (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (S06O2.rho_avg hc fun s hs hs' => ?_) (half_lt_self hε)
  have h2 : s < δ := (hs'.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)).trans hN
  have h3 := (hd s (by rwa [Real.dist_eq, sub_zero, abs_of_pos hs])).le
  rwa [sub_zero, Real.dist_eq] at h3

end MoT.S06O3
