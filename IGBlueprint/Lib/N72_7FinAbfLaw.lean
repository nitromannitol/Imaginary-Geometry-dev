import IGBlueprint.Lib.N72_7FinAbfMap
import IGBlueprint.Lib.N72_4FinPex

/-!
# Node 72.7, `AbvField`: the law near a free arc

`law_flat`: let the arc about `y` have no mark and no tip of the word `a`. Then the opposite of the field of `a`, read in the chart `ph`, with an added function whose
slope along the arc balances the slope of the mean, has near the centre a law which is absolutely continuous with respect to the law of a field with a constant mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Abf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_4Fin.Pex (mm mm_eq harm_cont law_add cw)

local notation "Cinf" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The arc about `y` has no tip and no mark. -/
def Free (a : CircleWord) (y ρ : ℝ) : Prop := ∀ θ ∈ Ioo (y - ρ) (y + ρ), cis θ ≠ cis a.w ∧ ∀ i, cis θ ≠ cis (a.v i)

theorem cis_unit (v : ℝ) : ‖cis v‖ = 1 := Complex.norm_exp_ofReal_mul_I v

theorem slit_of {ζ : ℂ} (h : ‖ζ‖ ≤ 1) {v : ℝ} (hv : ζ ≠ cis v) : 1 - ζ * cis (-v) ∈ Complex.slitPlane := by
  left
  have h1 : ‖ζ * cis (-v)‖ ≤ 1 := by rw [norm_mul, cis_unit, mul_one]; exact h
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  refine lt_of_le_of_ne ((Complex.re_le_norm _).trans h1) fun h2 => hv ?_
  have h3 := Complex.sq_norm (ζ * cis (-v))
  rw [Complex.normSq_apply, h2] at h3
  have h4 : (ζ * cis (-v)).im = 0 := by
    have : ‖ζ * cis (-v)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ζ * cis (-v))]
    have : (ζ * cis (-v)).im * (ζ * cis (-v)).im ≤ 0 := by linarith
    nlinarith [mul_self_nonneg (ζ * cis (-v)).im]
  have h5 : ζ * cis (-v) = 1 := Complex.ext h2 h4
  have h6 : cis (-v) * cis v = 1 := by rw [N72_0Fin.Loj.cis_mul']; simp [cis]
  calc ζ = ζ * (cis (-v) * cis v) := by rw [h6, mul_one]
    _ = cis v := by rw [← mul_assoc, h5, one_mul]

/-- The mean of a word is smooth off the slits. -/
theorem harm_smooth {a : CircleWord} (q C : ℝ) {ζ : ℂ} (h0 : 1 - ζ * cis (-a.w) ∈ Complex.slitPlane)
    (h : ∀ i, 1 - ζ * cis (-a.v i) ∈ Complex.slitPlane) : ContDiffAt ℝ Cinf (a.harmonic q C) ζ := by
  unfold CircleWord.harmonic
  exact (contDiffAt_const.sub (N72_0Fin.Loj.contDiffAt_term h0)).sub (ContDiffAt.sum fun i _ => N72_0Fin.Loj.contDiffAt_term (h i))

/-- **A cut-off.** -/
theorem cut_off {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {q : ℂ → ℝ} (hq : ∀ ζ ∈ U, ContDiffAt ℝ Cinf q ζ)
    (h0 : ∀ ζ ∈ U, ζ ∈ circle → q ζ = 0) :
    ∃ G : ℂ → ℝ, ContDiff ℝ Cinf G ∧ HasCompactSupport G ∧ (∀ ζ ∈ circle, G ζ = 0) ∧ ∀ ζ ∈ K, G ζ = q ζ := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV hK.isClosed hKV
  have htχ : tsupport χ ⊆ U := by rw [tsupport, hχs]; exact hVU
  have hcs : HasCompactSupport χ := by rw [HasCompactSupport, tsupport, hχs]; exact hVc
  refine ⟨fun ζ => χ ζ * q ζ, ?_, hcs.mul_right, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hq ζ (htχ hζ))
    · refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hζ] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · show χ ζ * q ζ = 0
    by_cases hζU : ζ ∈ U
    · rw [h0 ζ hζU hζ, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hζU (htχ h), zero_mul]
  · show χ ζ * q ζ = _
    rw [(hχ1 _).1 hζ, one_mul]

/-! ### The slopes on the arc -/

variable {a : CircleWord} {q C y ρ k : ℝ}

theorem const_arc (hρ : 0 < ρ) {f : ℝ → ℝ} (h : ∀ θ ∈ Ioo (y - ρ) (y + ρ), HasDerivAt f 0 θ) : ∀ θ ∈ Ioo (y - ρ) (y + ρ), f θ = f y := fun θ hθ =>
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun t ht => (h t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h t ht).deriv) hθ
    ⟨by linarith, by linarith⟩

theorem harm_slope (hf : Free a y ρ) {θ : ℝ} (hθ : θ ∈ Ioo (y - ρ) (y + ρ)) :
    HasDerivAt (fun θ => a.harmonic q C (cis θ)) (chi q - a.strength q) θ :=
  ((N21_1.boundary a q C).2 θ).1 (hf θ hθ).1 (hf θ hθ).2

theorem mm_slope (hf : Free a y ρ) {θ : ℝ} (hθ : θ ∈ Ioo (y - ρ) (y + ρ)) (A : ℝ) : HasDerivAt (fun θ => mm k a.w A (cis θ)) (chi k) θ := by
  have h := ((N21_1.boundary (cw k a.w) 1 (A + (a.w + (-2 * chi k - 2) * a.w / 2))).2 θ).1 (hf θ hθ).1 fun i => by
    have : (cw k a.w).v i = a.w := by
      obtain ⟨i, hi⟩ := i
      have h0 : i = 0 := by simpa [cw, CircleWord.one] using hi
      subst h0; rfl
    rw [this]; exact (hf θ hθ).1
  refine h.congr_deriv ?_
  unfold CircleWord.strength
  have : (cw k a.w).total = -2 * chi k - 2 := 
    (Fin.sum_univ_fun_getElem (cw k a.w).data fun d => d.2.1).trans (by simp [cw, CircleWord.one])
  rw [this, Real.sqrt_one]; ring

theorem log_ph {z : ℂ} (hρ : 0 < ρ) (hπ : ρ ≤ π) (h : ‖mu z‖ < 1) : ph y ρ z * cis (-y) ∈ Complex.slitPlane ∧
    Complex.log (ph y ρ z * cis (-y)) = Complex.I * (ρ * mu z) := by
  have e : ph y ρ z * cis (-y) = Complex.exp (Complex.I * (ρ * mu z)) := by
    unfold ph cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm (mu z)).trans_lt h)
  have e2 : (Complex.I * (ρ * mu z)).im = ρ * (mu z).re := by simp
  have h2 : Complex.log (ph y ρ z * cis (-y)) = Complex.I * (ρ * mu z) := by
    rw [e, Complex.log_exp] <;> rw [e2] <;> nlinarith
  refine ⟨?_, h2⟩
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h3 => ?_, by rw [e]; exact Complex.exp_ne_zero _⟩
  have h4 := congrArg Complex.im h2
  rw [Complex.log_im, h3, e2] at h4
  nlinarith

theorem arc_mem {z : ℂ} (hρ : 0 < ρ) (h : ‖mu z‖ < 1) : y + ρ * (mu z).re ∈ Ioo (y - ρ) (y + ρ) := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm (mu z)).trans_lt h)
  exact ⟨by nlinarith, by nlinarith⟩

/-- In the closed half disc the chart is off the slits of a free word. -/
theorem ph_free (hf : Free a y ρ) (hρ : 0 < ρ) {z : ℂ} (hz : 0 ≤ z.im) (h : ‖z‖ < 1/2) :
    1 - ph y ρ z * cis (-a.w) ∈ Complex.slitPlane ∧ ∀ i, 1 - ph y ρ z * cis (-a.v i) ∈ Complex.slitPlane := by
  have h1 := mu_lt hz h
  have h2 := (mu_mem hz).1
  have h3 : ‖ph y ρ z‖ ≤ 1 := by rw [ph_norm, Real.exp_le_one_iff]; have := mul_nonneg hρ.le h2; linarith
  have key : ∀ v : ℝ, (∀ θ ∈ Ioo (y - ρ) (y + ρ), cis θ ≠ cis v) → ph y ρ z ≠ cis v := fun v hv he => by
    have h4 : ‖ph y ρ z‖ = 1 := by rw [he, cis_unit]
    rw [ph_norm, Real.exp_eq_one_iff, neg_eq_zero] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_left hρ.ne'
    rw [ph_cis h5] at he
    exact hv _ (arc_mem hρ h1) he
  exact ⟨slit_of h3 (key _ fun θ hθ => (hf θ hθ).1), fun i => slit_of h3 (key _ fun θ hθ => (hf θ hθ).2 i)⟩

/-- **The mean near the arc**: up to a smooth function which vanishes on the circle it is a mean `mm`, which is constant on the arc after the turn. -/
theorem exists_match (hf : Free a y ρ) (hρ : 0 < ρ) (hπ : ρ ≤ π) (A B₁ B₂ : ℝ) (hs : B₁ - (chi q - a.strength q) = chi k) :
    ∃ (A' c₀ : ℝ) (G : ℂ → ℝ), ContDiff ℝ Cinf G ∧ HasCompactSupport G ∧ (∀ ζ ∈ circle, G ζ = 0) ∧
      (∀ t : ℝ, |t| < 1/2 → mm k a.w A' (ph y ρ t) - chi k * ta y ρ t = c₀) ∧
      ∀ z ∈ halfDisk (1/4), G (ph y ρ z) = A + B₁ * (ρ * (mu z).re) + B₂ * (ρ * (mu z).im) - a.harmonic q C (ph y ρ z) - mm k a.w A' (ph y ρ z) := by
  set A' := A + B₁ * (y - y) - a.harmonic q C (cis y) - mm k a.w 0 (cis y) with hA'
  have hadd : ∀ ζ, mm k a.w A' ζ = A' + mm k a.w 0 ζ := fun ζ => by rw [mm_eq, mm_eq, zero_add]
  have h1 : ∀ θ ∈ Ioo (y - ρ) (y + ρ), A + B₁ * (θ - y) - a.harmonic q C (cis θ) - mm k a.w 0 (cis θ) = A' :=
    const_arc hρ (f := fun θ => A + B₁ * (θ - y) - a.harmonic q C (cis θ) - mm k a.w 0 (cis θ)) fun θ hθ => by
      have := (((((hasDerivAt_id θ).sub_const y).const_mul B₁).const_add A).sub (harm_slope (q := q) (C := C) hf hθ)).sub (mm_slope (k := k) hf hθ 0)
      refine this.congr_deriv ?_
      linarith
  have h2 : ∀ θ ∈ Ioo (y - ρ) (y + ρ), mm k a.w A' (cis θ) - chi k * (π / 2 + θ) = mm k a.w A' (cis y) - chi k * (π / 2 + y) :=
    const_arc hρ (f := fun θ => mm k a.w A' (cis θ) - chi k * (π / 2 + θ)) fun θ hθ => by
      have := (mm_slope (k := k) hf hθ A').sub (((hasDerivAt_id θ).const_add (π / 2)).const_mul (chi k))
      refine this.congr_deriv ?_
      ring
  set L : ℂ → ℂ := fun ζ => Complex.log (ζ * cis (-y)) with hL
  set S : Set ℂ := {ζ | ζ * cis (-y) ∈ Complex.slitPlane} with hS
  have hSo : IsOpen S := Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hLs : ∀ ζ ∈ S, ContDiffAt ℝ Cinf L ζ := fun ζ h =>
    ContDiffAt.comp ζ (g := Complex.log) ((Complex.contDiffAt_log h).restrict_scalars ℝ) (contDiffAt_id.mul contDiffAt_const)
  have hLc : ContinuousOn (fun ζ => |(L ζ).im|) S := fun ζ hζ => ((Complex.continuous_im.continuousAt.comp (hLs ζ hζ).continuousAt).abs).continuousWithinAt
  set U : Set ℂ := (S ∩ (fun ζ => |(L ζ).im|) ⁻¹' Iio ρ) ∩ ({ζ | 1 - ζ * cis (-a.w) ∈ Complex.slitPlane} ∩ ⋂ i, {ζ | 1 - ζ * cis (-a.v i) ∈ Complex.slitPlane}) with hU
  have hUo : IsOpen U := (hLc.isOpen_inter_preimage hSo isOpen_Iio).inter ((Complex.isOpen_slitPlane.preimage (by fun_prop)).inter
    (isOpen_iInter_of_finite fun i => Complex.isOpen_slitPlane.preimage (by fun_prop)))
  set K : Set ℂ := ph y ρ '' ({z : ℂ | 0 ≤ z.im} ∩ closedBall 0 (1/4)) with hK
  have hKc : IsCompact K := ((isCompact_closedBall (0:ℂ) (1/4)).inter_left (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
    (ph_cont.mono inter_subset_left)
  have hn : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ closedBall 0 (1/4), ‖z‖ < 1/2 := fun z hz => (mem_closedBall_zero_iff.1 hz.2).trans_lt (by norm_num)
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have h3 := mu_lt hz.1 (hn z hz)
    obtain ⟨h4, h5⟩ := log_ph (y := y) hρ hπ h3
    obtain ⟨h6, h7⟩ := ph_free hf hρ hz.1 (hn z hz)
    refine ⟨⟨h4, ?_⟩, h6, mem_iInter.2 h7⟩
    show |(Complex.log _).im| < ρ
    rw [h5, show (Complex.I * (ρ * mu z)).im = ρ * (mu z).re by simp, abs_mul, abs_of_pos hρ]
    have := (Complex.abs_re_le_norm (mu z)).trans_lt h3
    nlinarith
  obtain ⟨G, g1, g2, g3, g4⟩ := cut_off (q := fun ζ => A + B₁ * (L ζ).im - B₂ * (L ζ).re - a.harmonic q C ζ - mm k a.w A' ζ) hUo hKc hKU
    (fun ζ hζ => by
      have c1 : ContDiffAt ℝ Cinf (fun ζ => (L ζ).im) ζ := Complex.imCLM.contDiff.contDiffAt.comp ζ (hLs ζ hζ.1.1)
      have c2 : ContDiffAt ℝ Cinf (fun ζ => (L ζ).re) ζ := Complex.reCLM.contDiff.contDiffAt.comp ζ (hLs ζ hζ.1.1)
      have c3 : ContDiffAt ℝ Cinf (mm k a.w A') ζ := by
        rw [show mm k a.w A' = fun ζ => A' + 2 * chi k * (1 - ζ * cis (-a.w)).arg from funext fun ζ => mm_eq _ _ _ ζ]
        exact contDiffAt_const.add (N72_0Fin.Loj.contDiffAt_term hζ.2.1)
      exact (((contDiffAt_const.add (contDiffAt_const.mul c1)).sub (contDiffAt_const.mul c2)).sub (harm_smooth q C hζ.2.1 (mem_iInter.1 hζ.2.2))).sub c3)
    (fun ζ hζ hc => by
      have n1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hc
      have r1 : (L ζ).re = 0 := by show (Complex.log _).re = 0; rw [Complex.log_re, norm_mul, n1, cis_unit]; simp
      have h3 := abs_lt.1 (show |(L ζ).im| < ρ from hζ.1.2)
      have h4 : ζ = cis (y + (L ζ).im) := by
        have h5 : Complex.exp (L ζ) = ζ * cis (-y) := Complex.exp_log (Complex.slitPlane_ne_zero hζ.1.1)
        have h6 : L ζ = (L ζ).im * Complex.I := by apply Complex.ext <;> simp [r1]
        have h7 : cis (-y) * cis y = 1 := by rw [N72_0Fin.Loj.cis_mul']; simp [cis]
        have h8 : cis (L ζ).im = ζ * cis (-y) := by rw [← h5]; conv_rhs => rw [h6]
                                                    rfl
        rw [add_comm, ← N72_0Fin.Loj.cis_mul', h8, mul_assoc, h7, mul_one]
      have h9 := h1 (y + (L ζ).im) ⟨by linarith, by linarith⟩
      rw [← h4, add_sub_cancel_left] at h9
      show A + B₁ * (L ζ).im - B₂ * (L ζ).re - a.harmonic q C ζ - mm k a.w A' ζ = 0
      rw [r1, hadd]; linarith)
  refine ⟨A', mm k a.w A' (cis y) - chi k * (π / 2 + y), G, g1, g2, g3, fun t ht => ?_, fun z hz => ?_⟩
  · obtain ⟨t1, t2⟩ := mu_real ht
    have h3 := mu_lt (z := (t : ℂ)) (by simp) (by rwa [Complex.norm_real])
    rw [ph_cis t1, ta_real ht]
    exact h2 _ (arc_mem hρ h3)
  · have hz' : z ∈ {z : ℂ | 0 ≤ z.im} ∩ closedBall 0 (1/4) := ⟨le_of_lt (show 0 < z.im from hz.1), ball_subset_closedBall hz.2⟩
    rw [g4 _ ⟨z, hz', rfl⟩]
    show A + B₁ * (Complex.log _).im - B₂ * (Complex.log _).re - _ - _ = _
    rw [(log_ph hρ hπ (mu_lt hz'.1 (hn z hz'))).2]
    simp

/-- **The law near a free arc.** -/
theorem law_flat (hf : Free a y ρ) (hρ : 0 < ρ) (hπ : ρ ≤ π) (A B₁ B₂ : ℝ) (hs : B₁ - (chi q - a.strength q) = chi k) :
    ∃ c₀ : ℝ, (gffLaw dWin fun ζ => -a.harmonic q C ζ).map
        (pullAdd (hCap (1/4)) (ph y ρ) fun z => A + B₁ * (ρ * (mu z).re) + B₂ * (ρ * (mu z).im) - chi k * ta y ρ z) ≪
      (gffLaw hWin fun _ => c₀).map (restrictField (hCap (1/4))) := by
  obtain ⟨A', c₀, G, g1, g2, g3, g4, g5⟩ := exists_match (C := C) hf hρ hπ A B₁ B₂ hs
  refine ⟨c₀, ?_⟩
  set m := a.harmonic q C with hm
  set m' := mm k a.w A' with hm'
  have hmc : ContinuousOn m (points dWin) := harm_cont _ _ _
  have hmc' : ContinuousOn m' (points dWin) := harm_cont _ _ _
  have hGG : ContinuousOn (fun ζ => m ζ + (m' ζ + G ζ)) (points dWin) := hmc.add (hmc'.add g1.continuous.continuousOn)
  have h1 : (gffLaw dWin fun ζ => -m ζ).map (fun T => T + regular dWin fun ζ => m ζ + (m' ζ + G ζ)) ≪ gffLaw dWin m' := by
    rw [law_add (a := fun ζ => -m ζ) hmc.neg hGG, show (fun ζ => -m ζ + (m ζ + (m' ζ + G ζ))) = m' + G from funext fun ζ => by simp]
    exact N72_0Fin.Loj.ac_shiftD (hmc'.locallyIntegrableOn dWin.isOpen.measurableSet) g1 g2 g3
  have hp : points (hCap (1/4)) = halfDisk (1/4) := N27_1Q3.points_hCap _
  have hsH : points (hCap (1/4)) ⊆ H := by rw [hp]; exact inter_subset_left
  have hb := ph_bank (y := y) hρ hπ
  have d1 : DifferentiableOn ℂ (ph y ρ) (points (hCap (1/4))) := ph_diff.mono hsH
  have d2 : InjOn (ph y ρ) (points (hCap (1/4))) := (ph_inj hρ hπ).mono hsH
  have d3 : MapsTo (ph y ρ) (points (hCap (1/4))) (points dWin) := fun z hz => by rw [N46_1Noise.dpts]; exact ph_D hρ (hsH hz)
  have cta : ContinuousOn (ta y ρ) (points (hCap (1/4))) := (ta_lift hρ).1.mono hsH
  have cmu : ContinuousOn mu (points (hCap (1/4))) := mu_cont.mono fun z hz => le_of_lt (show 0 < z.im from hsH hz)
  have cadd : ContinuousOn (fun z => A + B₁ * (ρ * (mu z).re) + B₂ * (ρ * (mu z).im) - chi k * ta y ρ z) (points (hCap (1/4))) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu)))).add
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul cta)
  have h2 : pullAdd (hCap (1/4)) (ph y ρ) (fun z => A + B₁ * (ρ * (mu z).re) + B₂ * (ρ * (mu z).im) - chi k * ta y ρ z) =
      coordField (hCap (1/4)) (ph y ρ) (ta y ρ) (chi k) ∘ fun T : DiskField => T + regular dWin fun ζ => m ζ + (m' ζ + G ζ) := by
    funext T
    have := N72_4Fin.pa_mean d1 d2 d3 cadd hGG (-T)
    rw [neg_neg, neg_sub, sub_neg_eq_add, add_comm] at this
    rw [← this]
    refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z hz => ?_) _
    rw [hp] at hz
    show _ - (m (ph y ρ z) + (m' (ph y ρ z) + G (ph y ρ z))) = -chi k * ta y ρ z
    rw [g5 z hz]; ring
  have hcm : Measurable (coordField (hCap (1/4)) (ph y ρ) (ta y ρ) (chi k) : DiskField → Fld (hCap (1/4))) := N27_1Fin.coord_meas _ d1 d2 d3 cta
  rw [h2, ← Measure.map_map hcm (N25_2.measurable_add_fld _)]
  refine (h1.map hcm).trans (N27_1Q3.bank_ac N21_1Pair.diskWin_admissible (by rw [N46_1Noise.dpts]; exact N21_1.harmonic_harmonic _ _ _) hb
    ⟨(ta_lift hρ).1.mono inter_subset_left, fun z hz => (ta_lift hρ).2 z hz.1⟩ (fun x hx => ?_) (by norm_num) (by norm_num))
  have hx' := abs_lt.2 hx
  have h0 : (0 : ℝ) ≤ (x : ℂ).im := by simp
  have hx2 : ‖(x : ℂ)‖ < 1/2 := by rwa [Complex.norm_real]
  have hsub : halfDisk (1/2) ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => le_of_lt (show 0 < z.im from hz.1)
  have c1 : ContinuousAt m' (ph y ρ x) := by
    rw [hm', show mm k a.w A' = fun ζ => A' + 2 * chi k * (1 - ζ * cis (-a.w)).arg from funext fun ζ => mm_eq _ _ _ ζ]
    exact continuousAt_const.add (N72_0Fin.Loj.contDiffAt_term (ph_free hf hρ h0 hx2).1).continuousAt
  have c2 := (c1.comp_continuousWithinAt (ph_cont (y := y) (ρ := ρ) x h0)).sub ((ta_at (y := y) (ρ := ρ) h0 (mu_lt h0 hx2)).const_mul (chi k))
  have c3 := (c2.mono hsub).tendsto
  rw [← g4 x hx']; exact c3

end IGBlueprint.Lib.N72_7Fin.Abf
