import IGBlueprint.Lib.PrintedP1TailApprox
import IGBlueprint.Lib.PrintedP1TailCaccStmt
import IGBlueprint.Lib.PrintedP1TailLimit
import IGBlueprint.Lib.PrintedP1TailMean

/-!
# Passing to the limit in membership of the zero boundary space

Harmonic functions with bounded square integrals which converge at the rational points converge
everywhere and are locally bounded. With the Caccioppoli inequality this shows that the limit of the
cut-off functions is a member of the zero boundary space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3 LQGMetric
open scoped Real ContDiff ENNReal

namespace IGBlueprint.PrintedIV.Tail

/-- Harmonic functions with bounded square integrals on a disc which converge at the rational points
converge at the centre and are uniformly bounded near it. -/
lemma harmonic_limit {A : Set ℂ} (hA : IsOpen A) {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ n, IGBlueprint.Harmonic A (u n)) (hv : IGBlueprint.Harmonic A v) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hsub : closedBall z (2 * δ) ⊆ A) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hL2 : ∀ n, ∫⁻ x in ball z (2 * δ), ENNReal.ofReal (u n x ^ 2) ≤ B)
    (hrat : ∀ a b : ℚ, (⟨a, b⟩ : ℂ) ∈ ball z δ →
      Tendsto (fun n => u n ⟨a, b⟩) atTop (𝓝 (v ⟨a, b⟩))) :
    Tendsto (fun n => u n z) atTop (𝓝 (v z)) ∧
      ∃ M : ℝ, ∀ n, ∀ w ∈ ball z δ, |u n w| ≤ M := by
  set D : Set ℂ := ball z (2 * δ) with hD
  have hDA : D ⊆ A := ball_subset_closedBall.trans hsub
  have hfin : volume D < ⊤ := measure_ball_lt_top
  -- the integral of the absolute value
  set I : ℝ := (B.toReal + volume.real D) / 2 with hI
  have hL1 : ∀ n, IntegrableOn (fun x => |u n x|) D ∧ ∫ x in D, |u n x| ≤ I := by
    intro n
    have hc : ContinuousOn (u n) (closedBall z (2 * δ)) := fun x hx =>
      (hu n x (hsub hx)).1.continuousAt.continuousWithinAt
    have hcK := isCompact_closedBall z (2 * δ)
    have i1 : IntegrableOn (fun x => |u n x|) D :=
      (hc.abs.integrableOn_compact hcK).mono_set ball_subset_closedBall
    have i2 : IntegrableOn (fun x => u n x ^ 2) D :=
      ((hc.pow 2).integrableOn_compact hcK).mono_set ball_subset_closedBall
    have h2 : ∫ x in D, u n x ^ 2 ≤ B.toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
        i2.aestronglyMeasurable]
      exact ENNReal.toReal_mono hB (hL2 n)
    have i3 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) D := integrableOn_const hfin.ne
    refine ⟨i1, ?_⟩
    calc ∫ x in D, |u n x| ≤ ∫ x in D, (u n x ^ 2 + 1) / 2 :=
          integral_mono i1 ((i2.add i3).div_const 2) fun x => by
            show |u n x| ≤ (u n x ^ 2 + 1) / 2
            nlinarith [sq_nonneg (|u n x| - 1), sq_abs (u n x)]
      _ = ((∫ x in D, u n x ^ 2) + volume.real D) / 2 := by
          rw [integral_div, integral_add i2 i3, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ I := by rw [hI]; linarith
  set r : ℝ := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hcl : ∀ w ∈ ball z δ, closedBall w r ⊆ D := fun w hw =>
    closedBall_subset_ball' (by
      have := mem_ball.1 hw
      linarith)
  have hmv : ∀ n, ∀ w ∈ ball z δ, u n w = ∫ x, u n x * ringBump w r x := fun n w hw =>
    (integral_mul_ringBump hA (hu n) hr0 ((hcl w hw).trans hDA)).symm
  have hshift : ∀ w x : ℂ, ringBump w r x = ringBump 0 r (x - w) := fun w x => by
    simp [ringBump]
  have hbc := (contDiff_ringBump 0 r).continuous
  have hbs := compact_ringBump (0 : ℂ) hr0
  -- a bound of an integral against a bounded function supported in `D`
  have est : ∀ n (f : ℂ → ℝ) (c : ℝ), (∀ x, |f x| ≤ c) → (∀ x ∉ D, f x = 0) →
      |∫ x, u n x * f x| ≤ c * I := by
    intro n f c hf hfD
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hf 0)
    have e : ∫ x, u n x * f x = ∫ x in D, u n x * f x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hfD x hx, mul_zero]).symm
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun x => c * |u n x|) ((hL1 n).1.const_mul c)
      (Eventually.of_forall fun x => ?_)).trans ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm c]
      exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hL1 n).2 hc0
  have hzero : ∀ w ∈ ball z δ, ∀ x ∉ D, ringBump w r x = 0 := fun w hw x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hcl w hw (tsupport_ringBump w hr0 h))
  obtain ⟨c, hc⟩ := hbs.exists_bound_of_continuous hbc
  have hbound : ∀ n, ∀ w ∈ ball z δ, |u n w| ≤ c * I := fun n w hw => by
    rw [hmv n w hw]
    refine est n _ c (fun x => ?_) (hzero w hw)
    rw [hshift, ← Real.norm_eq_abs]
    exact hc _
  refine ⟨?_, c * I, hbound⟩
  have hI0 : 0 ≤ I := by
    rw [hI]
    exact div_nonneg (add_nonneg ENNReal.toReal_nonneg measureReal_nonneg) (by norm_num)
  have hzm : z ∈ ball z δ := mem_ball_self hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / 4 / (I + 1) with hη
  have hη0 : 0 < η := div_pos (by positivity) (by linarith)
  have hηI : η * I < ε / 4 + ε / 4 := by
    have h : η * (I + 1) = ε / 4 := by rw [hη]; exact div_mul_cancel₀ _ (by linarith)
    nlinarith
  obtain ⟨d, hd, huc⟩ := Metric.uniformContinuous_iff.1
    (hbs.uniformContinuous_of_continuous hbc) η hη0
  obtain ⟨d', hd', hvc⟩ := Metric.continuousAt_iff.1
    (hv z (hsub (mem_closedBall_self (by positivity)))).1.continuousAt (ε / 4) (by positivity)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℚ, (⟨a, b⟩ : ℂ) ∈ ball z (min δ (min d d')) := by
    have h0 : 0 < min δ (min d d') := lt_min hδ (lt_min hd hd')
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re < z.re + min δ (min d d') / 2 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im < z.im + min δ (min d d') / 2 by linarith)
    refine ⟨a, b, ?_⟩
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im]
    dsimp only
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  set q : ℂ := ⟨a, b⟩ with hq
  have hqz : q ∈ ball z δ := ball_subset_ball (min_le_left _ _) hab
  have hqd : dist q z < d := (mem_ball.1 hab).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hqd' : dist q z < d' :=
    (mem_ball.1 hab).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hequi : ∀ n, |u n z - u n q| ≤ η * I := by
    intro n
    have i : ∀ w ∈ ball z δ, Integrable fun x => u n x * ringBump w r x := fun w hw => by
      refine (integrableOn_iff_integrable_of_support_subset (s := D) fun x hx => ?_).1 ?_
      · by_contra h
        exact hx (show u n x * ringBump w r x = 0 by rw [hzero w hw x h, mul_zero])
      have hc' : ContinuousOn (fun x => u n x * ringBump w r x) (closedBall z (2 * δ)) :=
        ContinuousOn.mul (fun x hx => (hu n x (hsub hx)).1.continuousAt.continuousWithinAt)
          (contDiff_ringBump w r).continuous.continuousOn
      exact (hc'.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    rw [hmv n z hzm, hmv n q hqz, ← integral_sub (i z hzm) (i q hqz)]
    simp_rw [← mul_sub]
    refine est n _ η (fun x => ?_) fun x hx => by rw [hzero z hzm x hx, hzero q hqz x hx, sub_zero]
    rw [hshift z, hshift q, ← Real.dist_eq]
    refine (huc ?_).le
    rw [dist_sub_left, dist_comm]
    exact hqd
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hrat a b hqz) (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hequi n
  have h2 := hN n hn
  have h3 := hvc hqd'
  rw [Real.dist_eq] at h2 h3 ⊢
  rw [abs_lt] at h2 h3 ⊢
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The limit of members of the zero boundary space cut off off a closed set.** -/
theorem dirichletMember_of_local (hC : CaccioppoliStmt) {A : Window} (hA : ZBAdmissible A)
    (hne : (points A).Nonempty)
    (hP : ∀ (c : ℂ) (R : ℝ), ∃ C : ℝ, ∀ f ∈ zeroSpace (points A),
      ∫ x in ball c R, f x ^ 2 ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2)
    {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ} (hu : ∀ n, IGBlueprint.Harmonic (points A) (u n))
    (hv : IGBlueprint.Harmonic (points A) v) {L : Set ℂ} (hL : IsClosed L)
    (hmem : ∀ χ : ℂ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → Disjoint (tsupport χ) L →
      ∀ n, dirichletMember A (fun z => χ z * u n z))
    (s : Finset (ℚ × ℚ × ℚ)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∀ n, ∀ b ∈ s,
      ∫⁻ x in points A ∩ ball ⟨b.1, b.2.1⟩ b.2.2, ENNReal.ofReal (u n x ^ 2) ≤ B)
    (hrat : ∀ a b : ℚ, (⟨a, b⟩ : ℂ) ∈ points A →
      Tendsto (fun n => u n ⟨a, b⟩) atTop (𝓝 (v ⟨a, b⟩)))
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχL : Disjoint (tsupport χ) L)
    (hcover : tsupport χ ⊆ ⋃ b ∈ s, ball (⟨b.1, b.2.1⟩ : ℂ) b.2.2) :
    dirichletMember A (fun z => χ z * v z) := by
  have hAo : IsOpen (points A) := A.isOpen
  -- the second cut-off
  obtain ⟨d, hd, hdL⟩ := hχc.isCompact.exists_cthickening_subset_open hL.isOpen_compl
    hχL.subset_compl_right
  let V : Window := ⟨Lᶜ, hL.isOpen_compl⟩
  obtain ⟨ψ, -, hone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := V)
    (hχc.isCompact.cthickening (r := d)) hdL
  have hψ1 : ∀ z ∈ tsupport χ, (ψ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1 := fun z hz => by
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hd _ hz)] with w hw
    exact hone (thickening_subset_cthickening _ _ hw)
  have hψL : Disjoint (tsupport (ψ : ℂ → ℝ)) L :=
    disjoint_left.2 fun z hz => ψ.tsupport_subset hz
  -- the bound of the Dirichlet energy of the cut-off
  obtain ⟨G, hG⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  set C : ℝ := (2 * π)⁻¹ * (G ^ 2 * (s.card * B.toReal)) with hCdef
  have hC0 : 0 ≤ C := by positivity
  set T : ℂ → ℚ × ℚ × ℚ → Set ℂ := fun _ b => points A ∩ ball ⟨b.1, b.2.1⟩ b.2.2 with hT
  have henergy : ∀ n, ∫ z in points A, ‖fderiv ℝ χ z‖ ^ 2 * u n z ^ 2
      ≤ G ^ 2 * (s.card * B.toReal) := by
    intro n
    have hm : AEStronglyMeasurable (fun z => ‖fderiv ℝ χ z‖ ^ 2 * u n z ^ 2)
        (volume.restrict (points A)) := by
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ ?_) hAo.measurableSet
      · exact ((hχ.continuous_fderiv (by simp)).norm.pow 2).continuousOn
      · exact ContinuousOn.pow (fun z hz => (hu n z hz).1.continuousAt.continuousWithinAt) 2
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => by positivity) hm]
    have h1 : ∫⁻ z in points A, ENNReal.ofReal (‖fderiv ℝ χ z‖ ^ 2 * u n z ^ 2)
        ≤ ENNReal.ofReal (G ^ 2) * ((s.card : ℝ≥0∞) * B) := by
      have h2 : ∀ z ∈ points A, ENNReal.ofReal (‖fderiv ℝ χ z‖ ^ 2 * u n z ^ 2)
          ≤ ENNReal.ofReal (G ^ 2) * ∑ b ∈ s, (ball (⟨b.1, b.2.1⟩ : ℂ) b.2.2).indicator
            (fun w => ENNReal.ofReal (u n w ^ 2)) z := by
        intro z _
        by_cases hz : z ∈ tsupport χ
        swap
        · rw [fderiv_of_notMem_tsupport ℝ hz]
          simp
        obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 (hcover hz)
        rw [ENNReal.ofReal_mul (sq_nonneg _)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (norm_nonneg _) (hG z) 2)) ?_
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hb)
        rw [indicator_of_mem hzb]
      have hum : ∀ b : ℚ × ℚ × ℚ, AEMeasurable ((ball (⟨b.1, b.2.1⟩ : ℂ) b.2.2).indicator
          (fun w => ENNReal.ofReal (u n w ^ 2))) (volume.restrict (points A)) := fun b =>
        (ContinuousOn.aemeasurable (ContinuousOn.pow
          (fun z hz => (hu n z hz).1.continuousAt.continuousWithinAt) 2)
            hAo.measurableSet).ennreal_ofReal.indicator measurableSet_ball
      refine (setLIntegral_mono' hAo.measurableSet h2).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum' _ fun b _ => hum b, ← nsmul_eq_mul]
      refine mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun b hb => ?_) _
      rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
        inter_comm]
      exact hbound n b hb
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hB)) h1).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_natCast]
  have hcacc : ∀ n (φ : Test A), (∫ z, χ z * u n z * φ z) ^ 2 ≤ C * greenCov (points A) φ φ := by
    intro n φ
    have h := hC A hA hne hP (u n) χ ψ (hu n) hχ hχc ψ.contDiff ψ.hasCompactSupport hψ1
      (hmem ψ ψ.contDiff ψ.hasCompactSupport hψL n) φ
    have h0 : 0 ≤ greenCov (points A) φ φ := by
      show 0 ≤ zeroGFFTestCov (A : Set ℂ) φ φ
      rw [zeroGFFTestCov_eq_inner hA]
      exact real_inner_self_nonneg
    refine h.trans (mul_le_mul_of_nonneg_right ?_ h0)
    exact mul_le_mul_of_nonneg_left (henergy n) (by positivity)
  refine dirichletMember_of_tendsto (f := fun n z => χ z * u n z) hC0 hcacc fun φ => ?_
  -- convergence of the pairings
  set K : Set ℂ := tsupport χ ∩ tsupport (φ : ℂ → ℝ) with hK
  have hKc : IsCompact K := hχc.isCompact.inter_right (isClosed_tsupport _)
  have hKA : K ⊆ points A := fun z hz => φ.tsupport_subset hz.2
  have hloc : ∀ z ∈ K, ∃ δ > 0, Tendsto (fun n => u n z) atTop (𝓝 (v z)) ∧
      ∃ M : ℝ, ∀ n, ∀ w ∈ ball z δ, |u n w| ≤ M := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 (hcover hz.1)
    obtain ⟨e, he, heA⟩ := Metric.isOpen_iff.1 (hAo.inter isOpen_ball) z ⟨hKA hz, hzb⟩
    have h2 : closedBall z (2 * (e / 3)) ⊆ points A ∩ ball ⟨b.1, b.2.1⟩ b.2.2 :=
      (closedBall_subset_ball (by linarith)).trans heA
    exact ⟨e / 3, by positivity, harmonic_limit hAo hu hv (by positivity)
      (h2.trans inter_subset_left) hB
      (fun n => (lintegral_mono_set (ball_subset_closedBall.trans h2)).trans (hbound n b hb))
      fun a b' h => hrat a b' (h2 (ball_subset_closedBall
        (ball_subset_ball (by linarith) h))).1⟩
  choose! δ hδ hlim M hM using hloc
  obtain ⟨t, htK, htc⟩ := hKc.elim_nhds_subcover (fun z => ball z (δ z))
    fun z hz => ball_mem_nhds z (hδ z hz)
  set Mt : ℝ := ∑ z ∈ t, |M z| with hMt
  have hMK : ∀ n, ∀ w ∈ K, |u n w| ≤ Mt := fun n w hw => by
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (htc hw)
    exact ((hM z (htK z hz) n w hwz).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun z => |M z|) (fun _ _ => abs_nonneg _) hz)
  obtain ⟨X, hX⟩ := hχc.exists_bound_of_continuous hχ.continuous
  have hφc : Continuous fun z => φ z := φ.contDiff.continuous
  have e : ∀ f : ℂ → ℝ, (fun z => χ z * f z * φ z) = fun z => χ z * (f z * φ z) := fun f =>
    funext fun z => mul_assoc _ _ _
  simp only [e]
  refine tendsto_integral_of_dominated_convergence (fun z => X * Mt * ‖φ z‖)
    (fun n => hχ.continuous.aestronglyMeasurable.mul (integrable_mul_test
      (fun z hz => (hu n z hz).1.continuousAt.continuousWithinAt) φ).aestronglyMeasurable)
    ((hφc.norm.integrable_of_hasCompactSupport φ.hasCompactSupport.norm).const_mul _)
    (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0)
    have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_cases hz : z ∈ K
    · rw [norm_mul, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hX z) (hMK n z hz) (norm_nonneg _) hX0) (norm_nonneg _)
    have h0 : χ z * (u n z * φ z) = 0 := by
      by_cases h1 : z ∈ tsupport χ
      · rw [image_eq_zero_of_notMem_tsupport (f := (φ : ℂ → ℝ)) fun h => hz ⟨h1, h⟩,
          mul_zero, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    rw [h0, norm_zero]
    positivity
  · by_cases hz : z ∈ K
    · exact ((hlim z hz).mul_const _).const_mul _
    have h0 : ∀ f : ℂ → ℝ, χ z * (f z * φ z) = 0 := fun f => by
      by_cases h1 : z ∈ tsupport χ
      · rw [image_eq_zero_of_notMem_tsupport (f := (φ : ℂ → ℝ)) fun h => hz ⟨h1, h⟩,
          mul_zero, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    simp only [h0]
    exact tendsto_const_nhds

end IGBlueprint.PrintedIV.Tail
