import IGBlueprint.Lib.N72_0FinJrg
import IGBlueprint.Lib.N72_0FinJrd
import IGBlueprint.Lib.N72_0FinJrj

/-!
# Node 72.0, JoinStep: the change of the field near the arc

`exists_shift`: the means of two words with the same start, total weight and `kap`, whose marks are on an arc, have the same values on the circle off the arc.
Hence there is a function `f` which vanishes off a collar of the arc, such that the field of the first word plus `f` has a law with a density for the second word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint IGBlueprint.Lib

variable {q C C' α β η : ℝ} {a a' : CircleWord}

theorem cis_mul' (s t : ℝ) : cis s * cis t = cis (s + t) := (N25_1Fin.cis_add s t).symm

theorem cis_place (a : CircleWord) (i : a.Idx) : cis (-a.v i) = cis (-(a.w + a.gap i)) := by
  have h : cis (a.v i) = cis (a.w + a.gap i) := cis_v a i
  have e : ∀ t, cis (-t) = (cis t)⁻¹ := fun t => by unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [e, e, h]

/-- **The mean on the circle beyond all marks.** -/
theorem harm_circle (hq : 0 < q) (a : CircleWord) (C : ℝ) {x : ℝ} (hx : ∀ i, x - (a.w + a.gap i) ∈ Ioo 0 (2 * π)) :
    a.harmonic q C (cis x) = kap q C a - a.w / √q - 2 / √q * (1 - cis x * cis (-a.w)).arg - a.total * (x - π) / (2 * √q) := by
  have hs : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have h1 : ∀ i, (1 - cis x * cis (-a.v i)).arg = (x - (a.v i + a.offset i)) / 2 - π / 2 := fun i => by
    rw [cis_place, cis_mul', show x + -(a.w + a.gap i) = x - (a.w + a.gap i) by ring, N21_1.arg_one_sub_cis (hx i)]
    unfold CircleWord.gap; ring
  unfold CircleWord.harmonic kap CircleWord.total
  simp only [h1]
  have h2 : ∑ i, a.ρ i / √q * ((x - (a.v i + a.offset i)) / 2 - π / 2) =
      (∑ i, a.ρ i) * (x - π) / (2 * √q) - (∑ i, a.ρ i * a.v i) / (2 * √q) - (∑ i, a.ρ i * a.offset i) / (2 * √q) := by
    rw [Finset.sum_mul, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by field_simp; ring
  rw [h2]
  field_simp
  ring

/-- The disk side of a neighbourhood of the arc is in the collar. -/
theorem near_arc (α β : ℝ) (hη : 0 < η) : ∃ δ > 0, D ∩ cthickening δ (cis '' Icc α β) ⊆ arcN α β η := by
  have h1 : ∀ᶠ w in 𝓝 (1 : ℂ), |w.arg| < η := by
    have h2 : ContinuousAt (fun w : ℂ => |w.arg|) 1 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).abs
    exact h2.eventually (gt_mem_nhds (by simpa using hη))
  obtain ⟨e, he, h1⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (min e η) 1 / 3, by positivity, fun z ⟨hzD, hz⟩ => ?_⟩
  set δ := min (min e η) 1 / 3 with hδ
  have l1 : 3 * δ ≤ e := by rw [hδ]; linarith [(min_le_left (min e η) 1).trans (min_le_left e η)]
  have l2 : 3 * δ ≤ η := by rw [hδ]; linarith [(min_le_left (min e η) 1).trans (min_le_right e η)]
  have l3 : 3 * δ ≤ 1 := by rw [hδ]; linarith [min_le_right (min e η) 1]
  have l0 : 0 < δ := by positivity
  have h3 := cthickening_subset_thickening' (show 0 < 2 * δ by positivity) (show δ < 2 * δ by linarith) _ hz
  obtain ⟨_, ⟨x, hx, rfl⟩, h4⟩ := mem_thickening_iff.1 h3
  rw [dist_eq_norm] at h4
  have hcc : cis x * cis (-x) = 1 := by rw [cis_mul', add_neg_cancel]; simp [cis]
  have h5 : ‖z * cis (-x) - 1‖ < 2 * δ := by
    rw [← hcc, ← sub_mul, norm_mul, ncis, mul_one]; exact h4
  have h6 : |(z * cis (-x)).arg| < η := h1 (by rw [dist_eq_norm]; linarith)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hzD
  have hz2 : 1 - 2 * δ < ‖z‖ := by
    have := norm_sub_norm_le (cis x) z
    rw [ncis, norm_sub_rev] at this; linarith
  obtain ⟨h7, h8⟩ := abs_lt.1 h6
  refine ⟨(‖z‖, x + (z * cis (-x)).arg), ⟨⟨by simp only; linarith, hz1⟩, by simp only; linarith [hx.1], by simp only; linarith [hx.2]⟩, ?_⟩
  have h9 := Complex.norm_mul_exp_arg_mul_I (z * cis (-x))
  rw [norm_mul, ncis, mul_one] at h9
  show (‖z‖ : ℂ) * cis (x + (z * cis (-x)).arg) = z
  rw [← cis_mul', mul_left_comm]
  have h10 : (‖z‖ : ℂ) * cis (z * cis (-x)).arg = z * cis (-x) := h9
  rw [h10, mul_left_comm, hcc, mul_one]

theorem exists_place {α β : ℝ} (hαβ : α ≤ β) {z : ℂ} (hz : z ∈ circle) (h : z ∉ cis '' Icc α β) : ∃ x ∈ Ioo β (α + 2 * π), cis x = z := by
  have hp := Real.two_pi_pos
  have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have e0 : cis z.arg = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hzn, Complex.ofReal_one, one_mul] at this
    exact this
  have hper : ∀ (t : ℝ) (n : ℤ), cis (t - n * (2 * π)) = cis t := fun t n => by
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩
  have e1 : cis (toIcoMod hp β z.arg) = z := by
    rw [toIcoMod, zsmul_eq_mul, hper, e0]
  have h1 := toIcoMod_mem_Ico hp β z.arg
  refine ⟨_, ⟨lt_of_le_of_ne h1.1 fun he => ?_, ?_⟩, e1⟩
  · exact h ⟨β, ⟨hαβ, le_rfl⟩, by rw [he]; exact e1⟩
  · by_contra! h2
    refine h ⟨toIcoMod hp β z.arg - 2 * π, ⟨by linarith, by linarith [h1.2]⟩, ?_⟩
    have := hper (toIcoMod hp β z.arg) 1
    rw [Int.cast_one, one_mul] at this
    rw [this, e1]

theorem contDiffAt_term {c v : ℝ} {z : ℂ} (h : 1 - z * cis (-v) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => c * (1 - z * cis (-v)).arg) z := by
  have e : (fun z : ℂ => c * (1 - z * cis (-v)).arg) = fun z => c * (Complex.log (1 - z * cis (-v))).im := funext fun z => by rw [Complex.log_im]
  rw [e]
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => 1 - z * cis (-v)) z := contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => Complex.log (1 - z * cis (-v))) z :=
    ContDiffAt.comp z (g := Complex.log) ((Complex.contDiffAt_log h).restrict_scalars ℝ) h1
  exact contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp z h2)

/-- **The change of the field near the arc.** -/
theorem exists_shift (hq : 0 < q) (hw : a.w = a'.w) (ht : a.total = a'.total) (hk : kap q C a = kap q C' a') (hαβ : α ≤ β)
    (hm : ∀ i, a.w + a.gap i ∈ Icc α β) (hm' : ∀ i, a'.w + a'.gap i ∈ Icc α β) (hη : 0 < η) :
    ∃ (f : ℂ → ℝ) (O : Window), LocallyIntegrableOn f (points dWin) ∧ O ≤ dWin ∧ D \ arcN α β η ⊆ points O ∧ (∀ z ∈ points O, f z = 0) ∧
      gffLaw dWin (a.harmonic q C + f) ≪ gffLaw dWin (a'.harmonic q C') := by
  obtain ⟨δ, hδ, hδN⟩ := near_arc α β hη
  have hcc : Continuous cis := by unfold cis; fun_prop
  set A : Set ℂ := cis '' Icc α β with hA
  have hAc : IsCompact A := isCompact_Icc.image hcc
  let h : ℂ → ℝ := fun z => a'.harmonic q C' z - a.harmonic q C z
  -- the set on which the difference is smooth
  let U₁ : Set ℂ := (⋂ i, {z | 1 - z * cis (-a.v i) ∈ Complex.slitPlane}) ∩ (⋂ i, {z | 1 - z * cis (-a'.v i) ∈ Complex.slitPlane}) ∩ Aᶜ
  have hopen : ∀ v : ℝ, IsOpen {z : ℂ | 1 - z * cis (-v) ∈ Complex.slitPlane} := fun v => Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hU₁ : IsOpen U₁ := ((isOpen_iInter_of_finite fun i => hopen _).inter (isOpen_iInter_of_finite fun i => hopen _)).inter hAc.isClosed.isOpen_compl
  let K₁ : Set ℂ := closedBall 0 1 \ thickening δ A
  have hK₁ : IsCompact K₁ := (isCompact_closedBall _ _).diff isOpen_thickening
  have hslit : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p ∈ Icc α β, z ∉ A → 1 - z * cis (-p) ∈ Complex.slitPlane := fun z hz p hp hzA => by
    have h1 : ‖z * cis (-p)‖ ≤ 1 := by rw [norm_mul, ncis, mul_one]; exact mem_closedBall_zero_iff.1 hz
    have h2 : z * cis (-p) ≠ 1 := fun he => hzA ⟨p, hp, by
      have hc : cis (-p) * cis p = 1 := by rw [cis_mul', neg_add_cancel]; simp [cis]
      calc cis p = (z * cis (-p)) * cis p := by rw [he, one_mul]
        _ = z := by rw [mul_assoc, hc, mul_one]⟩
    set w := z * cis (-p)
    rw [Complex.mem_slitPlane_iff]
    by_contra! h3
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero] at h3
    have h4 := Complex.re_le_norm w
    exact h2 (Complex.ext (by rw [Complex.one_re]; linarith [h3.1]) (by rw [Complex.one_im]; exact h3.2))
  have hKU : K₁ ⊆ U₁ := fun z hz => by
    have hzA : z ∉ A := fun h => hz.2 (self_subset_thickening hδ _ h)
    refine ⟨⟨mem_iInter.2 fun i => ?_, mem_iInter.2 fun i => ?_⟩, hzA⟩
    · show 1 - z * cis (-a.v i) ∈ Complex.slitPlane
      rw [cis_place]; exact hslit z hz.1 _ (hm i) hzA
    · show 1 - z * cis (-a'.v i) ∈ Complex.slitPlane
      rw [cis_place]; exact hslit z hz.1 _ (hm' i) hzA
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK₁ hU₁ hKU
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV hK₁.isClosed hKV
  have hsm : ∀ z ∈ U₁, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h z := fun z hz => by
    have e : h = fun z => (C' - (a'.w + (∑ i, a'.ρ i * a'.v i) / 2) / √q - (C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / √q)) -
        (∑ i, a'.ρ i / √q * (1 - z * cis (-a'.v i)).arg) + ∑ i, a.ρ i / √q * (1 - z * cis (-a.v i)).arg := by
      funext z
      show a'.harmonic q C' z - a.harmonic q C z = _
      unfold CircleWord.harmonic
      rw [hw]; ring
    rw [e]
    exact (contDiffAt_const.sub (ContDiffAt.sum fun i _ => contDiffAt_term (mem_iInter.1 hz.1.2 i))).add
      (ContDiffAt.sum fun i _ => contDiffAt_term (mem_iInter.1 hz.1.1 i))
  have htχ : tsupport χ ⊆ U₁ := by rw [tsupport, hχs]; exact hVU
  have hcs : HasCompactSupport χ := by rw [HasCompactSupport, tsupport, hχs]; exact hVc
  let G : ℂ → ℝ := fun z => -(χ z * h z)
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · exact ((hχ.contDiffAt).mul (hsm z (htχ hz))).neg
    · have hev : G =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
        show -(χ y * h y) = 0
        rw [image_eq_zero_of_notMem_tsupport hy]; simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hGc : HasCompactSupport G := HasCompactSupport.neg (f := fun z => χ z * h z) hcs.mul_right
  have hG0 : ∀ z ∈ circle, G z = 0 := fun z hz => by
    by_cases hzA : z ∈ A
    · have : χ z = 0 := by
        by_contra h1
        have h2 : z ∈ Function.support χ := h1
        rw [hχs] at h2
        exact (hVU (subset_closure h2)).2 hzA
      simp [G, this]
    · obtain ⟨x, hx, rfl⟩ := exists_place hαβ hz hzA
      have : h (cis x) = 0 := by
        show a'.harmonic q C' (cis x) - a.harmonic q C (cis x) = 0
        rw [harm_circle hq a' C' fun i => ⟨by linarith [hx.1, (hm' i).2], by linarith [hx.2, (hm' i).1]⟩,
          harm_circle hq a C fun i => ⟨by linarith [hx.1, (hm i).2], by linarith [hx.2, (hm i).1]⟩, hw, ht, hk]
        ring
      simp [G, this]
  have hD : points dWin = D := points_dWin'
  have hcont : ∀ (d : CircleWord) (c : ℝ), ContinuousOn (d.harmonic q c) D := fun d c => (N21_1.harmonic_harmonic d q c).continuousOn
  have hO : IsOpen (D \ cthickening δ A) := isOpen_ball.sdiff isClosed_cthickening
  refine ⟨fun z => (1 - χ z) * h z, win (D \ cthickening δ A), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD]
    exact ((continuousOn_const.sub hχ.continuous.continuousOn).mul ((hcont a' C').sub (hcont a C))).locallyIntegrableOn isOpen_ball.measurableSet
  · intro z hz
    have h1 : z ∈ points (win (D \ cthickening δ A)) := hz
    rw [show points (win (D \ cthickening δ A)) = D \ cthickening δ A from hO.interior_eq] at h1
    show z ∈ points dWin
    rw [hD]; exact h1.1
  · rw [show points (win (D \ cthickening δ A)) = D \ cthickening δ A from hO.interior_eq]
    exact fun z hz => ⟨hz.1, fun h1 => hz.2 (hδN ⟨hz.1, h1⟩)⟩
  · intro z hz
    rw [show points (win (D \ cthickening δ A)) = D \ cthickening δ A from hO.interior_eq] at hz
    have h1 : χ z = 1 := (hχ1 z).1 ⟨ball_subset_closedBall hz.1, fun h1 => hz.2 (thickening_subset_cthickening _ _ h1)⟩
    show (1 - χ z) * h z = 0
    rw [h1]; ring
  · have h1 := ac_shiftD (m := a'.harmonic q C') (G := G) (hD ▸ (hcont a' C').locallyIntegrableOn isOpen_ball.measurableSet) hG hGc hG0
    have e : gffLaw dWin (a.harmonic q C + fun z => (1 - χ z) * h z) = gffLaw dWin (a'.harmonic q C' + G) := N15_6.gffLaw_congr fun z _ => by
      show a.harmonic q C z + (1 - χ z) * (a'.harmonic q C' z - a.harmonic q C z) = a'.harmonic q C' z + -(χ z * (a'.harmonic q C' z - a.harmonic q C z))
      ring
    rw [e]; exact h1

end IGBlueprint.Lib.N72_0Fin.Loj
