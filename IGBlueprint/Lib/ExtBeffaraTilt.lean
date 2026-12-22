import IGBlueprint.Lib.ExtBeffaraGen
import QuantumZipper.Proofs.RS.MartingaleBound
import QuantumZipper.Proofs.RS.LocalDynkinSuper
import InteractingSLE.SLE8.ReverseFlow
import InteractingSLE.Foundations.SLE.SpaceFilling.Density

/-!
# The reverse flow keeps a good angle under the Rohde–Schramm weight

Let `u_s` be the reverse flow from `iy`, and `M_s = rsTest κ r (u_s, log |u_s'|)` the Rohde–Schramm
martingale, `0 < κ < 8`, `0 < r < 1/2`. There are `δ, Λ` depending only on `κ, r` such that at least
half of the mass of `M_T` is carried by the event `|u_s| < Λ (Im u_s)^{1-δ}` for all `s ≤ T`
(`good_mass`). The exponent `δ` is small enough for `rsLam + rsZeta < 2 - 2δ`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtBeffara

open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE

/-- `rsLam + rsZeta < 2` for `r < 1/2`. -/
theorem lam_add_zeta_lt {κ r : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (hr0 : 0 < r) (hr : r < 1 / 2) :
    rsLam κ r + rsZeta κ r < 2 := by
  have e : 2 - (rsLam κ r + rsZeta κ r) = (1 - 2 * r) * (2 - κ * r / 2) := by
    simp only [rsLam, rsZeta]; ring
  have h1 : 0 < 1 - 2 * r := by linarith
  have h2 : 0 < 2 - κ * r / 2 := by nlinarith
  nlinarith [mul_pos h1 h2]

theorem zeta_pos {κ r : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (hr0 : 0 < r) (hr : r < 1 / 2) :
    0 < rsZeta κ r := by
  have e : rsZeta κ r = r * (2 - κ * r / 2) := by simp only [rsZeta]; ring
  rw [e]
  exact mul_pos hr0 (by nlinarith)

theorem lam_pos {κ r : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (hr0 : 0 < r) (hr : r < 1 / 2) :
    0 < rsLam κ r := by
  have e : rsLam κ r = rsZeta κ r + κ * r / 2 := by simp only [rsZeta, rsLam]; ring
  rw [e]
  have := zeta_pos hκ hκ8 hr0 hr
  positivity

/-- The good event for the reverse flow from `z` driven by `V` on `[0, T]`. -/
def GoodRev (Λ δ : ℝ) (V : ℝ → ℝ) (T : ℝ) (z : ℂ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) T, ‖revMap V s z‖ < Λ * (revMap V s z).im ^ (1 - δ)

theorem rsTest_eq_mul_ratio (κ r : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) (η d C₂ C₃ : ℝ) :
    barTest κ r η d C₂ C₃ x = rsTest κ r x *
      (((x.1.re ^ 2 + x.1.im ^ 2) / x.1.im ^ 2) ^ η * x.1.im ^ d - C₂ * x.1.im ^ d + C₃) := by
  unfold barTest
  rw [genTest_shift_ratio _ _ _ _ _ hx, genTest_shift_im _ _ _ _ hx, rsTest_eq_genTest]
  ring

theorem normSq_eq' (u : ℂ) : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **The weight of the good event**, for given admissible parameters. -/
theorem good_mass_aux (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ ω, B 0 ω = 0) {κ r η d δ C₂ C₃ Λ : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) (hη : 0 < η) (hη1 : η ≤ 1) (hd : 0 < d)
    (hdη : 2 * d ≤ η * (8 + κ - 4 * κ * r - 2 * κ * η)) (hC₂ : C₂ = (2 * d + κ * η) / (2 * d))
    (hC₃ : C₃ = C₂ * 3 ^ d) (hδ : δ ≤ 1) (hdd : d = 2 * η * δ) (hΛ : 1 ≤ Λ)
    (hΛη : 2 * (1 + C₃) ≤ (Λ ^ 2) ^ η) (T : ℝ≥0) (hT : (T : ℝ) ≤ 2) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) :
    ENNReal.ofReal (y ^ rsZeta κ r / 2) ≤
      ∫⁻ ω, {ω | GoodRev Λ δ (drive κ B ω) T (y * Complex.I)}.indicator
        (fun ω => ENNReal.ofReal (rsTest κ r (rsProc κ B (y * Complex.I) T ω))) ω ∂P := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set z : ℂ := y * Complex.I with hzdef
  have hzim : z.im = y := by simp [hzdef]
  have hz : 0 < z.im := by rw [hzim]; exact hy
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  have hC₃0 : 0 < C₃ := by rw [hC₃]; positivity
  have hδ1 : 0 ≤ 1 - δ := by linarith
  set y₀ := z.im with hy₀
  set U := rsProc κ B z with hUdef
  have hU : ∀ ω (t : ℝ≥0), U t ω = (z, 0) + (∫ r in (0 : ℝ)..t, rsDrift y₀ (U r.toNNReal ω))
      + B t ω • rsNoise κ := rsProc_integralEq hBc κ hz
  have hb := lipschitz_rsDrift hz
  have hbM := norm_rsDrift_le hz
  have hUc : ∀ ω, Continuous (U · ω) := Dynkin.continuous_of_integralEq hBc hb.continuous hbM hU
  have hU0 : ∀ ω, U 0 ω = (z, 0) := by
    intro ω
    rw [hU ω 0, hB0 ω]
    simp
  have hWc : ∀ ω, Continuous (drive κ B ω) := NonSwallow.continuous_drive_ns hBc κ
  have him : ∀ ω t, y₀ ≤ (U t ω).1.im := fun ω t =>
    im_le_im_revMap _ (hWc ω) z hz t.coe_nonneg
  have him3 : ∀ ω (t : ℝ≥0), t ≤ T → (U t ω).1.im ≤ 3 := fun ω t ht => by
    refine (SLE8.im_revMap_mem_Icc (hWc ω) (z := z) hz t.coe_nonneg).2.trans ?_
    rw [Real.sqrt_le_left (by norm_num), ← hy₀, hzim]
    have : (t : ℝ) ≤ T := ht
    nlinarith
  set Lm : ℝ := 2 * T / y₀ ^ 2 with hLm
  have hL : ∀ ω (t : ℝ≥0), t ≤ T → |(U t ω).2| ≤ Lm := by
    intro ω t htT
    show |(∫ s in (0 : ℝ)..t, 2 / (revMap (drive κ B ω) s z) ^ 2).re| ≤ Lm
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / y₀ ^ 2)
      fun s hs => ?_).trans ?_
    · rw [uIoc_of_le t.coe_nonneg] at hs
      have h1 : y₀ ≤ ‖revMap (drive κ B ω) s z‖ :=
        (im_le_im_revMap _ (hWc ω) z hz hs.1.le).trans (Complex.im_le_norm _)
      rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
    · rw [sub_zero, abs_of_nonneg t.coe_nonneg, hLm]
      have : (t : ℝ) ≤ T := htT
      have h0 : 0 ≤ 2 / y₀ ^ 2 := by positivity
      calc 2 / y₀ ^ 2 * (t : ℝ) ≤ 2 / y₀ ^ 2 * T := mul_le_mul_of_nonneg_left this h0
        _ = 2 * T / y₀ ^ 2 := by ring
  -- the regions
  have cim : Continuous fun x : ℂ × ℝ => x.1.im := Complex.continuous_im.comp continuous_fst
  have cn : Continuous fun x : ℂ × ℝ => ‖x.1‖ := continuous_norm.comp continuous_fst
  have cp : Continuous fun x : ℂ × ℝ => Λ * x.1.im ^ (1 - δ) :=
    continuous_const.mul (cim.rpow_const fun _ => Or.inr hδ1)
  set Cl : Set (ℂ × ℝ) := {x | Λ * x.1.im ^ (1 - δ) ≤ ‖x.1‖} with hCl
  set K : Set (ℂ × ℝ) := {x | y₀ ≤ x.1.im} ∩ ({x | x.1.im ≤ 3} ∩
    ({x | ‖x.1‖ ≤ Λ * x.1.im ^ (1 - δ)} ∩ {x | |x.2| ≤ Lm})) with hK
  have hClc : IsClosed Cl := isClosed_le cp cn
  have hKc : IsClosed K := (isClosed_le continuous_const cim).inter
    ((isClosed_le cim continuous_const).inter ((isClosed_le cn cp).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)))
  have hKO : K ⊆ rsDom := fun x hx => hz.trans_le hx.1
  have hz0 : ‖z‖ ≤ Λ * z.im ^ (1 - δ) := by
    have h1 : ‖z‖ = y := by simp [hzdef, abs_of_pos hy]
    rw [h1, ← hy₀, hzim]
    have hδ0 : 0 ≤ δ := by nlinarith
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
      _ = 1 * y ^ (1 - δ) := (one_mul _).symm
      _ ≤ Λ * y ^ (1 - δ) := mul_le_mul_of_nonneg_right hΛ (Real.rpow_nonneg hy.le _)
  have hUK : ∀ ω (t : ℝ≥0), t ≤ T → (∀ s < t, U s ω ∉ Cl) → U t ω ∈ K := by
    intro ω t htT hs
    refine ⟨him ω t, him3 ω t htT, ?_, hL ω t htT⟩
    refine FrozenMart.mem_of_forall_lt_of_isClosed (hUc ω) (isClosed_le cn cp) ?_
      fun s hst => ?_
    · rw [hU0 ω]; exact hz0
    · have h : ¬ (Λ * (U s ω).1.im ^ (1 - δ) ≤ ‖(U s ω).1‖) := hs s hst
      exact (not_le.1 h).le
  -- boundedness on `K`
  have hbdd : ∀ F : ℂ × ℝ → ℝ, ContDiffOn ℝ 3 F rsDom → ∃ M : ℝ, ∀ x ∈ K, |F x| ≤ M := by
    intro F hF
    have hKcp : IsCompact K := by
      refine Metric.isCompact_of_isClosed_isBounded hKc ?_
      refine (isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := max (Λ * 3 ^ (1 - δ)) Lm)).subset ?_
      intro x hx
      rw [mem_closedBall_zero_iff]
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · refine le_trans (hx.2.2.1.trans ?_) (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hz.trans_le hx.1).le hx.2.1 hδ1)
          (by linarith)
      · exact le_trans hx.2.2.2 (le_max_right _ _)
    obtain ⟨M, hM⟩ := hKcp.exists_bound_of_continuousOn (hF.continuousOn.mono hKO)
    exact ⟨M, fun x hx => hM x hx⟩
  obtain ⟨M₁, hM₁⟩ := hbdd _ (contDiffOn_rsTest κ r)
  obtain ⟨M₂, hM₂⟩ := hbdd _ (contDiffOn_barTest κ r η d C₂ C₃)
  set Fl := NonSwallow.bmFilt hBm with hFl
  have hmart := martingale_localDynkin_stopped hB hBc Fl (NonSwallow.bmFilt_adapted hBm)
      (NonSwallow.bmFilt_le_past hBm) hb hbM hU isOpen_rsDom hClc hKc hKO
      (contDiffOn_rsTest κ r) (fun x hx _ => dynkinGen_rsTest hκ.le r (hz.trans_le hx.1) hx.1)
      T hUK hM₁
  have hsup := integral_localDynkin_stopped_le hB hBc Fl (NonSwallow.bmFilt_adapted hBm)
      (NonSwallow.bmFilt_le_past hBm) hb hbM hU isOpen_rsDom hClc hKc hKO
      (contDiffOn_barTest κ r η d C₂ C₃)
      (fun x hx _ => dynkinGen_barTest_le hκ hη hη1 hd hdη hC₂ (hz.trans_le hx.1) hx.1)
      T hUK hM₂
  set σ : Ω → ℝ≥0 := hittingBtwn U Cl 0 T with hσ
  have hσT : ∀ ω, σ ω ≤ T := fun ω => hittingBtwn_le ω
  have hmin : ∀ ω, min T (σ ω) = σ ω := fun ω => min_eq_right (hσT ω)
  have hKσ : ∀ ω, U (σ ω) ω ∈ K := fun ω =>
    hUK ω (σ ω) (hσT ω) fun s hs => notMem_of_lt_hittingBtwn hs zero_le
  -- measurability of the stopped state
  have hUm : ∀ t, Measurable[Fl t] (U t) := Dynkin.measurable_of_integralEq Fl
    (NonSwallow.bmFilt_adapted hBm) hBc hb hbM hU hUc
  have hUad : Adapted Fl U := hUm
  have hst : IsStoppingTime Fl (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) :=
    ItoLite.isStoppingTime_hittingBtwn_of_isClosed hUad hUc hClc T
  have hprog : IsStronglyProgressive Fl U :=
    (hUad.stronglyAdapted).isStronglyProgressive_of_continuous hUc
  have hUσm : Measurable fun ω => U (σ ω) ω := by
    have h := (hprog.stronglyMeasurable_stoppedProcess hst T).measurable
    have heq : stoppedProcess U (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) T =
        fun ω => U (σ ω) ω := by
      funext ω
      rw [← hmin ω]
      simp only [stoppedProcess, ← WithTop.coe_min]
      rw [min_eq_right (hσT ω)]
      rfl
    rwa [heq] at h
  have hrsm : Measurable (rsTest κ r) := by unfold rsTest; fun_prop
  have hbarm : Measurable (barTest κ r η d C₂ C₃) := by
    unfold barTest genTest; fun_prop
  have hbari : Integrable (fun ω => barTest κ r η d C₂ C₃ (U (σ ω) ω)) P :=
    Integrable.of_bound (hbarm.comp hUσm).aestronglyMeasurable M₂
      (ae_of_all _ fun ω => hM₂ _ (hKσ ω))
  have hrsi : Integrable (fun ω => rsTest κ r (U (σ ω) ω)) P :=
    Integrable.of_bound (hrsm.comp hUσm).aestronglyMeasurable M₁
      (ae_of_all _ fun ω => hM₁ _ (hKσ ω))
  -- values at the start
  set M₀ := y ^ rsZeta κ r with hM₀
  have hM₀0 : 0 < M₀ := Real.rpow_pos_of_pos hy _
  have hstart : rsTest κ r (z, 0) = M₀ := by
    have hn : ‖z‖ = y := by simp [hzdef, abs_of_pos hy]
    rw [rsTest_eq κ r (u := z) hz, ← hy₀, hzim, hn, div_self hy.ne', Real.one_rpow, mul_zero,
      Real.exp_zero]
    ring
  have hbar0 : barTest κ r η d C₂ C₃ (z, 0) ≤ M₀ * (1 + C₃) := by
    rw [rsTest_eq_mul_ratio κ r (x := (z, 0)) hz, hstart]
    refine mul_le_mul_of_nonneg_left ?_ hM₀0.le
    have hre : z.re = 0 := by simp [hzdef]
    dsimp only
    rw [hre, ← hy₀, hzim]
    have e : ((0 : ℝ) ^ 2 + y ^ 2) / y ^ 2 = 1 := by field_simp; ring
    rw [e, Real.one_rpow, one_mul]
    have h1 : y ^ d ≤ 1 := Real.rpow_le_one hy.le hy1 hd.le
    have h2 : 0 ≤ C₂ * y ^ d := by positivity
    linarith
  -- comparison with the barrier
  have hbarge : ∀ x ∈ K, rsTest κ r x * (((x.1.re ^ 2 + x.1.im ^ 2) / x.1.im ^ 2) ^ η *
      x.1.im ^ d) ≤ barTest κ r η d C₂ C₃ x := by
    intro x hx
    have hx0 : 0 < x.1.im := hz.trans_le hx.1
    rw [rsTest_eq_mul_ratio κ r hx0]
    refine mul_le_mul_of_nonneg_left ?_ (genTest_nonneg _ _ _ hx0)
    have h1 : C₂ * x.1.im ^ d ≤ C₃ := by
      rw [hC₃]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hx.2.1 hd.le) hC₂0.le
    linarith
  have hbarnn : ∀ x ∈ K, 0 ≤ barTest κ r η d C₂ C₃ x := fun x hx => by
    have hx0 : 0 < x.1.im := hz.trans_le hx.1
    refine le_trans (mul_nonneg (genTest_nonneg _ _ _ hx0) ?_) (hbarge x hx)
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hx0.le _)
  have hbarCl : ∀ x ∈ K, x ∈ Cl → 2 * (1 + C₃) * rsTest κ r x ≤ barTest κ r η d C₂ C₃ x := by
    intro x hx hxCl
    have hx0 : 0 < x.1.im := hz.trans_le hx.1
    refine le_trans ?_ (hbarge x hx)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (hΛη.trans ?_) (genTest_nonneg _ _ _ hx0)
    have hx1 : Λ * x.1.im ^ (1 - δ) ≤ ‖x.1‖ := hxCl
    have hp0 : 0 < x.1.im ^ (1 - δ) := Real.rpow_pos_of_pos hx0 _
    have h1 : Λ ^ 2 * (x.1.im ^ (-(2 * δ))) ≤ (x.1.re ^ 2 + x.1.im ^ 2) / x.1.im ^ 2 := by
      rw [normSq_eq', le_div_iff₀ (by positivity)]
      have h2 : (Λ * x.1.im ^ (1 - δ)) ^ 2 ≤ ‖x.1‖ ^ 2 := by gcongr
      refine le_of_eq_of_le ?_ h2
      rw [mul_pow, ← Real.rpow_natCast (x.1.im ^ (1 - δ)) 2, ← Real.rpow_mul hx0.le, mul_assoc,
        ← Real.rpow_natCast x.1.im 2, ← Real.rpow_add hx0]
      congr 2
      push_cast; ring
    have h3 := Real.rpow_le_rpow (by positivity) h1 hη.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx0.le d)
    rw [mul_assoc, ← Real.rpow_add hx0] at h4
    have e : -(2 * δ) * η + d = 0 := by rw [hdd]; ring
    rwa [e, Real.rpow_zero, mul_one] at h4
  -- pointwise splitting
  set G := {ω | GoodRev Λ δ (drive κ B ω) T z} with hG
  have h1C : 0 < 2 * (1 + C₃) := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (rsTest κ r (U (σ ω) ω)) ≤
      G.indicator (fun ω => ENNReal.ofReal (rsTest κ r (U T ω))) ω +
        ENNReal.ofReal (barTest κ r η d C₂ C₃ (U (σ ω) ω) / (2 * (1 + C₃))) := by
    intro ω
    by_cases hex : ∃ j ∈ Icc 0 T, U j ω ∈ Cl
    · have hmem := hittingBtwn_mem_of_isClosed' hClc (hUc ω) hex
      refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      rw [le_div_iff₀ h1C, mul_comm]
      exact hbarCl _ (hKσ ω) hmem
    · have hσe : σ ω = T := by rw [hσ]; simp only [hittingBtwn, if_neg hex]
      have hωG : ω ∈ G := by
        intro s hs
        push Not at hex
        have h := hex s.toNNReal ⟨zero_le, by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2⟩
        have h' : ¬ (Λ * (U s.toNNReal ω).1.im ^ (1 - δ) ≤ ‖(U s.toNNReal ω).1‖) := h
        rw [not_le] at h'
        simpa only [hUdef, rsProc, Real.coe_toNNReal _ hs.1] using h'
      rw [indicator_of_mem hωG, hσe]
      exact le_self_add
  have hint1 : ∫ ω, rsTest κ r (U (σ ω) ω) ∂P = M₀ := by
    have h := hmart.setIntegral_eq (show (0 : ℝ≥0) ≤ T from zero_le) MeasurableSet.univ
    simp only [Measure.restrict_univ, hmin, min_eq_left (zero_le : (0 : ℝ≥0) ≤ _), hU0,
      hstart, integral_const, probReal_univ, one_smul] at h
    exact h.symm
  have hint2 : ∫ ω, barTest κ r η d C₂ C₃ (U (σ ω) ω) / (2 * (1 + C₃)) ∂P ≤ M₀ / 2 := by
    simp only [hmin] at hsup
    rw [integral_div, div_le_iff₀ h1C]
    calc _ ≤ M₀ * (1 + C₃) := hsup.trans hbar0
      _ = M₀ / 2 * (2 * (1 + C₃)) := by ring
  have hmain : ENNReal.ofReal M₀ ≤
      (∫⁻ ω, G.indicator (fun ω => ENNReal.ofReal (rsTest κ r (U T ω))) ω ∂P) +
        ENNReal.ofReal (M₀ / 2) := by
    calc ENNReal.ofReal M₀ = ∫⁻ ω, ENNReal.ofReal (rsTest κ r (U (σ ω) ω)) ∂P := by
          rw [← hint1, ofReal_integral_eq_lintegral_ofReal hrsi
            (ae_of_all _ fun ω => genTest_nonneg _ _ _ (hKO (hKσ ω)))]
      _ ≤ ∫⁻ ω, (G.indicator (fun ω => ENNReal.ofReal (rsTest κ r (U T ω))) ω +
            ENNReal.ofReal (barTest κ r η d C₂ C₃ (U (σ ω) ω) / (2 * (1 + C₃)))) ∂P :=
          lintegral_mono hpt
      _ = _ := lintegral_add_right _ ((hbarm.comp hUσm).div_const _).ennreal_ofReal
      _ ≤ _ := by
          gcongr
          rw [← ofReal_integral_eq_lintegral_ofReal (hbari.div_const _)
            (ae_of_all _ fun ω => div_nonneg (hbarnn _ (hKσ ω)) h1C.le)]
          exact ENNReal.ofReal_le_ofReal hint2
  have h2 : ENNReal.ofReal M₀ = ENNReal.ofReal (M₀ / 2) + ENNReal.ofReal (M₀ / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [h2] at hmain
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hmain

/-- **Admissible parameters exist.** -/
theorem exists_params {κ r : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (hr0 : 0 < r) (hr : r < 1 / 2) :
    ∃ δ Λ : ℝ, 0 < δ ∧ δ < 1 ∧ rsLam κ r + rsZeta κ r < 2 - 2 * δ ∧ 1 ≤ Λ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsPreBrownianReal B P → (∀ ω, Continuous (B · ω)) → (∀ t, Measurable (B t)) →
        (∀ ω, B 0 ω = 0) → ∀ T : ℝ≥0, (T : ℝ) ≤ 2 → ∀ y : ℝ, 0 < y → y ≤ 1 →
        ENNReal.ofReal (y ^ rsZeta κ r / 2) ≤
          ∫⁻ ω, {ω | GoodRev Λ δ (drive κ B ω) T (y * Complex.I)}.indicator
            (fun ω => ENNReal.ofReal (rsTest κ r (rsProc κ B (y * Complex.I) T ω))) ω ∂P := by
  have hq := lam_add_zeta_lt hκ hκ8 hr0 hr
  set q := rsLam κ r + rsZeta κ r with hqdef
  set δ := min ((8 - κ) / 8) ((2 - q) / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδa : δ ≤ (8 - κ) / 8 := min_le_left _ _
  have hδb : δ ≤ (2 - q) / 4 := min_le_right _ _
  set η := min 1 ((8 - κ) / (4 * κ)) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hηb : 2 * κ * η ≤ (8 - κ) / 2 := by
    have h : η ≤ (8 - κ) / (4 * κ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  set d := 2 * η * δ with hd
  have hd0 : 0 < d := by positivity
  set C₂ := (2 * d + κ * η) / (2 * d) with hC₂
  set C₃ := C₂ * 3 ^ d with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  set Λ := (2 * (1 + C₃)) ^ (1 / (2 * η)) with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow (by linarith) (by positivity)
  refine ⟨δ, Λ, hδ0, by linarith, by linarith, hΛ1, ?_⟩
  intro Ω _ P B hB hBc hBm hB0 T hT y hy hy1
  refine good_mass_aux hB hBc hBm hB0 hκ hr0 hη0 (min_le_left _ _) hd0 ?_ hC₂ hC₃ (by linarith)
    hd hΛ1 ?_ T hT hy hy1
  · have h1 : 4 * δ ≤ 8 + κ - 4 * κ * r - 2 * κ * η := by nlinarith
    calc 2 * d = η * (4 * δ) := by rw [hd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hη0.le
  · have hb : 0 ≤ 2 * (1 + C₃) := by positivity
    rw [hΛ, ← Real.rpow_natCast, ← Real.rpow_mul hb, ← Real.rpow_mul hb]
    have e : 1 / (2 * η) * ((2 : ℕ) : ℝ) * η = 1 := by push_cast; field_simp
    rw [e, Real.rpow_one]

end IGBlueprint.Lib.ExtBeffara
