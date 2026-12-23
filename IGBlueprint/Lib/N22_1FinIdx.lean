import IGBlueprint.Lib.N22_1FinCG
import IGBlueprint.Lib.N22_1FinGreenB

/-!
# Node 22.1: the integer of a plane field relative to its conditional mean

Let `h` be a field modulo `r` whose conditional characters, given a record, are those of a Green
field with mean `M` on the complement `A` of a connected closed set through the origin and another
point. The unit tests `nearTest n` at the origin have vanishing conditional variance, so
`(rep h - M)(nearTest n)` converges almost surely to an integer multiple of `r` (`exists_index`).
After subtraction of this multiple the difference is conditionally centred Gaussian on *every*
test, of any mass (`cg_index`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric QuantumZipper

/-- the complement of a connected closed set through the origin and another point -/
structure Pit (A : Set ℂ) : Prop where
  closed : IsClosed Aᶜ
  conn : IsConnected Aᶜ
  zero : (0 : ℂ) ∈ Aᶜ
  pt : ∃ z ∈ Aᶜ, z ≠ 0
  ne : A.Nonempty

namespace Pit

variable {A : Set ℂ}

def op (h : Pit A) : Opens ℂ := ⟨A, isClosed_compl_iff.1 h.closed⟩

theorem anch (h : Pit A) : Anch h.op := by
  have h1 := anch_compl h.closed h.conn h.zero h.pt
  have e : (⟨Aᶜᶜ, h.closed.isOpen_compl⟩ : Opens ℂ) = h.op := Opens.ext (compl_compl A)
  rwa [e] at h1

theorem near (h : Pit A) : ∃ N : ℕ, ∀ n ≥ N,
    greenCov A (nearTest n) (nearTest n) ≤ (4 ^ n : ℝ)⁻¹ * (8 * π ^ 3 * bcost) := by
  obtain ⟨z, hz, hz0⟩ := h.pt
  have hR : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / ‖z‖ ^ 2) (show (1 : ℝ) < 4 by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  refine gc_near (A := h.op) h.anch h.ne h.closed h.conn h.zero hR ⟨z, hz, le_rfl⟩
    (compl_compl A).symm ?_
  have h1 : (4 : ℝ) ^ N ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
  exact (div_le_iff₀ (by positivity)).1 (hN.le.trans h1)

theorem summ (h : Pit A) (c : ℝ) :
    ∑' n, ENNReal.ofReal (c * greenCov A (nearTest n) (nearTest n)) < ⊤ := by
  obtain ⟨N, hN⟩ := h.near
  have hpi := Real.pi_pos
  have hs : Summable fun n => c * greenCov A (nearTest n) (nearTest n) := by
    refine Summable.mul_left c ?_
    have hg : Summable fun n : ℕ => (4 ^ n : ℝ)⁻¹ * (8 * π ^ 3 * bcost) := by
      refine Summable.mul_right _ ?_
      simpa using summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
    refine hg.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (Real.norm_of_nonneg (gc_nonneg (A := h.op) h.anch h.ne _)).le.trans (hN n hn)
  exact hs.tsum_ofReal_lt_top

theorem near_zero (h : Pit A) :
    Tendsto (fun n => greenCov A (nearTest n) (nearTest n)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := h.near
  have hg : Tendsto (fun n : ℕ => (4 ^ n : ℝ)⁻¹ * (8 * π ^ 3 * bcost)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 := h1.mul_const (8 * π ^ 3 * bcost)
    simpa using h2
  refine squeeze_zero' (Eventually.of_forall fun n => gc_nonneg (A := h.op) h.anch h.ne _) ?_ hg
  filter_upwards [eventually_ge_atTop N] with n hn using hN n hn

end Pit

/-! ### The nearest integer of a sequence -/

/-- the integer nearest to the limit of `z / r` -/
def nIdx (r : ℝ) (z : ℕ → ℝ) : ℤ := round (limsup z atTop / r)

theorem nIdx_eq {r : ℝ} (hr : 0 < r) {z : ℕ → ℝ} {k : ℤ} (h : Tendsto z atTop (𝓝 (r * k))) :
    nIdx r z = k := by
  unfold nIdx
  rw [h.limsup_eq, mul_div_cancel_left₀ _ hr.ne', round_intCast]

theorem measurable_nIdx (r : ℝ) : Measurable (nIdx r) := by
  unfold nIdx
  have h : Measurable fun z : ℕ → ℝ => limsup z atTop :=
    Measurable.limsup fun n => measurable_pi_apply n
  simp only [round_eq]
  exact ((h.div_const r).add_const _).floor

theorem exists_int_lim {r : ℝ} (hr : 0 < r) {z : ℕ → ℝ}
    (h1 : Tendsto (fun n => 1 - Real.cos (2 * π / r * z n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => z (n + 1) - z n) atTop (𝓝 0)) :
    ∃ k : ℤ, Tendsto z atTop (𝓝 (r * k)) := by
  have hpi := Real.pi_pos
  set x : ℕ → ℝ := fun n => z n / r with hx
  have hd : ∀ n, 8 * (x n - round (x n)) ^ 2 ≤ 1 - Real.cos (2 * π / r * z n) := by
    intro n
    set y := x n - round (x n) with hy
    have hy2 : |y| ≤ 1 / 2 := abs_sub_round (x n)
    have e1 : Real.cos (2 * π / r * z n) = Real.cos (2 * (π * y)) := by
      have : 2 * π / r * z n = 2 * (π * y) + round (x n) * (2 * π) := by
        rw [hy, hx]; field_simp; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    rw [e1, Real.cos_two_mul, Real.cos_sq']
    have h3 : 2 * |y| ≤ |Real.sin (π * y)| := by
      have h4 := Real.mul_abs_le_abs_sin (x := π * y) (by
        rw [abs_mul, abs_of_pos hpi]; nlinarith)
      rw [abs_mul, abs_of_pos hpi] at h4
      calc 2 * |y| = 2 / π * (π * |y|) := by field_simp
        _ ≤ _ := h4
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, sq_abs, sq_abs] at h5
    nlinarith
  have hy0 : Tendsto (fun n => x n - round (x n)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => (x n - round (x n)) ^ 2) atTop (𝓝 0) := by
      have h4 := h1.div_const 8
      rw [zero_div] at h4
      exact squeeze_zero (fun n => sq_nonneg _) (fun n => by linarith [hd n]) h4
    have h6 := h3.sqrt
    rw [Real.sqrt_zero] at h6
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 (h6.congr fun n => Real.sqrt_sq_eq_abs _)
  have hx2 : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 0) := by
    have h3 := h2.div_const r
    rw [zero_div] at h3
    exact h3.congr fun n => by rw [hx]; ring
  have hint : ∀ᶠ n in atTop, round (x (n + 1)) = round (x n) := by
    have h3 : Tendsto (fun n => (round (x (n + 1)) : ℝ) - round (x n)) atTop (𝓝 0) := by
      have h4 := (hx2.sub (hy0.comp (tendsto_add_atTop_nat 1))).add hy0
      simp only [sub_zero, add_zero] at h4
      exact h4.congr fun n => by simp only [Function.comp_apply]; ring
    have h5 := (Metric.tendsto_atTop.1 h3) 1 one_pos
    obtain ⟨N, hN⟩ := h5
    filter_upwards [eventually_ge_atTop N] with n hn
    have h6 := hN n hn
    rw [Real.dist_0_eq_abs] at h6
    have h7 : |round (x (n + 1)) - round (x n)| < 1 := by exact_mod_cast h6
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h7)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hint
  have hc : ∀ n ≥ N, round (x n) = round (x N) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hN n hn, ih]
  refine ⟨round (x N), ?_⟩
  have h7 : Tendsto x atTop (𝓝 (round (x N))) := by
    have h8 := hy0.add_const (round (x N) : ℝ)
    rw [zero_add] at h8
    refine h8.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hc n hn]; ring
  have h9 := h7.const_mul r
  exact h9.congr fun n => by rw [hx]; field_simp

/-! ### Conditional characters -/

variable {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Ω → H} {r : ℝ}

theorem aesm_of_known {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hk : ∀ B, MeasurableSet B → Known P (readSigma P F) (X ⁻¹' B)) :
    AEStronglyMeasurable[readSigma P F] X P := by
  refine ⟨hX.mk X, ?_, hX.ae_eq_mk⟩
  refine Measurable.stronglyMeasurable ?_
  intro B hB
  obtain ⟨C, hC, h1⟩ := known_read (hk B hB)
  refine mem_readSigma.2 ⟨hX.measurable_mk hB, C, hC, ?_⟩
  filter_upwards [h1, hX.ae_eq_mk] with ω h2 h3
  rw [← h2]
  simp only [mem_preimage, h3]

variable {h : Ω → WPField r} {M : Ω → PlaneField} {A : Ω → Set ℂ}

theorem mean_aesm (hM : ModGreenGiven P (readSigma P F) h M A) (φ : TestC) :
    AEStronglyMeasurable[readSigma P F] (fun ω => M ω φ) P := by
  have hp : Measurable fun g : PlaneField => g φ := LQGMetric.GFFInv.measurable_pair φ
  exact aesm_of_known (hp.comp_aemeasurable hM.1) fun B hB => hM.2.1 _ (hp hB)

/-- the difference of the canonical lift and the mean -/
def dif (h : Ω → WPField r) (M : Ω → PlaneField) (φ : TestC) (ω : Ω) : ℝ := (h ω).rep φ - M ω φ

theorem aemeasurable_dif (hr : 0 < r) (hh : AEMeasurable h P)
    (hM : ModGreenGiven P (readSigma P F) h M A) (φ : TestC) : AEMeasurable (dif h M φ) P :=
  (((LQGMetric.GFFInv.measurable_pair φ).comp (N21_2.measurable_rep hr)).comp_aemeasurable hh).sub
    ((mean_aesm hM φ).mono (N21_3.readSigma_le P F)).aemeasurable

theorem cis_sub' (a b : ℝ) : cis (a - b) = cis (-b) * cis a := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem norm_charGaussian (m v : ℝ) : ‖charGaussian m v‖ = Real.exp (-(v / 2)) := by
  unfold charGaussian
  rw [Complex.norm_exp]
  simp

theorem green_aesm (hM : ModGreenGiven P (readSigma P F) h M A) {φ : TestC} (hφ : resonant r φ) :
    AEStronglyMeasurable[readSigma P F] (fun ω => greenCov (A ω) φ φ) P := by
  have h1 : StronglyMeasurable[readSigma P F]
      (condExp (readSigma P F) P fun ω => (h ω).character φ) := stronglyMeasurable_condExp
  refine ⟨fun ω => -2 * Real.log ‖condExp (readSigma P F) P (fun ω => (h ω).character φ) ω‖,
    ?_, ?_⟩
  · exact ((Real.measurable_log.comp h1.norm.measurable).const_mul (-2)).stronglyMeasurable
  · filter_upwards [hM.2.2 φ hφ] with ω hω
    rw [hω, norm_charGaussian, Real.log_exp]; ring

/-- **The characters of the difference at a resonant test.** -/
theorem dif_char (hr : 0 < r) (hh : AEMeasurable h P)
    (hM : ModGreenGiven P (readSigma P F) h M A) {φ : TestC} (hφ : resonant r φ) {S : Set Ω}
    (hS : MeasurableSet[readSigma P F] S) :
    ∫ ω in S, cis (dif h M φ ω) ∂P =
      ∫ ω in S, ((Real.exp (-(greenCov (A ω) φ φ / 2)) : ℝ) : ℂ) ∂P := by
  have hG := N21_3.readSigma_le P F
  have hu : AEStronglyMeasurable[readSigma P F] (fun ω => cis (-(M ω φ))) P := by
    have hc : Continuous fun x : ℝ => cis (-x) := continuous_cis'.comp continuous_neg
    exact hc.comp_aestronglyMeasurable (mean_aesm hM φ)
  have hchm : AEStronglyMeasurable (fun ω => (h ω).character φ) P :=
    ((N21_2.measurable_character hr hφ).comp_aemeasurable hh).aestronglyMeasurable
  have hch : Integrable (fun ω => (h ω).character φ) P :=
    Integrable.of_bound hchm 1 (Eventually.of_forall fun ω => (norm_character _ _).le)
  have e1 : ∀ ω, cis (dif h M φ ω) =
      ContinuousLinearMap.mul ℝ ℂ (cis (-(M ω φ))) ((h ω).character φ) := fun ω => cis_sub' _ _
  have hprod : Integrable (fun ω => ContinuousLinearMap.mul ℝ ℂ (cis (-(M ω φ)))
      ((h ω).character φ)) P := by
    refine Integrable.of_bound ((hu.mono hG).mul hchm) 1 (Eventually.of_forall fun ω => ?_)
    rw [← e1]; exact (norm_cis1 _).le
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hu hprod hch
  simp only [e1]
  rw [← setIntegral_condExp hG hprod hS]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hpull, hM.2.2 φ hφ] with ω h1 h2
  rw [h1, h2]
  show cis (-(M ω φ)) * charGaussian (M ω φ) _ = _
  unfold cis charGaussian
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast; ring

theorem dif_smul (c : ℝ) (φ : TestC) (ω : Ω) : dif h M (c • φ) ω = c * dif h M φ ω := by
  unfold dif
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

theorem dif_add (φ ψ : TestC) (ω : Ω) : dif h M (φ + ψ) ω = dif h M φ ω + dif h M ψ ω := by
  unfold dif
  rw [map_add, map_add]; ring

theorem dif_sub (φ ψ : TestC) (ω : Ω) : dif h M (φ - ψ) ω = dif h M φ ω - dif h M ψ ω := by
  unfold dif
  rw [map_sub, map_sub]; ring

theorem gc_smul' {A : Set ℂ} (hA : Pit A) (c : ℝ) (φ : TestC) :
    greenCov A (c • φ : TestC) (c • φ : TestC) = c ^ 2 * greenCov A φ φ := by
  have h1 := gc_self (A := hA.op) hA.anch
  refine (h1 (c • φ)).trans (Eq.trans ?_ (congrArg (c ^ 2 * ·) (h1 φ)).symm)
  rw [rz_smul hA.anch hA.ne, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem mass_smul' (c : ℝ) (φ : TestC) : mass (c • φ) = c * mass φ := by
  rw [N21_2Fin.mass_eq, map_smul, ← N21_2Fin.mass_eq, smul_eq_mul]

theorem mass_sub' (φ ψ : TestC) : mass (φ - ψ) = mass φ - mass ψ := by
  rw [N21_2Fin.mass_eq, map_sub, ← N21_2Fin.mass_eq, ← N21_2Fin.mass_eq]

/-- Mass zero tests. -/
theorem cg_zero (hr : 0 < r) (hh : AEMeasurable h P) (hM : ModGreenGiven P (readSigma P F) h M A)
    (hA : ∀ᵐ ω ∂P, Pit (A ω)) {φ : TestC} (hφ : mass φ = 0) :
    CG P (readSigma P F) (dif h M φ) fun ω => greenCov (A ω) φ φ := by
  refine ⟨aemeasurable_dif hr hh hM φ, green_aesm hM (resonant_of_mass hφ), ?_, fun s S hS => ?_⟩
  · filter_upwards [hA] with ω hω using gc_nonneg (A := hω.op) hω.anch hω.ne φ
  · have h1 := dif_char hr hh hM (φ := s • φ)
      (resonant_of_mass (by rw [mass_smul', hφ, mul_zero])) hS
    simp only [dif_smul] at h1
    rw [h1]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hA] with ω hω
    rw [gc_smul' hω]

/-- **The integer of the field relative to its mean.** -/
theorem exists_index (hr : 0 < r) (hh : AEMeasurable h P)
    (hM : ModGreenGiven P (readSigma P F) h M A) (hA : ∀ᵐ ω ∂P, Pit (A ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => dif h M (nearTest n) ω) atTop
      (𝓝 (r * nIdx r fun n => dif h M (nearTest n) ω)) := by
  have hG := N21_3.readSigma_le P F
  have hpi := Real.pi_pos
  set c := 2 * π / r with hc
  have hres : ∀ n, resonant r (c • nearTest n) := fun n =>
    ⟨1, by rw [mass_smul', mass_nearTest, hc]; field_simp; simp⟩
  -- the class modulo `r`
  have h1 : ∀ᵐ ω ∂P, Tendsto (fun n => 1 - Real.cos (c * dif h M (nearTest n) ω)) atTop (𝓝 0) := by
    refine tendsto_zero_of_cond hG (v := fun n ω => greenCov (A ω) (c • nearTest n : TestC)
      (c • nearTest n : TestC)) (fun n => ?_) (fun n ω => ?_) (fun n => green_aesm hM (hres n))
      (fun n S hS => ?_) ?_
    · exact (Real.measurable_cos.comp_aemeasurable
        ((aemeasurable_dif hr hh hM _).const_mul _)).const_sub 1
    · linarith [Real.cos_le_one (c * dif h M (nearTest n) ω)]
    · have hv := ((green_aesm hM (hres n)).mono hG).aemeasurable
      have hnn : ∀ᵐ ω ∂P, 0 ≤ greenCov (A ω) (c • nearTest n : TestC) (c • nearTest n : TestC) := by
        filter_upwards [hA] with ω hω using gc_nonneg (A := hω.op) hω.anch hω.ne _
      have e := congrArg Complex.re (dif_char hr hh hM (hres n) hS)
      simp only [dif_smul] at e
      have i1 : Integrable (fun ω => cis (c * dif h M (nearTest n) ω)) (P.restrict S) :=
        Integrable.of_bound ((continuous_cis'.measurable.comp_aemeasurable
          ((aemeasurable_dif hr hh hM _).const_mul c)).aestronglyMeasurable.restrict) 1
          (Eventually.of_forall fun ω => (norm_cis1 _).le)
      have i2 : Integrable (fun ω => Real.exp (-(greenCov (A ω) (c • nearTest n : TestC)
          (c • nearTest n : TestC) / 2))) (P.restrict S) := by
        refine Integrable.of_bound (C := 1) ((Real.measurable_exp.comp_aemeasurable
          (hv.div_const 2).neg).aestronglyMeasurable).restrict ?_
        filter_upwards [ae_restrict_of_ae hnn] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by linarith)
      have e1 : (∫ ω in S, cis (c * dif h M (nearTest n) ω) ∂P).re =
          ∫ ω in S, Real.cos (c * dif h M (nearTest n) ω) ∂P :=
        (integral_re i1).symm.trans (integral_congr_ae (Eventually.of_forall fun ω => cis_re _))
      have e2 : ∫ ω in S, ((Real.exp (-(greenCov (A ω) (c • nearTest n : TestC)
          (c • nearTest n : TestC) / 2)) : ℝ) : ℂ) ∂P = ((∫ ω in S,
          Real.exp (-(greenCov (A ω) (c • nearTest n : TestC) (c • nearTest n : TestC) / 2)) ∂P
            : ℝ) : ℂ) := integral_ofReal
      rw [e1, e2, Complex.ofReal_re] at e
      have i3 : Integrable (fun ω => Real.cos (c * dif h M (nearTest n) ω)) (P.restrict S) :=
        i1.re.congr (Eventually.of_forall fun ω => cis_re _)
      have e3 : ∫ ω in S, (1 - Real.cos (c * dif h M (nearTest n) ω)) ∂P =
          ∫ ω in S, (1 - Real.exp (-(greenCov (A ω) (c • nearTest n : TestC)
            (c • nearTest n : TestC) / 2))) ∂P := by
        rw [integral_sub (integrable_const _) i3, integral_sub (integrable_const _) i2, e]
      have t1 := ofReal_integral_eq_lintegral_ofReal
        (f := fun ω => 1 - Real.cos (c * dif h M (nearTest n) ω)) (μ := P.restrict S)
        ((integrable_const _).sub i3) (Eventually.of_forall fun ω => by
          show (0 : ℝ) ≤ 1 - _
          linarith [Real.cos_le_one (c * dif h M (nearTest n) ω)])
      have t2 := ofReal_integral_eq_lintegral_ofReal
        (f := fun ω => 1 - Real.exp (-(greenCov (A ω) (c • nearTest n : TestC)
            (c • nearTest n : TestC) / 2))) (μ := P.restrict S)
        ((integrable_const _).sub i2) (by
          filter_upwards [ae_restrict_of_ae hnn] with ω hω
          have := Real.exp_le_one_iff.2 (show -(greenCov (A ω) (c • nearTest n : TestC)
            (c • nearTest n : TestC) / 2) ≤ 0 by linarith)
          show (0 : ℝ) ≤ 1 - _
          linarith)
      rw [← t1, e3, t2]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hnn] with ω hω
      refine ENNReal.ofReal_le_ofReal ?_
      have := Real.add_one_le_exp (-(greenCov (A ω) (c • nearTest n : TestC)
        (c • nearTest n : TestC) / 2))
      show 1 - _ ≤ _
      linarith
    · filter_upwards [hA] with ω hω
      simp only [gc_smul' hω]
      exact hω.summ _
  -- consecutive differences
  have h2 : ∀ᵐ ω ∂P, Tendsto (fun n => dif h M (nearTest (n + 1) - nearTest n) ω) atTop (𝓝 0) := by
    refine CG.tendsto_zero hG (fun n => cg_zero hr hh hM hA (by
      rw [mass_sub', mass_nearTest, mass_nearTest, sub_self])) ?_
    filter_upwards [hA] with ω hω
    have hle : ∀ n, greenCov (A ω) (nearTest (n + 1) - nearTest n : TestC)
        (nearTest (n + 1) - nearTest n : TestC) ≤
        2 * greenCov (A ω) (nearTest (n + 1)) (nearTest (n + 1)) +
          2 * greenCov (A ω) (nearTest n) (nearTest n) := fun n => by
      have h3 := gc_add_le (A := hω.op) hω.anch hω.ne (nearTest (n + 1)) (-nearTest n)
      have h4 := gc_neg (A := hω.op) hω.anch hω.ne (nearTest n)
      rw [← sub_eq_add_neg] at h3
      exact h3.trans (by rw [h4]; exact le_rfl)
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n =>
      (ENNReal.ofReal_le_ofReal (hle n)).trans ENNReal.ofReal_add_le) ?_
    rw [ENNReal.tsum_add]
    refine ENNReal.add_lt_top.2 ⟨?_, hω.summ 2⟩
    exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective
      (add_left_injective 1) fun n => ENNReal.ofReal
        (2 * greenCov (A ω) (nearTest n) (nearTest n))) (hω.summ 2)
  filter_upwards [h1, h2] with ω h3 h4
  simp only [dif_sub] at h4
  obtain ⟨k, hk⟩ := exists_int_lim hr (z := fun n => dif h M (nearTest n) ω) h3 h4
  rwa [nIdx_eq hr hk]

/-- **After subtraction of the integer all tests are conditionally Gaussian.** -/
theorem cg_index (hr : 0 < r) (hh : AEMeasurable h P)
    (hM : ModGreenGiven P (readSigma P F) h M A) (hA : ∀ᵐ ω ∂P, Pit (A ω)) (φ : TestC) :
    CG P (readSigma P F)
      (fun ω => dif h M φ ω - r * nIdx r (fun n => dif h M (nearTest n) ω) * mass φ)
      fun ω => greenCov (A ω) φ φ := by
  have hG := N21_3.readSigma_le P F
  refine CG.lim hG (fun n => cg_zero hr hh hM hA (φ := φ - mass φ • nearTest n) (by
    rw [mass_sub', mass_smul', mass_nearTest, mul_one, sub_self])) ?_ ?_
  · filter_upwards [exists_index hr hh hM hA] with ω hω
    simp only [dif_sub, dif_smul]
    have := (hω.const_mul (mass φ)).const_sub (dif h M φ ω)
    convert this using 2
    ring
  · filter_upwards [hA] with ω hω
    have h1 : Tendsto (fun n => rz hω.op (φ - mass φ • nearTest n)) atTop (𝓝 (rz hω.op φ)) := by
      have h2 : Tendsto (fun n => rz hω.op (nearTest n)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h3 := hω.near_zero.sqrt
        rw [Real.sqrt_zero] at h3
        refine h3.congr fun n => ?_
        have h4 := gc_self (A := hω.op) hω.anch (nearTest n)
        exact (congrArg Real.sqrt h4).trans (Real.sqrt_sq (norm_nonneg _))
      have h5 := (h2.const_smul (mass φ)).const_sub (rz hω.op φ)
      rw [smul_zero, sub_zero] at h5
      refine h5.congr fun n => ?_
      rw [rz_sub hω.anch hω.ne, rz_smul hω.anch hω.ne]
    have h6 := (h1.norm.pow 2)
    have h7 := gc_self (A := hω.op) hω.anch
    rw [show greenCov (A ω) φ φ = _ from h7 φ]
    exact h6.congr fun n => (h7 _).symm

end IGBlueprint.Lib.N22_1Fin
