import IGBlueprint.Lib.N30_2FinC1Var
import IGBlueprint.Lib.N26_2X
import IGBlueprint.Lib.N26_2E
import IGBlueprint.Lib.N30_2FinFine

/-!
# Node 30.2, step C1: the logarithmic bound of the mean in the plane

The proof of `N26_2.ae_scale_bound` and `N26_2.E1` with the normalized mean `nf M`: its exponential moments against the
normalized bumps are bounded by the variances of `bump_var`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_2FinC1
open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovZB
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest)

/-! ### The normalized mean -/

theorem measurable_nf : Measurable nf :=
  InteractingSLE.Sobolev.measurable_distOn_iff.2 fun φ => by
    simp_rw [nf_apply]; exact measurable_distOn_apply (ctr φ).1

theorem nf_harm {T : PlaneField} {B : Set ℂ} (hT : HarmonicDist T B) : HarmonicDist (nf T) B :=
  N30_2Ker.harmonicDist_shift hT _

theorem nf_value {T : PlaneField} {B : Set ℂ} (hB : IsOpen B) (hT : HarmonicDist T B) {w : ℂ} (hw : w ∈ B) :
    hvalue (nf T) w = hvalue T w + -T (unitTest ⊤) :=
  N30_2Fin.HD.value_shift hB (subset_univ _) hT _ hw

/-- The value of the bump field is the pairing with the normalized bump. -/
theorem bumpField_nbp {Q : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hQ : cthickening δ Q ⊆ points (⊤ : Window)) (T : PlaneField)
    {y : ℂ} (hy : y ∈ Q) : N26_2.bumpField Q hδ hQ T y = T (nbp y hδ) := by
  rw [N26_2.bumpField, dite_eq_left hy, nbp, map_smul, smul_eq_mul, div_eq_inv_mul]

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ℝ} {h M : Ω → PlaneField} {A : Ω → Window} {K : Ω → Set ℂ}

omit [IsProbabilityMeasure P] in
theorem Pl.nfm (H : Pl G P r h M A) : AEMeasurable (fun x => nf (M x)) P :=
  measurable_nf.comp_aemeasurable H.hs.2.1

/-- **The logarithmic bound on a ball.** -/
theorem Pl.log_ball (H : Pl G P r h M A) (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ HarmonicDist (M x) (K x)ᶜ) (k : ℕ) :
    ∀ᵐ x ∂P, N26_2.logBound (hvalue (nf (M x))) (closedBall 0 k) (K x) := by
  obtain ⟨C, hC, hV⟩ := bump_var
  set L : Set ℂ := closedBall 0 k with hL
  set Q : Set ℂ := closedBall 0 (k + 1) with hQ
  have hQc : IsCompact Q := isCompact_closedBall _ _
  have hδ : ∀ n : ℕ, 0 < 1 * (1 / 2 : ℝ) ^ n := fun n => by positivity
  have hδle : ∀ n : ℕ, 1 * (1 / 2 : ℝ) ^ n ≤ 1 := fun n =>
    mul_le_of_le_one_right zero_le_one (pow_le_one₀ (by norm_num) (by norm_num))
  have hQn : ∀ n : ℕ, cthickening (1 * (1 / 2) ^ n) Q ⊆ points (⊤ : Window) := fun n => subset_univ _
  have hMa := H.nfm
  set F : ℕ → Ω × ℂ → ℝ := fun n p => N26_2.bumpField Q (hδ n) (hQn n) (hMa.mk _ p.1) p.2 with hF
  have hFm : ∀ n, Measurable (F n) := fun n => N26_2.measurable_bumpField hQc (hδ n) (hQn n) hMa.measurable_mk
  have hmom : ∀ n : ℕ, ∀ y ∈ Q, ∫⁻ ω, ENNReal.ofReal (Real.exp |F n (ω, y)|) ∂P ≤
      ENNReal.ofReal (Real.exp (C / 2 * n + (Real.log 2 + C * (k + 1) / 2))) := by
    intro n y hy
    have e : (fun ω => ENNReal.ofReal (Real.exp |F n (ω, y)|)) =ᵐ[P]
        fun ω => ENNReal.ofReal (Real.exp |1 * nf (M ω) (nbp y (hδ n))|) := by
      filter_upwards [hMa.ae_eq_mk] with ω hω
      simp only [hF]
      rw [bumpField_nbp (hδ n) (hQn n) _ hy, ← hω, one_mul (nf (M ω) _)]
    rw [lintegral_congr_ae e]
    refine (H.expo (nbp y (hδ n)) 1).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hT : (1 : ℝ) ≤ k + 1 + n := by
      have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hy' : ‖y‖ ≤ Real.exp (k + 1 + n) := by
      have h1 := mem_closedBall_zero_iff.1 hy
      have h2 := Real.add_one_le_exp ((k : ℝ) + 1 + n)
      have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hd1 : Real.exp (-((k : ℝ) + 1 + n)) ≤ 1 * (1 / 2) ^ n := by
      have h1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have h2 : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
      rw [one_mul]
      refine (Real.exp_le_exp.2 ?_).trans (h2.trans_le (pow_le_pow_left₀ (Real.exp_pos _).le h1 n))
      have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h4 := hV _ hT y _ (hδ n) hy' hd1 ((hδle n).trans (Real.one_le_exp (by linarith)))
    rw [show C / 2 * n + (Real.log 2 + C * (k + 1) / 2) = Real.log 2 + C * (k + 1 + n) / 2 by ring,
      Real.exp_add, Real.exp_log (by norm_num)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    linarith
  have hBC := N26_2.ae_eventually_lintegral_lt hFm (S := fun _ => Q) (hQc.measure_lt_top.ne) (fun _ => le_rfl) hmom
  filter_upwards [hBC, hK, hMa.ae_eq_mk] with x hx hKx hMx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  have hVo : IsOpen (K x)ᶜ := hKx.1.isClosed.isOpen_compl
  obtain ⟨g, hg, hrep⟩ := nf_harm hKx.2
  refine N26_2.logBound_of_scale (N := N) (δ₀ := 1) (α := (Real.log 2 + C * (k + 1) / 2) + Real.log (expNegInvGlue 1) -
    Real.log bumpMass) (β := C / 2 + 1 - 2 * Real.log (1 / 2)) hKx.1.isClosed one_pos fun n hn z hz hzK => ?_
  have hball : ∀ y ∈ closedBall z (2 * (1 * (1 / 2) ^ n)), y ∈ (K x)ᶜ := by
    intro y hy hyK
    have := hzK y hyK
    rw [mem_closedBall, dist_comm] at hy
    linarith
  have hBV : closedBall z (1 * (1 / 2) ^ n) ⊆ (K x)ᶜ := fun y hy =>
    hball y (closedBall_subset_closedBall (by linarith [hδ n]) hy)
  have hBQ : closedBall z (1 * (1 / 2) ^ n) ⊆ Q := fun y hy => by
    rw [hQ, mem_closedBall_zero_iff]
    have h1 := mem_closedBall_zero_iff.1 hz
    have h2 : ‖y - z‖ ≤ 1 := (mem_closedBall_iff_norm.1 hy).trans (hδle n)
    have h3 := norm_add_le (y - z) z
    rw [sub_add_cancel] at h3; linarith
  have hFg : ∀ y ∈ closedBall z (1 * (1 / 2) ^ n), F n (x, y) = g y := by
    intro y hy
    simp only [hF]
    rw [← hMx]
    refine N26_2.bumpField_eq (hδ n) (hQn n) hVo hg hrep (hBQ hy) fun w hw => hball w ?_
    rw [mem_closedBall] at hy hw ⊢
    linarith [dist_triangle w y z]
  have hb := N26_2.abs_le_of_lintegral hVo hg (hδ n) hBV hBQ (F := fun y => F n (x, y)) hFg (hN n hn).le
  have hlog : Real.log ((1 * (1 / 2) ^ n) ^ 2 * bumpMass) = 2 * n * Real.log (1 / 2) + Real.log bumpMass := by
    rw [Real.log_mul (by positivity) bumpMass_pos.ne', Real.log_pow, one_mul, Real.log_pow]
    push_cast; ring
  rw [N26_2.hvalue_eq hVo (subset_univ _) hg hrep (hball z (mem_closedBall_self (by linarith [hδ n])))]
  linarith

/-- **The field `log`.** -/
theorem Pl.log (H : Pl G P r h M A) (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ HarmonicDist (M x) (K x)ᶜ) :
    ∀ᵐ x ∂P, ∀ L, IsCompact L → ∀ g r, bankChart (K x)ᶜ r g → MapsTo g (halfDisk r) L →
      chartBound (hvalue (M x) ∘ g) r := by
  filter_upwards [ae_all_iff.2 (H.log_ball hK), hK] with x hx hKx L hL g r hg hmap
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  obtain ⟨k, hk⟩ := exists_nat_ge R
  have hmem : ∀ z ∈ halfDisk r, g z ∈ (K x)ᶜ := fun z hz => hg.2.2.2.1 hz
  have h1 : chartBound (hvalue (nf (M x)) ∘ g) r :=
    N26_2.chartBound_of_logBound' (hx k) hg.2.1 hg.2.2.1 fun z hz =>
      ⟨closedBall_subset_closedBall hk (hR (hmap hz)), hmem z hz⟩
  have h2 : chartBound (fun _ => 0) r := fun u _ => ⟨1, one_pos, fun z _ => by
    rw [abs_zero, one_mul]; have := le_max_left 0 (-Real.log z.im); linarith⟩
  refine N30_2Fin.chartBound_of (c := M x (unitTest ⊤)) h1 h2 fun w hw => ?_
  show hvalue (M x) (g w) = hvalue (nf (M x)) (g w) - 0 + _
  rw [nf_value hKx.1.isClosed.isOpen_compl hKx.2 (hmem w hw)]; ring

end IGBlueprint.Lib.N30_2FinC1
