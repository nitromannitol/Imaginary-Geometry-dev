import MoT.S03A1BT

/-!
# A1b, part W: the mollified circle as a profile

`ck a`: the unit circle, mollified at the scale `a`; the literal `circleTest x e^{-s} n` is `atScale (ck (e^s / (n+1))) x s`.
`ck_prof`: its potentials are bounded uniformly in `a ∈ (0,1]`. `ck_lam`: its self energies tend to `0` as `a → 0`. `ck_pair`: the
covariances at a fixed centre and scale converge as `a, b → 0`, with the rate `a + b`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1Fin IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1BumpScale
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

/-- The unit circle, mollified at the scale `a`. -/
def ck (a : ℝ) : ℂ → ℝ := circleKernel a (0, 1)

variable {a b : ℝ}

theorem ck_smooth (ha : 0 < a) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ck a) := circleKernel_smooth ha _

theorem ck_tsupport (ha : 0 < a) : tsupport (ck a) ⊆ Metric.closedBall 0 (1 + a) := by
  have := circleKernel_support ha (0, 1)
  rwa [abs_one] at this

theorem ck_ne (ha : 0 < a) {z : ℂ} (hz : ck a z ≠ 0) : ‖z‖ ≤ 1 + a :=
  mem_closedBall_zero_iff.1 (ck_tsupport ha (subset_tsupport _ hz))

theorem ck_dns (ha : 0 < a) (ha1 : a ≤ 1) : Dns (ck a) :=
  ⟨(ck_smooth ha).continuous, circleKernel_nonneg ha _, integral_circleKernel ha 0 1, fun z hz => (ck_ne ha hz).trans (by linarith)⟩

/-- The potential of the mollified circle. -/
theorem ck_lp (ha : 0 < a) (z : ℂ) : lp (ck a) z = ∫ u, Real.log (max 1 ‖(0 : ℂ) - (z - a • u)‖) ∂Lib.N76_1Fin.beta := by
  rw [← integral_kernel_log ha 0 one_pos z]
  exact integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)

theorem ck_lp_nonneg (ha : 0 < a) (z : ℂ) : 0 ≤ lp (ck a) z := by
  rw [ck_lp ha]; exact integral_nonneg fun u => Real.log_nonneg (le_max_left _ _)

theorem beta_ae : ∀ᵐ u ∂Lib.N76_1Fin.beta, ‖u‖ ≤ 1 := unit_bump_ae

theorem ck_lp_le (ha : 0 < a) {z : ℂ} (hz : ‖z‖ ≤ 1 + b) (hb : 0 ≤ b) : lp (ck a) z ≤ a + b := by
  rw [ck_lp ha]
  have h : ∀ᵐ u ∂Lib.N76_1Fin.beta, ‖Real.log (max 1 ‖(0 : ℂ) - (z - a • u)‖)‖ ≤ a + b := by
    filter_upwards [beta_ae] with u hu
    have h1 : ‖(0 : ℂ) - (z - a • u)‖ ≤ 1 + (a + b) := by
      rw [zero_sub, norm_neg]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ha.le]; nlinarith
    have h2 : max 1 ‖(0 : ℂ) - (z - a • u)‖ ≤ 1 + (a + b) := max_le (by linarith) h1
    have h3 : (0 : ℝ) < max 1 ‖(0 : ℂ) - (z - a • u)‖ := lt_max_of_lt_left one_pos
    rw [Real.norm_of_nonneg (Real.log_nonneg (le_max_left _ _))]
    linarith [Real.log_le_sub_one_of_pos h3]
  have h4 := norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at h4
  exact (le_abs_self _).trans h4

theorem ck_prof (ha : 0 < a) (ha1 : a ≤ 1) : Prof 204 (ck a) := by
  have hd := ck_dns ha ha1
  refine ⟨hd, fun x hx => ?_⟩
  have i1 := hd.int_log x
  have i2 : Integrable fun w => (102 : ℝ) * ck a w := hd.int.const_mul _
  have h1 : ∫ w, |Real.log ‖x - w‖| * ck a w ≤ ∫ w, (2 * (102 * ck a w) - Real.log ‖x - w‖ * ck a w) := by
    obtain ⟨M, -, hb⟩ := hd.log_aux
    refine integral_mono (hb x).1 ((i2.const_mul 2).sub i1) fun w => ?_
    by_cases hw : ck a w = 0
    · simp [hw]
    have h2 : ‖x - w‖ ≤ 102 := (norm_sub_le _ _).trans (by linarith [ck_ne ha hw])
    have h3 : Real.log ‖x - w‖ ≤ 102 := by
      rcases eq_or_lt_of_le (norm_nonneg (x - w)) with h | h
      · rw [← h, Real.log_zero]; norm_num
      · linarith [Real.log_le_sub_one_of_pos h]
    have h4 : |Real.log ‖x - w‖| ≤ 2 * 102 - Real.log ‖x - w‖ := abs_le'.2 ⟨by linarith, by linarith⟩
    calc _ ≤ (2 * 102 - Real.log ‖x - w‖) * ck a w := mul_le_mul_of_nonneg_right h4 (hd.nonneg w)
      _ = _ := by ring
  refine h1.trans ?_
  rw [integral_sub (i2.const_mul 2) i1, integral_const_mul, integral_const_mul, hd.mass]
  have : 0 ≤ ∫ w, Real.log ‖x - w‖ * ck a w := ck_lp_nonneg ha x
  linarith

theorem lam_ck (ha : 0 < a) (ha1 : a ≤ 1) {ψ : ℂ → ℝ} (hψ : Dns ψ) (h : ∀ z, ‖z‖ ≤ 1 + a → 0 ≤ lp ψ z ∧ lp ψ z ≤ a + b) :
    0 ≤ Lam (ck a) ψ 0 ∧ Lam (ck a) ψ 0 ≤ a + b := by
  have hd := ck_dns ha ha1
  have h1 := hd.avg' (F := fun z => lp ψ (0 + z)) (hd.int_lam hψ 0) (c := (a + b) / 2) (e := (a + b) / 2) fun z hz => by
    have := h z (ck_ne ha hz)
    rw [zero_add, abs_le]; constructor <;> linarith
  have h2 := abs_le.1 h1
  unfold Lam
  constructor <;> linarith [h2.1, h2.2]

/-- **The energies of the mollified circles tend to `0`.** -/
theorem ck_lam (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    |Lam (ck a) (ck b) 0 + σ * Lam (ck a) (fun z => ck b (star z)) 0| ≤ 2 * (a + b) := by
  have e1 := lam_ck (b := b) ha ha1 (ck_dns hb hb1) fun z hz => ⟨ck_lp_nonneg hb z, by linarith [ck_lp_le hb hz ha.le]⟩
  have e2 := lam_ck (b := b) ha ha1 (ck_dns hb hb1).star fun z hz => by
    rw [lp_star]; exact ⟨ck_lp_nonneg hb _, by linarith [ck_lp_le hb (by rwa [norm_star] : ‖star z‖ ≤ 1 + a) ha.le]⟩
  have : σ * Lam (ck a) (fun z => ck b (star z)) 0 ≤ 1 * (a + b) := mul_le_mul h1 e2.2 e2.1 zero_le_one
  have : 0 ≤ σ * Lam (ck a) (fun z => ck b (star z)) 0 := mul_nonneg h0 e2.1
  rw [abs_of_nonneg (by linarith [e1.1])]; linarith [e1.2]

theorem es_ck (ha : 0 < a) (ha1 : a ≤ 1) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : |Es σ (ck a)| ≤ 4 * a :=
  (ck_lam ha ha1 ha ha1 h0 h1).trans (by linarith)

/-! ## The part of `g` -/

theorem base_ae : ∀ᵐ p ∂base, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1 := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := Lib.N76_1Fin.beta) (ν := QuantumZipper.circleUnif 0 1)).ae unit_bump_ae
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := Lib.N76_1Fin.beta) (ν := QuantumZipper.circleUnif 0 1)).ae
    (show ∀ᵐ z ∂QuantumZipper.circleUnif 0 1, ‖z‖ = 1 by simpa using _root_.QuantumZipper.CircleMV.ae_circleUnif 0 1)
  filter_upwards [h1, h2] with p hp hq using ⟨hp, hq⟩

theorem ck_int (ha : 0 < a) {F : ℂ → ℝ} (hF : Measurable F) : ∫ z, ck a z * F z = ∫ p, F (a • p.1 + p.2) ∂base := by
  have := integral_kernel_mul ha 0 1 hF
  simp only [zero_add, one_smul] at this
  exact this

theorem ck_smear {G : ℂ → ℂ → ℝ} (hG : Measurable fun p : ℂ × ℂ => G p.1 p.2) {R M L : ℝ}
    (hM : ∀ z w, ‖z‖ ≤ R → ‖w‖ ≤ R → |G z w| ≤ M)
    (hL : ∀ z z' w w', ‖z‖ ≤ R → ‖z'‖ ≤ R → ‖w‖ ≤ R → ‖w'‖ ≤ R → |G z w - G z' w'| ≤ L * (‖z - z'‖ + ‖w - w'‖)) (hL0 : 0 ≤ L)
    (ha : 0 < a) (haR : 1 + a ≤ R) (hb : 0 < b) (hbR : 1 + b ≤ R) :
    |(∫ z, ck a z * ∫ w, ck b w * G z w) - ∫ p, ∫ q, G p.2 q.2 ∂base ∂base| ≤ L * (a + b) := by
  have mT : ∀ c : ℝ, Measurable fun p : ℂ × ℂ => c • p.1 + p.2 := fun c => (measurable_fst.const_smul c).add measurable_snd
  have nT : ∀ c : ℝ, 0 < c → 1 + c ≤ R → ∀ᵐ p ∂base, ‖c • p.1 + p.2‖ ≤ R ∧ ‖p.2‖ ≤ R ∧ ‖c • p.1 + p.2 - p.2‖ ≤ c := fun c hc hcR => by
    filter_upwards [base_ae] with p hp
    have h1 : ‖c • p.1‖ ≤ c := by rw [norm_smul, Real.norm_of_nonneg hc.le]; exact mul_le_of_le_one_right hc.le hp.1
    exact ⟨(norm_add_le _ _).trans (by linarith [hp.2]), by linarith [hp.2], by rwa [add_sub_cancel_right]⟩
  have m1 : Measurable fun p : (ℂ × ℂ) × ℂ × ℂ => G (a • p.1.1 + p.1.2) (b • p.2.1 + p.2.2) :=
    hG.comp (((mT a).comp measurable_fst).prodMk ((mT b).comp measurable_snd))
  have m2 : Measurable fun p : (ℂ × ℂ) × ℂ × ℂ => G p.1.2 p.2.2 :=
    hG.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have m3 : Measurable fun z => ∫ q, G z (b • q.1 + q.2) ∂base := by
    have : Measurable fun p : ℂ × ℂ × ℂ => G p.1 (b • p.2.1 + p.2.2) := hG.comp (measurable_fst.prodMk ((mT b).comp measurable_snd))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := base)).measurable
  have mI := (m1.stronglyMeasurable.integral_prod_right' (ν := base)).measurable
  have mJ := (m2.stronglyMeasurable.integral_prod_right' (ν := base)).measurable
  have e1 : (∫ z, ck a z * ∫ w, ck b w * G z w) = ∫ p, ∫ q, G (a • p.1 + p.2) (b • q.1 + q.2) ∂base ∂base := by
    rw [← ck_int ha m3]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ck_int hb (F := G z) (hG.comp measurable_prodMk_left)]
  rw [e1]
  have bI : ∀ᵐ p ∂base, ‖∫ q, G (a • p.1 + p.2) (b • q.1 + q.2) ∂base‖ ≤ M := by
    filter_upwards [nT a ha haR] with p hp
    refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans (by simp)
    filter_upwards [nT b hb hbR] with q hq using hM _ _ hp.1 hq.1
  have bJ : ∀ᵐ p ∂base, ‖∫ q, G p.2 q.2 ∂base‖ ≤ M := by
    filter_upwards [nT a ha haR] with p hp
    refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans (by simp)
    filter_upwards [nT b hb hbR] with q hq using hM _ _ hp.2.1 hq.2.1
  rw [← integral_sub (Integrable.of_bound mI.aestronglyMeasurable M bI) (Integrable.of_bound mJ.aestronglyMeasurable M bJ),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := L * (a + b)) ?_).trans (by simp)
  filter_upwards [nT a ha haR] with p hp
  have i1 : Integrable (fun q : ℂ × ℂ => G (a • p.1 + p.2) (b • q.1 + q.2)) base :=
    Integrable.of_bound (m1.comp measurable_prodMk_left).aestronglyMeasurable M (by
      filter_upwards [nT b hb hbR] with q hq using hM _ _ hp.1 hq.1)
  have i2 : Integrable (fun q : ℂ × ℂ => G p.2 q.2) base :=
    Integrable.of_bound (m2.comp measurable_prodMk_left).aestronglyMeasurable M (by
      filter_upwards [nT b hb hbR] with q hq using hM _ _ hp.2.1 hq.2.1)
  rw [← integral_sub i1 i2]
  refine (norm_integral_le_of_norm_le_const (C := L * (a + b)) ?_).trans (by simp)
  filter_upwards [nT b hb hbR] with q hq
  refine (hL _ _ _ _ hp.1 hp.2.1 hq.1 hq.2.1).trans (mul_le_mul_of_nonneg_left ?_ hL0)
  linarith [hp.2.2, hq.2.2]

/-! ## The covariances at one point -/

variable {U : Window} {g : ℂ → ℂ → ℝ} {σ : ℝ}

theorem ck_pair (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hg : LipOn2 g (points U)) {x : ℂ} (hx : σ = 0 ∨ star x = x) {s a₀ : ℝ} (ha₀1 : a₀ ≤ 1)
    (hU : Metric.closedBall x (Real.exp (-s) * (1 + a₀)) ⊆ points U) :
    ∃ c C, 0 ≤ C ∧ ∀ a b, 0 < a → a ≤ a₀ → 0 < b → b ≤ a₀ → ∀ φ ψ : Test U, (φ : ℂ → ℝ) = atScale (ck a) x s → (ψ : ℂ → ℝ) = atScale (ck b) x s →
      |pair (lk σ (sy U g)) φ ψ - c| ≤ C * (a + b) := by
  have he := Real.exp_pos (-s)
  set ε := Real.exp (-s) with hε
  have hK := isCompact_closedBall x (ε * (1 + a₀))
  obtain ⟨L, hL⟩ := hg _ hU hK
  obtain ⟨M, hM0, hM⟩ := hg.bdd hK hU
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 + a₀ → x + ε • z ∈ Metric.closedBall x (ε * (1 + a₀)) := fun z hz => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.le]
    exact mul_le_mul_of_nonneg_left hz he.le
  set G : ℂ → ℂ → ℝ := fun z w => sy U g (x + ε • z) (x + ε • w) with hGd
  have hsy : ∀ z w, z ∈ points U → w ∈ points U → sy U g z w = (g z w + g w z) / 2 := fun z w hz hw => by
    unfold sy; exact ite_eq_left ⟨hz, hw⟩
  have mG : Measurable fun p : ℂ × ℂ => G p.1 p.2 := (measurable_sy hg.cont).comp
    (((measurable_fst.const_smul ε).const_add x).prodMk ((measurable_snd.const_smul ε).const_add x))
  have key := fun a b ha haR hb hbR => ck_smear (a := a) (b := b) mG (R := 1 + a₀) (M := M) (L := |L| * ε) (fun z w hz hw => by
      rw [hGd]; beta_reduce
      rw [hsy _ _ (hU (hin z hz)) (hU (hin w hw))]
      have := abs_le.1 (hM _ (hin z hz) _ (hin w hw)); have := abs_le.1 (hM _ (hin w hw) _ (hin z hz))
      rw [abs_le]; constructor <;> linarith) (fun z z' w w' hz hz' hw hw' => by
      rw [hGd]; beta_reduce
      rw [hsy _ _ (hU (hin z hz)) (hU (hin w hw)), hsy _ _ (hU (hin z' hz')) (hU (hin w' hw'))]
      have q1 := hL _ (hin z hz) _ (hin z' hz') _ (hin w hw) _ (hin w' hw')
      have q2 := hL _ (hin w hw) _ (hin w' hw') _ (hin z hz) _ (hin z' hz')
      have n : ∀ y y' : ℂ, ‖x + ε • y - (x + ε • y')‖ = ε * ‖y - y'‖ := fun y y' => by
        rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg he.le]
      rw [n, n] at q1 q2
      have q3 : L * (ε * ‖z - z'‖ + ε * ‖w - w'‖) ≤ |L| * ε * (‖z - z'‖ + ‖w - w'‖) := by
        have := mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity : 0 ≤ ε * ‖z - z'‖ + ε * ‖w - w'‖)
        linarith
      have r1 := abs_le.1 q1; have r2 := abs_le.1 q2
      rw [abs_le]; constructor <;> linarith) (by positivity) ha haR hb hbR
  refine ⟨(1 + σ) * s + ∫ p, ∫ q, G p.2 q.2 ∂base ∂base, 2 + |L| * ε, by positivity, fun a b ha haa hb hbb φ ψ hφ hψ => ?_⟩
  have pa := ck_dns ha (haa.trans ha₀1)
  have pb := ck_dns hb (hbb.trans ha₀1)
  have k1 := ck_lam ha (haa.trans ha₀1) hb (hbb.trans ha₀1) h0 h1
  have k2 := key a b ha (by linarith) hb (by linarith)
  have k3 := pair_prof (σ := σ) pa pb (f := fun _ _ => 0) measurable_const (t := x) (u := x) hx (s := s) (c := 0) (e := 0) (by simp)
  rw [sub_self, smul_zero] at k3
  have k4 : pair (sy U g) (atScale (ck a) x s) (atScale (ck b) x s) = ∫ z, ck a z * ∫ w, ck b w * G z w := by
    have e : ∀ z, ∫ w, sy U g z w * atScale (ck a) x s z * atScale (ck b) x s w =
        (∫ w, ck b w * sy U g z (x + ε • w)) * atScale (ck a) x s z := fun z => by
      rw [← integral_atScale (ck b) x s (fun w => sy U g z w), ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    unfold pair
    simp only [e]
    exact integral_atScale (ck a) x s fun z => ∫ w, ck b w * sy U g z (x + ε • w)
  have k5 : pair (lk σ (sy U g)) φ ψ = pair (lk σ fun _ _ => 0) φ ψ + pair (sy U g) φ ψ := by
    have i1 := (ker_lk0 σ U).int φ ψ
    have i2 := (ker_lk hg.cont σ).int φ ψ
    have i3 : Integrable (fun p : ℂ × ℂ => sy U g p.1 p.2 * φ p.1 * ψ p.2) (volume.prod volume) :=
      (i2.sub i1).congr (ae_of_all _ fun p => by simp only [Pi.sub_apply, lk]; ring)
    rw [pair_prod (ker_lk hg.cont σ), pair_prod (ker_lk0 σ U)]
    unfold pair
    rw [← integral_prod _ i3, ← integral_add i1 i3]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only [lk]; ring)
  rw [k5, hφ, hψ, k4]
  have r1 := abs_le.1 k1; have r2 := abs_le.1 k2; have r3 := abs_le.1 k3
  rw [abs_le]; constructor <;> nlinarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2]

end MoT.S03A1B
