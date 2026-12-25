import MoT.S03A1BG
import MoT.S03A1BC

/-!
# A1b, part H: the tests of two profiles and of a ring form a `Fam`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Window} {g : ℂ → ℂ → ℝ} {σ Λ s₀ B s : ℝ}
  {ι : X → ℂ} {K : Set X} {φ ψ a b χ : ℂ → ℝ}

/-- `χ` is (almost) a ring around the ball of radius 3: its potential is constant there, up to `e^{-s}`. -/
def Ring (σ : ℝ) (χ : ℂ → ℝ) (s : ℝ) : Prop :=
  ∃ c, ∀ x, ‖x‖ ≤ 3 → |lp χ x + σ * lp (fun z => χ (star z)) x - c| ≤ Real.exp (-s)

theorem Dns.avg' (hφ : Dns φ) {F : ℂ → ℝ} (hF : Integrable fun z => φ z * F z) {c e : ℝ}
    (h : ∀ z, φ z ≠ 0 → |F z - c| ≤ e) : |(∫ z, φ z * F z) - c| ≤ e := by
  have e1 : (∫ z, φ z * F z) - c = ∫ z, φ z * (F z - c) := by
    simp only [mul_sub]
    rw [integral_sub hF (hφ.int.mul_const c), integral_mul_const, hφ.mass, one_mul]
  rw [e1, ← Real.norm_eq_abs]
  have h2 : ∫ z, φ z * e = e := by rw [integral_mul_const, hφ.mass, one_mul]
  refine (norm_integral_le_of_norm_le (hφ.int.mul_const e) (ae_of_all _ fun z => ?_)).trans_eq h2
  rw [norm_mul, Real.norm_of_nonneg (hφ.nonneg z), Real.norm_eq_abs]
  by_cases hz : φ z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (h z hz) (hφ.nonneg z)

theorem ring_lam {c : ℝ} (hc : ∀ x, ‖x‖ ≤ 3 → |lp χ x + σ * lp (fun z => χ (star z)) x - c| ≤ Real.exp (-s))
    (pa : Dns a) (pχ : Dns χ) (h3 : ∀ z, a z ≠ 0 → ‖z‖ ≤ 3) :
    |Lam a χ 0 + σ * Lam a (fun z => χ (star z)) 0 - c| ≤ Real.exp (-s) := by
  have i1 := pa.int_lam pχ 0
  have i2 := (pa.int_lam pχ.star 0).const_mul σ
  have e : Lam a χ 0 + σ * Lam a (fun z => χ (star z)) 0 = ∫ z, a z * (lp χ z + σ * lp (fun z => χ (star z)) z) := by
    unfold Lam
    rw [← integral_const_mul]
    refine (integral_add i1 i2).symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [zero_add]; ring
  rw [e]
  refine pa.avg' ((i1.add i2).congr (ae_of_all _ fun z => ?_)) fun z hz => hc z (h3 z hz)
  simp only [Pi.add_apply, zero_add]; ring

/-- The constant of the family. -/
def cF (lam B Λ : ℝ) : ℝ := lam ^ 2 * (160 * B + 1600 * Λ + 200)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} {lam : ℝ}

theorem abs_lam (lam : ℝ) {x y M : ℝ} (h : |x - y| ≤ M) : |lam ^ 2 * x - lam ^ 2 * y| ≤ lam ^ 2 * M := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg lam)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg lam)

theorem Geo.diag (G : Geo σ U g ι K Λ s₀) (hφ : Adm U ι K s₀ φ) (hψ : Adm U ι K s₀ ψ) (pφ : Prof B φ) (pψ : Prof B ψ)
    {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) :
    |S03F1.pair (lk σ (sy U g)) (tst U ι K φ s t) (tst U ι K ψ s t) - (1 + σ) * s| ≤ 160 * B + 1600 * Λ + 200 := by
  have h1 := G.pair hφ hψ pφ.toDns pψ.toDns ht ht hs
  rw [sub_self, smul_zero] at h1
  have h2 := (lams G.σ0 G.σ1 pφ pψ 0).1 (by simp)
  have h3 := G.Rle t ht t ht
  have hB : 0 ≤ B := by linarith [abs_nonneg (Lam φ ψ 0 + σ * Lam φ (fun z => ψ (star z)) 0)]
  have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [G.s1])
  have hΛ := G.Λ0
  have h4 : 20 * Λ * Real.exp (-s) ≤ 20 * Λ := mul_le_of_le_one_right (by linarith) he
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem Geo.off (G : Geo σ U g ι K Λ s₀) (hφ : Adm U ι K s₀ φ) (hψ : Adm U ι K s₀ ψ) (pφ : Prof B φ) (pψ : Prof B ψ)
    {t u : X} (ht : t ∈ K) (hu : u ∈ K) (htu : t ≠ u) (hs : s₀ ≤ s) :
    |S03F1.pair (lk σ (sy U g)) (tst U ι K φ s t) (tst U ι K ψ s u) - (1 + σ) * qd ι s t u| ≤ 160 * B + 1600 * Λ + 200 := by
  have h1 := G.pair hφ hψ pφ.toDns pψ.toDns ht hu hs
  have h2 := lams G.σ0 G.σ1 pφ pψ (Real.exp s • (ι t - ι u))
  have h3 := G.Rle t ht u hu
  have hB : 0 ≤ B := by
    have := (lams G.σ0 G.σ1 pφ pψ 0).1 (by simp)
    linarith [abs_nonneg (Lam φ ψ 0 + σ * Lam φ (fun z => ψ (star z)) 0)]
  have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [G.s1])
  have hΛ := G.Λ0
  have h4 : 20 * Λ * Real.exp (-s) ≤ 20 * Λ := mul_le_of_le_one_right (by linarith) he
  obtain ⟨q1, q2, q3⟩ := qd_est G ht hu htu hs
  have hqs : qd ι s t u ≤ s := min_le_left _ _
  have σ0 := G.σ0
  have σ1 := G.σ1
  set v := Real.exp s • (ι t - ι u)
  set q := qd ι s t u
  rcases le_or_gt ‖v‖ 40 with hv | hv
  · have k1 := h2.1 (by linarith)
    have k2 := (q2 hv).1
    have k3 : (1 + σ) * (s - q) ≤ 2 * 39 := mul_le_mul (by linarith) k2 (by linarith) (by norm_num)
    have k4 : 0 ≤ (1 + σ) * (s - q) := mul_nonneg (by linarith) (by linarith)
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, k1.1, k1.2, h3.1, h3.2]
  · have k1 := h2.2 hv.le
    have k2 := (q3 hv).1
    have k3 : 80 / ‖v‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have k4 : |(1 + σ) * (q + Real.log ‖ι t - ι u‖)| ≤ 2 * Λ := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + σ)]
      exact mul_le_mul (by linarith) k2 (abs_nonneg _) (by norm_num)
    rw [q1] at k1
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, k1.1, k1.2, h3.1, h3.2, k4.1, k4.2]

theorem Geo.near (G : Geo σ U g ι K Λ s₀) (ha : Adm U ι K s₀ a) (hb : Adm U ι K s₀ b) (hψ : Adm U ι K s₀ ψ)
    (pa : Prof B a) (pb : Prof B b) (pψ : Prof B ψ)
    {t u : X} (ht : t ∈ K) (hu : u ∈ K) (htu : t ≠ u) (hs : s₀ ≤ s) :
    |S03F1.pair (lk σ (sy U g)) (tst U ι K a s t) (tst U ι K ψ s u) - S03F1.pair (lk σ (sy U g)) (tst U ι K b s t) (tst U ι K ψ s u)| ≤
      (160 * B + 1600 * Λ + 200) * Real.exp (-(s - qd ι s t u)) := by
  have h1 := G.pair ha hψ pa.toDns pψ.toDns ht hu hs
  have h1' := G.pair hb hψ pb.toDns pψ.toDns ht hu hs
  have h2 := lams G.σ0 G.σ1 pa pψ (Real.exp s • (ι t - ι u))
  have h2' := lams G.σ0 G.σ1 pb pψ (Real.exp s • (ι t - ι u))
  have hB : 0 ≤ B := by
    have := (lams G.σ0 G.σ1 pa pψ 0).1 (by simp)
    linarith [abs_nonneg (Lam a ψ 0 + σ * Lam a (fun z => ψ (star z)) 0)]
  have hΛ := G.Λ0
  obtain ⟨q1, q2, q3⟩ := qd_est G ht hu htu hs
  have hq0 : 0 ≤ qd ι s t u := le_min (by linarith [G.s1]) (le_max_left _ _)
  have he : Real.exp (-s) ≤ Real.exp (-(s - qd ι s t u)) := Real.exp_le_exp.2 (by linarith)
  have hE0 := Real.exp_pos (-(s - qd ι s t u))
  have h4 : 20 * Λ * Real.exp (-s) ≤ 20 * Λ * Real.exp (-(s - qd ι s t u)) := mul_le_mul_of_nonneg_left he (by linarith)
  set v := Real.exp s • (ι t - ι u)
  set E := Real.exp (-(s - qd ι s t u))
  have p1 : 0 ≤ Λ * E := by positivity
  have p2 : 0 ≤ B * E := by positivity
  rcases le_or_gt ‖v‖ 40 with hv | hv
  · have k1 := h2.1 (by linarith)
    have k1' := h2'.1 (by linarith)
    have k2 : B * (1 / 40) ≤ B * E := mul_le_mul_of_nonneg_left (q2 hv).2 hB
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, k1.1, k1.2, h1'.1, h1'.2, k1'.1, k1'.2]
  · have k1 := h2.2 hv.le
    have k1' := h2'.2 hv.le
    have k3 : 80 / ‖v‖ ≤ 80 * E := by
      have := (q3 hv).2
      have e : 80 / ‖v‖ = 80 * (1 / ‖v‖) := by ring
      rw [e]; linarith
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, k1.1, k1.2, h1'.1, h1'.2, k1'.1, k1'.2]

theorem Geo.ring (G : Geo σ U g ι K Λ s₀) (ha : Adm U ι K s₀ a) (hb : Adm U ι K s₀ b) (hχ : Adm U ι K s₀ χ)
    (pa : Prof B a) (pb : Prof B b) (pχ : Prof B χ) (ha3 : ∀ z, a z ≠ 0 → ‖z‖ ≤ 3) (hb3 : ∀ z, b z ≠ 0 → ‖z‖ ≤ 3) (hR : Ring σ χ s)
    {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) :
    |S03F1.pair (lk σ (sy U g)) (tst U ι K a s t) (tst U ι K χ s t) - S03F1.pair (lk σ (sy U g)) (tst U ι K b s t) (tst U ι K χ s t)| ≤
      (160 * B + 1600 * Λ + 200) * Real.exp (-s) := by
  obtain ⟨c, hc⟩ := hR
  have h1 := G.pair ha hχ pa.toDns pχ.toDns ht ht hs
  have h1' := G.pair hb hχ pb.toDns pχ.toDns ht ht hs
  rw [sub_self, smul_zero] at h1 h1'
  have k1 := ring_lam hc pa.toDns pχ.toDns ha3
  have k1' := ring_lam hc pb.toDns pχ.toDns hb3
  have hB : 0 ≤ B := by
    have := (lams G.σ0 G.σ1 pa pχ 0).1 (by simp)
    linarith [abs_nonneg (Lam a χ 0 + σ * Lam a (fun z => χ (star z)) 0)]
  have hΛ := G.Λ0
  have hE0 := Real.exp_pos (-s)
  have p1 : 0 ≤ Λ * Real.exp (-s) := by positivity
  have p2 : 0 ≤ B * Real.exp (-s) := by positivity
  rw [abs_le] at *
  constructor <;> nlinarith [h1.1, h1.2, k1.1, k1.2, h1'.1, h1'.2, k1'.1, k1'.2]

theorem measurable_covK {I : Type} {Y : I → Ω → ℝ} [SFinite P] (hc : ∀ i, P[Y i] = 0) {e : X → I}
    (hm : Measurable fun p : X × Ω => Y (e p.1) p.2) : Measurable fun t => covK Y P (e t) (e t) := by
  have h1 : Measurable fun t => ∫ ω, Y (e t) ω * Y (e t) ω ∂P :=
    ((hm.mul hm).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  convert h1 using 2 with t
  unfold covK covariance
  simp only [hc, sub_zero]

theorem Geo.fam (G : Geo σ U g ι K Λ s₀) (H : IsGauss U (lk σ g) P h) (hm : Measurable h)
    (ha : Adm U ι K s₀ a) (hb : Adm U ι K s₀ b) (hχ : Adm U ι K s₀ χ)
    (pa : Prof B a) (pb : Prof B b) (pχ : Prof B χ) (ha3 : ∀ z, a z ≠ 0 → ‖z‖ ≤ 3) (hb3 : ∀ z, b z ≠ 0 → ‖z‖ ≤ 3) (hR : Ring σ χ s)
    (hs : s₀ ≤ s) :
    Fam (Yp lam h) P (tst U ι K a s) (tst U ι K b s) (tst U ι K χ s) K (lam ^ 2 * (1 + σ)) s (cF lam B Λ) (qd ι s) := by
  have := H.prob
  have hB : 0 ≤ B := by
    have := (lams G.σ0 G.σ1 pa pb 0).1 (by simp)
    linarith [abs_nonneg (Lam a b 0 + σ * Lam a (fun z => b (star z)) 0)]
  have hΛ := G.Λ0
  have M : ∀ {φ}, Adm U ι K s₀ φ → Measurable fun p : X × Ω => Yp lam h (tst U ι K φ s p.1) p.2 := fun hφ =>
    ((hφ.meas G.iso.continuous G.comp.measurableSet hs).comp ((hm.comp measurable_snd).prodMk measurable_fst)).const_mul lam
  have cl : ∀ t, ∀ i ∈ ({tst U ι K a s t, tst U ι K b s t, tst U ι K χ s t} : Set (Test U)),
      ∃ φ, Adm U ι K s₀ φ ∧ Prof B φ ∧ i = tst U ι K φ s t := by
    rintro t i (h | h | h)
    · exact ⟨a, ha, pa, h⟩
    · exact ⟨b, hb, pb, h⟩
    · exact ⟨χ, hχ, pχ, h⟩
  refine ⟨gauss_Yp G.cts H, meas_Yp hm, cent_Yp G.cts H, M ha, M hb, M hχ, measurable_covK (cent_Yp G.cts H) (M ha),
    measurable_covK (cent_Yp G.cts H) (M hb), by linarith [G.s1], by unfold cF; positivity,
    fun t u => le_min (by linarith [G.s1]) (le_max_left _ _), fun t u => min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · intro t ht i hi j hj
    obtain ⟨φ, hφ, pφ, rfl⟩ := cl t i hi
    obtain ⟨ψ, hψ, pψ, rfl⟩ := cl t j hj
    rw [covK_Yp G.cts H, mul_assoc]
    exact abs_lam lam (G.diag hφ hψ pφ pψ ht hs)
  · intro t ht u hu htu i hi j hj
    obtain ⟨φ, hφ, pφ, rfl⟩ := cl t i hi
    obtain ⟨ψ, hψ, pψ, rfl⟩ := cl u j hj
    rw [covK_Yp G.cts H, mul_assoc]
    exact abs_lam lam (G.off hφ hψ pφ pψ ht hu htu hs)
  · intro t ht u hu htu j hj
    obtain ⟨ψ, hψ, pψ, rfl⟩ := cl u j hj
    rw [covK_Yp G.cts H, covK_Yp G.cts H, cF, mul_assoc]
    exact abs_lam lam (G.near ha hb hψ pa pb pψ ht hu htu hs)
  · intro t ht
    rw [covK_Yp G.cts H, covK_Yp G.cts H, cF, mul_assoc]
    exact abs_lam lam (G.ring ha hb hχ pa pb pχ ha3 hb3 hR ht hs)

end MoT.S03A1B
