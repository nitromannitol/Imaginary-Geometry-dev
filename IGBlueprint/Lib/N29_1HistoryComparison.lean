import IGBlueprint.Lib.N29_1HistoryTestVariance
import IGBlueprint.Lib.N29_1EntranceRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2 LQGMetric

/-- The selected finite opening code is read from the recorded marks. -/
def historyBankCode (p : Seed) (s : ℝ) (h : History) : OpeningCode :=
  code (openingCodeIndex p.ρ (historyW h s) (historyV h s))

theorem measurable_historyBankCode (p : Seed) (s : ℝ) : Measurable (historyBankCode p s) :=
  (measurable_of_countable code).comp ((measurable_openingCodeIndex p.ρ).comp
    ((measurable_historyW s).prodMk (measurable_historyV s)))

theorem historyBankCode_past {e : PlaneRay} (he : e.generated) (hN : e.normalized) (p : Seed)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : historyBankCode p s (e.past t) = cutOpeningCode p e s := by
  unfold historyBankCode cutOpeningCode
  rw [historyW_past he hN hs hst,historyV_past he hN hs hst]

def historyBankDifference (p : Seed) (s t : ℝ) (T : ℝ≥0) (n : ℕ) (h : History) : Test punctured :=
  historyBankDifferenceFixed p s t T (historyBankCode p s h) (historyBankCode p t h) n h

theorem measurable_read_at_countable {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C]
    [Countable C] [MeasurableSingletonClass C] (f : Ω → C) (hf : Measurable f)
    (R : C → Ω → ℝ) (hm : ∀ a, Measurable (R a)) : Measurable fun h => R (f h) h := by
  have hR : Measurable (fun ah : C × Ω => R ah.1 ah.2) :=
    measurable_from_prod_countable_right (f := fun ah => R ah.1 ah.2) hm
  exact hR.comp (hf.prodMk measurable_id)

theorem measurable_historyBankDifference (p : Seed) (s t : ℝ) (T : ℝ≥0) (n : ℕ) (z : ℂ) :
    Measurable fun h => historyBankDifference p s t T n h z := by
  let C := OpeningCode × OpeningCode
  let f := fun h : History => (historyBankCode p s h,historyBankCode p t h)
  let R := fun a : C => fun h : History => historyBankDifferenceFixed p s t T a.1 a.2 n h z
  have hf : Measurable f := (measurable_historyBankCode p s).prodMk (measurable_historyBankCode p t)
  have hm (a : C) : Measurable (R a) := measurable_historyBankDifferenceFixed p s t T a.1 a.2 n z
  change Measurable (fun h => R (f h) h)
  exact measurable_read_at_countable f hf R hm

theorem historyBankDifference_mass_zero (p : Seed) (s t : ℝ) (T : ℝ≥0) (n : ℕ) (h : History) :
    mass (historyBankDifference p s t T n h) = 0 := historyBankDifferenceFixed_mass_zero _ _ _ _ _ _ _ _

/-- For an actual generated history both selected full-disk bank variances
vanish, so the mass-zero comparison variance vanishes even when its support
condition has not become true. -/
theorem historyBankDifference_variance_tendsto {p : Seed} (hp : p.good) {e : PlaneRay}
    (he : e.generated) (hN : e.normalized) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (T : ℝ≥0) :
    Tendsto (fun n => greenCov (points dWin) (historyBankDifference p s t T n (e.past t))
      (historyBankDifference p s t T n (e.past t))) atTop (𝓝 0) := by
  let a := cutOpeningCode p e s
  let b := cutOpeningCode p e t
  obtain ⟨hv,hu,hI,hm⟩ := cutOpening_ready hp he s
  obtain ⟨hv',hu',hI',hm'⟩ := cutOpening_ready hp he t
  have h0 := diskBankTest_variance hv hI
  have h1 := diskBankTest_variance hv' hI'
  have hcode0 := historyBankCode_past he hN p hs hst
  have hcode1 := historyBankCode_past he hN p (hs.trans hst) le_rfl
  have hw0 := historyW_past he hN hs hst
  have hw1 := historyW_past he hN (hs.trans hst) le_rfl
  have hv0 := historyV_past he hN hs hst
  have hv1 := historyV_past he hN (hs.trans hst) le_rfl
  have hbounds (n : ℕ) := historyBankDifferenceFixed_variance_le p s t T
    (historyBankCode p s (e.past t)) (historyBankCode p t (e.past t)) n (e.past t)
  have hbounds' (n : ℕ) : 0 ≤ greenCov (points dWin) (historyBankDifference p s t T n (e.past t))
      (historyBankDifference p s t T n (e.past t)) ∧
    greenCov (points dWin) (historyBankDifference p s t T n (e.past t)) (historyBankDifference p s t T n (e.past t)) ≤
      2*greenCov (points dWin) (diskBankTest (e.w s) (e.v s) p.ρ a n) (diskBankTest (e.w s) (e.v s) p.ρ a n) +
      2*greenCov (points dWin) (diskBankTest (e.w t) (e.v t) p.ρ b n) (diskBankTest (e.w t) (e.v t) p.ρ b n) := by
    have h := hbounds n
    change _ ∧ _ ≤ 2*greenCov (points dWin) (diskBankTest (historyW (e.past t) s) (historyV (e.past t) s) p.ρ (historyBankCode p s (e.past t)) n) _ +
      2*greenCov (points dWin) (diskBankTest (historyW (e.past t) t) (historyV (e.past t) t) p.ρ (historyBankCode p t (e.past t)) n) _ at h
    rw [hw0,hw1,hv0,hv1,hcode0,hcode1] at h
    simpa only [historyBankDifference,hcode0,hcode1,a,b] using h
  have hlim := (h0.const_mul 2).add (h1.const_mul 2)
  simp only [mul_zero,add_zero] at hlim
  exact squeeze_zero (fun n => (hbounds' n).1) (fun n => (hbounds' n).2) hlim

/-- A pointwise measurable family of tests has a measurable full-disk
variance, by its second moment under a single centered Dirichlet field law. -/
theorem measurable_fullDisk_variance {Ω : Type} [MeasurableSpace Ω] (φ : Ω → Test punctured)
    (hφ : ∀ z, Measurable fun ω => φ ω z) :
    Measurable fun ω => greenCov (points dWin) (φ ω) (φ ω) := by
  have hsub : punctured ≤ dWin := interior_mono diff_subset
  let ψ := fun ω => InteractingSLE.GFF.testIncl punctured dWin (φ ω)
  have hψ (ω : Ω) : (ψ ω : ℂ → ℝ) = φ ω := InteractingSLE.GFF.coe_testIncl hsub _
  have hEval (z : ℂ) : Measurable fun ω => ψ ω z := by simp_rw [show ∀ ω, ψ ω z = φ ω z from fun ω => congrFun (hψ ω) z]; exact hφ z
  have hD : points dWin = D := isOpen_ball.interior_eq
  have hAd : ZBAdmissible dWin := zbAdmissible_of_isBounded (by change Bornology.IsBounded (points dWin); rw [hD]; exact Metric.isBounded_ball)
  let P := gffLaw dWin (fun _ => 0)
  have hP : GFF P id (fun _ => 0) := N25_2.gff_gffLaw hAd locallyIntegrableOn_zero
  haveI := hP.1
  have he : Measurable fun x : Fld dWin × Ω => (x.1 (ψ x.2))^2 :=
    (N29_2.measurable_pairing_of_testEval ψ hEval).pow_const 2
  have hM : Measurable fun ω => ∫ H, (H (ψ ω))^2 ∂P :=
    ((he.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hE (ω : Ω) : (∫ H, (H (ψ ω))^2 ∂P) = greenCov (points dWin) (φ ω) (φ ω) := by
    let X := fun H : Fld dWin => H (ψ ω)
    have hL : MemLp X 2 P := by simpa only [X,id_eq,zero_mul,integral_zero,sub_zero] using
      (hP.2.2.gaussian.hasGaussianLaw_eval (ψ ω)).memLp_two
    have h0 : ∫ H, X H ∂P = 0 := by simpa only [X,id_eq,zero_mul,integral_zero,sub_zero] using hP.2.2.centered (ψ ω)
    have hc : Var[X;P] = greenCov (points dWin) (φ ω) (φ ω) := by
      rw [← hψ ω,← covariance_self hL.aemeasurable]
      have hh := hP.2.2.covariance_eq (ψ ω) (ψ ω)
      simp only [id_eq,zero_mul,integral_zero,sub_zero] at hh
      change cov[X,X;P] = greenCov (points dWin) (ψ ω) (ψ ω) at hh
      exact hh
    have hh := variance_eq_sub hL
    rw [h0,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero,hc] at hh
    exact hh.symm
  rw [← show (fun ω => ∫ H, (H (ψ ω))^2 ∂P) = _ from funext hE]
  exact hM

end IGBlueprint.Lib.N29_1
