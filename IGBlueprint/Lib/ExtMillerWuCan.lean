import IGBlueprint.Lib.ExtMillerWuMake
import IGBlueprint.Lib.ExtYuOneStrong
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N2_7Life
import InteractingSLE.Spec.Exist.Param12LimitGiry

/-!
# Miller–Wu, boundary dimension: the driver as a function of the Brownian path

The path space is standard Borel; the driver of a one-force process is a measurable function of
its Brownian path; swallowing events are measurable there, and so do not depend on the space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open InteractingSLE.Sec2.Assembly
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

theorem borel_cpath : StandardBorelSpace CPath := by
  have : StandardBorelSpace PCode := StandardBorelSpace.pi_countable
  let g : PCode → CPath := fun c => ⟨N2_3.regC c, N2_3.continuous_regC c⟩
  have hg : Measurable g := N2_3.measurable_regC.subtype_mk
  have hgf : ∀ f : CPath, g (encC f) = f := fun f => Subtype.ext (N2_3.regC_enc f.2)
  have hr : range encC = {c : PCode | encC (g c) = c} := by
    ext c
    constructor
    · rintro ⟨f, rfl⟩
      show encC (g (encC f)) = encC f
      rw [hgf]
    · intro h
      exact ⟨g c, h⟩
  refine Exist.Param12.standardBorelSpace_of_measurableEmbedding (f := encC)
    ⟨fun f f' h => ?_, measurable_encC, fun S hS => ?_⟩
  · rw [← hgf f, h, hgf]
  · have : encC '' S = {c : PCode | encC (g c) = c} ∩ g ⁻¹' S := by
      ext c
      constructor
      · rintro ⟨f, hf, rfl⟩
        refine ⟨?_, ?_⟩
        · show encC (g (encC f)) = encC f
          rw [hgf]
        · show g (encC f) ∈ S
          rw [hgf]; exact hf
      · rintro ⟨h1, h2⟩
        exact ⟨g c, h2, h1⟩
    rw [this]
    exact (measurableSet_eq_fun (measurable_encC.comp hg) measurable_id).inter (hg hS)

/-- The gap as a function of the Brownian path. -/
def cT (κ ρ : ℝ) (f : CPath) (t : ℝ≥0) : ℝ :=
  √κ * Bessel.besselProc ((ρ + 2) / κ) 0 (fun t f => -canonBM t f) t f

/-- The driver as a function of the Brownian path. -/
def cD (κ ρ : ℝ) (f : CPath) (t : ℝ≥0) : ℝ :=
  2 / (ρ + 2) * (cT κ ρ f t + √κ * canonBM t f) - cT κ ρ f t

theorem measurable_cD {κ ρ : ℝ} (hκ : 0 < κ) (hρ : -2 < ρ) : Measurable (cD κ ρ) := by
  refine measurable_pi_iff.2 fun t => ?_
  have hc : 0 < (ρ + 2) / κ := div_pos (by linarith) hκ
  have h1 : Measurable fun f => cT κ ρ f t :=
    ((Bessel.besselProc_measurable (Bessel.natFilt measurable_canonBM)
      (fun t => (Bessel.natFilt_adapted measurable_canonBM t).neg)
      (fun f => (continuous_canonBM f).neg) hc t).mono ((Bessel.natFilt _).le t) le_rfl).const_mul _
  exact ((h1.add ((measurable_canonBM t).const_mul _)).const_mul _).sub h1

/-- The driver is read from the Brownian path. -/
theorem ae_eq_cD {κ ρ : ℝ} (hκ : 0 < κ) (hρ : -2 < ρ) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B W U : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → ℝ} (hbm : ∀ t, Measurable (b t))
    (hbc : ∀ ω, Continuous (b · ω)) (hbB : IsPreBrownianReal b P) (hbe : ∀ᵐ ω ∂P, ∀ t, b t ω = B t ω)
    (hU : ∀ᵐ ω ∂P, Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√κ * B t ω)) (fun t => U t ω))
    (hW : ∀ᵐ ω ∂P, ∀ t, W t ω = 2 / (ρ + 2) * (U t ω + √κ * B t ω) - U t ω) :
    ∀ᵐ ω ∂P, (W · ω) = cD κ ρ (toCPath b hbc ω) := by
  have h2 : (0 : ℝ) < ρ + 2 := by linarith
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hc : 0 < (ρ + 2) / κ := div_pos h2 hκ
  filter_upwards [Bessel.ae_isBesselPath hbB.neg (fun ω => (hbc ω).neg)
      (fun r => (hbm r).neg) hc le_rfl, hU, hbe, hW] with ω h h3 h4 h5
  have h' := h.const_mul hsκ
  rw [Real.sq_sqrt hκ.le, mul_div_cancel₀ _ hκ.ne', mul_zero] at h'
  have e : (fun t => √κ * (-b) t ω) = fun t => -(√κ * B t ω) := by
    funext t; simp [h4 t]
  rw [e] at h'
  have h7 := h'.eq h2 h3
  funext t
  have h8 := congrFun h7 t
  show W t ω = 2 / (ρ + 2) * (cT κ ρ (toCPath b hbc ω) t + √κ * b t ω) - cT κ ρ (toCPath b hbc ω) t
  have h9 : cT κ ρ (toCPath b hbc ω) t = U t ω := h8
  rw [h9, h5 t, h4 t]

/-- Drivers which swallow every point, and points near `0` immediately, read at rational data. -/
def SwS : Set (ℝ≥0 → ℝ) :=
  (⋂ n : ℕ, ⋃ m : ℕ, (LP.LP3.aliveSet 1 ((n : ℝ) + 1) (by positivity) (m : ℝ≥0))ᶜ) ∩
    ⋂ m : ℕ, ⋃ n : ℕ, (LP.LP3.aliveSet 1 (1 / ((n : ℝ) + 1)) (by positivity) (1 / ((m : ℝ≥0) + 1)))ᶜ

theorem measurableSet_SwS : MeasurableSet SwS :=
  (MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
      (LP.LP3.measurableSet_aliveSet _ _ _ _).compl).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
      (LP.LP3.measurableSet_aliveSet _ _ _ _).compl)

theorem mem_SwS_iff {W : ℝ≥0 → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) :
    W ∈ SwS ↔ (∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (fun s : ℝ => W s.toNNReal) x t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (fun s : ℝ => W s.toNNReal) x t := by
  have hd : LP.LP3.pathDrive 1 W = fun s : ℝ => W s.toNNReal := funext fun s => one_mul _
  have hc : Continuous fun s : ℝ => W s.toNNReal := hW.comp continuous_real_toNNReal
  simp only [SwS, Set.mem_inter_iff, mem_iInter, mem_iUnion, Set.mem_compl_iff,
    LP.LP3.mem_aliveSet_iff hW hW0, hd]
  have hcv : ∀ (x : ℝ) (t : ℝ≥0), 0 < x → (LP.LP3.Alive (fun s : ℝ => W s.toNNReal) x t ↔
      Alive (fun s : ℝ => W s.toNNReal) x t) := fun x t hx =>
    ⟨fun ⟨v, hv⟩ => N2_6.alive_of_isForwardSol t.coe_nonneg
      (by simpa [hW0] using hx) hv, N2_6.isForwardSol_of_alive⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun t ht => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge x
      obtain ⟨m, hm⟩ := h1 n
      exact ⟨m, fun h => hm ((hcv _ _ (by positivity)).2
        (h.of_le hc (by linarith) (NNReal.coe_nonneg _)))⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 ht)
      obtain ⟨n, hn⟩ := h2 m
      refine ⟨1 / ((n : ℝ) + 1), by positivity, fun h => hn ((hcv _ _ (by positivity)).2 (h.mono ?_))⟩
      push_cast
      exact hm.le
  · rintro ⟨h1, h2⟩
    refine ⟨fun n => ?_, fun m => ?_⟩
    · obtain ⟨t, ht⟩ := h1 ((n : ℝ) + 1) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_ge t
      exact ⟨m, fun h => ht (((hcv _ _ (by positivity)).1 h).mono (NNReal.coe_le_coe.2 hm))⟩
    · obtain ⟨x, hx, hxd⟩ := h2 (1 / ((m : ℝ≥0) + 1)) (by positivity)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, fun h => hxd (((hcv _ _ (by positivity)).1 h).of_le hc hn.le (NNReal.coe_nonneg _))⟩

/-- The gap of an integrated path with one force point on the right and no weight on the left. -/
theorem bessel_of_path {κ ρ : ℝ} {nL : ℕ} {xL : Fin nL → ℝ} {xR : Fin 1 → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin 1 → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin 1 → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
    (hρ : -2 < ρ)
    (hx : xR 0 = 0) (hL : ∀ i, ρL i = 0) (hR : ρR 0 = ρ)
    (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ⊤) :
    Continuous w ∧ w 0 = 0 ∧
      Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√κ * b t)) (fun t => vR 0 t - w t) ∧
      ∀ t, w t = 2 / (ρ + 2) * ((vR 0 t - w t) + √κ * b t) - (vR 0 t - w t) := by
  obtain ⟨h0, -, hR0, hwc, -, hRc, -, -, hle, -, -, hint, hweq, -, hReq, -, hnull, -, -⟩ := h
  have h2 : (0 : ℝ) < ρ + 2 := by linarith
  have htop : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ⊤ := fun t => ENNReal.coe_lt_top
  have hwc' : Continuous w := continuousOn_univ.1 (by simpa using hwc)
  have hRc' : Continuous (vR 0) := continuousOn_univ.1 (by simpa using hRc 0)
  have hi : ∀ t : ℝ≥0, IntervalIntegrable
      (fun s : ℝ => (vR 0 s.toNNReal - w s.toNNReal)⁻¹) volume 0 t := fun t =>
    ((hint t (htop t) 0).const_mul (-1)).congr fun s _ => by
      show -1 * (w s.toNNReal - vR 0 s.toNNReal)⁻¹ = _
      rw [← neg_sub (vR 0 s.toNNReal), inv_neg]; ring
  have hw' : ∀ t : ℝ≥0, w t = √κ * b t -
      ρ * ∫ s in (0 : ℝ)..t, (vR 0 s.toNNReal - w s.toNNReal)⁻¹ := fun t => by
    have h1 := hweq t (htop t)
    simp only [hL, zero_div, intervalIntegral.integral_zero, Finset.sum_const_zero, add_zero,
      Finset.univ_unique, Finset.sum_singleton] at h1
    rw [h1, sub_eq_add_neg, ← mul_neg, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    congr 2
    funext s
    rw [show (default : Fin 1) = 0 from rfl, hR, ← neg_sub (vR 0 s.toNNReal), div_neg, div_eq_mul_inv]
    ring
  have hv' : ∀ t : ℝ≥0, vR 0 t =
      2 * ∫ s in (0 : ℝ)..t, (vR 0 s.toNNReal - w s.toNNReal)⁻¹ := fun t => by
    rw [hReq t (htop t) 0, hx, zero_add, ← intervalIntegral.integral_const_mul]
    simp only [div_eq_mul_inv]
  refine ⟨hwc', h0, ⟨hRc'.sub hwc', fun t => sub_nonneg.2 (hle t (htop t) 0), ?_, hi, fun t => ?_⟩,
    fun t => ?_⟩
  · refine measure_mono_null (fun s hs => ?_) (hnull 0)
    exact ⟨hs.1, htop _, (sub_eq_zero.1 hs.2).symm⟩
  · have e : ∫ s in (0 : ℝ)..t, (ρ + 2) / (vR 0 s.toNNReal - w s.toNNReal) =
        (ρ + 2) * ∫ s in (0 : ℝ)..t, (vR 0 s.toNNReal - w s.toNNReal)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      simp only [div_eq_mul_inv]
    rw [e]
    linear_combination hv' t - hw' t
  · have h3 := hv' t
    have h4 := hw' t
    set J := ∫ s in (0 : ℝ)..t, (vR 0 s.toNNReal - w s.toNNReal)⁻¹
    field_simp
    linear_combination 2 * h4 + ρ * h3

end IGBlueprint.Lib.ExtMillerWu
