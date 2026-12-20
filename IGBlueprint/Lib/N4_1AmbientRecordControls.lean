import IGBlueprint.Lib.N4_1RecordControlRead
import IGBlueprint.Lib.N4_1AmbientCanonicalClock

/-! The concrete bounded record controls give every uniform coefficient
bound and exact capacity integral used by the actual field comparison. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1
open Zhan.Retarget
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
    {w β M : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {nL nR mL mR : ℕ}

set_option maxHeartbeats 800000 in
theorem ambient_record_controls (hw : Adapted F w) (hc : ∀ ω, Continuous (w · ω))
    (h0 : ∀ ω, w 0 ω=0) (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    {a l r : ℝ} (ha : 0<a) (hl : l<0) (hr : 0<r) (hra : r<a)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => w t.toNNReal ω) (σ ω) a l r K φ)
    (q : ℝ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (hL : ∀ i, xL (eL i)∈Icc l 0) (hR : ∀ i, xR (eR i)∈Icc 0 r)
    (hLo : ∀ i, i∉range eL → xL i≤l) (hRo : ∀ i, i∉range eR → r≤xR i)
    {N : ℝ} (hN : 1≤N) (hσN : ∀ ω, (σ ω:ℝ)≤N)
    (hbound : ∀ ω t, t≤σ ω → recordControlEnvelope q a K xL ρL xR ρR eL eR (w · ω) (σ ω) t≤N)
    (hβe : ∀ ω, EqOn (recordInnovation q xL ρL xR ρR (w · ω)) (β · ω) (Icc 0 (σ ω))) :
    let D := fun t ω => recordSlope a K (w · ω) (min t (σ ω))
    let G := fun t ω => recordImageInnovation q a K xL ρL xR ρR eL eR (w · ω) (min t (σ ω))
    let I := fun t ω => recordImageClock a K (w · ω) (min t (σ ω))
    let C := fun t ω => recordChartDrift q a K xL ρL xR ρR eL eR (w · ω) (min t (σ ω))
    (∀ ω t, t≤σ ω→M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω) →
    StoppedScalarRead F σ D ∧ StoppedScalarRead F σ G ∧ StoppedScalarRead F σ I ∧ StoppedScalarRead F σ C ∧
    (∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2) ∧
    (∀ ω t, |D t ω|≤N ∧ |C t ω|≤N ∧ N⁻¹≤D t ω ∧ (N^2)⁻¹≤D t ω^2 ∧ D t ω^2≤N^2) ∧
    (∀ ω t, |M (min t (σ ω)) ω|≤N+N^2) ∧
    (∀ ω, I (σ ω) ω≤N) := by
  intro D G I C hMβ
  let Y := fun (i : Fin 7) t ω => recordControlVector q a K xL ρL xR ρR eL eR (w · ω) (min t (σ ω)) i
  obtain ⟨hY,_⟩ := record_control_reads hw hc h0 hσ ha hl hr hra hK hφ p q xL ρL xR ρR eL eR hL hR hLo hRo
  have hD : StoppedScalarRead F σ D := hY 1
  have hG : StoppedScalarRead F σ G := hY 3
  have hI : StoppedScalarRead F σ I := hY 4
  have hC : StoppedScalarRead F σ C := hY 5
  have hIe (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) : I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2 := by
    simp only [I,recordImageClock,min_eq_left ht]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hu' := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht
    change _=recordSlope a K (w · ω) (min u.toNNReal (σ ω))^2
    rw [min_eq_left hu']
  have hpos (ω : Ω) (t : ℝ≥0) : 0<D t ω := by
    let u := min t (σ ω)
    have h := ((p ω).clock_read (hc ω |>.comp continuous_real_toNNReal) (by simpa using h0 ω)
      hl hr hra hK hφ).2.2.2.1 (u:ℝ) ⟨u.coe_nonneg,NNReal.coe_le_coe.2 (min_le_right _ _)⟩
    simpa only [D,recordSlope,Function.comp_def,Real.toNNReal_coe,u] using h.2.1
  have hyb (i : Fin 7) (t : ℝ≥0) (ω : Ω) : |Y i t ω|≤N := by
    have hh := controlEnvelope_bound Y i t ω
    have he := hbound ω (min t (σ ω)) (min_le_right _ _)
    have he' : controlEnvelope Y t ω≤N := by
      simpa only [recordControlEnvelope,min_assoc,min_self,controlEnvelope,Y] using he
    exact hh.trans he'
  have hN0 : 0<N := zero_lt_one.trans_le hN
  have hβK (t : ℝ≥0) (ω : Ω) : |β (min t (σ ω)) ω|≤N := by
    have he : β (min t (σ ω)) ω=recordInnovation q xL ρL xR ρR (w · ω) (min t (σ ω)) :=
      (hβe ω ⟨bot_le,min_le_right _ _⟩).symm
    rw [he]
    exact hyb 0 t ω
  refine ⟨hD,hG,hI,hC,hIe,fun ω t => ?_,fun ω t => ?_,fun ω => ?_⟩
  · have hd := hpos ω t
    have hb : |D t ω|≤N := hyb 1 t ω
    have hi : |(D t ω)⁻¹|≤N := hyb 6 t ω
    rw [abs_of_pos (inv_pos.2 hd),←one_div] at hi
    have hprod := (div_le_iff₀ hd).1 hi
    refine ⟨hb,hyb 5 t ω,?_,?_,?_⟩
    · rw [←one_div]
      exact (div_le_iff₀ hN0).2 (by simpa only [mul_comm] using hprod)
    · rw [←one_div]
      apply (div_le_iff₀ (pow_pos hN0 2)).2
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hprod 2
      simpa only [one_pow,mul_pow,mul_comm] using hsq
    · rw [abs_of_pos hd] at hb
      exact pow_le_pow_left₀ hd.le hb 2
  · let u := min t (σ ω)
    rw [hMβ ω u (min_le_right _ _)]
    refine (abs_add_le _ _).trans (add_le_add (hβK t ω) ?_)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(u:ℝ))
      (C:=N) (fun r _ => by rw [Real.norm_eq_abs]; exact hyb 5 r.toNNReal ω)
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg u.coe_nonneg] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left (show (u:ℝ)≤N from (NNReal.coe_le_coe.2 (min_le_right _ _)).trans (hσN ω)) hN0.le])
  · exact (le_abs_self _).trans (hyb 4 (σ ω) ω)

end IGBlueprint.Lib.N4_1
