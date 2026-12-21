import IGBlueprint.Lib.N4_1RecordControlRead
import IGBlueprint.Lib.N4_1RecordOldDrift
import IGBlueprint.Lib.N4_1ProtectedRegionSystem
import IGBlueprint.Lib.N4_1CanonicalImageSampling

/-! A canonically bounded stopped record has the equivalent tilted
law and the genuine image-clock Brownian innovation, with its mixed
old/image martingale compensation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {w β : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {nL nR mL mR : ℕ}

set_option maxHeartbeats 1000000 in
theorem bounded_record_innovations (hw : Adapted F w) (hc : ∀ ω, Continuous (w · ω))
    (h0 : ∀ ω, w 0 ω=0) (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    {a l r : ℝ} (ha : 0<a) (hl : l<0) (hr : 0<r) (hra : r<a)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => w t.toNNReal ω) (σ ω) a l r K φ)
    {q : ℝ} (hq : 0<q) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (hL : ∀ i, xL (eL i)∈Icc l 0) (hR : ∀ i, xR (eR i)∈Icc 0 r)
    (hLo : ∀ i, i∉range eL → xL i≤l) (hRo : ∀ i, i∉range eR → r≤xR i)
    (hL0 : ∀ i, xL i≤0) (hR0 : ∀ i, 0≤xR i)
    (hβ : IsFilteredBrownianReal F β P) (hβc : ∀ ω, Continuous (β · ω))
    (hβe : ∀ ω, EqOn (recordInnovation q xL ρL xR ρR (w · ω)) (β · ω) (Icc 0 (σ ω)))
    (hfL : ∀ ω i, ClosedForce (fun t : ℝ => w t.toNNReal ω)
      (fun t : ℝ => recordLeft (xL i) (w · ω) t.toNNReal) (σ ω))
    (hfR : ∀ ω i, ClosedForce (fun t : ℝ => w t.toNNReal ω)
      (fun t : ℝ => recordRight (xR i) (w · ω) t.toNNReal) (σ ω))
    {N : ℝ} (hN : 1≤N) (hσN : ∀ ω, (σ ω:ℝ)≤N)
    (hbound : ∀ ω t, t≤σ ω →
      recordControlEnvelope q a K xL ρL xR ρR eL eR (w · ω) (σ ω) t≤N) :
    let D := fun t ω => recordSlope a K (w · ω) (min t (σ ω))
    let H := fun t ω => recordCurvature q a K (w · ω) (min t (σ ω))
    let G := fun t ω => recordImageInnovation q a K xL ρL xR ρR eL eR (w · ω) (min t (σ ω))
    let I := fun t ω => recordImageClock a K (w · ω) (min t (σ ω))
    let C := fun t ω => recordChartDrift q a K xL ρL xR ρR eL eR (w · ω) (min t (σ ω))
    let J := extendedRecordClock I σ
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
      ∃ M : ℝ≥0 → Ω → ℝ, IsFilteredBrownianReal F M Q ∧ (∀ ω, Continuous (M · ω)) ∧
        (∀ ω t, t≤σ ω→M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω) ∧
        Martingale G F Q ∧ Martingale (fun t ω => G t ω^2-I t ω) F Q ∧
        Martingale (fun t ω => G t ω*M (min t (σ ω)) ω-
          ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) F Q ∧
        ∃ (hτ : ∀ u, IsStoppingTime F (invClock J u))
          (hmono : ∀ u v, u≤v→∀ ω, invClock J u ω ≤ invClock J v ω)
          (B : ℝ≥0 → Ω → ℝ),
          IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt F hτ hmono) B Q ∧
          (∀ ω, Continuous (B · ω)) ∧ (∀ ω t, t≤σ ω→B (I t ω).toNNReal ω=G t ω) ∧
          IsStoppingTime (Zhan.Retarget.timeChangeFilt F hτ hmono)
            (fun ω => ((I (σ ω) ω).toNNReal:WithTop ℝ≥0)) ∧
          (∀ ω, 0<σ ω→0<I (σ ω) ω) ∧
          (∀ ω u, I (invClockT J u ω) ω=min (u:ℝ) (I (σ ω) ω)) ∧
          ∀ Y : ℝ≥0 → Ω → ℝ, StoppedScalarRead F σ Y →
            Adapted (Zhan.Retarget.timeChangeFilt F hτ hmono) (fun u ω => Y (invClockT J u ω) ω) ∧
            ∀ ω, Continuous (fun u => Y (invClockT J u ω) ω) := by
  intro D H G I C J
  let W := fun (u : ℝ) ω => w u.toNNReal ω
  let X := fun (u : ℝ) ω => retainedRecordForces xL xR eL eR (w · ω) u.toNNReal
  let R := fun (u : ℝ) ω => remoteRecordDrift xL ρL xR ρR eL eR (w · ω) u.toNNReal
  let b := Sum.elim (ρL ∘ eL) (ρR ∘ eR)
  let Y := fun (i : Fin 7) t ω => recordControlVector q a K xL ρL xR ρR eL eR (w · ω) (min t (σ ω)) i
  obtain ⟨hY,_⟩ := record_control_reads hw hc h0 hσ ha hl hr hra hK hφ p q xL ρL xR ρR eL eR hL hR hLo hRo
  obtain ⟨hXm,hXc,hXI,hRm,hRc,_,_⟩ := record_force_data hw hc h0 hl hr p xL ρL xR ρR eL eR hL hR hLo hRo
  have hD : StoppedScalarRead F σ D := hY 1
  have hH : StoppedScalarRead F σ H := hY 2
  have hG : StoppedScalarRead F σ G := hY 3
  have hI : StoppedScalarRead F σ I := hY 4
  have hC : StoppedScalarRead F σ C := hY 5
  have hWc (ω : Ω) : Continuous (W · ω) := (hc ω).comp continuous_real_toNNReal
  have hW0 (ω : Ω) : W 0 ω=0 := by simpa only [W,Real.toNNReal_zero] using h0 ω
  have hf (ω : Ω) (i : Fin mL ⊕ Fin mR) : ClosedForce (W · ω) (fun t => X t ω i) (σ ω) := by
    cases i with
    | inl i => exact hfL ω (eL i)
    | inr i => exact hfR ω (eR i)
  have hWβ (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) : W t ω/Real.sqrt q=β t ω+
      ∫ u in (0:ℝ)..t,((∑ i,b i/(W u ω-X u ω i))+R u ω)/Real.sqrt q := by
    simpa only [W,X,R,b,Real.toNNReal_coe] using
      record_old_drift (hc ω) (h0 ω) hq xL ρL xR ρR eL eR hL0 hR0 (hfL ω) (hfR ω) (hβe ω) t ht
  have hDe (ω : Ω) (t : ℝ≥0) : D t ω=(deriv (canonicalChart a K (fun u => W u ω) (min t (σ ω)))
      (W (min t (σ ω):ℝ≥0) ω)).re := by simp only [D,recordSlope,W,Real.toNNReal_coe]
  have hHe (ω : Ω) (t : ℝ≥0) : H t ω=Real.sqrt q*(deriv (deriv (canonicalChart a K (fun u => W u ω) (min t (σ ω))))
      (W (min t (σ ω):ℝ≥0) ω)).re/2 := by simp only [H,recordCurvature,W,Real.toNNReal_coe]
  have hGe (ω : Ω) (t : ℝ≥0) : G t ω=
      ((canonicalChart a K (fun u => W u ω) (min t (σ ω)) (W (min t (σ ω):ℝ≥0) ω)).re -
        (canonicalChart a K (fun u => W u ω) 0 (W 0 ω)).re)/Real.sqrt q -
      chartCompensator q b (fun u => canonicalChart a K (fun v => W v ω) u.toNNReal)
        (fun u i => X u ω i) (min t (σ ω):ℝ≥0) := by
    simp only [G,recordImageInnovation,recordImageValue,recordImageMark,chartCompensator,b,W,X,
      Real.toNNReal_coe,Real.toNNReal_zero]
    rw [sub_div]
  have hIe (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) : I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2 := by
    simp only [I,recordImageClock,min_eq_left ht]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hu' := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht
    change _=recordSlope a K (w · ω) (min u.toNNReal (σ ω))^2
    rw [min_eq_left hu']
  have hCe (ω : Ω) (t : ℝ≥0) : C t ω=chartDrift q b (canonicalChart a K (fun u => W u ω) (min t (σ ω)))
      (W (min t (σ ω):ℝ≥0) ω) (fun i => (X (min t (σ ω):ℝ≥0) ω i:ℂ)) (R (min t (σ ω):ℝ≥0) ω) := by
    simp only [C,recordChartDrift,W,X,R,b,Real.toNNReal_coe]
  have hpos (ω : Ω) (t : ℝ≥0) : 0<D t ω := by
    let u := min t (σ ω)
    have h := ((p ω).clock_read (hWc ω) (hW0 ω) hl hr hra hK hφ).2.2.2.1
      (u:ℝ) ⟨u.coe_nonneg,NNReal.coe_le_coe.2 (min_le_right _ _)⟩
    simpa only [D,recordSlope,W,Real.toNNReal_coe,u] using h.2.1
  have hyb (i : Fin 7) (t : ℝ≥0) (ω : Ω) : |Y i t ω|≤N := by
    have hh := controlEnvelope_bound Y i t ω
    have he := hbound ω (min t (σ ω)) (min_le_right _ _)
    have he' : controlEnvelope Y t ω≤N := by
      simpa only [recordControlEnvelope,min_assoc,min_self,controlEnvelope,Y] using he
    exact hh.trans he'
  have hN0 : 0<N := zero_lt_one.trans_le hN
  let M₀ := N^2+N+1
  let c := (N^2)⁻¹
  have hNM : N≤M₀ := by dsimp [M₀]; nlinarith
  have h1M : 1≤M₀ := hN.trans hNM
  have hc0 : 0<c := inv_pos.2 (pow_pos hN0 2)
  have hc1 : c≤1 := by
    change (N^2)⁻¹≤1
    rw [←one_div]
    apply (div_le_iff₀ (pow_pos hN0 2)).2
    nlinarith
  have hβK (t : ℝ≥0) (ω : Ω) : |β (min t (σ ω)) ω|≤N := by
    have he : β (min t (σ ω)) ω=recordInnovation q xL ρL xR ρR (w · ω) (min t (σ ω)) :=
      (hβe ω ⟨bot_le,min_le_right _ _⟩).symm
    rw [he]
    exact hyb 0 t ω
  have hspeed (ω : Ω) (t : ℝ≥0) : c≤D t ω^2 ∧ D t ω^2≤M₀ := by
    have hd := hpos ω t
    have hb : |D t ω|≤N := hyb 1 t ω
    have hi : |(D t ω)⁻¹|≤N := hyb 6 t ω
    rw [abs_of_pos (inv_pos.2 hd),←one_div] at hi
    have hprod := (div_le_iff₀ hd).1 hi
    refine ⟨?_,?_⟩
    · change (N^2)⁻¹≤D t ω^2
      rw [←one_div]
      apply (div_le_iff₀ (pow_pos hN0 2)).2
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hprod 2
      simpa only [one_pow,mul_pow,mul_comm] using hsq
    · rw [abs_of_pos hd] at hb
      exact (pow_le_pow_left₀ hd.le hb 2).trans (by dsimp [M₀]; linarith)
  have hcap (ω : Ω) : N+N*(σ ω:ℝ)≤M₀ := by
    dsimp [M₀]
    nlinarith [mul_le_mul_of_nonneg_left (hσN ω) hN0.le]
  obtain ⟨Q,hQ,M,hM,hMc,hMβ,hGm,hG2,hCross,hτ,hmono,B,hB,hBc,hBr⟩ :=
    protected_region_innovations hl hr hra hK hφ p hWc hW0 hXc hXI hRc hq b
    hβ hβc hσ (ae_of_all _ hf) (ae_of_all _ hWβ) hD hH hG hI hC hDe hHe hGe hIe hCe
    hN0.le hN0.le h1M hc0 hc1 (fun ω => (hσN ω).trans hNM) hβK
    (fun t ω _ => hyb 5 t ω) hcap (fun t ω => (hyb 1 t ω).trans hNM)
    (fun t ω => (hyb 2 t ω).trans hNM) (fun t ω => (hyb 3 t ω).trans hNM)
    (fun t ω => (hyb 4 t ω).trans hNM) (fun ω t _ => hspeed ω t)
  refine ⟨Q,hQ,M,hM,hMc,hMβ,hGm,hG2,hCross,hτ,hmono,B,hB,hBc,hBr,?_⟩
  exact canonical_image_sampling hσ hD.continuous hI hIe hc0 hc1 (zero_le_one.trans h1M)
    (fun ω t _ => hspeed ω t) hτ hmono

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.bounded_record_innovations
