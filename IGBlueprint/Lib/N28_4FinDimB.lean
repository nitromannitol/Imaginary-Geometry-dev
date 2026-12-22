import IGBlueprint.Lib.N28_4FinDimA
import IGBlueprint.Lib.N23_1FinWindow
import IGBlueprint.Lib.N23_1CutPolarity
import IGBlueprint.Lib.RadTransfer

/-!
# Companion of node 28.4: the dimension bound for a short radial window

`radial_dim_of_canon`: the interior part of the radial trace in a window is the conformal image of
the interior part of the chordal trace. `ae_radial_dim`: almost surely, for the radial law with one
force point, the bound holds for every short window started at time zero.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open OneRad OneLaw ChartRad ChartProc ChartInst RadTransfer RadSew WinDet GapPath SW
open QuantumZipper.RS (CPath)

theorem dimH_mobInv_le {A C : ℝ} (hA : 0 < A) (p : ℂ) (S : Set ℂ) :
    dimH (mobInv A C p '' (S ∩ IGBlueprint.H)) ≤ dimH (S ∩ IGBlueprint.H) := by
  refine DifferentiableOn.dimH_image_le (𝕜 := ℂ) fun z hz => DifferentiableAt.differentiableWithinAt ?_
  have hz' : (z - C) / A + Complex.I ≠ 0 := q_add_I_ne hA hz.2
  unfold mobInv
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - C) / A) z :=
    (differentiableAt_id.sub_const _).div_const _
  exact ((h1.sub_const Complex.I).div (h1.add_const Complex.I) hz').const_mul p

theorem norm_mobInv_eq {A C : ℝ} {p w : ℂ} (hp : ‖p‖ = 1) (hw : w.im = 0)
    : ‖mobInv A C p w‖ = 1 ∨ mobInv A C p w = 0 := by
  by_cases hq : (w - C) / A + Complex.I = 0
  · right; unfold mobInv; rw [hq, div_zero, mul_zero]
  left
  unfold mobInv
  rw [norm_mul, hp, one_mul, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hq)]
  have h0 : ((w - C) / A).im = 0 := by rw [im_q, hw, zero_div]
  have h1 : ‖(w - C) / A - Complex.I‖ ^ 2 = ‖(w - C) / A + Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, h0]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

section Canon
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {p : Prm} {w g : ℝ≥0 → Ω → ℝ}

theorem radial_dim_of_canon {ω : Ω} {q : ℝ}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ha : 0 < a0F p w g ω) {cap : ℝ≥0} {T : ℝ} (hT : 0 < T) (hTc : T < cap)
    (hy : ∀ r ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε))
    (hCanon : CanonWDim q p cap (a0F p w g) w ω) :
    dimH (radialTip (fun t => w t ω) '' {r : ℝ≥0 | (r : ℝ) ≤ T} ∩ D) ≤
      ENNReal.ofReal (1+q/8) := by
  let W : Angle := fun t => w t ω
  let f := rp w ω
  let y := y0 p w ω
  let A0 := a0F p w g ω
  let A := Ap A0 p.ε y f
  let C := Cp A0 p.ε y f
  let u := up A0 p.ε y f
  let θ := θp p.x p.ε y f
  obtain ⟨hwin,h0,hcd,hθ0,-⟩ := canonical_window hc hε hεπ ha hT hy
  change IsWindow W T θ A C u at hwin
  change chordDriver A C θ W u T 0 = 0 at h0
  change chordDriver A C θ W u T = chD A0 p.ε y f T at hcd
  obtain ⟨η,hη,hηc,hdim⟩ := hCanon T hT.le hTc hy
  rw [← hcd] at hη
  refine (dimH_mono ?_).trans
    ((dimH_mobInv_le (C := C 0) (hwin.A_pos 0 ⟨le_rfl,hT.le⟩) (cis (θ 0)) (η '' Icc 0 (u T))).trans hdim)
  rintro _ ⟨⟨r,hr,rfl⟩,hD⟩
  have hv : u r ∈ Icc 0 (u T) := clock_mem hT.le hwin.strictMonoOn_u hwin.u_zero ⟨r.coe_nonneg,hr⟩
  have htip : radialTip (fun t => w t ω) r = mobInv (A 0) (C 0) (cis (θ 0)) (η (u r)) :=
    hwin.radialTip_eq h0 hη hηc hr
  have him : 0 ≤ (η (u r)).im := hwin.trace_mem_Hbar h0 hη hηc hv
  refine ⟨η (u r),⟨mem_image_of_mem _ hv,?_⟩,htip.symm⟩
  refine him.lt_of_ne fun h1 => ?_
  have hD' : ‖mobInv (A 0) (C 0) (cis (θ 0)) (η (u r))‖ < 1 := by
    rw [← htip]; exact mem_ball_zero_iff.1 hD
  have hq0 : ((η (u r) - C 0)/A 0+Complex.I) ≠ 0 := by
    intro hh
    have hh' := congrArg Complex.im hh
    rw [Complex.add_im,im_q,Complex.I_im,Complex.zero_im,← h1,zero_div] at hh'
    norm_num at hh'
  rcases norm_mobInv_eq (A := A 0) (C := C 0) (SW.norm_cis' (θ 0)) h1.symm with h2 | h2
  · exact hD'.ne h2
  · have h3 := mob_mobInv (hwin.A_pos 0 ⟨le_rfl,hT.le⟩).ne'
      (cis_ne_zero (θ 0)) hq0
    rw [h2] at h3
    have h4 : (mob (A 0) (C 0) (cis (θ 0)) 0).im = A 0 := by
      unfold mob
      rw [add_zero,sub_zero,mul_div_assoc,div_self (cis_ne_zero _)]
      simp
    rw [h3,← h1] at h4
    exact (hwin.A_pos 0 ⟨le_rfl,hT.le⟩).ne h4
end Canon

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

/-- For a deterministic cut and pole, the bound holds in every cleared canonical window. -/
theorem ae_cut_window_dim (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) (pole : ℝ) (k : ℤ) (n : ℕ) :
    ∀ᵐ ω ∂P, let r := radProc q ρ μ w x B ω
      AvoidsMod pole (r.V 0 s) →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) (pole - wOf r.W s 0 - 2*π*k)
        (wOf r.W s) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      dimH (radialTip (shiftW r.W s) '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ D) ≤ ENNReal.ofReal (1+q/8) := by
  set 𝓗s := ChartRad.𝓗 q ρ μ x hBm hBc hρ P s with h𝓗s
  let p := prmOf pole k n
  let ws := wS q ρ μ w x B s
  let gs := gS q ρ μ w x B s
  have hgood := ae_goodE (q := q) (μ := μ) hB hBm hBc hρ hx
  set N := toMeasurable P {ω | ¬ GoodE q ρ μ x B ω} with hNdef
  have hN0 : P N = 0 := by rw [hNdef,measure_toMeasurable]; exact ae_iff.1 hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hGd : MeasurableSet[𝓗s 0] Nᶜ := (Ito.measurableSet_usualAugmentation_of_null hNm hN0 0).compl
  have hGood : ∀ ω ∈ Nᶜ, GoodE q ρ μ x B ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  have hwm : StronglyAdapted 𝓗s ws := fun a =>
    (measurable_wS hBm hBc hρ s a).stronglyMeasurable
  have hgm : StronglyAdapted 𝓗s gs := fun a =>
    (measurable_gS hBm hBc hρ s a).stronglyMeasurable
  have hwc : ∀ ω, Continuous (ws · ω) := continuous_wS hBc hρ s
  have hε : 0 < p.ε := by simp only [p,prmOf]; positivity
  have hε4 : 4*p.ε ≤ π := by
    simp only [p,prmOf]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [Real.pi_gt_three]
  have hεπ : p.ε < π := by linarith
  have h4 : 4*p.ε = 1 / ((n : ℝ)+1) := by dsimp [p,prmOf]; ring
  have hCanon := ae_canonW_dim (𝓗 := 𝓗s) (p := p) (μ := μ) (cap := 1) hq hε hε4 hρ
    (by norm_num) hwm hwc hgm (continuous_gS hBc hρ s)
    (isFilteredBrownianReal_βS hB hBm hBc hρ hx s) (continuous_βS hBc s) (βS_zero s) hGd
    (fun ω hω => goodPath_of_goodE hq.1 hρ hBc (hGood ω hω) s)
    (fun ω hω T hT => gapOn_of_goodE hq.1 hρ hBc (hGood ω hω) s hT)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hCanon,hNc] with ω hCanon hω
  dsimp only
  intro hav T hT hTc hin
  have hy0 := y0_wS (q := q) (ρ := ρ) (μ := μ) (w := w) (x := x) (B := B) s pole k n ω
  have hin' : ∀ a ∈ Icc 0 T, Yp p.ε (y0 p ws ω) (rp ws ω) a ∈ Icc (4*p.ε) (2*π-4*p.ε) := by
    intro a ha
    change Yp p.ε (y0 (prmOf pole k n) (wS q ρ μ w x B s) ω)
      (rp (wS q ρ μ w x B s) ω) a ∈ _
    rw [hy0,rp_wS,h4]
    exact hin a ha
  have hy4 : y0 p ws ω ∈ Icc (4*p.ε) (2*π-4*p.ε) := by
    have h := hin' 0 ⟨le_rfl,hT.le⟩
    rwa [ChartInst.Yp_zero hwc hε hεπ] at h
  have hyI : y0 p ws ω ∈ Ioo 0 (2*π) := ⟨by linarith [hy4.1],by linarith [hy4.2]⟩
  exact radial_dim_of_canon (g := gs) (cap := 1) (hwc ω) hε hεπ (aOf_pos hyI) hT
    (by simpa only [NNReal.coe_one] using hTc) hin' (hCanon hω hy4 (sin_ne_of_avoids s pole k n hav))

/-- Almost surely the bound holds in every short window started at time zero. -/
theorem ae_radial_dim (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ T : ℝ, 0 < T → T ≤ π/16 →
      (∀ v ∈ Icc (0 : ℝ) T, |r.W v.toNNReal - r.W 0| < π/8) →
      dimH (radialTip r.W '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ D) ≤ ENNReal.ofReal (1+q/8) := by
  change ∀ᵐ r ∂radial q μ (CircleWord.one w (w+x) ρ), _
  obtain ⟨P,hP,hB,hP0⟩ := RadTransfer.exists_wiener
  let _ := hP
  let X := radProc q ρ μ w x canonBM0
  have hAll := ae_all_iff.2 fun pole : ℚ => ae_all_iff.2 fun k : ℤ => ae_all_iff.2 fun n : ℕ =>
    ae_cut_window_dim (μ := μ) (w := w) hq hρ hx hB measurable_canonBM0 continuous_canonBM0
      0 (pole : ℝ) k n
  apply RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq.1 hρ hx hB hP0
  filter_upwards [hAll] with f hAll
  have hc : Continuous (X f).W := (continuous_radProc continuous_canonBM0 hρ f).1
  intro T hT hTπ hcl
  obtain ⟨pole,k,n,hav,-,hin⟩ := exists_window_pole hc hT hTπ hcl ((X f).V 0 0)
  have hsh : shiftW (X f).W 0 = (X f).W := by
    funext t; change (X f).W (0+t) = _; rw [zero_add]
  have hw : wOf (X f).W 0 = fun r => (X f).W r.toNNReal := by
    funext r; change (X f).W (0+r.toNNReal) = _; rw [zero_add]
  have h := hAll pole k n hav T hT (by linarith [Real.pi_lt_four]) (by
    intro a ha
    have h1 := hin a ha
    change Yp _ ((pole : ℝ) - wOf (X f).W 0 0 - 2*π*k) (wOf (X f).W 0) a ∈ _
    rw [hw]
    simpa only [Real.toNNReal_zero] using h1)
  change dimH (radialTip (shiftW (X f).W 0) '' _ ∩ D) ≤ _ at h
  rwa [hsh] at h

end IGBlueprint.Lib.N28_4Fin
