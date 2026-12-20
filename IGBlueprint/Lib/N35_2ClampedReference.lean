import IGBlueprint.Lib.N35_2PassiveCollar
import IGBlueprint.Lib.N35_2PrefixUnique
import IGBlueprint.Lib.N35_2TiltBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapEst IGBlueprint.Lib.N20_2
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneRad

/-- A clamped passive gap driven by the actual reference driver has all
the required estimates on a fixed collar-controlled horizon. -/
theorem reference_passive_bound {q μ w ρ : ℝ} {r : Radial} {B : Angle}
    (hs : r.solves q μ (.one w (w+π) ρ) B) (hB0 : B 0=0) (hl : r.life=⊤)
    {T : ℝ≥0} {ε c z : ℝ} (hε : 0<ε) (hεπ : ε<π) (hc : 0<c)
    (hz : 0≤π-z) (hz' : π-z<c)
    (hband : ∀ t≤T, r.oneGap t∈Icc (2*ε) (2*π-2*ε))
    (hcol : ∀ t≤T, c≤Real.sin (r.oneGap t/2)*Real.exp (atr r.oneGap t/16)) :
    let X := fun t : ℝ≥0 => pathSol (gDrift 1 0 ε) z (fun u : ℝ => -(r.W u.toNNReal-r.W 0)) (t:ℝ)
    ∀ t≤T, X t∈Icc ε (2*π-ε) ∧ X t∈Ioo 0 (2*π) ∧
      0≤Real.cot (X t/2)-Real.cot (r.oneGap t/2) ∧
      Real.cot (X t/2)-Real.cot (r.oneGap t/2) ≤ (π-z)/c^2*Real.exp (-(t:ℝ)/16) := by
  intro X
  let S := fun u : ℝ=>r.oneGap u.toNNReal
  let Y := fun u : ℝ=>X u.toNNReal
  have hWc := hs.1.1
  have hnoise : Continuous (fun u : ℝ => -(r.W u.toNNReal-r.W 0)) :=
    ((hWc.comp continuous_real_toNNReal).sub continuous_const).neg
  have hScont : Continuous S := ((hs.1.2.1 0).sub hWc).comp continuous_real_toNNReal
  have hYcont : ContinuousOn Y (Icc 0 (T:ℝ)) := by
    have hp := continuousOn_pathSol (x := z) (admissible_gDrift (m := 0) (by norm_num : (0:ℝ)≤1) hε hεπ)
      hnoise T.coe_nonneg
    apply hp.congr
    intro u hu
    simp only [Y,X,Real.coe_toNNReal _ hu.1]
  have hSr : ∀ u∈Icc 0 (T:ℝ), S u ∈ Ioo 0 (2*π) ∧ S u∈Icc (2*ε) (2*π-2*ε) := by
    intro u hu
    have hh := hband u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
  let i : (CircleWord.one w (w+π) ρ).Idx := ⟨0,by simp [CircleWord.one]⟩
  have hV (t : ℝ≥0) : r.V 0 t = w+π+cotInt r.oneGap t := by
    have h := ((hs.2 t (by simp [hl])).2.2.1 i).2
    rw [one_v,radial_gap_one] at h
    exact h
  have hw0 : r.W 0=w := (radial_initial_state hs hB0).1
  have hS0 : S 0=π := by
    change r.oneGap (Real.toNNReal 0)=π
    rw [Real.toNNReal_zero]
    change r.V 0 0-r.W 0=π
    rw [hV 0,hw0]
    simp [cotInt,CircleWord.one]
  have hY0 : Y 0=z := by
    have h := pathSol_eq (x := z) (admissible_gDrift (m := 0) (by norm_num : (0:ℝ)≤1) hε hεπ)
      hnoise (show (0:ℝ)≤0 from le_rfl)
    simpa [Y,X] using h
  have hEq (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) :
      S u-Y u = π-z+∫ v in (0:ℝ)..u, gDrift 1 0 ε (S v)-gDrift 1 0 ε (Y v) := by
    have hY := pathSol_eq (x := z) (admissible_gDrift (m := 0) (by norm_num : (0:ℝ)≤1) hε hεπ)
      hnoise hu.1
    have hY' : Y u=z+(-(r.W u.toNNReal-r.W 0))+∫ v in (0:ℝ)..u, gDrift 1 0 ε (Y v) := by
      change pathSol (gDrift 1 0 ε) z (fun v : ℝ => -(r.W v.toNNReal-r.W 0)) (u.toNNReal:ℝ) = _
      rw [Real.coe_toNNReal _ hu.1,hY]
      congr 1
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hu.1] at hv
      simp only [Y,X,Real.coe_toNNReal _ hv.1]
    have hS' : S u=π+(-(r.W u.toNNReal-r.W 0))+∫ v in (0:ℝ)..u, gDrift 1 0 ε (S v) := by
      have h := hV u.toNNReal
      change r.V 0 u.toNNReal-r.W u.toNNReal=_
      rw [h,hw0]
      unfold cotInt
      rw [Real.coe_toNNReal _ hu.1]
      have he : (∫ v in (0:ℝ)..u, Real.cot (S v/2)) = ∫ v in (0:ℝ)..u, gDrift 1 0 ε (S v) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hu.1] at hv
        have hh := (hSr v ⟨hv.1,hv.2.trans hu.2⟩).2
        change Real.cot (S v/2)=gDrift 1 0 ε (S v)
        rw [gDrift_of_mem (show S v∈Icc ε (2*π-ε) from ⟨by linarith [hh.1],by linarith [hh.2]⟩)]
        ring
      change w+π+(∫ v in (0:ℝ)..u, Real.cot (S v/2))-r.W u.toNNReal=_
      rw [he]
      ring
    have hb := continuous_gDrift (m := 0) (by norm_num : (0:ℝ)≤1) hε hεπ
    have hsi : IntervalIntegrable (fun v=>gDrift 1 0 ε (S v)) volume 0 u := (hb.comp hScont).intervalIntegrable _ _
    have hyi : IntervalIntegrable (fun v=>gDrift 1 0 ε (Y v)) volume 0 u := (hb.comp_continuousOn (hYcont.mono (Icc_subset_Icc le_rfl hu.2))).intervalIntegrable_of_Icc hu.1
    rw [intervalIntegral.integral_sub hsi hyi,hS',hY']
    ring
  have hd (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) : HasDerivWithinAt (fun v => S v-Y v)
      (gDrift 1 0 ε (S u)-gDrift 1 0 ε (Y u)) (Icc 0 (T:ℝ)) u := by
    have hb := continuous_gDrift (m := 0) (by norm_num : (0:ℝ)≤1) hε hεπ
    exact ((GapPath.hasDerivWithinAt_integral_Icc
      ((hb.comp hScont).continuousOn.sub (hb.comp_continuousOn hYcont)) hu).const_add (π-z)).congr hEq (hEq u hu)
  have hA (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) :
      HasDerivWithinAt (atr r.oneGap) (1/(2*Real.sin (S u/2)^2)) (Icc 0 (T:ℝ)) u :=
    GapPath.hasDerivWithinAt_integral_Icc (continuousOn_const.div
      (continuousOn_const.mul ((Real.continuous_sin.comp_continuousOn (hScont.continuousOn.div_const 2)).pow 2))
      (fun v hv => (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (sin_half_pos (hSr v hv).1) 2)).ne')) hu
  have hb := passive_collar T.coe_nonneg hε hεπ hc hScont.continuousOn hYcont hSr (by simp [atr]) hA
    (fun u hu => by have h := hcol u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2); rwa [Real.coe_toNNReal _ hu.1] at h)
    (by rwa [hS0,hY0]) (by rwa [hS0,hY0]) hd
  intro t ht
  have hh := hb t ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  simp only [S,Y,Real.toNNReal_coe,hS0,hY0] at hh
  have hAhalf : (t:ℝ)/2≤atr r.oneGap t := by
    have hcont : ContinuousOn (fun u : ℝ => 1/(2*Real.sin (S u/2)^2)) (Icc 0 (t:ℝ)) :=
      continuousOn_const.div (continuousOn_const.mul ((Real.continuous_sin.comp_continuousOn (hScont.continuousOn.div_const 2)).pow 2))
        (fun u hu => (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (sin_half_pos (hSr u ⟨hu.1,hu.2.trans (NNReal.coe_le_coe.2 ht)⟩).1) 2)).ne')
    have h := intervalIntegral.integral_mono_on t.coe_nonneg (intervalIntegrable_const (μ := volume) (c := (1/2:ℝ)))
      (hcont.intervalIntegrable_of_Icc t.coe_nonneg)
      (fun u hu => by
        have hs := sin_half_pos (hSr u ⟨hu.1,hu.2.trans (NNReal.coe_le_coe.2 ht)⟩).1
        apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos hs 2))).2
        nlinarith [Real.sin_le_one (S u/2),mul_nonneg hs.le (sub_nonneg.2 (Real.sin_le_one (S u/2)))])
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
    simpa [atr,S,div_eq_mul_inv] using h
  refine ⟨hh.1,hh.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (div_nonneg hz (sq_nonneg _))

end IGBlueprint.Lib.N35_2
