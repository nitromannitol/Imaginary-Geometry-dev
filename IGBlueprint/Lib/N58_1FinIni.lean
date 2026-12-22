import IGBlueprint.Lib.N35_4FinIni
import IGBlueprint.Lib.N58_1FinSpt

/-!
# Node 58.1, `MissStep`: the first short window of a radial law does not come to the outermost mark

`target_spot`: the place of a mark is the image of its circle point. `ae_start`: the proof of `N35_4FinIni.ae_start` for this point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N58_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N35_4FinDet
open IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartPath IGBlueprint.Lib.WinDet IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N35_4FinIni (Clean)

theorem sin_half_gap {ε y g : ℝ} (hε : 0 < ε) (hy : y ∈ Icc (4 * ε) (2 * π - 4 * ε)) (hg : g ∈ Icc 0 (2 * π)) (h : g ≠ y) :
    Real.sin ((y - g) / 2) ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hg.1, hy.2])).ne'
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hg.2, hy.1])).ne

/-- **The place of a mark is the image of its circle point.** -/
theorem target_spot {p : Prm} {a : CircleWord} (hε : 0 < p.ε)
    (hy : p.x - a.w - 2 * π * p.k ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) {m : a.Idx} (h : a.gap m ≠ p.x - a.w - 2 * π * p.k)
    (ha : a.ordered) : target p a.w (cis (a.v m)) = ((spot p.ε (p.x - a.w - 2 * π * p.k) (a.gap m) : ℝ) : ℂ) := by
  have hs := sin_half_gap hε hy (ha.2 m) h
  have e : (p.x - a.v m) / 2 = (p.x - a.w - 2 * π * p.k - a.gap m) / 2 + ((p.k + a.turns m : ℤ) : ℝ) * π := by
    unfold CircleWord.gap CircleWord.offset; push_cast; ring
  have hs' : Real.sin ((p.x - a.v m) / 2) ≠ 0 := by rw [e]; exact RadialChordal.sin_add_int_mul_pi_ne hs _
  unfold target spot
  rw [SW.mob_eq, SW.cay_cis hs', e, RadialChordal.cot_add_int_mul_pi]
  push_cast; ring

/-- The gap of a pole opposite to the driver. -/
theorem pole_side {x w ε : ℝ} {k : ℤ} (hx : |x - (w - π)| < π / 8) (hy : x - w - 2 * π * k ∈ Icc (4 * ε) (2 * π - 4 * ε)) (hε : 0 < ε) :
    3 * π / 4 < x - w - 2 * π * k ∧ x - w - 2 * π * k < 5 * π / 4 := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have k1 : (k : ℝ) < 0 := by
    by_contra h
    have := mul_nonneg hpi.le (not_lt.1 h)
    linarith [hy.1]
  have k2 : (-2 : ℝ) < k := by
    by_contra h
    have : π * k ≤ π * (-2) := mul_le_mul_of_nonneg_left (not_lt.1 h) hpi.le
    linarith [hy.2]
  have k3 : k = -1 := by
    have h3 : k < 0 := by exact_mod_cast k1
    have h4 : -2 < k := by exact_mod_cast k2
    omega
  rw [k3]; push_cast
  constructor <;> linarith

/-- **The outermost mark is missed in the first short window.** -/
theorem ae_start {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) {m : a.Idx} (hm : Last q a m ∨ Front q a m)
    {T : ℝ≥0} (hT0 : 0 < T) (hTπ : (T:ℝ) ≤ π/16) :
    ∀ᵐ r ∂radial q μ a, Clean T (cis (a.v m)) r := by
  by_cases hk : a.killed
  · filter_upwards [(radial_clauses_killed (μ := μ) hq ha hk).2.2.2] with r hr
    have h0 := hr.2.2 hk
    intro h
    rw [h0] at h
    exact absurd h not_lt_zero
  obtain ⟨P,hP,F,X,hX,hXc,hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  have : IsProbabilityMeasure P := hP
  rw [← hL]
  apply ae_radial_of_experiment hX.2.1 hXc
  let G := (toMeasurable P {ω | ¬(X ω).solves q μ a (codeNoise · ω)})ᶜ
  have hnull : P (Gᶜ)=0 := by
    simp only [G,compl_compl,measure_toMeasurable]
    exact ae_iff.1 hX.2.2.2.2
  have hPG : ∀ᵐ ω ∂P,ω∈G := by
    rw [ae_iff]
    exact hnull
  have hG : MeasurableSet[usualAugmentation F P 0] G :=
    (Ito.measurableSet_usualAugmentation_of_null (measurableSet_toMeasurable _ _)
      (by simpa only [G,compl_compl] using hnull) 0).compl
  have hsol (ω) (hω : ω∈G) : (X ω).solves q μ a (codeNoise · ω) := by
    by_contra hbad
    exact hω (subset_toMeasurable _ _ hbad)
  let w := continuedRadialDriver q μ X codeNoise
  let v (ω) (r : ℝ) := (X ω).W r.toNNReal
  have hv (ω) : Continuous (v ω) := (hXc ω).1.comp continuous_real_toNNReal
  have hw (ω) : Continuous (rp w ω) :=
    continuous_rp (continuous_continuedRadialDriver (fun ω => (hXc ω).1) continuous_codeNoise) ω
  have hinit (ω) (hω : ω∈G) := radial_initial_state (hsol ω hω) (codeNoise_zero ω)
  have he (ω) (hT : (T:ℝ≥0∞)<(X ω).life) : EqOn (rp w ω) (v ω) (Icc 0 (T:ℝ)) := by
    intro r hr
    exact continuedRadialDriver_eq
      ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hT.le)
  -- a pole opposite to the starting point which avoids the marks
  obtain ⟨x,hx1,hx2,hxv⟩ := exists_rat_avoids_all
    (show a.w-π-π/8 < a.w-π+π/8 by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) a.v
  have hpole : |(x:ℝ)-(a.w-π)| < π/8 := abs_lt.2 ⟨by linarith,by linarith⟩
  have hAll (k : ℤ) (n : ℕ) : ∀ᵐ ω ∂P,ω∈G → (T:ℝ≥0∞)<(X ω).life →
      let p := wordWindowPrm x k n
      let y := (x:ℝ)-(X ω).W 0-2*π*k
      (∀ t∈Icc 0 (T:ℝ),Yp p.ε y (v ω) t∈Icc (4*p.ε) (2*π-4*p.ε)) →
      ∀ u : ℝ≥0,(u:ℝ)≤T → diskGenerated (X ω).W u ∧ radialTip (X ω).W u≠cis (a.v m) := by
    let p := wordWindowPrm x k n
    let y := (x:ℝ)-a.w-2*π*k
    have hε := wordWindowPrm_pos x k n
    have hε4 := wordWindowPrm_bound x k n
    have hεπ : p.ε<π := by linarith [hε4,Real.pi_pos]
    by_cases hy : y∈Icc (4*p.ε) (2*π-4*p.ε)
    · have hgap (i : a.Idx) : a.gap i≠y := by
        intro hh
        apply hxv i (k+a.turns i)
        simp only [CircleWord.gap,CircleWord.offset,y] at hh
        push_cast
        linarith
      have hXa : Adapted (usualAugmentation F P) (fun t ω => (X ω).past t) :=
        fun t => (hX.2.2.2.1 t).mono (Ito.le_usualAugmentation F P t) le_rfl
      have hcap : 0<T+1 := by positivity
      have hlocal := ae_window (c := target p a.w (cis (a.v m))) hq hk
        (Ito.isFilteredBrownianReal_usualAugmentation hX.2.2.1)
        continuous_codeNoise codeNoise_zero hXa hXc hG hPG hsol p hε hε4 hy hgap (fun hO => by
          rw [target_spot hε hy (hgap m) ha]
          have hside := pole_side hpole hy hε
          rcases hm with hm | hm
          · exact avoids_last ha hε hy hq hm (hm.near.trans_lt hside.1) hO
          · exact avoids_front ha hε hy hq hm (hside.2.trans_le hm.near) hO) hcap
      filter_upwards [hlocal] with ω hω
      dsimp only
      intro hωG hT hInside
      have hW0 : (X ω).W 0=a.w := (hinit ω hωG).1
      have hyw : y0 p w ω=y := by
        change (x:ℝ)-w 0 ω-2*π*k=y
        have hw0 : w 0 ω=(X ω).W 0 := continuedRadialDriver_eq zero_le
        rw [hw0,hW0]
      have hyv : (x:ℝ)-(X ω).W 0-2*π*k=y := by rw [hW0]
      have hInside' := hInside
      rw [hyv] at hInside'
      have hpar := chart_parameters_congr (A := 1) (y := y) (hw ω) (hv ω) hε hεπ T.2 (he ω hT)
      have hI : ∀ t∈Icc 0 (T:ℝ),Yp p.ε (y0 p w ω) (rp w ω) t∈Icc (4*p.ε) (2*π-4*p.ε) := by
        intro t ht
        rw [hyw,hpar.1 ht]
        exact hInside' t ht
      have hTc : (T:ℝ)<(T+1:ℝ≥0) := by push_cast;linarith
      obtain ⟨η,hη,hηc,hηm⟩ := hω T T.2 hTc (by simpa only [ENNReal.ofReal_coe_nnreal] using hT) hI
      rw [hyw] at hη hηc hηm
      change IsLoewnerTraceLT (chD 1 p.ε y (rp w ω) T) (up 1 p.ε y (rp w ω) T) η at hη
      change ContinuousOn η (Icc 0 (up 1 p.ε y (rp w ω) T)) at hηc
      change ∀ s∈Icc 0 (up 1 p.ε y (rp w ω) T),η s≠target p a.w (cis (a.v m)) at hηm
      have hD : chD 1 p.ε y (rp w ω) T=chD 1 p.ε y (v ω) T :=
        chart_driver_congr (hw ω) (hv ω) hε hεπ one_pos T.2 (he ω hT)
      have hu : up 1 p.ε y (rp w ω) T=up 1 p.ε y (v ω) T := hpar.2.2.2.2 (right_mem_Icc.2 T.2)
      rw [hD,hu,← hyv] at hη
      rw [hu,← hyv] at hηc hηm
      rw [← hW0] at hηm
      exact tip_miss (p := p) (hXc ω).1 hε hεπ (NNReal.coe_pos.2 hT0) hInside hη hηc hηm
    · exact ae_of_all _ fun ω hω _ => by
        dsimp only
        intro hin
        exfalso
        apply hy
        have h0 := hin 0 (left_mem_Icc.2 T.2)
        rw [WinDet.Yp_zero (hv ω) hε hεπ,(hinit ω hω).1] at h0
        exact h0
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun n => hAll k n,hPG] with ω hh hω hT hcl u hu
  have hW0 : (X ω).W 0=a.w := (hinit ω hω).1
  obtain ⟨k,n,hin⟩ := exists_window (hXc ω).1 (NNReal.coe_pos.2 hT0) hTπ (fun s hs =>
    hcl s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)) (pole := x) (by rw [hW0]; exact hpole)
  refine hh k n hω hT (fun t ht => ?_) u hu
  have h4 : 4*(wordWindowPrm x k n).ε=1/((n:ℝ)+1) := by simp only [wordWindowPrm];ring
  rw [h4]
  exact hin t ht

end IGBlueprint.Lib.N58_1Fin
