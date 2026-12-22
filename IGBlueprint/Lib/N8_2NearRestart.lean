import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2NearMarkEq

/-! # The restart state of a path with a mark just right of the launch

The restart state at level `r` of a force path whose first right mark starts at `e < r` is the near
level map of the log-angle of a stationary-type path started from the two marks `0` and `e`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec2.Assembly3 InteractingSLE.Sec2.TwoSeed InteractingSLE.Sec2.Jacobi
open InteractingSLE.Supp12.Aux4 InteractingSLE.Supp12.DS3Reach
open InteractingSLE.Supp12
open IGBlueprint.Lib.N8_2NearHit

theorem near_restartState_eq {κ e : ℝ} {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) {Ω : Type*}
    {ω : Ω} {xL yL ρL' : Fin nL → ℝ} {xR yR ρR' : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {Z : Ω → ℝ≥0∞} {η r : ℝ}
    (he : 0 < e) (hκ : 0 < κ)
    (hp : IsForcePath xL xR ρL' ρR' (W · ω) (fun i t => VL i t ω) (fun j t => VR j t ω) (Z ω))
    {b' : ℝ≥0 → ℝ}
    (hpQ : IsSLEPathUpTo κ xL xR (seedW yL ρL') (seedW yR ρR') (W · ω) (fun i t => VL i t ω)
      (fun j t => VR j t ω) b' (entT (η / 2) yL yR Z W VL VR ω))
    {sL sR : ℝ} (hsL : -2 < sL) (hsR : -2 < sR) {Gw : ℝ≥0 → ℝ} {Gl Gr : Fin 1 → ℝ≥0 → ℝ}
    {bG : ℝ≥0 → ℝ} (hbG : Continuous bG)
    (hpG : IsIntegratedSLEPath κ (fun _ : Fin 1 => 0) (fun _ => e) (fun _ => sL) (fun _ => sR)
      Gw Gl Gr bG ⊤)
    (hagree : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ entT (η / 2) yL yR Z W VL VR ω →
      Gw t = W t ω ∧ Gl 0 t = VL ⟨0, hnL⟩ t ω ∧ Gr 0 t = VR ⟨0, hnR⟩ t ω)
    (hlt : entT (η / 2) yL yR Z W VL VR ω < Z ω)
    {U : ℝ → ℝ} (hUc : Continuous U) (hU01 : ∀ v, U v ∈ Icc (0:ℝ) 1)
    (hUeq : ∀ u, U u = logAngle Gw Gl Gr ⊤ u)
    (hL0 : yL ⟨0, hnL⟩ = 0) (hR0 : yR ⟨0, hnR⟩ = 0) (hLx : ∀ i, yL i = 0 → xL i = 0)
    (hRx : ∀ j, yR j = 0 → xR j = e) (hLη : ∀ i, yL i ≠ 0 → xL i ≤ -η)
    (hRη : ∀ j, yR j ≠ 0 → η ≤ xR j) (hr0 : 0 < r) (her : e < r) (hrη : r ≤ η / 4)
    (hr1 : r ≤ 1) :
    tauR hnL hnR r Z VL VR ω < Z ω ∧
      restartState hnL hnR r Z W VL VR ω =
        let q := nearMap (R := r.toNNReal) (η / 2) yL yR (fun i => xL i - e) (fun j => xR j - e)
          (vPath U hUc)
        (e + q.1, q.2) := by
  have hη : 0 < η := by linarith
  have hδ : 0 < η / 2 := by linarith
  set R : ℝ≥0 := r.toNNReal with hRdef
  have hRr : (R : ℝ) = r := Real.coe_toNNReal _ hr0.le
  have hxL0 : xL ⟨0, hnL⟩ = 0 := hLx _ hL0
  have hxR0 : xR ⟨0, hnR⟩ = e := hRx _ hR0
  have hstate : ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z ω → |W t ω| ≤ cg hnL hnR VL VR t ω := by
    intro t ht
    have hL : VL ⟨0, hnL⟩ t ω ≤ xL ⟨0, hnL⟩ := hp.vL_le_xL ht ⟨0, hnL⟩
    have hR : xR ⟨0, hnR⟩ ≤ VR ⟨0, hnR⟩ t ω := hp.xR_le_vR ht ⟨0, hnR⟩
    have h1 : VL ⟨0, hnL⟩ t ω ≤ W t ω := hp.vL_le_w ht ⟨0, hnL⟩
    have h2 : W t ω ≤ VR ⟨0, hnR⟩ t ω := hp.w_le_vR ht ⟨0, hnR⟩
    rw [hxL0] at hL
    rw [hxR0] at hR
    change |W t ω| ≤ VR ⟨0, hnR⟩ t ω - VL ⟨0, hnL⟩ t ω
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h00 : VR ⟨0, hnR⟩ 0 ω - VL ⟨0, hnL⟩ 0 ω = e := by
    have h1 : VL ⟨0, hnL⟩ 0 ω = xL ⟨0, hnL⟩ := hp.vL_zero ⟨0, hnL⟩
    have h2 : VR ⟨0, hnR⟩ 0 ω = xR ⟨0, hnR⟩ := hp.vR_zero ⟨0, hnR⟩
    rw [h1, h2, hxL0, hxR0, sub_zero]
  have hD : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ tauR hnL hnR r Z VL VR ω → (t : ℝ≥0∞) < Z ω →
      cg hnL hnR VL VR t ω ≤ r := by
    intro t ht htZ
    rcases ht.lt_or_eq with h | h
    · exact (crossGap_lt_of_lt_tauR hnL hnR h).2.le
    rcases eq_or_ne t 0 with h0 | h0
    · subst h0
      change VR ⟨0, hnR⟩ 0 ω - VL ⟨0, hnL⟩ 0 ω ≤ r
      rw [h00]; exact her.le
    have hc : ContinuousOn (fun s => cg hnL hnR VL VR s ω) {s | (s : ℝ≥0∞) < Z ω} :=
      (hp.continuousOn_vR ⟨0, hnR⟩).sub (hp.continuousOn_vL ⟨0, hnL⟩)
    have hsub : Iio t ⊆ {s : ℝ≥0 | (s : ℝ≥0∞) < Z ω} :=
      fun s hs => lt_trans (ENNReal.coe_lt_coe.2 hs) htZ
    have htm : t ∈ closure (Iio t) := by
      rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h0⟩]
      exact le_refl t
    exact ContinuousWithinAt.closure_le htm ((hc t htZ).mono hsub) continuousWithinAt_const
      fun s hs => (crossGap_lt_of_lt_tauR hnL hnR
        (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs) h.le)).2.le
  -- `τ_r` comes before the localization time
  have hτent : tauR hnL hnR r Z VL VR ω < entT (η / 2) yL yR Z W VL VR ω := by
    have : Nonempty (Fin nL ⊕ Fin nR) := ⟨Sum.inl ⟨0, hnL⟩⟩
    have hτle := tauR_le hnL hnR hp hr0.le
    have hτ1 : tauR hnL hnR r Z VL VR ω < 1 := by
      refine lt_of_le_of_lt hτle ?_
      rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, Real.toNNReal_lt_iff_lt_coe (by positivity),
        NNReal.coe_one]
      nlinarith
    by_contra hcon
    push Not at hcon
    have hentle : entT (η / 2) yL yR Z W VL VR ω ≤
        hitTime (killedFam Z (gapFam (η / 2) yL yR W VL VR)) (η / 2) ω := min_le_left _ _
    rcases min_cases (hitTime (killedFam Z (gapFam (η / 2) yL yR W VL VR)) (η / 2) ω) 1
      with ⟨hm, -⟩ | ⟨hm, -⟩
    swap
    · have : (1 : ℝ≥0∞) ≤ tauR hnL hnR r Z VL VR ω := by rw [← hm]; exact hcon
      exact absurd hτ1 (not_lt.2 this)
    have hentζ : hitTime (killedFam Z (gapFam (η / 2) yL yR W VL VR)) (η / 2) ω < Z ω := by
      rw [← hm]; exact hlt
    set s := (hitTime (killedFam Z (gapFam (η / 2) yL yR W VL VR)) (η / 2) ω).toNNReal
    have hsne : hitTime (killedFam Z (gapFam (η / 2) yL yR W VL VR)) (η / 2) ω ≠ ⊤ :=
      ne_top_of_lt hentζ
    have hcont : ∀ k, ContinuousOn (gapFam (η / 2) yL yR W VL VR k · ω)
        {t | (t : ℝ≥0∞) < Z ω} := by
      rintro (i | j)
      · simp only [gapFam, Sum.elim_inl]
        split_ifs
        · exact continuousOn_const
        · exact hp.continuousOn_w.sub (hp.continuousOn_vL i)
      · simp only [gapFam, Sum.elim_inr]
        split_ifs
        · exact continuousOn_const
        · exact (hp.continuousOn_vR j).sub hp.continuousOn_w
    obtain ⟨t, hts, k, hk⟩ := (hitTime_le_iff_of_isClosed
      (isClosed_killedFam (by linarith) hcont) (s := s)).1
      (le_of_eq (ENNReal.coe_toNNReal hsne).symm)
    have ht1 : (t : ℝ≥0∞) ≤ hitTime (killedFam Z (gapFam (η / 2) yL yR W VL VR)) (η / 2) ω := by
      rw [← ENNReal.coe_toNNReal hsne]; exact_mod_cast hts
    have ht2 : hitTime (killedFam Z (gapFam (η / 2) yL yR W VL VR)) (η / 2) ω ≤
        tauR hnL hnR r Z VL VR ω := by rw [← hm]; exact hcon
    have htζ : (t : ℝ≥0∞) < Z ω := lt_of_le_of_lt ht1 hentζ
    have htτ : (t : ℝ≥0∞) ≤ tauR hnL hnR r Z VL VR ω := ht1.trans ht2
    simp only [killedFam, Girsanov.killed_of_lt htζ] at hk
    have hW : |W t ω| ≤ r := (hstate t htζ).trans (hD t htτ htζ)
    rw [abs_le] at hW
    rcases k with i | j
    · simp only [gapFam, Sum.elim_inl] at hk
      split_ifs at hk with hi
      · linarith
      · have h1 : VL i t ω ≤ xL i := hp.vL_le_xL htζ i
        linarith [hLη i hi]
    · simp only [gapFam, Sum.elim_inr] at hk
      split_ifs at hk with hj
      · linarith
      · have h1 : xR j ≤ VR j t ω := hp.xR_le_vR htζ j
        linarith [hRη j hj]
  have hτζ : tauR hnL hnR r Z VL VR ω < Z ω := hτent.trans hlt
  have hτe := coe_TR_eq hnL hnR hp hr0.le (by linarith)
  set T := TR hnL hnR r Z VL VR ω with hTdef
  have hTent : (T : ℝ≥0∞) < entT (η / 2) yL yR Z W VL VR ω := by rw [hτe]; exact hτent
  have hTζ : (T : ℝ≥0∞) < Z ω := by rw [hτe]; exact hτζ
  have hτT : (tauR hnL hnR r Z VL VR ω).toNNReal = T := by rw [← hτe, ENNReal.toNNReal_coe]
  have hDge := le_crossGap_tauR hnL hnR hp hτζ
  rw [hτT] at hDge
  have hDle := hD T (le_of_eq hτe) hTζ
  have hag := hagree T hTent.le
  have hsep : sepN Gl Gr T = r := by
    simp only [sepN, hag.2.1, hag.2.2]
    simp only [cg] at hDge hDle
    linarith
  have hρLf : (-2 : ℝ) < (fun _ : Fin 1 => sL) 0 := hsL
  have hρRf : (-2 : ℝ) < (fun _ : Fin 1 => sR) 0 := hsR
  have hle : log e ≤ log r := log_le_log he her.le
  have hhit : hitTime Gl Gr ⊤ (log r) = T := by
    obtain ⟨-, hs, -⟩ := near_hitTime_spec he hκ hρLf hρRf hpG hbG hle
    rw [exp_log hr0] at hs
    rcases lt_trichotomy (hitTime Gl Gr ⊤ (log r)) T with h1 | h1 | h1
    · have h2 := near_sepN_lt he hκ hρLf hρRf hpG (t₀ := T) ENNReal.coe_lt_top h1 le_rfl
      rw [hs, hsep] at h2
      exact absurd h2 (lt_irrefl _)
    · exact h1
    · have h2 := near_sepN_lt he hκ hρLf hρRf hpG (t₀ := hitTime Gl Gr ⊤ (log r))
        ENNReal.coe_lt_top h1 le_rfl
      rw [hs, hsep] at h2
      exact absurd h2 (lt_irrefl _)
  have hUfun : U = logAngle Gw Gl Gr ⊤ := funext hUeq
  obtain ⟨hl, hu, hw⟩ := near_recover he hκ hρLf hρRf hpG hbG hle
  rw [hhit, ← hUfun] at hl hu hw
  have hrmem : r ∈ Ioc (0 : ℝ) R := ⟨hr0, by rw [hRr]⟩
  have hlow : Gl 0 T = e + InteractingSLE.Supp12.Aux4.low (vPath (R := R) U hUc) R := by
    rw [hRr, hl, low_vPath hUc hU01 hrmem]
  have hupp : Gr 0 T = e + InteractingSLE.Supp12.Aux4.upp (vPath (R := R) U hUc) R := by
    rw [hRr, hu, upp_vPath hUc hU01 hrmem]
  have hdrv : W T ω = e + InteractingSLE.Supp12.Aux4.drv (vPath (R := R) U hUc) R := by
    rw [hRr, ← hag.1, hw, drv_vPath hUc hU01 hrmem]
  have hWlow : ∀ t ≤ T, -r ≤ W t ω ∧ W t ω ≤ r := fun t ht => by
    have htζ : (t : ℝ≥0∞) < Z ω := lt_of_le_of_lt (by exact_mod_cast ht) hTζ
    have h1 := hD t (by rw [← hτe]; exact_mod_cast ht) htζ
    exact abs_le.1 ((hstate t htζ).trans h1)
  have hk : (R : ℝ) ^ 2 / (4 * (η / 2) ^ 2) < 1 := by
    rw [hRr, div_lt_one (by positivity)]; nlinarith
  have hRsep : (R : ℝ) = sepN Gl Gr T := by rw [hRr, hsep]
  refine ⟨hτζ, ?_⟩
  simp only [restartState, nearMap]
  refine Prod.ext hdrv (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · simp only
    change VL i T ω - W T ω = _
    rw [hdrv]
    by_cases hi : yL i = 0
    · simp only [hi, ↓reduceIte]
      have h1 : VL i T ω = VL ⟨0, hnL⟩ T ω := hpQ.vL_eq_of_xL_eq (by rw [hLx i hi, hxL0]) hTent
      rw [h1, ← hag.2.1, hlow]
      ring
    · simp only [hi, ↓reduceIte]
      have h1 : VL i T ω = e + mark (FL (η / 2)) (xL i - e) (vPath (R := R) U hUc) R := by
        refine near_mark_eq he hκ hρLf hρRf hpG hbG hUc hU01 hUeq (t₁ := T) ENNReal.coe_lt_top
          hRsep (isCut_FL hδ) hk (Or.inl fun x => ?_) (Y := fun t => VL i t ω) (x₀ := xL i) ?_ ?_
        · rw [FL]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_of_le_right hδ.le)
        · exact (hp.continuousOn_vL i).comp continuous_real_toNNReal.continuousOn fun s hs =>
            lt_of_le_of_lt (by exact_mod_cast Real.toNNReal_le_iff_le_coe.2 hs.2) hTζ
        · intro t ht
          have htent : (t : ℝ≥0∞) < entT (η / 2) yL yR Z W VL VR ω :=
            lt_of_le_of_lt (by exact_mod_cast ht) hTent
          rw [hpQ.vL_eq htent i]
          congr 1
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
          rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
          have hst : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
          have hsζ : (s.toNNReal : ℝ≥0∞) < Z ω := lt_of_le_of_lt (by exact_mod_cast hst) hTζ
          have hGw := (hagree s.toNNReal (le_trans (by exact_mod_cast hst) hTent.le)).1
          have h1 : VL i s.toNNReal ω ≤ xL i := hp.vL_le_xL hsζ i
          have hgap : VL i s.toNNReal ω - W s.toNNReal ω ≤ -(η / 2) := by
            linarith [hLη i hi, (hWlow _ hst).1]
          rw [hGw, FL_eq_inv hδ hgap]; ring
      rw [h1]
      ring
  · simp only
    change VR j T ω - W T ω = _
    rw [hdrv]
    by_cases hj : yR j = 0
    · simp only [hj, ↓reduceIte]
      have h1 : VR j T ω = VR ⟨0, hnR⟩ T ω := hpQ.vR_eq_of_xR_eq (by rw [hRx j hj, hxR0]) hTent
      rw [h1, ← hag.2.2, hupp]
      ring
    · simp only [hj, ↓reduceIte]
      have h1 : VR j T ω = e + mark (FR (η / 2)) (xR j - e) (vPath (R := R) U hUc) R := by
        refine near_mark_eq he hκ hρLf hρRf hpG hbG hUc hU01 hUeq (t₁ := T) ENNReal.coe_lt_top
          hRsep (isCut_FR hδ) hk (Or.inr fun x => ?_) (Y := fun t => VR j t ω) (x₀ := xR j) ?_ ?_
        · rw [FR]; exact div_nonneg zero_le_one (le_max_of_le_right hδ.le)
        · exact (hp.continuousOn_vR j).comp continuous_real_toNNReal.continuousOn fun s hs =>
            lt_of_le_of_lt (by exact_mod_cast Real.toNNReal_le_iff_le_coe.2 hs.2) hTζ
        · intro t ht
          have htent : (t : ℝ≥0∞) < entT (η / 2) yL yR Z W VL VR ω :=
            lt_of_le_of_lt (by exact_mod_cast ht) hTent
          rw [hpQ.vR_eq htent j]
          congr 1
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
          rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
          have hst : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
          have hsζ : (s.toNNReal : ℝ≥0∞) < Z ω := lt_of_le_of_lt (by exact_mod_cast hst) hTζ
          have hGw := (hagree s.toNNReal (le_trans (by exact_mod_cast hst) hTent.le)).1
          have h1 : xR j ≤ VR j s.toNNReal ω := hp.xR_le_vR hsζ j
          have hgap : η / 2 ≤ VR j s.toNNReal ω - W s.toNNReal ω := by
            linarith [hRη j hj, (hWlow _ hst).2]
          rw [hGw, FR_eq_inv hδ hgap]; ring
      rw [h1]
      ring

end IGBlueprint.Lib.N8_2Arc
