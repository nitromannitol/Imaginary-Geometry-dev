import IGBlueprint.Lib.N10_5Bad

/-!
# Node 10.5, case (d): the growth before a finite lifetime

`tail_death`: for a right total `> -2`, the probability that the lifetime is finite and that
`G = P - M` reaches `L ≥ H` before it is at most `2 H^ε / (L/e)^ε`. The phases of `N10_5Phase`
run at every localizing level `k`; near a finite lifetime the gauge is close to `1`
(`death_window`), so the event is seen by the phases at every large level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open N2_6

variable {nL nR : ℕ}

/-- The phase data at the localizing level `k`, started at the first time `G ≥ H`. -/
def phD {Ω : Type*} (A : SData nL nR) (S : Proc Ω nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0)
    (q0 q1 H : ℝ) (k : ℕ) : PhD nL nR Ω :=
  let D0 : PhD nL nR Ω := ⟨A, S, G, T, 2, k, q0, q1, fun _ => 0⟩
  { D0 with τ0 := hitAfter D0.g (Ici H) (fun _ => 0) k }

theorem tail_death {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (S : Proc Ω nL nR)
    (hE : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR P F S.W S.VL S.VR
      S.B S.ζ)
    (hthr : ¬ InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR)
    (A : SData nL nR) {q0 q1 m H L : ℝ} (hok : SOk A S.ρL S.ρR q1 m) (hAq : A.q = S.q)
    (hiP : ∀ i, i ≤ A.iP) (hi0 : ∀ i, A.i0 ≤ i) (hjM : ∀ j, A.jM ≤ j)
    (hdw : ∀ᵐ ω ∂P, S.ζ ω < ⊤ → ∀ t1 : ℝ≥0, (t1 : ℝ≥0∞) < S.ζ ω →
      (∀ u : ℝ≥0, (u : ℝ≥0∞) < S.ζ ω → 0 < S.VR A.iP u ω - S.VR A.i0 u ω) ∧
      ∃ ts : ℝ≥0, t1 ≤ ts ∧ (ts : ℝ≥0∞) < S.ζ ω ∧ ∀ u : ℝ≥0, ts ≤ u → (u : ℝ≥0∞) < S.ζ ω →
        q1 < (S.VR A.iP u ω - S.VR A.i0 u ω) / (S.VR A.iP u ω - S.W u ω))
    (hxL : S.xL A.jM ≤ 0) (hx0 : 0 ≤ S.xR A.i0) (hz0 : S.z0 ∈ sRegion A)
    (hq0 : 0 < q0) (hq01 : q0 < q1)
    (hc : ENNReal.ofReal (q1 ^ (-A.p) * ((1 + A.x ^ (-A.a)) ^ (A.p / A.a) * q0 ^ A.p)) ≤ 2⁻¹)
    (hH : 2 * (S.xR A.iP - S.xR A.i0) / q0 ≤ H) (hG0 : sG A S.z0 ≤ H) (hHL : H ≤ L) :
    P {ω | S.ζ ω < ⊤ ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧ L ≤ S.VR A.iP t ω - S.VL A.jM t ω} ≤
      2 * ENNReal.ofReal (H ^ A.ε) / ENNReal.ofReal ((L / Real.exp 1) ^ A.ε) := by
  have hq : 0 < S.q := hAq ▸ hok.q_pos
  have hD0 : 0 < S.xR A.iP - S.xR A.i0 := hz0.1
  have hHp : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hLp : 0 < L := hHp.trans_le hHL
  have hX := InteractingSLE.Coupling.isMeasurableKilledDriving_of_adaptedBefore hE.2.1 hE.2.2.1
    hE.2.2.2.1
  obtain ⟨T, ⟨hTs, hTm, hTlt, hTex⟩, -⟩ :=
    hE.exists_isAnnouncingSeq_drivingFiltration hq hthr hX
  have hTG : ∀ m, IsStoppingTime (InteractingSLE.usualAugmentation F P)
      fun ω => (T m ω : WithTop ℝ≥0) := fun m =>
    InteractingSLE.Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE hX (hTs m)
  have hgood : ∀ᵐ ω ∂P, S.Good T ω ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω → ∃ k, t ≤ T k ω) ∧
      (S.ζ ω < ⊤ → ∀ t1 : ℝ≥0, (t1 : ℝ≥0∞) < S.ζ ω →
        (∀ u : ℝ≥0, (u : ℝ≥0∞) < S.ζ ω → 0 < S.VR A.iP u ω - S.VR A.i0 u ω) ∧
        ∃ ts : ℝ≥0, t1 ≤ ts ∧ (ts : ℝ≥0∞) < S.ζ ω ∧ ∀ u : ℝ≥0, ts ≤ u → (u : ℝ≥0∞) < S.ζ ω →
          q1 < (S.VR A.iP u ω - S.VR A.i0 u ω) / (S.VR A.iP u ω - S.W u ω)) := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, ae_all_iff.2 hTlt, hTex, hdw] with ω h1 h2 h3 h4 h5
    exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  obtain ⟨G, hGmeas, hGae, hGgood⟩ := OnGood.exists_good hgood
  have hG : ∀ ω ∈ G, S.Good T ω := fun ω hω => (hGgood ω hω).1
  have hGc : P Gᶜ = 0 := ae_iff.1 hGae
  have hGm0 : MeasurableSet[InteractingSLE.usualAugmentation F P 0] G := by
    have h := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGmeas.compl
      hGc 0
    simpa only [compl_compl] using h.compl
  have hBA := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hE.1
  have hBg : InteractingSLE.IsFilteredBrownianReal (InteractingSLE.usualAugmentation F P)
      (S.Bg G) P := by
    have h := (InteractingSLE.Ito.isFilteredBrownianReal_modify hBA hGmeas hGc
      (fun ω hω => (hG ω hω).2.1)).1
    rw [InteractingSLE.Ito.nullAugmented_usualAugmentation] at h
    exact h
  have hle := InteractingSLE.Ito.le_usualAugmentation F P
  have hWA : InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ S.W :=
    InteractingSLE.Ito.adaptedBefore_mono hle hE.2.1
  have hVLA : ∀ j, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ
      (S.VL j) := fun j => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.1 j)
  have hVRA : ∀ i, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ
      (S.VR i) := fun i => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.2.1 i)
  have hBm : ∀ t, Measurable[InteractingSLE.usualAugmentation F P t] (S.B t) :=
    fun t => hBA.2.1 t
  -- the start is kept at every large level
  have hQ0 : sQ A S.z0 < 2 := by
    have hY : 0 < sY A S.z0 := hz0.2.1
    have hDY : sD A S.z0 ≤ sY A S.z0 := by
      simp only [sD, sY, sP, s0, sW, Proc.z0]
      simp only [mul_zero, add_zero]
      linarith
    exact lt_of_le_of_lt ((div_le_one hY).2 hDY) one_lt_two
  obtain ⟨k0, hk0⟩ := eventually_atTop.1
    (eventually_notMem_exitSet (isOpen_sRegion A) (compl_sRegion_nonempty A) hz0 hQ0)
  -- the phases at every level `k ≥ k0`
  set D : ℕ → PhD nL nR Ω := fun k => phD A S G T q0 q1 H k with hDdef
  set D0 : ℕ → PhD nL nR Ω := fun k => ⟨A, S, G, T, 2, k, q0, q1, fun _ => 0⟩ with hD0def
  have hMW : ∀ k ω t, sM A ((D0 k).z t ω) ≤ sW A ((D0 k).z t ω) := fun k ω t => by
    set u := min t ((D0 k).s ω) with hu'
    show sM A (S.Lam G (T k) u ω, S.Bg G u ω) ≤ sW A (S.Lam G (T k) u ω, S.Bg G u ω)
    by_cases hω : ω ∈ G
    · have hu : u ≤ T k ω := (min_le_right _ _).trans (ssig_le_T ω)
      have hζ : (u : ℝ≥0∞) < S.ζ ω :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ((hG ω hω).2.2 k)
      rw [Proc.Lam_of_le hω hu]
      simp only [sM, sW, Proc.cof, Proc.Bg, hω, ↓reduceIte, hAq, sub_add_cancel]
      exact (hG ω hω).1.2.2.2.2.2.2.2.1 _ hζ A.jM
    · simp only [sM, sW, Proc.Lam, Proc.Bg, hω, ↓reduceIte, mul_zero, add_zero]
      exact hxL
  have hOk0 : ∀ k, k0 ≤ k → (D0 k).Ok P (InteractingSLE.usualAugmentation F P) m := fun k hk =>
    { hok := hok, hq := hq, hG := hG, hGm := hGm0, hW := hWA, hVL := hVLA, hVR := hVRA,
      hBm := hBm, hBg := hBg, hT := hTG, hX0 := hk0 k hk, hAq := hAq, hiP := hiP, hi0 := hi0,
      hjM := hjM, hτ0 := isStoppingTime_const _ _, hMW := hMW k, hq01 := hq01.le,
      hq0 := hq0.le, hq1 := hq0.trans hq01 }
  have hOk : ∀ k, k0 ≤ k → (D k).Ok P (InteractingSLE.usualAugmentation F P) m := fun k hk =>
    { hOk0 k hk with
      hτ0 := isStoppingTime_hitAfter ((hOk0 k hk).adapted_g) ((hOk0 k hk).continuous_g)
        isClosed_Ici (isStoppingTime_const _ _) _
      hMW := hMW k }
  -- the bound at each level
  set c : ℝ≥0∞ := ENNReal.ofReal ((L / Real.exp 1) ^ A.ε) with hcdef
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2
    (Real.rpow_pos_of_pos (div_pos hLp (Real.exp_pos 1)) _)).ne'
  set Ev : ℕ → Set Ω := fun k => {ω | ∃ j, (D k).tau j ω < (D k).s ω ∧
    c ≤ (D k).V A.ε j ω} with hEvdef
  have hEv : ∀ k, k0 ≤ k → P (Ev k) ≤ 2 * ENNReal.ofReal (H ^ A.ε) / c := fun k hk => by
    refine ((hOk k hk).measure_V_le hc hc0 ENNReal.ofReal_ne_top).trans ?_
    gcongr
    exact (hOk k hk).lintegral_V0_le (fun ω => rfl) hG0
  set En : ℕ → Set Ω := fun N => {ω | ∀ k, max N k0 ≤ k → ω ∈ Ev k} with hEndef
  have hmono : Monotone En := fun N N' hNN' ω hω k hk =>
    hω k ((max_le_max hNN' le_rfl).trans hk)
  have hsub : {ω | S.ζ ω < ⊤ ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧
      L ≤ S.VR A.iP t ω - S.VL A.jM t ω} ≤ᵐ[P] ⋃ N, En N := by
    filter_upwards [hGae] with ω hω
    rintro ⟨hζ, t, htζ, hLt⟩
    obtain ⟨⟨hpath, hBc, -⟩, hex, hdwω⟩ := hGgood ω hω
    obtain ⟨hDpos, ts, hts1, htsζ, hQts⟩ := hdwω hζ t htζ
    have hLts : L ≤ S.VR A.iP ts ω - S.VL A.jM ts ω :=
      hLt.trans (growth_nonneg hpath _ _ htsζ hts1)
    -- a time past `ts` before the lifetime
    set Tz := (S.ζ ω).toNNReal with hTz
    have hTzc : (Tz : ℝ≥0∞) = S.ζ ω := ENNReal.coe_toNNReal hζ.ne
    have hltz : ∀ u : ℝ≥0, (u : ℝ≥0∞) < S.ζ ω ↔ u < Tz := fun u => by
      rw [← hTzc, ENNReal.coe_lt_coe]
    have htsT : ts < Tz := (hltz ts).1 htsζ
    set t2 : ℝ≥0 := (ts + Tz) / 2 with ht2
    have hts2 : ts < t2 := left_lt_add_div_two.2 htsT
    have ht2ζ : (t2 : ℝ≥0∞) < S.ζ ω := (hltz t2).2 (add_div_two_lt_right.2 htsT)
    have hlt' : ∀ u, u ≤ t2 → (u : ℝ≥0∞) < S.ζ ω := fun u hu =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht2ζ
    -- the path before `t2` lies in the region, with gauge at most `1`
    have hsat : ∀ u, u ≤ t2 → sat S u ω ∈ sRegion A ∧ sQ A (sat S u ω) ≤ 1 := fun u hu => by
      have hu' := hlt' u hu
      have hW0 : S.W u ω ≤ S.VR A.i0 u ω := hpath.2.2.2.2.2.2.2.2.1 u hu' A.i0
      have hWM : S.VL A.jM u ω ≤ S.W u ω := hpath.2.2.2.2.2.2.2.1 u hu' A.jM
      have hD := hDpos u hu'
      have eW : sW A (sat S u ω) = S.W u ω := by
        simp only [sW, sat, Proc.cof, hAq, sub_add_cancel]
      have eD : sD A (sat S u ω) = S.VR A.iP u ω - S.VR A.i0 u ω := rfl
      have eY : sY A (sat S u ω) = S.VR A.iP u ω - S.W u ω := by
        simp only [sY, eW]; rfl
      have eG : sG A (sat S u ω) = S.VR A.iP u ω - S.VL A.jM u ω := rfl
      have hY : 0 < sY A (sat S u ω) := by rw [eY]; linarith
      refine ⟨⟨by rw [eD]; exact hD, hY, by rw [eG]; linarith⟩, ?_⟩
      rw [sQ, div_le_one hY, eD, eY]
      linarith
    have hYc : ContinuousOn (fun u => sat S u ω) (Icc 0 t2) :=
      ((Proc.continuousOn_cof hpath hBc).mono fun u hu => hlt' u hu.2).prodMk
        hBc.continuousOn
    set K := (fun u => sat S u ω) '' Icc 0 t2 with hKdef
    have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hYc
    have hKne : K.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    have hpos : ∀ p ∈ K, 0 < infDist p (sRegion A)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      exact ((isOpen_sRegion A).isClosed_compl.notMem_iff_infDist_pos
        (compl_sRegion_nonempty A)).1 (fun h => h (hsat u hu.2).1)
    obtain ⟨p0, hp0K, hmin⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt _).continuousOn
    have hδ := hpos p0 hp0K
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N2, hN2⟩ := exists_nat_gt R
    obtain ⟨N3, hN3⟩ := exists_nat_ge (t2 : ℝ)
    obtain ⟨k1, hk1⟩ := hex t2 ht2ζ
    refine mem_iUnion.2 ⟨max (max N1 N2) (max N3 k1), fun k hk => ?_⟩
    have hk' : max (max N1 N2) (max N3 k1) ≤ k := (le_max_left _ _).trans hk
    have hkk0 : k0 ≤ k := (le_max_right _ _).trans hk
    have hkN1 : N1 ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk')
    have hkN2 : N2 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk')
    have hkN3 : N3 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk')
    have hkk1 : k1 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk')
    have htk : t2 ≤ T k ω := hk1.trans (hTm ω hkk1)
    have htk'' : t2 ≤ (k : ℝ≥0) := by
      have : (t2 : ℝ) ≤ k := hN3.trans (by exact_mod_cast hkN3)
      exact_mod_cast this
    have hXp : ∀ u, u ≤ T k ω →
        InteractingSLE.Zhan.pathX (S.Lam G (T k)) (S.Bg G) u ω = sat S u ω := fun u hu => by
      simp only [InteractingSLE.Zhan.pathX, Proc.Lam_of_le hω hu, Proc.Bg, hω, ↓reduceIte, sat]
    -- the localizing time is past `t2`
    have hloc : t2 ≤ InteractingSLE.Zhan.locStop G (S.Lam G (T k)) (S.Bg G) (sRegion A) (sQ A)
        2 k ω := by
      unfold InteractingSLE.Zhan.locStop
      simp only [hω, ↓reduceIte]
      refine le_hittingBtwn_of_not htk'' fun u hut => ?_
      rw [hXp u (hut.le.trans htk)]
      have huK : sat S u ω ∈ K := ⟨u, ⟨zero_le, hut.le⟩, rfl⟩
      rintro (h | h | ⟨-, h⟩)
      · have h5 : infDist p0 (sRegion A)ᶜ ≤ infDist (sat S u ω) (sRegion A)ᶜ := hmin huK
        have h6 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by
            have : (N1 : ℝ) ≤ k := by exact_mod_cast hkN1
            linarith)
        linarith
      · have h5 : ‖sat S u ω‖ ≤ R := hR _ huK
        have h6 : (N2 : ℝ) ≤ k := by exact_mod_cast hkN2
        linarith
      · linarith [(hsat u hut.le).2]
    have hs2 : t2 ≤ (D k).s ω := le_min hloc htk
    have htss : ts < (D k).s ω := hts2.trans_le hs2
    have hOkk := hOk k hkk0
    have hgts : H ≤ (D k).g ts ω := by
      rw [hOkk.g_eq hω htss.le]
      exact hHL.trans hLts
    obtain ⟨hτ0, h0⟩ := hOkk.start_ge (fun ω => rfl) htss hgts
    have hQ : ∀ u, ts ≤ u → u ≤ (D k).s ω → (D k).q1 < (D k).Q u ω := fun u hu1 hu2 => by
      rw [hOkk.Q_eq hω hu2]
      exact hQts u hu1 (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hu2.trans (ssig_le_T ω)))
        ((hG ω hω).2.2 k))
    have hLg : L ≤ (D k).g ts ω := by
      rw [hOkk.g_eq hω htss.le]
      exact hLts
    exact hOkk.exists_V_ge hω hq0 hq01 hD0 hH h0 htss hτ0 hQ hLp hLg
  refine (measure_mono_ae hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => ?_
  have hAN : En N ⊆ Ev (max N k0) := fun ω hω => hω _ le_rfl
  exact (measure_mono hAN).trans (hEv _ (le_max_right _ _))

end IGBlueprint.Lib.N10_5
