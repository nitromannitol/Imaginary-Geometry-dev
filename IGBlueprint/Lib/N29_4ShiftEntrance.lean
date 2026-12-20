import IGBlueprint.Lib.N29_4ForceWindow

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.T26Pv
open InteractingSLE.Sec7 InteractingSLE.MartChar InteractingSLE.Sec7.Aux117
open InteractingSLE.Sec7.PhaseSelFull InteractingSLE.Restart.ConverseBefore
open InteractingSLE.Restart.StoppedK2 InteractingSLE.Sec7.PocketTraversal

variable {nL nR : ℕ} {Ω : Type*} {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Brownian continuation and the integrated force equations before a stop
where each colliding group has weight different from −2. The proof uses the
same force-defect provider as `T26Pv.isRandomWordEvolutionUpTo_prod_of_martProc`,
with the weaker collider hypothesis needed for the shifted launch. -/
theorem entrance_of_martProc_of_colliderNe [IsProbabilityMeasure P] {κ : ℝ} (hκ : 0 < κ)
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (h𝒢 : 𝒢 ≤ 𝓕 0) {F : Set Ω}
    (hF : MeasurableSet[𝒢] F) {xL : Ω → Fin nL → ℝ} {xR : Ω → Fin nR → ℝ} (hxL : Measurable[𝒢] xL)
    (hxR : Measurable[𝒢] xR) (hxL0 : ∀ ω i, xL ω i ≤ 0) (hxR0 : ∀ ω j, 0 ≤ xR ω j)
    (hxLa : ∀ ω, Antitone (xL ω)) (hxRm : ∀ ω, Monotone (xR ω)) {W : ℝ≥0 → Ω → ℝ}
    (hW0 : ∀ ω, W 0 ω = 0) (hWc : ∀ ω, Continuous fun t => W t ω) (hWa : StronglyAdapted 𝓕 W)
    {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime 𝓕 T)
    (hM : MartChar.IsLocalMartingaleBefore 𝓕 P T
      (martProc (jointρ ρL ρR) W (jointV (geomLW W xL) (geomRW W xR))))
    (hM2 : MartChar.IsLocalMartingaleBefore 𝓕 P T
      (fun t ω => martProc (jointρ ρL ρR) W (jointV (geomLW W xL) (geomRW W xR)) t ω ^ 2 - κ * t))
    (hcoll : ∀ᵐ ω ∂P, ω ∈ F → ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) < T ω →
      ColliderNe ρL (fun t => W t ω) (fun i t => geomLW W xL i t ω) t ∧
      ColliderNe ρR (fun t => W t ω) (fun j t => geomRW W xR j t ω) t) :
    ∃ (P₀ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P₀)
      (𝓦 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ))) (B : ℝ≥0 → Ω × (ℕ → ℝ) → ℝ),
      IsFilteredBrownianReal (WholeField.prodFiltration 𝓕 𝓦) B (P.prod P₀) ∧
      (∀ p, Continuous fun t => B t p) ∧
      ∀ᵐ p ∂(P.prod P₀), p.1 ∈ F →
        IsWordEntrance κ (xL p.1) (xR p.1) ρL ρR (fun t => W t p.1)
          (fun i t => geomLW W xL i t p.1) (fun j t => geomRW W xR j t p.1)
          (fun t => B t p) (T p.1 : ℝ≥0∞) := by
  set VL := geomLW W xL with hVLdef
  set VR := geomRW W xR with hVRdef
  have hxL' : Measurable[𝓕 0] xL := hxL.mono h𝒢 le_rfl
  have hxR' : Measurable[𝓕 0] xR := hxR.mono h𝒢 le_rfl
  have hVLa : ∀ i, StronglyAdapted 𝓕 (VL i) := fun i => stronglyAdapted_geomLW hWa hWc hxL' i
  have hVRa : ∀ j, StronglyAdapted 𝓕 (VR j) := fun j => stronglyAdapted_geomRW hWa hWc hxR' j
  have hordL : ∀ ω t i, VL i t ω ≤ W t ω := fun ω t i => geomLW_le hWc xL ω t i
  have hordR : ∀ ω t j, W t ω ≤ VR j t ω := fun ω t j => le_geomRW hWc xR ω t j
  have hpathL : ∀ ω i, MartChar.IsForcePath (fun t => W t ω) (fun t => VL i t ω) := fun ω i =>
    isForcePath_geomLW hWc xL ω i
  have hpathR : ∀ ω j, MartChar.IsForcePath (fun t => W t ω) (fun t => VR j t ω) := fun ω j =>
    isForcePath_geomRW hWc xR ω j
  have hantiL : ∀ ω i, Antitone fun t => VL i t ω := fun ω i => antitone_geomLW hWc xL ω i
  have hmonoR : ∀ ω j, Monotone fun t => VR j t ω := fun ω j => monotone_geomRW hWc xR ω j
  have hidxL : ∀ ω t, Antitone fun i => VL i t ω := fun ω t => antitone_index_geomLW hWc (hxLa ω) t
  have hidxR : ∀ ω t, Monotone fun j => VR j t ω := fun ω t => monotone_index_geomRW hWc (hxRm ω) t
  have hmergeL : ∀ ω i j s t, s ≤ t → VL i s ω = VL j s ω → VL i t ω = VL j t ω :=
    fun ω i j s t hst h => geomLW_merge hWc xL ω i j s t hst h
  have hmergeR : ∀ ω i j s t, s ≤ t → VR i s ω = VR j s ω → VR i t ω = VR j t ω :=
    fun ω i j s t hst h => geomRW_merge hWc xR ω i j s t hst h
  have hsep : ∀ ω t, 0 < t → ∀ i j, VL i t ω = W t ω → VR j t ω ≠ W t ω :=
    fun ω t ht i j h => geom_sep hWc xL xR ω t ht i j h
  have hVL0 : ∀ ω i, VL i 0 ω = xL ω i := fun ω i => geomLW_zero hWc hW0 (hxL0 ω i)
  have hVR0 : ∀ ω j, VR j 0 ω = xR ω j := fun ω j => geomRW_zero hWc hW0 (hxR0 ω j)
  obtain ⟨P₀, hP₀, 𝓦, B, hB, hBc, hBeq⟩ := exists_brownian_continuation_of_martProc hκ hWc hWa hVLa hVRa
    (fun i ω => (hpathL ω i).1) (fun j ω => (hpathR ω j).1) hT hM hM2
  refine ⟨P₀, hP₀, 𝓦, B, hB, hBc, ?_⟩
  set 𝓖 := WholeField.prodFiltration 𝓕 𝓦 with h𝓖
  have hBpre := LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hsk : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  have hdec : ∀ (t : ℝ≥0) (ω : Ω), W t ω = Real.sqrt κ * (martProc (jointρ ρL ρR) W (jointV VL VR) t ω /
      Real.sqrt κ) - (1 / 2) * ((∑ i, ρL i * (VL i t ω - xL ω i)) + ∑ j, ρR j * (VR j t ω - xR ω j)) := by
    intro t ω
    have h := driver_eq_martProc (ρL := ρL) (ρR := ρR) (VL := VL) (VR := VR) hκ hW0 t ω
    simp only [hVL0, hVR0] at h
    exact h
  have hW' : ∀ (t : ℝ≥0) (p : Ω × (ℕ → ℝ)), (t : WithTop ℝ≥0) ≤ T p.1 → W t p.1 = Real.sqrt κ * B t p
      - (1 / 2) * ((∑ i, ρL i * (VL i t p.1 - xL p.1 i)) + ∑ j, ρR j * (VR j t p.1 - xR p.1 j)) :=
    fun t p ht => by rw [hBeq p t ht]; exact hdec t p.1
  have hL := ae_forceDefect_left_eq_zero_before (P := P.prod P₀) (𝓕 := 𝓖) (ρL := ρL) (ρR := ρR)
    (xL := fun p i => xL p.1 i) (xR := fun p j => xR p.1 j) (W := fun t p => W t p.1)
    (VL := fun i t p => VL i t p.1) (VR := fun j t p => VR j t p.1) hsk hBpre (isStoppingTime_fst hT) hW'
    (fun p => hWc p.1) (stronglyAdapted_fst hWa) (fun i => stronglyAdapted_fst (hVLa i))
    (fun j => stronglyAdapted_fst (hVRa j)) (fun p => hpathL p.1) (fun p => hpathR p.1)
    (fun p => hordL p.1) (fun p => hantiL p.1) (fun p => hmonoR p.1) (fun p => hmergeL p.1)
    (fun p => hidxL p.1) (fun p => hsep p.1)
  have hR := ae_forceDefect_right_eq_zero_before (P := P.prod P₀) (𝓕 := 𝓖) (ρL := ρL) (ρR := ρR)
    (xL := fun p i => xL p.1 i) (xR := fun p j => xR p.1 j) (W := fun t p => W t p.1)
    (VL := fun i t p => VL i t p.1) (VR := fun j t p => VR j t p.1) hsk hBpre (isStoppingTime_fst hT) hW'
    (fun p => hWc p.1) (stronglyAdapted_fst hWa) (fun i => stronglyAdapted_fst (hVLa i))
    (fun j => stronglyAdapted_fst (hVRa j)) (fun p => hpathL p.1) (fun p => hpathR p.1)
    (fun p => hordR p.1) (fun p => hantiL p.1) (fun p => hmonoR p.1) (fun p => hmergeR p.1)
    (fun p => hidxR p.1) (fun p => hsep p.1)
  have hcoll' : ∀ᵐ p ∂(P.prod P₀), p.1 ∈ F → ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) < T p.1 →
      ColliderNe ρL (fun t => W t p.1) (fun i t => VL i t p.1) t ∧
      ColliderNe ρR (fun t => W t p.1) (fun j t => VR j t p.1) t := Measure.quasiMeasurePreserving_fst.ae hcoll
  filter_upwards [hL, hR, hcoll'] with p hLp hRp hCp hpF
  set b' : ℝ≥0 → ℝ := fun t => (W t p.1 + (1 / 2) * ((∑ i, ρL i * (VL i t p.1 - xL p.1 i)) +
    ∑ j, ρR j * (VR j t p.1 - xR p.1 j))) / Real.sqrt κ with hb'
  have hw' : ∀ t, W t p.1 = Real.sqrt κ * b' t
      - (1 / 2) * ((∑ i, ρL i * (VL i t p.1 - xL p.1 i)) + ∑ j, ρR j * (VR j t p.1 - xR p.1 j)) :=
    fun t => by simp only [hb']; field_simp; ring
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T p.1 → (t : WithTop ℝ≥0) ≤ T p.1 := fun t ht => ht.le
  have hnot : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T p.1 → ∀ u : ℝ≥0, 0 < u → u ≤ t →
      ColliderNe ρL (fun t => W t p.1) (fun i t => VL i t p.1) u ∧
        ColliderNe ρR (fun t => W t p.1) (fun j t => VR j t p.1) u :=
    fun t ht u hu hut => hCp hpF u hu (lt_of_le_of_lt (WithTop.coe_le_coe.2 hut) ht)
  have hE := Aux117.isWordEntrance_of_forceDefect_eq_zero (a := κ) (b := b') (T := (T p.1 : ℝ≥0∞)) (hW0 p.1)
    (fun i => hVL0 p.1 i) (fun j => hVR0 p.1 j) (hWc p.1) (hpathL p.1) (hpathR p.1) (hordL p.1) (hordR p.1)
    (hidxL p.1) (hidxR p.1) hw'
    (fun t ht i => hLp t (hlt t ht) (fun u hu hut => (hnot t ht u hu hut).1) i)
    (fun t ht j => hRp t (hlt t ht) (fun u hu hut => (hnot t ht u hu hut).2) j)
  have hE' := PhaseSelFull.IsWordEntrance.congr_b (b' := fun t => B t p) hE fun t ht => by
    have h := hW' t p (hlt t ht)
    simp only [hb']
    rw [div_eq_iff hsk]
    linarith
  exact hE'

end IGBlueprint.Lib.N29_4
