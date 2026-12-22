import IGBlueprint.Lib.N8_2NearConv
import InteractingSLE.Spec.Supplement.Aux4Entrance

/-!
# Node 8.2, D1c: covering a word with near marks `(0⁻, e)` by the two-mark evolution

Leo's two-seed cover (`Aux4EntranceCover`) keeps the seeds at zero. Here the right near mark starts
at `e`. His localization time and seed weights test the positions only for being zero, so the limit
positions `yL, yR` are put into these tests while the evolution runs from the true positions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec2.Assembly3 InteractingSLE.Girsanov

namespace IGBlueprint.Lib.N8_2NearCover

variable {a e : ℝ} {nL nR : ℕ} {xL yL : Fin nL → ℝ} {xR yR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ}

/-- A weighted sum of drift integrals over the near group, all near marks integrating the same
function. -/
theorem sum_nearW_div_integral {n : ℕ} (y ρ : Fin n → ℝ) (g : Fin n → ℝ → ℝ) (g₀ : ℝ → ℝ) (t : ℝ)
    (hg : ∀ i, y i = 0 → ∫ s in (0 : ℝ)..t, (g i s)⁻¹ = ∫ s in (0 : ℝ)..t, (g₀ s)⁻¹) :
    ∑ i, ∫ s in (0 : ℝ)..t, seedW y ρ i / g i s =
      ∑ _i : Fin 1, ∫ s in (0 : ℝ)..t, seedSum y ρ / g₀ s :=
  sum_seedW_div_integral y ρ g g₀ t hg

/-- **Merging the near groups.** If only the near marks carry weight and the near marks of each side
start at one point, each group may be replaced by one of its marks. -/
theorem mergeNear {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
    {τ : ℝ≥0∞} (h : IsSLEPathUpTo a xL xR (seedW yL ρL) (seedW yR ρR) w vL vR b τ)
    {pL : Fin nL} {pR : Fin nR} (hpL : yL pL = 0) (hpR : yR pR = 0)
    (hnL : ∀ i, yL i = 0 → xL i = 0) (hnR : ∀ j, yR j = 0 → xR j = e)
    (hL : -2 < seedSum yL ρL) (hR : -2 < seedSum yR ρR) :
    IsSLEPathUpTo a (fun _ : Fin 1 => 0) (fun _ : Fin 1 => e) (fun _ => seedSum yL ρL)
      (fun _ => seedSum yR ρR) w (fun _ => vL pL) (fun _ => vR pR) b τ where
  w_zero := h.w_zero
  vL_zero _ := by rw [h.vL_zero, hnL _ hpL]
  vR_zero _ := by rw [h.vR_zero, hnR _ hpR]
  continuousOn_w := h.continuousOn_w
  continuousOn_vL _ := h.continuousOn_vL pL
  continuousOn_vR _ := h.continuousOn_vR pR
  antitone_vL _ _ _ _ := le_rfl
  vL_le_w ht _ := h.vL_le_w ht pL
  w_le_vR ht _ := h.w_le_vR ht pR
  monotone_vR _ _ _ _ := le_rfl
  integrable_gapL ht _ := h.integrable_gapL ht pL
  integrable_gapR ht _ := h.integrable_gapR ht pR
  w_eq {t} ht := by
    rw [h.w_eq ht]
    congr 1
    · congr 1
      refine sum_nearW_div_integral yL ρL _ _ _ fun i hi => ?_
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [h.vL_eq_of_xL_eq ((hnL _ hi).trans (hnL _ hpL).symm) (IsSLEPathUpTo.toNNReal_lt_of_mem ht hs)]
    · refine sum_nearW_div_integral yR ρR _ _ _ fun i hi => ?_
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [h.vR_eq_of_xR_eq ((hnR _ hi).trans (hnR _ hpR).symm) (IsSLEPathUpTo.toNNReal_lt_of_mem ht hs)]
  vL_eq ht _ := by rw [h.vL_eq ht pL, hnL _ hpL]
  vR_eq ht _ := by rw [h.vR_eq ht pR, hnR _ hpR]
  volume_collisionL _ := h.volume_collisionL pL
  volume_collisionR _ := h.volume_collisionR pR
  not_threshold _ := not_thr_twoSeed hL hR _ _ _

/-- **The localization time is almost surely before the lifetime**, for near marks `0⁻`, `e`. -/
theorem near_entT_lt_lifetime (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) {pL : Fin nL} {pR : Fin nR}
    (hpL : yL pL = 0) (hpR : yR pR = 0) (hnL : ∀ i, yL i = 0 → xL i = 0)
    (hnR : ∀ j, yR j = 0 → xR j = e) (hsL : -2 < seedSum yL ρL) (hsR : -2 < seedSum yR ρR)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hζ0 : ∀ ω, 0 < ζ ω)
    (hE : IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, entT δ yL yR ζ W VL VR ω < ζ ω := by
  classical
  have : Nonempty (Fin nL ⊕ Fin nR) := ⟨Sum.inl pL⟩
  filter_upwards [hE.2.2.2.2, hE.ae_tendsto_threshold ha] with ω hp hlim
  have hle := entT_le_lifetime (ζ := ζ) (W := W) (VL := VL) (VR := VR) (xL := yL) (xR := yR)
    hδ.le ω
  refine lt_of_le_of_ne hle fun heq => ?_
  have hfin : ζ ω ≠ ⊤ := by rw [← heq]; exact entT_ne_top ω
  have h0 : ζ ω ≠ 0 := (hζ0 ω).ne'
  set T : ℝ≥0 := (ζ ω).toNNReal with hTdef
  have hT : (T : ℝ≥0∞) = ζ ω := ENNReal.coe_toNNReal hfin
  have hT0 : 0 < T := by
    have : (0 : ℝ≥0∞) < T := by rw [hT]; exact pos_iff_ne_zero.2 h0
    exact_mod_cast this
  obtain ⟨w₀, vL₀, vR₀, hl, hthr₀⟩ := hlim T hT0 hT
  have hNe : NeBot (𝓝[<] T) := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
  have hbefore : ∀ᶠ t : ℝ≥0 in 𝓝[<] T, ((t : ℝ≥0) : ℝ≥0∞) < ζ ω ∧
      ∀ k, δ < gapFam δ yL yR W VL VR k t ω := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine lt_of_lt_entT hδ.le ?_
    rw [heq, ← hT]; exact_mod_cast ht
  have hw := (continuous_fst.tendsto _).comp hl
  have hvL : ∀ i, Tendsto (fun t => VL i t ω) (𝓝[<] T) (𝓝 (vL₀ i)) := fun i =>
    (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).tendsto _).comp hl
  have hvR : ∀ j, Tendsto (fun t => VR j t ω) (𝓝[<] T) (𝓝 (vR₀ j)) := fun j =>
    (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).tendsto _).comp hl
  have hp' := hp.isSLEPathUpTo (le_refl (ζ ω))
  -- seeds have a common limit; the other marks stay away
  have hseedL : ∀ i, yL i = 0 → vL₀ i = vL₀ pL := fun i hi =>
    tendsto_nhds_unique (hvL i) ((hvL pL).congr' (by
      filter_upwards [hbefore] with t ht
      exact hp'.vL_eq_of_xL_eq ((hnL _ hpL).trans (hnL _ hi).symm) ht.1))
  have hseedR : ∀ j, yR j = 0 → vR₀ j = vR₀ pR := fun j hj =>
    tendsto_nhds_unique (hvR j) ((hvR pR).congr' (by
      filter_upwards [hbefore] with t ht
      exact hp'.vR_eq_of_xR_eq ((hnR _ hpR).trans (hnR _ hj).symm) ht.1))
  have hfarL : ∀ i, yL i ≠ 0 → vL₀ i ≠ w₀ := fun i hi he => by
    have hg : δ ≤ w₀ - vL₀ i := ge_of_tendsto (hw.sub (hvL i)) (by
      filter_upwards [hbefore] with t ht
      have := ht.2 (Sum.inl i)
      simp only [gapFam, Sum.elim_inl, hi, ↓reduceIte] at this
      exact this.le)
    rw [he, sub_self] at hg
    linarith
  have hfarR : ∀ j, yR j ≠ 0 → vR₀ j ≠ w₀ := fun j hj he => by
    have hg : δ ≤ vR₀ j - w₀ := ge_of_tendsto ((hvR j).sub hw) (by
      filter_upwards [hbefore] with t ht
      have := ht.2 (Sum.inr j)
      simp only [gapFam, Sum.elim_inr, hj, ↓reduceIte] at this
      exact this.le)
    rw [he, sub_self] at hg
    linarith
  -- the sums over the marks at the limit driver
  have hsumL : -2 < ∑ i ∈ Finset.univ.filter (fun i => vL₀ i = w₀), ρL i := by
    by_cases hpw : vL₀ pL = w₀
    · have e : Finset.univ.filter (fun i => vL₀ i = w₀) =
          Finset.univ.filter (fun i => yL i = 0) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => by_contra fun hi => hfarL i hi h, fun hi => by rw [hseedL i hi, hpw]⟩
      rw [e]; exact hsL
    · have e : Finset.univ.filter (fun i => vL₀ i = w₀) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        by_cases hi : yL i = 0
        · exact hpw (by rw [← hseedL i hi]; exact h)
        · exact hfarL i hi h
      rw [e, Finset.sum_empty]; norm_num
  have hsumR : -2 < ∑ j ∈ Finset.univ.filter (fun j => vR₀ j = w₀), ρR j := by
    by_cases hpw : vR₀ pR = w₀
    · have e : Finset.univ.filter (fun j => vR₀ j = w₀) =
          Finset.univ.filter (fun j => yR j = 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => by_contra fun hj => hfarR j hj h, fun hj => by rw [hseedR j hj, hpw]⟩
      rw [e]; exact hsR
    · have e : Finset.univ.filter (fun j => vR₀ j = w₀) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        by_cases hj : yR j = 0
        · exact hpw (by rw [← hseedR j hj]; exact h)
        · exact hfarR j hj h
      rw [e, Finset.sum_empty]; norm_num
  rcases hthr₀ with h | h
  · exact absurd h (not_le.2 hsumL)
  · exact absurd h (not_le.2 hsumR)

section Cover

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓖 : Filtration ℝ≥0 mΩ} [𝓖.IsRightContinuous] {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- **The cover of a word with near marks `0⁻`, `e` by the two-mark evolution, pathwise.** The limit
positions `yL, yR` only decide which marks are near. -/
theorem exists_near_cover_path (ha : 0 < a) (hF : IsOrderedForceWord xL xR) {δ : ℝ} (hδ : 0 < δ)
    (hδL : ∀ i, yL i ≠ 0 → δ < -xL i) (hδR : ∀ j, yR j ≠ 0 → δ < xR j)
    (hnL : ∀ i, yL i = 0 → xL i = 0) (hnR : ∀ j, yR j = 0 → xR j = e)
    {pL : Fin nL} {pR : Fin nR} (hpL : yL pL = 0) (hpR : yR pR = 0)
    (hsL : -2 < seedSum yL ρL) (hsR : -2 < seedSum yR ρR)
    (hE : IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓖 W VL VR B ζ)
    (hWc : ∀ ω, ContinuousOn (W · ω) {t | (t : ℝ≥0∞) < ζ ω})
    (hVLc : ∀ i ω, ContinuousOn (VL i · ω) {t | (t : ℝ≥0∞) < ζ ω})
    (hVRc : ∀ j ω, ContinuousOn (VR j · ω) {t | (t : ℝ≥0∞) < ζ ω})
    (hBc : ∀ ω, Continuous (B · ω)) (hW0 : ∀ ω, W 0 ω = 0) (hVL0 : ∀ i ω, VL i 0 ω = xL i)
    (hVR0 : ∀ j ω, VR j 0 ω = xR j) (hζ0 : ∀ ω, 0 < ζ ω)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → ∀ t, MeasurableSet[𝓖 t] N) :
    ∃ (Gw : ℝ≥0 → Ω → ℝ) (Gl Gr : Fin 1 → ℝ≥0 → Ω → ℝ) (ζG : Ω → ℝ≥0∞),
      IsProbabilityMeasure (girsanovMeasure P 𝓖 B (weightDrift a δ ρL (seedW yL ρL) ρR
        (seedW yR ρR) (entT δ yL yR ζ W VL VR) ζ W VL VR) (1 + 1)) ∧
      IsIntegratedSLEEvolution a (fun _ : Fin 1 => 0) (fun _ : Fin 1 => e)
        (fun _ => seedSum yL ρL) (fun _ => seedSum yR ρR)
        (girsanovMeasure P 𝓖 B (weightDrift a δ ρL (seedW yL ρL) ρR (seedW yR ρR)
          (entT δ yL yR ζ W VL VR) ζ W VL VR) (1 + 1)) 𝓖 Gw Gl Gr
        (girsanovProcess B (weightDrift a δ ρL (seedW yL ρL) ρR (seedW yR ρR)
          (entT δ yL yR ζ W VL VR) ζ W VL VR)) ζG ∧
      (∀ᵐ ω ∂(girsanovMeasure P 𝓖 B (weightDrift a δ ρL (seedW yL ρL) ρR (seedW yR ρR)
          (entT δ yL yR ζ W VL VR) ζ W VL VR) (1 + 1)),
        ζG ω = ⊤ ∧ entT δ yL yR ζ W VL VR ω < ζ ω ∧
        IsIntegratedSLEPath a xL xR ρL ρR (W · ω) (fun i t => VL i t ω) (fun j t => VR j t ω) (B · ω) (ζ ω) ∧
        IsIntegratedSLEPath a (fun _ : Fin 1 => 0) (fun _ : Fin 1 => e) (fun _ => seedSum yL ρL)
          (fun _ => seedSum yR ρR) (Gw · ω) (fun i t => Gl i t ω) (fun j t => Gr j t ω)
          (girsanovProcess B (weightDrift a δ ρL (seedW yL ρL) ρR (seedW yR ρR)
            (entT δ yL yR ζ W VL VR) ζ W VL VR) · ω) (ζG ω) ∧
        IsSLEPathUpTo a xL xR (seedW yL ρL) (seedW yR ρR) (W · ω) (fun i t => VL i t ω)
          (fun j t => VR j t ω) (girsanovProcess B (weightDrift a δ ρL (seedW yL ρL) ρR (seedW yR ρR)
            (entT δ yL yR ζ W VL VR) ζ W VL VR) · ω) (entT δ yL yR ζ W VL VR ω) ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ entT δ yL yR ζ W VL VR ω →
          Gw t ω = W t ω ∧ Gl 0 t ω = VL pL t ω ∧ Gr 0 t ω = VR pR t ω) := by
  classical
  have hne : Nonempty (Fin nL ⊕ Fin nR) := ⟨Sum.inl pL⟩
  set T := entT δ yL yR ζ W VL VR with hTdef
  set θ := weightDrift a δ ρL (seedW yL ρL) ρR (seedW yR ρR) T ζ W VL VR with hθdef
  set Q := girsanovMeasure P 𝓖 B θ (1 + 1) with hQdef
  set Bh := girsanovProcess B θ with hBhdef
  -- the localization time
  have hTle : ∀ s : ℝ≥0, MeasurableSet[𝓖 s] {ω | T ω ≤ s} :=
    measurableSet_entT_le hδ.le hE.2.1 hE.2.2.1 hE.2.2.2.1 hWc hVLc hVRc
  have hTζ : ∀ ω, T ω ≤ ζ ω := entT_le_lifetime hδ.le
  have hT1 : ∀ ω, T ω ≤ ((1 : ℝ≥0) : ℝ≥0∞) := fun ω => by
    rw [ENNReal.coe_one]; exact entT_le_one ω
  have h0gap : ∀ ω k, δ < gapFam δ yL yR W VL VR k 0 ω := by
    rintro ω (i | j)
    · simp only [gapFam, Sum.elim_inl]
      split_ifs with hi
      · linarith
      · rw [hW0, hVL0]; linarith [hδL i hi]
    · simp only [gapFam, Sum.elim_inr]
      split_ifs with hj
      · linarith
      · rw [hW0, hVR0]; linarith [hδR j hj]
  have hT0 : ∀ ω, 0 < T ω := fun ω =>
    entT_pos hδ.le (hWc ω) (fun i => hVLc i ω) (fun j => hVRc j ω) (hζ0 ω) (h0gap ω)
  -- Girsanov
  have hgap : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < T ω →
      (∀ i, seedW yL ρL i ≠ ρL i → δ ≤ |W t ω - VL i t ω|) ∧
        ∀ j, seedW yR ρR j ≠ ρR j → δ ≤ |W t ω - VR j t ω| := ae_of_all _ fun ω t ht => by
    have hk := (lt_of_lt_entT hδ.le ht).2
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · have hxi : yL i ≠ 0 := fun h => hi (seedW_of_eq h)
      have := hk (Sum.inl i)
      simp only [gapFam, Sum.elim_inl, hxi, ↓reduceIte] at this
      exact this.le.trans (le_abs_self _)
    · have hxj : yR j ≠ 0 := fun h => hj (seedW_of_eq h)
      have := hk (Sum.inr j)
      simp only [gapFam, Sum.elim_inr, hxj, ↓reduceIte] at this
      rw [abs_sub_comm]
      exact this.le.trans (le_abs_self _)
  have hEu := hE.isSLEEvolutionUpTo
  obtain ⟨hQ, hEQ⟩ := hEu.girsanov_changeWeights ha (seedW yL ρL) (seedW yR ρR) hTle hTζ hT1 hδ
    hgap
  have hQp : IsProbabilityMeasure Q := hQ.isProb
  have hQP : Q ≪ P := hQ.ac
  obtain ⟨hθp, hθb, -⟩ := hEu.weightDrift_props (seedW yL ρL) (seedW yR ρR) hTle hTζ hδ
  have hBhc : ∀ ω, Continuous (Bh · ω) := fun ω =>
    (hBc ω).add (Girsanov.continuous_drift hθp hθb ω)
  -- `T < ζ` almost surely
  have hTltP : ∀ᵐ ω ∂P, T ω < ζ ω := near_entT_lt_lifetime ha hδ hpL hpR hnL hnR hsL hsR hζ0 hE
  -- the stopped processes
  set Tn : Ω → ℝ≥0 := fun ω => (T ω).toNNReal with hTndef
  have hTn : ∀ ω, (Tn ω : ℝ≥0∞) = T ω := fun ω => ENNReal.coe_toNNReal (entT_ne_top ω)
  have hTn0 : ∀ ω, 0 < Tn ω := fun ω => by
    have : (0 : ℝ≥0∞) < Tn ω := by rw [hTn]; exact hT0 ω
    exact_mod_cast this
  have hTst : IsStoppingTime 𝓖 fun ω => (Tn ω : WithTop ℝ≥0) := fun u => by
    have e : {ω | (Tn ω : WithTop ℝ≥0) ≤ u} = {ω | T ω ≤ u} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [← hTn ω]
      exact WithTop.coe_le_coe.trans ENNReal.coe_le_coe.symm
    rw [e]
    exact hTle u
  have hTm : Measurable T := by
    refine measurable_of_Iic fun x => ?_
    induction x using ENNReal.recTopCoe with
    | top => simp
    | coe s => exact 𝓖.le s _ (hTle s)
  have hζm : Measurable ζ := measurable_lifetime hE.2.1
  set N₂ : Set Ω := {ω | ¬ (T ω < ζ ω)} with hN₂
  have hN₂m : MeasurableSet N₂ := (measurableSet_lt hTm hζm).compl
  have hN₂0 : P N₂ = 0 := ae_iff.1 hTltP
  have hN₂Q : ∀ᵐ ω ∂Q, ω ∉ N₂ := hQP.ae_le (measure_eq_zero_iff_ae_notMem.1 hN₂0)
  set Ws : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N₂ then 0 else stopK ζ Tn W t ω with hWs
  set Ls : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N₂ then 0 else stopK ζ Tn (VL pL) t ω with hLs
  set Rs : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N₂ then 0 else stopK ζ Tn (VR pR) t ω with hRs
  have hsm : ∀ {X : ℝ≥0 → Ω → ℝ}, AdaptedBefore 𝓖 ζ X →
      (∀ ω, ContinuousOn (X · ω) {t | (t : ℝ≥0∞) < ζ ω}) → ∀ t,
      Measurable[𝓖 t] (fun ω => if ω ∈ N₂ then 0 else stopK ζ Tn X t ω) := fun {X} hX hXc t => by
    let _ : MeasurableSpace Ω := 𝓖 t
    exact Measurable.ite (hnull N₂ hN₂m hN₂0 t) measurable_const (measurable_stopK hX hXc hTst t)
  have hsc : ∀ {X : ℝ≥0 → Ω → ℝ}, (∀ ω, ContinuousOn (X · ω) {t | (t : ℝ≥0∞) < ζ ω}) →
      ∀ ω, Continuous (fun t => if ω ∈ N₂ then 0 else stopK ζ Tn X t ω) := fun {X} hXc ω => by
    by_cases hω : ω ∈ N₂
    · simp only [hω, ↓reduceIte]; exact continuous_const
    · simp only [hω, ↓reduceIte]
      have : T ω < ζ ω := by simpa [hN₂] using hω
      exact continuous_stopK (hXc ω) (by rw [hTn]; exact this)
  have hsEq : ∀ {X : ℝ≥0 → Ω → ℝ} {ω : Ω}, ω ∉ N₂ → ∀ t : ℝ≥0, t ≤ Tn ω →
      (if ω ∈ N₂ then 0 else stopK ζ Tn X t ω) = X t ω := fun {X ω} hω t ht => by
    have : T ω < ζ ω := by simpa [hN₂] using hω
    simp only [hω, ↓reduceIte]
    exact stopK_of_le (by rw [hTn]; exact this) ht
  -- the merged two-seed path under `Q` up to `T`
  have hmerge : ∀ᵐ ω ∂Q, IsSLEPathUpTo a (fun _ : Fin 1 => 0) (fun _ : Fin 1 => e)
      (fun _ => seedSum yL ρL) (fun _ => seedSum yR ρR) (Ws · ω) (fun _ t => Ls t ω)
      (fun _ t => Rs t ω) (Bh · ω) (Tn ω) := by
    filter_upwards [hEQ.ae_path, hN₂Q] with ω hp hω
    have hm := mergeNear hp hpL hpR hnL hnR hsL hsR
    rw [← hTn ω] at hm
    refine isSLEPathUpTo_congr hm (hsEq hω 0 (zero_le)) (fun _ => hsEq hω 0 (zero_le))
      (fun _ => hsEq hω 0 (zero_le)) (fun t ht => hsEq hω t ?_) (fun t ht _ => hsEq hω t ?_)
      (fun t ht _ => hsEq hω t ?_) fun _ _ => rfl
    all_goals exact le_of_lt (by exact_mod_cast ht)
  -- the word at `T` is good
  have hgood : ∀ᵐ ω ∂Q, GoodWord (fun _ : Fin 1 => seedSum yL ρL) (fun _ : Fin 1 => seedSum yR ρR)
      (contWord Ws (fun _ : Fin 1 => Ls) (fun _ : Fin 1 => Rs) Tn ω) := by
    filter_upwards [hQP.ae_le hE.2.2.2.2, hQP.ae_le hTltP, hN₂Q] with ω hp hlt hω
    have hp' := hp.isSLEPathUpTo (le_refl (ζ ω))
    have hTlt : (Tn ω : ℝ≥0∞) < ζ ω := by rw [hTn]; exact hlt
    have hw : Ws (Tn ω) ω = W (Tn ω) ω := hsEq hω _ le_rfl
    have hl : Ls (Tn ω) ω = VL pL (Tn ω) ω := hsEq hω _ le_rfl
    have hr : Rs (Tn ω) ω = VR pR (Tn ω) ω := hsEq hω _ le_rfl
    refine ⟨fun _ _ => ?_, ⟨fun _ _ _ => le_rfl, fun _ => ?_, fun _ _ _ => le_rfl, fun _ => ?_⟩,
      not_thr_twoSeed hsL hsR _ _ _⟩
    · show Ls (Tn ω) ω - Ws (Tn ω) ω < Rs (Tn ω) ω - Ws (Tn ω) ω
      rw [hw, hl, hr]
      linarith [hp'.vL_lt_vR_of_pos hF (hTn0 ω) hTlt pL pR]
    · show Ls (Tn ω) ω - Ws (Tn ω) ω ≤ 0
      rw [hw, hl]
      linarith [hp'.vL_le_w hTlt pL]
    · show 0 ≤ Rs (Tn ω) ω - Ws (Tn ω) ω
      rw [hw, hr]
      linarith [hp'.w_le_vR hTlt pR]
  -- the continuation
  have hG := isIntegratedSLEEvolution_contClosed (P := Q) (𝓕 := 𝓖) ha hEQ.brownian hBhc
    (hsm hE.2.1 hWc) (fun _ t => hsm (hE.2.2.1 pL) (hVLc pL) t)
    (fun _ t => hsm (hE.2.2.2.1 pR) (hVRc pR) t) (hsc hWc) (fun _ => hsc (hVLc pL))
    (fun _ => hsc (hVRc pR)) hmerge hTst hTn0 hgood
  refine ⟨_, _, _, _, hQp, hG, ?_⟩
  filter_upwards [ae_lifetime_eq_top_twoSeed ha hG hsL hsR, hG.2.2.2.2, hQP.ae_le hE.2.2.2.2,
    hQP.ae_le hTltP, hN₂Q, hEQ.ae_path] with ω hζω hpG hp hlt hω hpQ
  have hpG' := hpG.isForcePath
  rw [hζω] at hpG'
  have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ := eq_univ_of_forall fun _ => ENNReal.coe_lt_top
  have hGwc := continuousOn_univ.1 (huniv ▸ hpG'.continuousOn_w)
  have hGlc := continuousOn_univ.1 (huniv ▸ hpG'.continuousOn_vL 0)
  have hGrc := continuousOn_univ.1 (huniv ▸ hpG'.continuousOn_vR 0)
  have hTlt : (Tn ω : ℝ≥0∞) < ζ ω := by rw [hTn]; exact hlt
  have hIic : Iic (Tn ω) ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := fun t ht =>
    lt_of_le_of_lt (by exact_mod_cast ht) hTlt
  have hag : ∀ {f g : ℝ≥0 → ℝ}, Continuous f → ContinuousOn g {t | (t : ℝ≥0∞) < ζ ω} →
      (∀ s < Tn ω, f s = g s) → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T ω → f t = g t := by
    intro f g hf hg hfg t ht
    have ht' : t ≤ Tn ω := by rw [← hTn ω] at ht; exact_mod_cast ht
    rcases lt_or_eq_of_le ht' with h | h
    · exact hfg t h
    · rw [h]
      exact eq_of_eqOn_Iio (hTn0 ω) hf.continuousOn (hg.mono hIic) hfg
  refine ⟨hζω, hlt, hp, hpG, hpQ, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · refine hag hGwc (hWc ω) (fun s hs => ?_) t ht
    show concatAt (Tn ω) (Ws · ω) _ _ s = W s ω
    rw [concatAt_of_lt hs]; exact hsEq hω s hs.le
  · refine hag hGlc (hVLc pL ω) (fun s hs => ?_) t ht
    show concatAt (Tn ω) (Ls · ω) _ _ s = VL pL s ω
    rw [concatAt_of_lt hs]; exact hsEq hω s hs.le
  · refine hag hGrc (hVRc pR ω) (fun s hs => ?_) t ht
    show concatAt (Tn ω) (Rs · ω) _ _ s = VR pR s ω
    rw [concatAt_of_lt hs]; exact hsEq hω s hs.le

end Cover

end IGBlueprint.Lib.N8_2NearCover
