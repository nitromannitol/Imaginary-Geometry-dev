import InteractingSLE.Spec.Sec5.Aux22StripExt
import InteractingSLE.Spec.Sec2.AddMarksGirsanov
import InteractingSLE.Spec.Sec7.LocalExtASetup
import InteractingSLE.Spec.Sec7.ContinuityProb10Seed
import InteractingSLE.Spec.Zhan.WordsGap

/-!
# Node 5.4: changing weights while the changed marks stay away from the driver

`exists_reweight`: on the sample space of an integrated evolution of an ordered word, for a level
`δ` and a horizon `T`, there are an equivalent measure `Q` and, under `Q`, an integrated evolution
of the word with the same positions and new weights (the changed marks are not at the start) which
agrees with the given one on `[0, s₀)` for every `s₀ ≤ T` before which the changed marks stay at
distance at least `δ` from the driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov InteractingSLE.Coupling

variable {nL nR : ℕ}

/-! ### The gap of the changed marks -/

/-- The gaps of the changed marks, with the level itself as a dummy entry. -/
def chGap (cL : Fin nL → Prop) (cR : Fin nR → Prop) (δ : ℝ)
    (p : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)) : Option (Fin nL ⊕ Fin nR) → ℝ
  | none => δ
  | some (Sum.inl i) => open Classical in if cL i then |p.1 - p.2.1 i| else δ
  | some (Sum.inr j) => open Classical in if cR j then |p.1 - p.2.2 j| else δ

/-- The smallest gap of the changed marks, capped at the level. -/
def chMin (cL : Fin nL → Prop) (cR : Fin nR → Prop) (δ : ℝ)
    (p : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (chGap cL cR δ p)

theorem continuous_chMin (cL : Fin nL → Prop) (cR : Fin nR → Prop) (δ : ℝ) :
    Continuous (chMin cL cR δ) := by
  classical
  refine Continuous.finset_inf'_apply (f := fun k p => chGap cL cR δ p k) _ fun k _ => ?_
  rcases k with _ | i | j
  · exact continuous_const
  · show Continuous fun p : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) =>
      if cL i then |p.1 - p.2.1 i| else δ
    split_ifs <;> fun_prop
  · show Continuous fun p : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) =>
      if cR j then |p.1 - p.2.2 j| else δ
    split_ifs <;> fun_prop

theorem le_chMin_iff {cL : Fin nL → Prop} {cR : Fin nR → Prop} {δ : ℝ}
    {p : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)} :
    δ ≤ chMin cL cR δ p ↔
      (∀ i, cL i → δ ≤ |p.1 - p.2.1 i|) ∧ ∀ j, cR j → δ ≤ |p.1 - p.2.2 j| := by
  classical
  rw [chMin, Finset.le_inf'_iff]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · have := h (some (Sum.inl i)) (Finset.mem_univ _)
      simpa only [chGap, hi, ite_true] using this
    · have := h (some (Sum.inr j)) (Finset.mem_univ _)
      simpa only [chGap, hj, ite_true] using this
  · rintro ⟨hL, hR⟩ k -
    rcases k with _ | i | j
    · exact le_rfl
    · by_cases hi : cL i
      · simpa only [chGap, hi, ite_true] using hL i hi
      · simp only [chGap, hi, ite_false, le_refl]
    · by_cases hj : cR j
      · simpa only [chGap, hj, ite_true] using hR j hj
      · simp only [chGap, hj, ite_false, le_refl]

theorem gap_of_le_chMin {cL : Fin nL → Prop} {cR : Fin nR → Prop} {δ a : ℝ}
    {p : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)} (h : a ≤ chMin cL cR δ p) :
    (∀ i, cL i → a ≤ |p.1 - p.2.1 i|) ∧ ∀ j, cR j → a ≤ |p.1 - p.2.2 j| := by
  classical
  rw [chMin, Finset.le_inf'_iff] at h
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have := h (some (Sum.inl i)) (Finset.mem_univ _)
    simpa only [chGap, hi, ite_true] using this
  · have := h (some (Sum.inr j)) (Finset.mem_univ _)
    simpa only [chGap, hj, ite_true] using this

/-! ### The stop -/

section Stop

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The first time a changed gap falls below `δ`, capped by the lifetime and `T`, on `G`. -/
def chStop (cL : Fin nL → Prop) (cR : Fin nR → Prop) (δ : ℝ) (T : ℝ≥0) (G : Set Ω)
    (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ω : Ω) : ℝ≥0∞ :=
  open Classical in
  if ω ∈ G then
    min (hitBelow (fun s => chMin cL cR δ (stateAt W VL VR s ω)) (ζ ω) δ) (min (ζ ω) (T : ℝ≥0∞))
  else 0

variable {cL : Fin nL → Prop} {cR : Fin nR → Prop} {δ : ℝ} {T : ℝ≥0} {G : Set Ω}
  {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}

theorem chStop_le_zeta (ω : Ω) : chStop cL cR δ T G ζ W VL VR ω ≤ ζ ω := by
  unfold chStop
  split_ifs
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact zero_le

theorem chStop_le (ω : Ω) : chStop cL cR δ T G ζ W VL VR ω ≤ T := by
  unfold chStop
  split_ifs
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact zero_le

theorem measurableSet_chStop_le {𝓖 : Filtration ℝ≥0 mΩ} [𝓖.IsRightContinuous]
    (hW : AdaptedBefore 𝓖 ζ W) (hVL : ∀ i, AdaptedBefore 𝓖 ζ (VL i))
    (hVR : ∀ i, AdaptedBefore 𝓖 ζ (VR i)) (hG : MeasurableSet[𝓖 0] G)
    (hGc : ∀ ω ∈ G, ContinuousOn (fun s => stateAt W VL VR s ω) {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω})
    (s : ℝ≥0) : MeasurableSet[𝓖 s] {ω | chStop cL cR δ T G ζ W VL VR ω ≤ s} := by
  classical
  have hst := (isStoppingTime_hitBelow_state hW hVL hVR hG hGc (continuous_chMin cL cR δ) δ) s
  have hGs : MeasurableSet[𝓖 s] G := 𝓖.mono (zero_le (a := s)) _ hG
  have hζ : MeasurableSet[𝓖 s] {ω | (s : ℝ≥0∞) < ζ ω ∧ W s ω ∈ (univ : Set ℝ)} :=
    hW s univ MeasurableSet.univ
  have e : {ω | chStop cL cR δ T G ζ W VL VR ω ≤ s} =
      Gᶜ ∪ (G ∩ ({ω | (if ω ∈ G then hitBelow (fun s => chMin cL cR δ (stateAt W VL VR s ω)) (ζ ω) δ
        else ⊤) ≤ (s : WithTop ℝ≥0)} ∪
        ({ω | (s : ℝ≥0∞) < ζ ω ∧ W s ω ∈ (univ : Set ℝ)}ᶜ ∪ {_ω | (T : ℝ≥0∞) ≤ s}))) := by
    ext ω
    by_cases hω : ω ∈ G
    · simp only [chStop, hω, ite_true, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff,
        true_and, not_true_eq_false, false_or, mem_univ, and_true, not_lt]
      exact min_le_iff.trans (or_congr Iff.rfl min_le_iff)
    · simp [chStop, hω]
  rw [e]
  exact hGs.compl.union (hGs.inter (hst.union (hζ.compl.union (MeasurableSet.const _))))

theorem gap_of_lt_chStop {ω : Ω} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < chStop cL cR δ T G ζ W VL VR ω) :
    (∀ i, cL i → δ ≤ |W t ω - VL i t ω|) ∧ ∀ j, cR j → δ ≤ |W t ω - VR j t ω| := by
  have hω : ω ∈ G := by
    by_contra h
    simp [chStop, h] at ht
  have hζ : (t : ℝ≥0∞) < ζ ω := ht.trans_le (chStop_le_zeta ω)
  refine (le_chMin_iff (p := stateAt W VL VR t ω)).1 (not_lt.1 fun hlt => ?_)
  simp only [chStop, hω, ite_true] at ht
  exact absurd (ht.trans_le (min_le_left _ _)) (not_lt.2 (hitBelow_le hζ hlt))

theorem le_chStop {ω : Ω} (hω : ω ∈ G) {s₀ : ℝ≥0} (hT : s₀ ≤ T) (hζ : (s₀ : ℝ≥0∞) ≤ ζ ω)
    (hgap : ∀ t < s₀, (∀ i, cL i → δ ≤ |W t ω - VL i t ω|) ∧
      ∀ j, cR j → δ ≤ |W t ω - VR j t ω|) :
    (s₀ : ℝ≥0∞) ≤ chStop cL cR δ T G ζ W VL VR ω := by
  simp only [chStop, hω, ite_true]
  refine le_min (le_hitBelow fun s _ hs => ?_) (le_min hζ (by exact_mod_cast hT))
  by_contra hlt
  exact absurd ((le_chMin_iff (p := stateAt W VL VR s ω)).2 (hgap s (not_le.1 hlt)))
    (not_le.2 hs)

end Stop

/-! ### The change of weights -/

universe u

/-- **Changing weights before the changed marks come close.** -/
theorem exists_reweight {κ : ℝ} (hκ : 0 < κ) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL ρL' : Fin nL → ℝ} {ρR ρR' : Fin nR → ℝ} {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hF : IsOrderedForceWord xL xR) (hseed : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hL : ∀ i, ρL' i ≠ ρL i → xL i ≠ 0) (hR : ∀ j, ρR' j ≠ ρR j → xR j ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    ∃ (Q : Measure Ω) (𝓖 : Filtration ℝ≥0 mΩ) (B' gW : ℝ≥0 → Ω → ℝ) (gL : Fin nL → ℝ≥0 → Ω → ℝ)
      (gR : Fin nR → ℝ≥0 → Ω → ℝ) (ζG : Ω → ℝ≥0∞), IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsIntegratedSLEEvolution κ xL xR ρL' ρR' Q 𝓖 gW gL gR B' ζG ∧
      ∀ᵐ ω ∂P, ∀ s₀ : ℝ≥0, s₀ ≤ T → (s₀ : ℝ≥0∞) ≤ ζ ω →
        (∀ t < s₀, (∀ i, ρL' i ≠ ρL i → δ ≤ |W t ω - VL i t ω|) ∧
          ∀ j, ρR' j ≠ ρR j → δ ≤ |W t ω - VR j t ω|) →
        (s₀ : ℝ≥0∞) ≤ ζG ω ∧ ∀ t < s₀, W t ω = gW t ω ∧ (∀ i, VL i t ω = gL i t ω) ∧
          ∀ j, VR j t ω = gR j t ω := by
  classical
  obtain ⟨k, hk⟩ := LocalExt.exists_isSeedRadius_half_pow xL xR
  set r : ℝ := (1 / 2 : ℝ) ^ k with hrdef
  have hr : 0 < r := hk.1
  set 𝓖 := usualAugmentation 𝓕 P with h𝓖
  have hE𝓖 := Ito.isIntegratedSLEEvolution_usualAugmentation hE
  obtain ⟨G, hGm, hG0, hGg⟩ := LocalExt.exists_goodEvent hE hκ
  have hG𝓖 : MeasurableSet[𝓖 0] G := by
    have := Ito.measurableSet_usualAugmentation_of_null (𝓕 := 𝓕) hGm.compl hG0 0
    simpa using this.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.2 hG0
  have hGc : ∀ ω ∈ G, ContinuousOn (fun s => stateAt W VL VR s ω)
      {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} := fun ω hω => by
    have hp := (hGg ω hω).isSLEPathUpTo
    exact hp.continuousOn_w.prodMk ((continuousOn_pi.2 fun i => hp.continuousOn_vL i).prodMk
      (continuousOn_pi.2 fun i => hp.continuousOn_vR i))
  set δ' : ℝ := min δ r with hδ'def
  have hδ' : 0 < δ' := lt_min hδ hr
  set T' : ℝ≥0 := max T (LocalExt.stopHorizon r) + 1 with hT'
  set cL : Fin nL → Prop := fun i => ρL' i ≠ ρL i with hcL
  set cR : Fin nR → Prop := fun j => ρR' j ≠ ρR j with hcR
  set τ : Ω → ℝ≥0∞ := chStop cL cR δ' T' G ζ W VL VR with hτ
  have hτm : ∀ s : ℝ≥0, MeasurableSet[𝓖 s] {ω | τ ω ≤ s} :=
    measurableSet_chStop_le hE𝓖.2.1 hE𝓖.2.2.1 hE𝓖.2.2.2.1 hG𝓖 hGc
  obtain ⟨hQ, hE'⟩ := hE𝓖.isSLEEvolutionUpTo.girsanov_changeWeights hκ ρL' ρR' hτm
    chStop_le_zeta (T := T') chStop_le hδ' (ae_of_all _ fun ω t ht => gap_of_lt_chStop ht)
  set Q := girsanovMeasure P 𝓖 B (weightDrift κ δ' ρL ρL' ρR ρR' τ ζ W VL VR) (T' + 1) with hQdef
  have hQp : IsProbabilityMeasure Q := hQ.isProb
  -- a positive stop before `τ`
  set S : Ω → ℝ≥0 := fun ω => (LocalExt.localStop r G ζ W ω).untop LocalExt.localStop_ne_top
    with hSdef
  have hS : ∀ ω, (S ω : WithTop ℝ≥0) = LocalExt.localStop r G ζ W ω := fun ω =>
    WithTop.coe_untop _ _
  have hSst : IsStoppingTime (usualAugmentation 𝓖 Q) fun ω => (S ω : WithTop ℝ≥0) := by
    simp only [hS]
    exact fun s => Ito.le_usualAugmentation 𝓖 Q s _
      (LocalExt.isStoppingTime_localStop hE𝓖.2.1 hE𝓖.2.2.1 hE𝓖.2.2.2.1 hG𝓖 hGg r s)
  have hS0 : ∀ ω, 0 < S ω := fun ω => by
    have := LocalExt.localStop_pos hGg hseed hr ω
    rw [← hS] at this
    exact_mod_cast this
  have hSτ : ∀ ω ∈ G, (S ω : ℝ≥0∞) < τ ω := fun ω hω => by
    have hSζ : (S ω : ℝ≥0∞) < ζ ω := by
      have := LocalExt.localStop_lt hGg hF hk hseed hω
      rw [← hS] at this
      exact this
    have hSp : (S ω : WithTop ℝ≥0) = LocalExt.localStopPath r (ζ ω) (W · ω) := by
      rw [hS, LocalExt.localStop_of_mem hω]
    have hp := (hGg ω hω).isSLEPathUpTo
    have hSh : S ω ≤ LocalExt.stopHorizon r := LocalExt.le_stopHorizon_of_le_localStopPath hSp.le
    have hgap7 : ∀ t ≤ S ω, δ' < chMin (nL := nL) (nR := nR) cL cR (2 * r) (stateAt W VL VR t ω) := by
      intro t ht
      refine lt_of_lt_of_le ((min_le_right _ _).trans_lt (by linarith : r < 2 * r)) ?_
      have htζ : (t : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (by exact_mod_cast ht) hSζ
      have hwt : |W t ω| ≤ r / 4 := LocalExt.abs_le_of_le_localStopPath hp.continuousOn_w
        (hGg ω hω).W_zero hr.le ((WithTop.coe_le_coe.2 ht).trans hSp.le) htζ
      refine le_chMin_iff.2 ⟨fun i hi => ?_, fun j hj => ?_⟩
      · have := LocalExt.seven_mul_le_sub_vL hp hF hk (hL i hi) htζ hwt
        exact le_trans (by linarith) (this.trans (le_abs_self _))
      · have := LocalExt.seven_mul_le_vR_sub hp hF hk (hR j hj) htζ hwt
        rw [abs_sub_comm]
        exact le_trans (by linarith) (this.trans (le_abs_self _))
    have hfc : ContinuousAt (fun t => chMin cL cR (2 * r) (stateAt W VL VR t ω)) (S ω) :=
      ((continuous_chMin cL cR (2 * r)).comp_continuousOn (hGc ω hω)).continuousAt
        ((isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds hSζ)
    have hev : ∀ᶠ t in 𝓝 (S ω), δ' < chMin cL cR (2 * r) (stateAt W VL VR t ω) ∧
        (t : ℝ≥0∞) < ζ ω :=
      (hfc.eventually (lt_mem_nhds (hgap7 _ le_rfl))).and
        ((isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds hSζ)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set e : ℝ≥0 := min (ε / 2).toNNReal 1 with he
    have he0 : 0 < e := lt_min (Real.toNNReal_pos.2 (by linarith)) one_pos
    have heε : (e : ℝ) ≤ ε / 2 := by
      have := NNReal.coe_le_coe.2 (min_le_left (ε / 2).toNNReal 1)
      rwa [Real.coe_toNNReal _ (by linarith)] at this
    have hnear : ∀ t : ℝ≥0, S ω ≤ t → t ≤ S ω + e → dist t (S ω) < ε := fun t h1 h2 => by
      have h2' := NNReal.coe_le_coe.2 h2
      rw [NNReal.coe_add] at h2'
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h1))]
      linarith
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right (S ω) he0))
      (le_chStop hω (add_le_add (hSh.trans (le_max_right _ _)) (min_le_right _ _))
        (hball (hnear _ le_self_add le_rfl)).2.le fun t ht => ?_)
    refine gap_of_le_chMin (δ := 2 * r) (p := stateAt W VL VR t ω) (le_of_lt ?_)
    rcases le_total t (S ω) with h | h
    · exact hgap7 t h
    · exact (hball (hnear t h ht.le)).1
  have hgood : ∀ᵐ ω ∂Q, Assembly2.GoodWord ρL' ρR' (Assembly2.contWord W VL VR S ω) := by
    filter_upwards [hE'.ae_path, hQ.ac.ae_le hGae] with ω hp hω
    exact Sec7.goodWord_of_isSLEPathUpTo hp hF (hS0 ω) (hSτ ω hω)
  obtain ⟨B', gW, gL, gR, ζG, hG, hag⟩ := Sec5.Aux22Strip.exists_integrated_of_stop hκ hE' hSst hS0
    (by filter_upwards [hQ.ac.ae_le hGae] with ω hω using hSτ ω hω) hgood
  refine ⟨Q, _, B', gW, gL, gR, ζG, hQp, hQ.ac, hQ.ac', hG, ?_⟩
  filter_upwards [hQ.ac'.ae_le hag, hGae] with ω hω hωG s₀ hs₀ hsζ hgap
  have hle : (s₀ : ℝ≥0∞) ≤ τ ω := by
    refine le_chStop hωG (hs₀.trans ((le_max_left _ _).trans (le_self_add))) hsζ fun t ht => ?_
    exact ⟨fun i hi => (min_le_left _ _).trans ((hgap t ht).1 i hi),
      fun j hj => (min_le_left _ _).trans ((hgap t ht).2 j hj)⟩
  exact ⟨hle.trans hω.2.1, fun t ht => hω.2.2 t (lt_of_lt_of_le (by exact_mod_cast ht) hle)⟩

end IGBlueprint.Lib.N5_4Fin
