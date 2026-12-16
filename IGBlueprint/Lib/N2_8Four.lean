import IGBlueprint.Lib.N2_8
import InteractingSLE.Spec.Sec4.Aux25Term

/-!
# Node 2.8 at `k = 4`: injectivity up to the lifetime

Leo's Aux. lemma 25 (`InteractingSLE.Theorem15.aux25Statement`) is stated for `0 < κ < 4`. In its
proof the bound `κ < 4` enters only through `-1 < β` with `β = 2(4 + ρ_S − κ)/κ` and `ρ_S > −2`
(`InteractingSLE.Aux25.ae_not_endpointCase_group`), which also holds for `κ = 4`; the localization
`ae_exists_localization` already takes `κ ≤ 4`. This file repeats the chain with `κ ≤ 4`:

* `ae_not_endpointCase_group_le`, `ae_noRightEndpoint_le` (endpoint exclusion);
* `ae_injOn_lt_le` (injectivity before the lifetime);
* `aux25_le` (up to and including the lifetime);
* `injAtFour : IGBlueprint.Lib.N2_8.InjAtFour w`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_8Four

open InteractingSLE InteractingSLE.Aux25 InteractingSLE.Girsanov

section Main

variable {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- `InteractingSLE.Aux25.ae_not_endpointCase_group` with `κ ≤ 4`. -/
theorem ae_not_endpointCase_group_le [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) (q : ℚ) (k : Fin nR) (m : ℕ)
    (S : Finset (Fin nR)) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ σ : ℝ≥0, EndpointCase (fun t => W t ω) (fun i t => VL i t ω) (fun j t => VR j t ω)
      (ζ ω) q k m σ → (∀ j, VR j (ratTime q) ω = VR k (ratTime q) ω ↔ j ∈ S) →
        (σ : ℝ) - ratTime q ≤ N → False := by
  set r := ratTime q with hrdef
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hδdef
  have hδ : 0 < δ := by positivity
  set ρS := ∑ j ∈ S, ρR j with hρSdef
  by_cases hρS : -2 < ρS
  swap
  · filter_upwards [hE.2.2.2.2] with ω hp σ hcase hgrp _
    exact hρS (neg_two_lt_of_endpointCase hp hcase hgrp)
  have hE' := hE
  obtain ⟨hBF, hWad, -, hVRad, hpathE⟩ := hE'
  obtain ⟨Q, Bv, 𝓖, hQprob, hPQ, hQP, hBt, hBvc, h𝓖0, hident⟩ :=
    exists_girsanov_restart hE S hδ r (r + (N : ℝ≥0) + 1)
  set Bt : ℝ≥0 → Ω → ℝ := fun t ω => Bv (r + t) ω - Bv r ω with hBtdef
  have hBtc : ∀ ω, Continuous (Bt · ω) := fun ω =>
    ((hBvc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hBt0 : ∀ ω, Bt 0 ω = 0 := fun ω => by simp [hBtdef]
  set sk := Real.sqrt κ with hskdef
  have hsk : sk ^ 2 = κ := Real.sq_sqrt hκ.le
  set α : ℝ := 2 * (2 + ρS) / κ with hαdef
  set β : ℝ := 2 * (4 + ρS - κ) / κ with hβdef
  have hβ1 : -1 < β := by rw [hβdef, lt_div_iff₀ hκ]; linarith
  set Bad : Set Ω := {ω | ∃ σ : ℝ≥0, EndpointCase (fun t => W t ω) (fun i t => VL i t ω)
      (fun j t => VR j t ω) (ζ ω) q k m σ ∧ (∀ j, VR j r ω = VR k r ω ↔ j ∈ S) ∧
        (σ : ℝ) - r ≤ N} with hBaddef
  set Good : Set Ω := {ω | IsIntegratedSLEPath κ xL xR ρL ρR (fun t => W t ω) (fun i t => VL i t ω)
      (fun j t => VR j t ω) (fun t => B t ω) (ζ ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ min (ζ ω) ((r + (N : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) →
        Bv t ω = B t ω + ∫ s in (0 : ℝ)..(t : ℝ), (Real.sqrt κ)⁻¹ *
          addedDriftCut (removedWeights ρL ρR S) δ (W s.toNNReal ω)
            (fun j => allMarks VL VR j s.toNNReal ω)} with hGooddef
  have hGood : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [hpathE, hident] with ω h1 h2
    exact ⟨h1, h2⟩
  suffices hQ0 : Q (Bad ∩ Good) = 0 by
    have hP0 : P (Bad ∩ Good) = 0 := hPQ hQ0
    have hPG : P Goodᶜ = 0 := ae_iff.1 hGood
    have hPB : P Bad = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (measure_union_null hP0 hPG)
      by_cases hg : ω ∈ Good
      · exact Or.inl ⟨hω, hg⟩
      · exact Or.inr hg
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPB] with ω hω σ h1 h2 h3
    exact hω ⟨σ, h1, h2, h3⟩
  have hbound : ∀ n : ℕ, Q (Bad ∩ Good) ≤ ENNReal.ofReal ((scaleTop α β -
      scaleFn α β (1 - 1 / ((n : ℝ) + 3))) / scaleTop α β) := by
    intro n
    set cc : ℝ := 1 - 1 / ((n : ℝ) + 3) with hccdef
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [n.cast_nonneg (α := ℝ)]
    have hcc : 2 / 3 ≤ cc := by
      rw [hccdef]
      have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn3
      linarith
    have hcc1 : cc < 1 := by
      have : 0 < 1 / ((n : ℝ) + 3) := by positivity
      rw [hccdef]; linarith
    have hcc0 : 0 < cc := by linarith
    set b : ℝ := 1 / cc with hbdef
    have hb : 1 < b := by rw [hbdef, lt_div_iff₀ hcc0]; linarith
    have hb32 : b ≤ 3 / 2 := by rw [hbdef, div_le_iff₀ hcc0]; linarith
    have hccb : cc * b = 1 := by rw [hbdef]; field_simp
    set ε := (scaleTop α β - scaleFn α β cc) / scaleTop α β with hεdef
    have hcell : ∀ j : ℤ, Q (Bad ∩ Good ∩ gridCell W VR ζ r k S b j) ≤
        ENNReal.ofReal ε * Q (gridCell W VR ζ r k S b j) := by
      intro j
      set I := gridCell W VR ζ r k S b j with hIdef
      set y : ℝ := b ^ (j + 1) with hydef
      have hbj : 0 < b ^ j := zpow_pos (by linarith) j
      have hy : 0 < y := zpow_pos (by linarith) (j + 1)
      have hyb : y = b ^ j * b := by rw [hydef, zpow_add_one₀ (by linarith)]
      set gapK : Ω → ℝ := fun ω => killed ζ (VR k) r ω - killed ζ W r ω with hgapKdef
      have hgapK : Measurable[𝓖 0] gapK := fun t ht =>
        h𝓖0 _ (((measurable_killed (hVRad k) r).sub (measurable_killed hWad r)) ht)
      have hI : MeasurableSet[𝓖 0] I := h𝓖0 _ (measurableSet_gridCell hWad hVRad r k S b j)
      have hIgap : ∀ ω ∈ I, cc * y ≤ gapK ω ∧ gapK ω < y := fun ω hω => by
        obtain ⟨-, -, -, h1, h2⟩ := hω
        refine ⟨?_, h2⟩
        have : cc * y = b ^ j := by rw [hyb, ← mul_assoc, mul_comm cc, mul_assoc, hccb, mul_one]
        rw [this]; exact h1
      obtain ⟨L₁, hL₁⟩ := cell_bound hBt hBtc hBt0 hκ hsk hρS hαdef hβdef hβ1 hcc hcc1 hy hgapK hI
        hIgap (N : ℝ≥0)
      have hsub : Bad ∩ Good ∩ I ⊆ ⋃ L₀ : ℕ, ⋂ L : ℕ, ⋂ (_ : max L₀ L₁ ≤ L),
          cellHit sk ρS y I gapK Bt (N : ℝ≥0) L := by
        rintro ω ⟨⟨⟨σ, hcase, hgrp, hσN⟩, hp, hid⟩, hωI⟩
        have hcase' := hcase
        obtain ⟨h1, h2, -, h4, h5, -, h7, h8, h9⟩ := hcase'
        have hrζ : (r : ℝ≥0∞) < ζ ω := lt_trans (ENNReal.coe_lt_coe.2 h1) h2
        have hgapeq : gapK ω = VR k r ω - W r ω := by
          simp only [hgapKdef, killed_of_lt hrζ]
        have hωI' := hωI
        obtain ⟨-, -, -, hj1, hj2⟩ := hωI'
        rw [show killed ζ (VR k) r ω - killed ζ W r ω = gapK ω from rfl, hgapeq] at hj1 hj2
        have hgrpS : ∀ j' ∈ S, ∀ s : ℝ≥0, r ≤ s → s ≤ σ → VR j' s ω = VR k s ω :=
          fun j' hj' s hrs hsσ => vR_eq_of_eq hp hrs (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hsσ) h2)
            ((hgrp j').2 hj')
        have hσle : (σ : ℝ) ≤ r + N := by linarith
        have hστ : (σ : ℝ≥0∞) ≤ min (ζ ω) ((r + (N : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) := by
          refine le_min h2.le (ENNReal.coe_le_coe.2 ?_)
          rw [← NNReal.coe_le_coe]; push_cast; linarith
        have hdrv : ∀ s : ℝ≥0, r ≤ s → s ≤ σ → W s ω - W r ω = sk * (Bv s ω - Bv r ω) +
            ∫ t in (r : ℝ)..s, ρS / (W t.toNNReal ω - VR k t.toNNReal ω) := fun s hrs hsσ =>
          driver_oneGroup (w := fun t => W t ω) (vL := fun i t => VL i t ω) (vR := fun j t => VR j t ω)
            (b := fun t => B t ω) hκ hδ hp (S := S) (k := k) (u := fun j t => allMarks VL VR j t ω)
            (fun i => by funext t; simp [allMarks]) (fun j => by funext t; simp [allMarks])
            (bh := fun t => Bv t ω) hid hστ h2 hgrpS
            (fun s hrs hsσ j hj => h7 s hrs hsσ j fun he => hj ((hgrp j).1 he)) h8 hrs hsσ
        have hy1 : y / 2 < VR k r ω - W r ω := by
          have : y ≤ b ^ j * (3 / 2) := by rw [hyb]; exact mul_le_mul_of_nonneg_left hb32 hbj.le
          linarith
        have halive := h9 y hj2
        have hσN' : (σ : ℝ) - r ≤ ((N : ℝ≥0) : ℝ) := by push_cast; exact hσN
        obtain ⟨L₀, hL₀⟩ := tamed_hit_of_endpoint (w := fun t => W t ω) (vL := fun i t => VL i t ω)
          (vR := fun j t => VR j t ω) (b := fun t => B t ω) hκ hp h1 h2 hρS (hBvc ω) hdrv h4 h5 hy1
          halive hσN' (B := Bt) (g₀ := fun _ => VR k r ω - W r ω) (ω := ω) (fun t => rfl) rfl
        refine mem_iUnion.2 ⟨L₀, mem_iInter₂.2 fun L hL => ?_⟩
        obtain ⟨hst, hhit⟩ := hL₀ L (le_of_max_le_left hL)
        have hz1 : tU1 sk ρS (1 / (L : ℝ)) (fun _ => VR k r ω - W r ω) Bt 0 ω = 0 :=
          Sec2.markFlow_zero _ _ _ _ ω
        have hz2 : tU2 sk ρS (1 / (L : ℝ)) y (fun _ => VR k r ω - W r ω) Bt 0 ω = 0 :=
          Sec2.markFlow_zero _ _ _ _ ω
        have hlt : gapK ω < (1 - 1 / (L : ℝ)) * y := by
          rw [hgapeq]
          by_contra hcon
          refine hst (Or.inr (Or.inl ?_))
          simp only [gapU, gapX, stW, statePath, tState, tU1, tU2, Sec2.markFlow_zero, hBt0]
          linarith [not_lt.1 hcon]
        refine ⟨⟨hωI, hlt⟩, ?_⟩
        have hcl : clampGap I gapK y L ω = (fun _ : Ω => VR k r ω - W r ω) ω := by
          rw [clampGap, ite_eq_left ⟨hωI, hlt⟩, hgapeq]
        show gapU sk 0 (statePath (tState sk ρS (1 / (L : ℝ)) y (clampGap I gapK y L) Bt) Bt
            (hitStop (tState sk ρS (1 / (L : ℝ)) y (clampGap I gapK y L) Bt) Bt
              (exitC sk (1 / (L : ℝ)) L) (N : ℝ≥0) ω) ω) ≤ _
        rw [hitStop_congr (g₀' := fun _ : Ω => VR k r ω - W r ω) hcl]
        simp only [statePath, tState_congr (g₀' := fun _ : Ω => VR k r ω - W r ω) hcl] at hhit ⊢
        exact hhit
      have hmono : Monotone fun L₀ : ℕ => ⋂ L : ℕ, ⋂ (_ : max L₀ L₁ ≤ L),
          cellHit sk ρS y I gapK Bt (N : ℝ≥0) L := by
        intro a a' haa' ω hω
        refine mem_iInter₂.2 fun L hL => mem_iInter₂.1 hω L ((max_le_max_right L₁ haa').trans hL)
      calc Q (Bad ∩ Good ∩ I)
          ≤ Q (⋃ L₀ : ℕ, ⋂ L : ℕ, ⋂ (_ : max L₀ L₁ ≤ L), cellHit sk ρS y I gapK Bt (N : ℝ≥0) L) :=
            measure_mono hsub
        _ = ⨆ L₀ : ℕ, Q (⋂ L : ℕ, ⋂ (_ : max L₀ L₁ ≤ L), cellHit sk ρS y I gapK Bt (N : ℝ≥0) L) :=
            hmono.measure_iUnion
        _ ≤ ENNReal.ofReal ε * Q I := iSup_le fun L₀ =>
            (measure_mono (iInter₂_subset (max L₀ L₁) le_rfl)).trans (hL₁ _ (le_max_right _ _))
    have hcover : Bad ∩ Good ⊆ ⋃ j : ℤ, Bad ∩ Good ∩ gridCell W VR ζ r k S b j := by
      rintro ω ⟨⟨σ, hcase, hgrp, hσN⟩, hg⟩
      have hcase' := hcase
      obtain ⟨h1, h2, h3, -, -, h6, -, -, -⟩ := hcase'
      have hrζ : (r : ℝ≥0∞) < ζ ω := lt_trans (ENNReal.coe_lt_coe.2 h1) h2
      obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (x := VR k r ω - W r ω) (sub_pos.2 h3) hb
      refine mem_iUnion.2 ⟨j, ⟨⟨σ, hcase, hgrp, hσN⟩, hg⟩, hrζ, fun j' => ?_, fun j' => ?_, ?_, ?_⟩
      · simp only [killed_of_lt hrζ]; exact hgrp j'
      · simp only [killed_of_lt hrζ]; exact h6 j'
      · simp only [killed_of_lt hrζ]; exact hj.1
      · simp only [killed_of_lt hrζ]; exact hj.2
    have hdisj : Pairwise (Function.onFun Disjoint fun j : ℤ => gridCell W VR ζ r k S b j) := by
      intro j j' hjj'
      refine Set.disjoint_left.2 fun ω hω hω' => hjj' ?_
      obtain ⟨-, -, -, a1, a2⟩ := hω
      obtain ⟨-, -, -, a1', a2'⟩ := hω'
      have hlt1 : j < j' + 1 := (zpow_lt_zpow_iff_right₀ hb).1 (lt_of_le_of_lt a1 a2')
      have hlt2 : j' < j + 1 := (zpow_lt_zpow_iff_right₀ hb).1 (lt_of_le_of_lt a1' a2)
      omega
    have hmeas : ∀ j : ℤ, MeasurableSet (gridCell W VR ζ r k S b j) := fun j =>
      𝓕.le r _ (measurableSet_gridCell hWad hVRad r k S b j)
    calc Q (Bad ∩ Good) ≤ ∑' j : ℤ, Q (Bad ∩ Good ∩ gridCell W VR ζ r k S b j) :=
          (measure_mono hcover).trans (measure_iUnion_le _)
      _ ≤ ∑' j : ℤ, ENNReal.ofReal ε * Q (gridCell W VR ζ r k S b j) := ENNReal.tsum_le_tsum hcell
      _ = ENNReal.ofReal ε * Q (⋃ j : ℤ, gridCell W VR ζ r k S b j) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion hdisj hmeas]
      _ ≤ ENNReal.ofReal ε * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal ε := mul_one _
  have hTop := scaleTop_pos (α := α) hβ1
  have hcc : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 3)) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
        refine h.congr fun n => ?_
        simp only [Function.comp_apply]
        push_cast
        ring_nf
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3
    · show 1 - 1 / ((n : ℝ) + 3) < 1
      have : 0 < 1 / ((n : ℝ) + 3) := by positivity
      linarith
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((scaleTop α β -
      scaleFn α β (1 - 1 / ((n : ℝ) + 3))) / scaleTop α β)) atTop (𝓝 0) := by
    have h := ((tendsto_scaleTop_sub_scaleFn (α := α) hβ1).comp hcc).div_const (scaleTop α β)
    rw [zero_div] at h
    simpa using ENNReal.tendsto_ofReal h
  exact le_antisymm (ge_of_tendsto' hlim hbound) zero_le

/-- The endpoint case never happens, almost surely, at any rational restart time (`κ ≤ 4`). -/
theorem ae_noRightEndpoint_le [IsProbabilityMeasure P]
    (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, NoRightEndpoint (fun t => W t ω) (fun i t => VL i t ω) (fun j t => VR j t ω) (ζ ω) := by
  classical
  have h : ∀ᵐ ω ∂P, ∀ (q : ℚ) (k : Fin nR) (m : ℕ) (S : Finset (Fin nR)) (N : ℕ) (σ : ℝ≥0),
      EndpointCase (fun t => W t ω) (fun i t => VL i t ω) (fun j t => VR j t ω) (ζ ω) q k m σ →
        (∀ j, VR j (ratTime q) ω = VR k (ratTime q) ω ↔ j ∈ S) →
          (σ : ℝ) - ratTime q ≤ N → False := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun k => ae_all_iff.2 fun m => ae_all_iff.2 fun S =>
      ae_all_iff.2 fun N => ?_
    exact ae_not_endpointCase_group_le hκ hκ4 hE q k m S N
  filter_upwards [h] with ω hω
  refine noRightEndpoint_of fun q k m σ hcase => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ((σ : ℝ) - ratTime q)
  exact hω q k m (Finset.univ.filter fun j => VR j (ratTime q) ω = VR k (ratTime q) ω) N σ hcase
    (fun j => by simp) hN

/-- Injectivity before the lifetime (`κ ≤ 4`). -/
theorem ae_injOn_lt_le [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η →
      InjOn η {t | (t : ℝ≥0∞) < ζ ω} := by
  have hR := ae_noRightEndpoint_le hκ hκ4 hE
  have hL := ae_noRightEndpoint_le hκ hκ4 hE.reflect
  have hloc := hE.ae_exists_localization hκ hκ4
  filter_upwards [hE.2.2.2.2, hloc, hR, hL] with ω hp hlocω hRω hLω η hη
  exact injOn_lt_of_noEndpoint hp hη hlocω hRω hLω

/-- Injectivity up to and including the lifetime (`κ ≤ 4`); the terminal step of
`InteractingSLE.Theorem15.aux25Statement`. -/
theorem aux25_le [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η →
      InjOn η {t | (t : ℝ≥0∞) ≤ ζ ω} := by
  filter_upwards [ae_injOn_lt_le hκ hκ4 hE, hE.ae_tendsto_threshold hκ, hE.ae_isIntegratedSLEPath]
    with ω hinj hthr hpath
  intro η hη
  have hlt := hinj η hη
  induction hζ : ζ ω using ENNReal.recTopCoe with
  | top =>
    intro s _ t _ hst
    exact hlt (by rw [mem_ofPred_eq, hζ]; exact ENNReal.coe_lt_top)
      (by rw [mem_ofPred_eq, hζ]; exact ENNReal.coe_lt_top) hst
  | coe T =>
    intro s hs t ht hst
    rw [mem_ofPred_eq, ENNReal.coe_le_coe] at hs ht
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hT0
    · have hs0 : s = 0 := le_antisymm (by rw [hT0]; exact hs) zero_le
      have ht0 : t = 0 := le_antisymm (by rw [hT0]; exact ht) zero_le
      rw [hs0, ht0]
    obtain ⟨w₀, vL₀, vR₀, hlim, hthrT⟩ := hthr T hT0 hζ.symm
    have hne := fun {r : ℝ≥0} (hr : r < T) =>
      hpath.isForcePath.trace_ne_trace_terminal hη hT0 hζ.symm hlim hthrT hr
    rcases hs.lt_or_eq with hsT | hsT <;> rcases ht.lt_or_eq with htT | htT
    · exact hlt (by rw [mem_ofPred_eq, hζ]; exact ENNReal.coe_lt_coe.2 hsT)
        (by rw [mem_ofPred_eq, hζ]; exact ENNReal.coe_lt_coe.2 htT) hst
    · exact absurd (htT ▸ hst) (hne hsT)
    · exact absurd (hsT ▸ hst.symm) (hne htT)
    · rw [hsT, htT]

end Main

/-- **Missing input 2 of node 2.8 holds**: injectivity up to the lifetime at `k = 4`. -/
theorem injAtFour (w : IGBlueprint.Word) : IGBlueprint.Lib.N2_8.InjAtFour w := by
  intro e X hR
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  have := hP
  have h := aux25_le (by norm_num : (0 : ℝ) < 4) le_rfl hE
  filter_upwards [h, hae] with ω hω hg
  exact hω (X ω).η hg.2.1

/-- Node 2.8 from the transfer input alone. -/
theorem n2_8_of_transfer (k : ℝ) (w : IGBlueprint.Word) (hk : IGBlueprint.ordinary k)
    (hw : w.ready) (htr : IGBlueprint.Lib.N2_8.SimpleTransfer k w) :
    ∀ᵐ a ∂IGBlueprint.stageLaw k w, IGBlueprint.Lib.N2_8.SimpleStage a :=
  IGBlueprint.Lib.N2_8.n2_8_of k w hk hw htr fun _ => injAtFour w

end IGBlueprint.Lib.N2_8Four

