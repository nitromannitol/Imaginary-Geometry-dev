import IGBlueprint.Lib.N9_2Seed
import IGBlueprint.Lib.N9_2Open
import IGBlueprint.Lib.N2_7Run
import InteractingSLE.Spec.Supplement.GB5
import InteractingSLE.Spec.Supplement.G12RemPassiveWord

/-!
# Node 9.2: no swallowing before the lifetime, almost surely

IG.tex 3578 and 3644-3645, without the missing input `N9_2Seed.LocalNoncollision`.

Fix `y > 0` and an evolution with a right mark at `0` whose right cumulatives are at least
`κ/2 - 2`. Insert the passive zero-weight mark at `y` after the last mark `x_k < y` (Leo's
`Supp7.G12.isIntegratedSLEEvolution_insertPassive`). In the extended word every right group end
has partial sum a right cumulative of the old word, so Leo's Lemma GB5 (`Supp8.GB5.gb5`, no
hypothesis on the lifetime) applies to the inserted label: almost surely the passive mark stays
strictly right of the driver before the lifetime. Along such a path the life of `y` cannot end
before the lifetime: at a finite end the passive mark is the coordinate `V^k`, which meets the
driver there (`PassHyp.vk_passEnd_eq`). So the flow of `y` is a forward real solution
(`ae_fwdSol_core`). Rational points and monotonicity of exposure give all `y > 0` at once
(`ae_hall`), and the passive equation of the opening image follows (`ae_Uo_spec`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_2Pass

open IGBlueprint IGBlueprint.Lib.N9_2Unhit IGBlueprint.Lib.N9_2Seed InteractingSLE.Supp7

/-- **A fixed point `y > 0` is never swallowed before the lifetime**, on an evolution with a right
mark at `0` and right cumulatives at least `κ/2 - 2`. -/
theorem ae_fwdSol_core {k : ℝ} (hk : 0 < k) {nL nR : ℕ}
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hord : InteractingSLE.IsOrderedForceWord xL xR)
    (hsum : ∀ r : ℝ, 0 ≤ r →
      k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => xR i ≤ r), ρR i)
    (hnR : 0 < nR) (h0 : xR ⟨0, hnR⟩ = 0) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution k xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {y : ℝ} (hy : 0 < y) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      ∃ u : ℝ → ℝ, FwdSol (fun s : ℝ => W s.toNNReal ω) y t u := by
  classical
  -- the last right mark below `y`
  set S : Finset (Fin nR) := Finset.univ.filter (fun j => xR j < y) with hS
  have hSne : S.Nonempty :=
    ⟨⟨0, hnR⟩, by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [h0]; exact hy⟩⟩
  set k₀ := S.max' hSne with hk₀def
  have hk₀ : xR k₀ < y := (Finset.mem_filter.1 (S.max'_mem hSne)).2
  have hky : ∀ j, xR j < y → j ≤ k₀ := fun j hj =>
    S.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  have hE' := G12.isIntegratedSLEEvolution_insertPassive hE hord hy hk₀ hky
  set x' : Fin (nR + 1) → ℝ := Fin.insertNth k₀.succ y xR with hx'
  set ρ' : Fin (nR + 1) → ℝ := Fin.insertNth k₀.succ 0 ρR with hρ'
  have hmono : Monotone x' := by
    refine G12.monotone_insertNth hord.2.2.1 k₀.succ (fun j hj => ?_) (fun j hj => ?_)
    · exact (hord.2.2.1 (Fin.castSucc_lt_succ_iff.1 hj)).trans hk₀.le
    · have hkj : k₀ < j := by
        by_contra hjk
        rw [not_lt] at hjk
        exact absurd hj (not_le.2 (Fin.castSucc_lt_succ_iff.2 hjk))
      by_contra hlt
      rw [not_le] at hlt
      exact absurd (hky j hlt) (not_le.2 hkj)
  have hnonneg : ∀ i, 0 ≤ x' i := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove k₀.succ i with rfl | ⟨j, rfl⟩
    · simp only [hx', Fin.insertNth_apply_same]; exact hy.le
    · simp only [hx', Fin.insertNth_apply_succAbove]; exact hord.2.2.2 j
  have hord' : InteractingSLE.IsOrderedForceWord xL x' := ⟨hord.1, hord.2.1, hmono, hnonneg⟩
  have hins : ∀ r : ℝ, ∑ l ∈ Finset.univ.filter (fun l => x' l ≤ r), ρ' l =
      ∑ j ∈ Finset.univ.filter (fun j => xR j ≤ r), ρR j := by
    intro r
    rw [Finset.sum_filter, Finset.sum_filter,
      G12.sum_insertNth_of_eq_zero k₀.succ _ (by simp [hx', hρ'])]
    simp only [hx', hρ', Fin.insertNth_apply_succAbove]
  have hgrp : ∀ i : Fin (nR + 1), (∀ i', i < i' → x' i < x' i') →
      k / 2 - 2 ≤ ∑ l ∈ Finset.univ.filter (fun l => l ≤ i), ρ' l := by
    intro i hi
    have hset : Finset.univ.filter (fun l => x' l ≤ x' i) =
        Finset.univ.filter (fun l => l ≤ i) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hl => ?_, fun hl => hmono hl⟩
      by_contra hli
      exact absurd hl (not_le.2 (hi l (not_le.1 hli)))
    rw [← hset, hins]
    exact hsum _ (hnonneg i)
  have hxd : x' ⟨0, Fin.pos k₀.succ⟩ < x' k₀.succ := by
    have h1 : x' (k₀.succ.succAbove k₀) = xR k₀ := by
      simp only [hx', Fin.insertNth_apply_succAbove]
    have h2 : x' k₀.succ = y := by simp only [hx', Fin.insertNth_apply_same]
    have h3 : x' ⟨0, Fin.pos k₀.succ⟩ ≤ x' (k₀.succ.succAbove k₀) :=
      hmono (by rw [Fin.le_def]; exact Nat.zero_le _)
    rw [h2]
    rw [h1] at h3
    exact lt_of_le_of_lt h3 hk₀
  have hg := InteractingSLE.Supp8.GB5.gb5 hk hord' k₀.succ
    (fun i _ hi => by linarith [hgrp i hi]) (fun i _ hi => hgrp i hi) hxd hE'
  filter_upwards [hg, hE.2.2.2.2, hWc] with ω hlt hp hc t ht
  have hF := hp.isForcePath
  have hH := G12.passHyp_of_continuousOn (ζ := ζ) (W := W) hy hF.w_zero hF.continuousOn_w
  have hlt' : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → W s ω < G12.passMark y ζ W (VR k₀) s ω := by
    intro s hs
    have h := hlt s hs
    rwa [Fin.insertNth_apply_same] at h
  -- the life of `y` lasts up to `t`
  have halive : G12.Alive (fun s => W s ω) (ζ ω) (fun n t => G12.passCut y ζ W n t ω) t := by
    by_contra hna
    have hle : G12.passEnd (fun s => W s ω) (ζ ω) (fun n t => G12.passCut y ζ W n t ω) ≤ t :=
      not_lt.1 fun h => hna (hH.lt_passEnd_iff.1 h)
    obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)
    have hτ' := hτ.symm
    have hτt : τ ≤ t := by
      rw [hτ'] at hle
      exact ENNReal.coe_le_coe.1 hle
    have hτζ : (τ : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hτt) ht
    have hdead : ¬ G12.Alive (fun s => W s ω) (ζ ω) (fun n t => G12.passCut y ζ W n t ω) τ := by
      intro h
      have h' := hH.lt_passEnd_iff.2 h
      rw [hτ'] at h'
      exact lt_irrefl _ h'
    have hτ0 := hH.passEnd_pos hτ' hτζ
    have hmeet : VR k₀ τ ω = W τ ω :=
      hH.vk_passEnd_eq hτ' hτζ (G12.forceCoord_of_isForcePath hF k₀) hk₀.le
    have h1 : G12.passMark y ζ W (VR k₀) τ ω = VR k₀ τ ω := by
      rw [G12.passMark_eq_path hy hF.w_zero hF.continuousOn_w hτζ,
        G12.passMarkPath_of_dead hτ0.ne' hdead]
    have h2 := hlt' τ hτζ
    rw [h1, hmeet] at h2
    exact lt_irrefl _ h2
  refine ⟨fun s => G12.pflow (fun n t => G12.passCut y ζ W n t ω) s.toNNReal - W s.toNNReal ω,
    fun s hs => ?_, fun s hs => ?_⟩
  · have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    exact (((hH.continuousAt_pflow (G12.alive_anti halive hs')).comp
      continuous_real_toNNReal.continuousAt).sub
      ((hc.comp continuous_real_toNNReal).continuousAt)).continuousWithinAt
  · have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    have ha := G12.alive_anti halive hs'
    have heq := hH.pflow_eq_integral ha
    rw [Real.coe_toNNReal _ hs.1] at heq
    refine ⟨sub_ne_zero.2 (hH.w_lt_pflow ha).ne', ?_⟩
    beta_reduce
    linarith [heq]

/-- **A fixed point `y > 0` is never swallowed before the lifetime of a run**, when every right
cumulative is at least `κ/2 - 2`. -/
theorem ae_fwdSol {k : ℝ} (hk : ordinary k) {w : Word}
    (hw : w.ordered) (hr : ∀ z, 0 ≤ z → avoid k ≤ w.cum .right z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage} (hR : Runs k w P X)
    {y : ℝ} (hy : 0 < y) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life →
      ∃ u : ℝ → ℝ, FwdSol (X ω).toDrive.realDriver y t u := by
  have hdrv := N9_2Flow.ae_driver hR
  obtain ⟨-, ⟨F, B, hP, hE⟩, -⟩ := hR
  haveI := hP
  have hsum : ∀ r, 0 ≤ r →
      k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ r), w.ρR i := fun r hr0 => by
    rw [sum_le_eq_cum hw]
    exact hr r hr0
  by_cases h0 : ∃ i, w.xR i = 0
  · obtain ⟨i, hi⟩ := h0
    have hnR : 0 < w.right.length := Fin.pos i
    have hx0 : w.xR ⟨0, hnR⟩ = 0 := by
      have h1 := hw.2.2.1 (show (⟨0, hnR⟩ : Fin w.right.length) ≤ i from Nat.zero_le _)
      rw [hi] at h1
      exact le_antisymm h1 (hw.2.2.2 _)
    filter_upwards [ae_fwdSol_core hk.1 hw hsum hnR hx0 hE (hdrv.mono fun ω h => h.2.1) hy]
      with ω h
    exact h
  · push Not at h0
    have hpos : ∀ i, 0 < w.xR i := fun i => lt_of_le_of_ne (hw.2.2.2 i) (h0 i).symm
    obtain ⟨G, hG, hPG, hGp⟩ := OnGood.exists_good hE.2.2.2.2
    haveI := OnGood.isProbabilityMeasure_onG hG hPG
    have hE' := OnGood.evolution_onG hG hPG hE
    obtain ⟨V, hE2⟩ := N2_5.seedRightEvery N2_5.seedNoDefect k hk.1 w.xL w.xR w.ρL w.ρR hw hpos
      _ _ _ _ _ _ _ hE' (fun y => hGp y.1 y.2)
    have hord' := N2_5.ordered_cons_zero_right hw
    have hsum' : ∀ r : ℝ, 0 ≤ r → k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter
        (fun i => (Fin.cons (0 : ℝ) w.xR : Fin (w.right.length + 1) → ℝ) i ≤ r),
        (Fin.cons (0 : ℝ) w.ρR : Fin (w.right.length + 1) → ℝ) i := fun r hr0 => by
      rw [N2_5.sum_cons_zero w.right.length w.xR w.ρR (fun z => z ≤ r)]
      exact hsum r hr0
    have hc : ∀ᵐ y ∂OnGood.onG P G, Continuous fun t => (X y.1).W t :=
      (OnGood.ae_onG_iff hG hPG (p := fun ω => Continuous fun t => (X ω).W t)).2
        (hdrv.mono fun ω h => h.2.1)
    have h := ae_fwdSol_core hk.1 hord' hsum' (Nat.succ_pos _) (by rfl) hE2 hc hy
    exact (OnGood.ae_onG_iff hG hPG (p := fun ω => ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life →
      ∃ u : ℝ → ℝ, FwdSol (X ω).toDrive.realDriver y t u)).1 h

/-- **No swallowing on a run** (the hypothesis `hall` of `N9_2Open.Uo_spec` almost surely), when
every right cumulative is at least `κ/2 - 2`. -/
theorem ae_hall {k : ℝ} (hk : ordinary k) {w : Word}
    (hw : w.ordered) (hr : ∀ z, 0 ≤ z → avoid k ≤ w.cum .right z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage} (hR : Runs k w P X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → ∀ y : ℝ, 0 < y →
      ∃ u : ℝ → ℝ, FwdSol (X ω).toDrive.realDriver y t u := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P, 0 < (q : ℝ) → ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life →
      ∃ u : ℝ → ℝ, FwdSol (X ω).toDrive.realDriver q t u := by
    intro q
    by_cases hq0 : 0 < (q : ℝ)
    · filter_upwards [ae_fwdSol hk hw hr hR hq0] with ω h _
      exact h
    · exact Eventually.of_forall fun ω h => absurd h hq0
  filter_upwards [ae_all_iff.2 hq, N9_2Flow.ae_driver hR] with ω h hd t ht y hy
  obtain ⟨q, hq0, hqy⟩ := exists_rat_btwn hy
  obtain ⟨u, hu⟩ := h q hq0 t ht
  have hex : (X ω).toDrive.exposed q t := ⟨_, N9_2Open.isForwardSol_of_fwdSol hu⟩
  obtain ⟨v, hv⟩ := N2_7Run.exposed_of_le (X ω).toDrive hd.2.1 hd.2.2 hq0 hqy.le hex
  exact ⟨_, fwdSol_of_isForwardSol (hd.2.1.comp continuous_real_toNNReal) t.coe_nonneg hv⟩

/-- **The passive equation of the opening image on almost every path** (IG.tex 3578-3587, the
`U` of the printed proof before the marks). -/
theorem ae_Uo_spec {k : ℝ} (hk : ordinary k) {w : Word}
    (hw : w.ordered) (hr : ∀ z, 0 ≤ z → avoid k ≤ w.cum .right z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage} (hR : Runs k w P X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → ∀ s ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun r => 2 / N9_2Open.Uo (X ω).toDrive.realDriver t r) volume 0 s ∧
      (∀ᵐ r ∂volume.restrict (Ioc 0 s), 0 < N9_2Open.Uo (X ω).toDrive.realDriver t r) ∧
      N9_2Open.Uo (X ω).toDrive.realDriver t s = -(X ω).toDrive.realDriver s +
        ∫ r in (0 : ℝ)..s, 2 / N9_2Open.Uo (X ω).toDrive.realDriver t r := by
  filter_upwards [ae_hall hk hw hr hR, N9_2Flow.ae_driver hR] with ω h hd t ht s hs
  have hW0 : (X ω).toDrive.realDriver 0 = 0 := by
    show (X ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hd.2.2]
  exact N9_2Open.Uo_spec (hd.2.1.comp continuous_real_toNNReal) hW0 (h t ht) hs

end IGBlueprint.Lib.N9_2Pass
