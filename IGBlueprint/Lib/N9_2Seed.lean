import IGBlueprint.Lib.N9_2Swal
import IGBlueprint.Lib.N2_5Every
import IGBlueprint.Lib.N2_5NoDefect
import InteractingSLE.Spec.Sec4.RepulsionDrift

/-!
# Node 9.2: the passive seed at `0⁺` and no swallowing, almost surely

IG.tex 3578 and 3644-3645. The image `V = g(0⁺)` of the seed solves `V = ∫ 2/(V - W)`
(`PassiveSeed`). If it stays strictly right of the driver up to `t`, every `y > 0` has a forward
real solution on `[0, t]` (`hall_of_seed`, from `N9_2Swal.hall_of_passive`).

On a run of a word whose right cumulatives are all at least `t = κ/2 - 2`, a seed coordinate is
available: the right mark at `0` if there is one, otherwise the seed mark added by
`N2_5.seedRightEvery` (lc-ig-p1, through the good set of `OnGood`). The word with the seed
first has right group-end sums at least `κ/2 - 2` (`groupEnd_of_le`). Strict separation of
the first right mark from the driver before the lifetime is `LocalNoncollision`: Leo's
`IsIntegratedSLEEvolution.ae_w_lt_vR` without its hypothesis `ζ = ∞` almost surely. From it
`ae_hall` gives the hypothesis `hall` of `N9_2Open.Uo_spec` on almost every path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_2Seed

open IGBlueprint IGBlueprint.Lib.N9_2Unhit

/-- A passive seed at `0⁺` along one path before `ζ`: `V = ∫ 2/(V - W)`. -/
def PassiveSeed (W : ℝ≥0 → ℝ) (ζ : ℝ≥0∞) (V : ℝ≥0 → ℝ) : Prop :=
  ContinuousOn V {t | (t : ℝ≥0∞) < ζ} ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
    IntervalIntegrable (fun s : ℝ => (W s.toNNReal - V s.toNNReal)⁻¹) volume 0 t) ∧
  ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → V t = ∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal)

/-- A right mark at `0` is a passive seed. -/
theorem passiveSeed_of_path {k : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ}
    {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (h : InteractingSLE.IsIntegratedSLEPath k xL xR ρL ρR w vL vR b ζ) (i : Fin nR)
    (hi : xR i = 0) : PassiveSeed w ζ (vR i) := by
  obtain ⟨-, -, -, -, -, hvRc, -, -, -, -, -, hgapR, -, -, hvReq, -⟩ := h
  refine ⟨hvRc i, fun t ht => hgapR t ht i, fun t ht => ?_⟩
  rw [hvReq t ht i, hi, zero_add]

/-- **No swallowing beyond a strictly separated passive seed.** -/
theorem hall_of_seed {W : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {V : ℝ≥0 → ℝ} (hW : Continuous W)
    (hW0 : W 0 = 0) (hV : PassiveSeed W ζ V) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ)
    (hpos : ∀ s : ℝ≥0, 0 < s → s ≤ t → W s < V s) :
    ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol (fun s : ℝ => W s.toNNReal) y t u := by
  have hlt : ∀ s : ℝ, s ∈ Icc (0 : ℝ) t → (s.toNNReal : ℝ≥0∞) < ζ := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht
  have hWr : Continuous (fun s : ℝ => W s.toNNReal) := hW.comp continuous_real_toNNReal
  have hWr0 : (fun s : ℝ => W s.toNNReal) 0 = 0 := by
    show W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hW0]
  have hVc : ContinuousOn (fun s : ℝ => V s.toNNReal) (Icc 0 t) :=
    hV.1.comp continuous_real_toNNReal.continuousOn fun s hs => hlt s hs
  refine N9_2Swal.hall_of_passive (v := fun s : ℝ => V s.toNNReal - W s.toNNReal) hWr hWr0
    t.coe_nonneg (hVc.sub hWr.continuousOn) ?_ (N2_5.gap_integrable (hV.2.1 t ht)) ?_
  · intro s hs
    have h0 : 0 < s.toNNReal := Real.toNNReal_pos.2 hs.1
    have h1 : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    exact sub_pos.2 (hpos _ h0 h1)
  · intro s hs
    have h := hV.2.2 s.toNNReal (hlt s hs)
    rw [Real.coe_toNNReal _ hs.1] at h
    show V s.toNNReal - W s.toNNReal =
      -W s.toNNReal + ∫ r in (0 : ℝ)..s, 2 / (V r.toNNReal - W r.toNNReal)
    rw [h]
    ring

/-- Group-end sums from sums over positions. -/
theorem groupEnd_of_le {c : ℝ} {n : ℕ} {ρ x : Fin n → ℝ} (hmono : Monotone x)
    (h : ∀ j, c ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≤ x j), ρ i) :
    InteractingSLE.Sec4.HasGroupEndSums c ρ x := by
  intro j hj
  have hset : Finset.univ.filter (fun i => x i ≤ x j) = Finset.univ.filter (fun i => i ≤ j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hi => ?_, fun hij => hmono hij⟩
    by_contra hij
    exact absurd hi (not_le.2 (hj i (not_le.1 hij)))
  rw [← hset]
  exact h j

/-- The right cumulative as a sum over positions. -/
theorem sum_le_eq_cum {w : Word} (hw : w.ordered) (r : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ r), w.ρR i = w.cum .right r := by
  rw [Finset.sum_filter]
  show _ = ∑ i : Fin w.right.length, if |w.xR i| ≤ r then w.ρR i else 0
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  rw [abs_of_nonneg (hw.2.2.2 i)]

/-- **Missing input (Leo's right noncollision before the lifetime).** The first right mark of an
evolution with right group-end sums at least `κ/2 - 2` is strictly right of the driver at every
positive time before the lifetime. This is `IsIntegratedSLEEvolution.ae_w_lt_vR` without the
hypothesis `∀ᵐ ω, ζ ω = ⊤`. -/
def LocalNoncollision : Prop :=
  ∀ (k : ℝ), 0 < k → ∀ {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ), InteractingSLE.IsOrderedForceWord xL xR →
    InteractingSLE.Sec4.HasGroupEndSums (k / 2 - 2) ρR xR → ∀ (hnR : 0 < nR) {Ω : Type}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞), InteractingSLE.IsIntegratedSLEEvolution k xL xR ρL ρR P 𝓕 W VL VR B ζ →
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ζ ω → W t ω < VR ⟨0, hnR⟩ t ω

/-- No swallowing on an evolution whose first right mark is a seed at `0`. -/
theorem ae_hall_core (hLN : LocalNoncollision) {k : ℝ} (hk : 0 < k) {nL nR : ℕ}
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hord : InteractingSLE.IsOrderedForceWord xL xR)
    (hG : InteractingSLE.Sec4.HasGroupEndSums (k / 2 - 2) ρR xR) (hnR : 0 < nR)
    (h0 : xR ⟨0, hnR⟩ = 0) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution k xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∀ y : ℝ, 0 < y →
      ∃ u : ℝ → ℝ, FwdSol (fun s : ℝ => W s.toNNReal ω) y t u := by
  filter_upwards [hLN k hk xL xR ρL ρR hord hG hnR P 𝓕 W VL VR B ζ hE, hE.2.2.2.2, hWc]
    with ω hnc hp hc t ht y hy
  exact hall_of_seed hc hp.1 (passiveSeed_of_path hp ⟨0, hnR⟩ h0) ht
    (fun s hs hst => hnc s hs (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) ht)) y hy

/-- **No swallowing on a run** (the hypothesis `hall` of `N9_2Open.Uo_spec` almost surely),
from `LocalNoncollision`, when every right cumulative is at least `κ/2 - 2`. -/
theorem ae_hall (hLN : LocalNoncollision) {k : ℝ} (hk : ordinary k) {w : Word}
    (hw : w.ordered) (hr : ∀ z, 0 ≤ z → avoid k ≤ w.cum .right z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage} (hR : Runs k w P X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → ∀ y : ℝ, 0 < y →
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
    have hG : InteractingSLE.Sec4.HasGroupEndSums (k / 2 - 2) w.ρR w.xR :=
      groupEnd_of_le hw.2.2.1 fun j => hsum _ (hw.2.2.2 j)
    filter_upwards [ae_hall_core hLN hk.1 hw hG hnR hx0 hE (hdrv.mono fun ω h => h.2.1)]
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
    have hGE : InteractingSLE.Sec4.HasGroupEndSums (k / 2 - 2)
        (Fin.cons (0 : ℝ) w.ρR : Fin (w.right.length + 1) → ℝ)
        (Fin.cons (0 : ℝ) w.xR : Fin (w.right.length + 1) → ℝ) :=
      groupEnd_of_le hord'.2.2.1 fun j => by
        rw [N2_5.sum_cons_zero w.right.length w.xR w.ρR
          (fun r => r ≤ (Fin.cons (0 : ℝ) w.xR : Fin (w.right.length + 1) → ℝ) j)]
        exact hsum _ (hord'.2.2.2 j)
    have hc : ∀ᵐ y ∂OnGood.onG P G, Continuous fun t => (X y.1).W t :=
      (OnGood.ae_onG_iff hG hPG (p := fun ω => Continuous fun t => (X ω).W t)).2
        (hdrv.mono fun ω h => h.2.1)
    have h := ae_hall_core hLN hk.1 hord' hGE (Nat.succ_pos _) (by rfl) hE2 hc
    exact (OnGood.ae_onG_iff hG hPG (p := fun ω => ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life →
      ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol (X ω).toDrive.realDriver y t u)).1 h

/-- **The passive equation of the opening image on almost every path** (IG.tex 3578-3587, the
`U` of the printed proof before the marks), from `LocalNoncollision`. -/
theorem ae_Uo_spec (hLN : LocalNoncollision) {k : ℝ} (hk : ordinary k) {w : Word}
    (hw : w.ordered) (hr : ∀ z, 0 ≤ z → avoid k ≤ w.cum .right z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage} (hR : Runs k w P X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → ∀ s ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun r => 2 / N9_2Open.Uo (X ω).toDrive.realDriver t r) volume 0 s ∧
      (∀ᵐ r ∂volume.restrict (Ioc 0 s), 0 < N9_2Open.Uo (X ω).toDrive.realDriver t r) ∧
      N9_2Open.Uo (X ω).toDrive.realDriver t s = -(X ω).toDrive.realDriver s +
        ∫ r in (0 : ℝ)..s, 2 / N9_2Open.Uo (X ω).toDrive.realDriver t r := by
  filter_upwards [ae_hall hLN hk hw hr hR, N9_2Flow.ae_driver hR] with ω h hd t ht s hs
  have hW0 : (X ω).toDrive.realDriver 0 = 0 := by
    show (X ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hd.2.2]
  exact N9_2Open.Uo_spec (hd.2.1.comp continuous_real_toNNReal) hW0 (h t ht) hs

end IGBlueprint.Lib.N9_2Seed
