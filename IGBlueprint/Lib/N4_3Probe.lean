/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
Passive insertion uses the ordered extension from G12Low.
-/
import IGBlueprint.Lib.N4_3Excursion

/-!
# Detect the last excursion with a countable family of passive marks

An inner point at distance smaller than the minimum target gap up to
the start of the excursion stays strictly to the right of the driver.
The comparison is on the original probability space.
-/
set_option autoImplicit false
noncomputable section
open InteractingSLE InteractingSLE.Supp7
namespace IGBlueprint.Lib.N4_3
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical
variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {κ : ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞}

theorem ordered_probe (hord : IsOrderedForceWord xL xR) {y : ℝ} (hy : 0 < y)
    {k : Fin nR} (hk : xR k < y) (hky : ∀ j, xR j < y → j ≤ k) :
    IsOrderedForceWord xL (Fin.insertNth (α := fun _ => ℝ) k.succ y xR) := by
  set p := k.succ with hpdef
  have hb : ∀ j : Fin nR, j.castSucc < p → xR j ≤ y := fun j hj => by
    rw [hpdef, Fin.castSucc_lt_succ_iff] at hj
    exact (hord.2.2.1 hj).trans hk.le
  have ha : ∀ j : Fin nR, p ≤ j.castSucc → y ≤ xR j := fun j hj => by
    have hkj : k < j := by
      rw [hpdef] at hj
      by_contra hjk; rw [not_lt] at hjk
      exact absurd hj (not_le.2 (Fin.castSucc_lt_succ_iff.2 hjk))
    by_contra hlt; rw [not_le] at hlt
    exact absurd (hky j hlt) (not_le.2 hkj)
  have hmono := G12.monotone_insertNth hord.2.2.1 p hb ha
  have hord' : IsOrderedForceWord xL (Fin.insertNth (α := fun _ => ℝ) p y xR) := by
    refine ⟨hord.1, hord.2.1, hmono, fun i => ?_⟩
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same]; exact hy.le
    · simp only [Fin.insertNth_apply_succAbove]; exact hord.2.2.2 j
  exact hord'

theorem sum_probe (x ρ : Fin nR → ℝ) (p : Fin (nR+1)) (y : ℝ)
    (r : ℝ → Prop) [DecidablePred r] :
    ∑ i ∈ univ.filter (fun i => r (Fin.insertNth (α := fun _ => ℝ) p y x i)),
        Fin.insertNth (α := fun _ => ℝ) p 0 ρ i =
      ∑ i ∈ univ.filter (fun i => r (x i)), ρ i := by
  rw [Finset.sum_filter, Finset.sum_filter, G12.sum_insertNth_of_eq_zero p _ (by simp)]
  simp only [Fin.insertNth_apply_succAbove]

/-- The countable intersection will be taken before choosing the distance
from the target. -/
theorem ae_one_probe [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω))
    {j₀ : Fin nR} {z : ℝ} (hz : 0 < z) (hzy : z < xR j₀) (hex : ∃ j, xR j < z)
    (hS' : ∑ i ∈ univ.filter (fun i => xR i < xR j₀), ρR i < κ / 2 - 2)
    (hS : ∑ i ∈ univ.filter (fun i => xR i ≤ xR j₀), ρR i ≤ κ / 2 - 4) :
    ∀ᵐ ω ∂P, ∀ t p : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 < p → p < t →
      (∀ s : ℝ≥0, p ≤ s → s < t → η ω s ∈ QuantumZipper.H) →
      (∀ s ≤ p, xR j₀ - z < VR j₀ s ω - W s ω) → η ω t ≠ xR j₀ := by
  obtain ⟨j, hj⟩ := hex
  have hne : (univ.filter (fun i => xR i < z)).Nonempty := ⟨j, by simp [hj]⟩
  set k := (univ.filter (fun i => xR i < z)).max' hne
  have hk : xR k < z := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hky : ∀ i, xR i < z → i ≤ k := fun i hi =>
    Finset.le_max' _ i (Finset.mem_filter.2 ⟨mem_univ _, hi⟩)
  have he := G12.isIntegratedSLEEvolution_insertPassive hE hord hz hk hky
  have ho := ordered_probe hord hz hk hky
  have h := ae_no_excursion hκ hκ4 ho he hη (k := k.succ) (j₀ := k.succ.succAbove j₀)
    (by simpa using hz) (by simpa using hzy)
    (by rw [Fin.insertNth_apply_succAbove, sum_probe xR ρR k.succ z (fun v => v < xR j₀)]; exact hS')
    (by rw [Fin.insertNth_apply_succAbove, sum_probe xR ρR k.succ z (fun v => v ≤ xR j₀)]; exact hS)
  simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using h

theorem ae_no_landing_mark [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω))
    {j₀ : Fin nR} (hex : ∃ j, xR j < xR j₀)
    (hS' : ∑ i ∈ univ.filter (fun i => xR i < xR j₀), ρR i < κ / 2 - 2)
    (hS : ∑ i ∈ univ.filter (fun i => xR i ≤ xR j₀), ρR i ≤ κ / 2 - 4) :
    ∀ᵐ ω ∂P, ∀ t p : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 < p → p < t →
      (∀ s : ℝ≥0, p ≤ s → s < t → η ω s ∈ QuantumZipper.H) → η ω t ≠ xR j₀ := by
  obtain ⟨j,hj⟩ := hex
  have hy := (hord.2.2.2 j).trans_lt hj
  have hall : ∀ᵐ ω ∂P, ∀ z : ℚ, xR j < (z : ℝ) → (z : ℝ) < xR j₀ →
      ∀ t p : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 < p → p < t →
      (∀ s : ℝ≥0, p ≤ s → s < t → η ω s ∈ QuantumZipper.H) →
      (∀ s ≤ p, xR j₀ - (z : ℝ) < VR j₀ s ω - W s ω) → η ω t ≠ xR j₀ := by
    rw [ae_all_iff]
    intro z
    by_cases hz : xR j < (z : ℝ) ∧ (z : ℝ) < xR j₀
    · exact (ae_one_probe hκ hκ4 hord hE hη ((hord.2.2.2 j).trans_lt hz.1)
        hz.2 ⟨j,hz.1⟩ hS' hS).mono fun _ h _ _ => h
    · exact ae_of_all _ fun _ h1 h2 => (hz ⟨h1,h2⟩).elim
  have hinj := N2_8Four.aux25_le hκ hκ4 hE
  filter_upwards [hall, hE.2.2.2.2, hη, hinj] with ω ha he hg hi t p ht hp hpt hH heq
  have hf := he.isForcePath
  have hl : ∀ s ≤ p, (s : ℝ≥0∞) < ζ ω := fun s hs =>
    (ENNReal.coe_lt_coe.2 (hs.trans_lt hpt)).trans_le ht
  have hu : ∀ s ≤ p, W s ω < VR j₀ s ω := by
    intro s hs
    refine lt_of_le_of_ne (hf.w_le_vR (hl s hs) j₀) fun h => ?_
    refine G12.trace_ne_of_gap_eq_zero hf hg hy (hl s hs) h.symm ?_ t ht heq
    intro r hr hrx
    exact ((hr.trans hs).trans_lt hpt).ne
      (hi _ hg (hl r (hr.trans hs)).le ht (hrx.trans heq.symm))
  have hc : ContinuousOn (fun s => VR j₀ s ω - W s ω) (Set.Icc 0 p) :=
    ((hf.continuousOn_vR j₀).sub hf.continuousOn_w).mono fun s hs => hl s hs.2
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨p, zero_le, le_rfl⟩ hc
  obtain ⟨z,hz,hzy⟩ := exists_rat_btwn
    (max_lt hj (sub_lt_self (xR j₀) (sub_pos.2 (hu r hr.2))))
  refine ha z (lt_of_le_of_lt (le_max_left _ _) hz) hzy t p ht hp hpt hH ?_ heq
  intro s hs
  have hm : VR j₀ r ω - W r ω ≤ VR j₀ s ω - W s ω := hmin ⟨zero_le,hs⟩
  linarith [(max_lt_iff.1 hz).2]

end IGBlueprint.Lib.N4_3
