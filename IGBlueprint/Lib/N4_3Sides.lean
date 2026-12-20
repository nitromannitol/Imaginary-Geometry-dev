import IGBlueprint.Lib.N4_3Probe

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

/-- Whenever there is a nearer mark, insert the target as a passive
coordinate. This works even if the target is itself already marked. -/
theorem right_constraints [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω))
    {y : ℝ} (hy : 0 < y) (hex : ∃ j, xR j < y) :
    ∀ᵐ ω ∂P, ∀ t p : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 < p → p < t →
      (∀ s : ℝ≥0, p ≤ s → s < t → η ω s ∈ QuantumZipper.H) → η ω t = y →
      (∑ i ∈ univ.filter (fun i => xR i ≤ y), ρR i) ≤ κ / 2 - 4 ∧
      κ / 2 - 2 ≤ ∑ i ∈ univ.filter (fun i => xR i < y), ρR i := by
  obtain ⟨j₁, hj₁⟩ := hex
  have hne : (univ.filter (fun j => xR j < y)).Nonempty := ⟨j₁, Finset.mem_filter.2 ⟨mem_univ _, hj₁⟩⟩
  set k := (univ.filter (fun j => xR j < y)).max' hne with hkdef
  have hk : xR k < y := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hky : ∀ j, xR j < y → j ≤ k := fun j hj => Finset.le_max' _ j (Finset.mem_filter.2 ⟨mem_univ _, hj⟩)
  set p : Fin (nR + 1) := k.succ with hpdef
  have hE' := G12.isIntegratedSLEEvolution_insertPassive hE hord hy hk hky
  have hyp : Fin.insertNth (α := fun _ => ℝ) p y xR p = y := Fin.insertNth_apply_same _ _ _
  have hkp : Fin.insertNth (α := fun _ => ℝ) p y xR (p.succAbove k) = xR k := Fin.insertNth_apply_succAbove _ _ _ _
  have hord' := ordered_probe hord hy hk hky
  have hex' : ∃ i, Fin.insertNth (α := fun _ => ℝ) p y xR i <
      Fin.insertNth (α := fun _ => ℝ) p y xR p :=
    ⟨p.succAbove k, by rw [hkp,hyp]; exact hk⟩
  by_cases hS : (∑ i ∈ univ.filter (fun i => xR i ≤ y), ρR i) ≤ κ / 2 - 4
  · by_cases hm : κ / 2 - 2 ≤ ∑ i ∈ univ.filter (fun i => xR i < y), ρR i
    · exact ae_of_all _ fun _ _ _ _ _ _ _ _ => ⟨hS,hm⟩
    have h := ae_no_landing_mark hκ hκ4 hord' hE' hη hex'
      (by rw [hyp, sum_probe xR ρR p y (fun v => v < y)]; exact not_le.1 hm)
      (by rw [hyp, sum_probe xR ρR p y (fun v => v ≤ y)]; exact hS)
    rw [hyp] at h
    filter_upwards [h] with ω ha t r ht hr hrt hH he
    exact (ha t r ht hr hrt hH he).elim
  · have h := N4_4.ae_right_mark hκ hκ4 hord' hE' hη hex'
      (by rw [hyp, sum_probe xR ρR p y (fun v => v ≤ y)]; exact not_le.1 hS)
    rw [hyp] at h
    filter_upwards [h] with ω ha t r ht hr hrt hH he
    exact (ha t ht he).elim

theorem left_constraints [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω))
    {y : ℝ} (hy : y < 0) (hex : ∃ j, y < xL j) :
    ∀ᵐ ω ∂P, ∀ t p : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 < p → p < t →
      (∀ s : ℝ≥0, p ≤ s → s < t → η ω s ∈ QuantumZipper.H) → η ω t = y →
      (∑ i ∈ univ.filter (fun i => y ≤ xL i), ρL i) ≤ κ / 2 - 4 ∧
      κ / 2 - 2 ≤ ∑ i ∈ univ.filter (fun i => y < xL i), ρL i := by
  have hE' := hE.reflect
  have hη' : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => (-W) t ω) (ζ ω) (fun t => LP.reflectC (η ω t)) := by
    filter_upwards [hη] with ω h
    exact LP.isGeneratingTrace_reflect h
  obtain ⟨j₁, hj₁⟩ := hex
  have hf1 : univ.filter (fun k => (-xL) k < -y) = univ.filter (fun k => y < xL k) :=
    Finset.filter_congr fun k _ => by simp
  have hf2 : univ.filter (fun k => (-xL) k ≤ -y) = univ.filter (fun k => y ≤ xL k) :=
    Finset.filter_congr fun k _ => by simp
  have h := right_constraints (y := -y) hκ hκ4 (G12.isOrderedForceWord_reflect hord)
    hE' hη' (by linarith) ⟨j₁, by simpa using hj₁⟩
  rw [hf1,hf2] at h
  filter_upwards [h] with ω ha t p ht hp hpt hH he
  refine ha t p ht hp hpt (fun s hs hst => ?_) ?_
  · simpa [QuantumZipper.H, LP.reflectC] using hH s hs hst
  · simp [he, LP.reflectC]

end IGBlueprint.Lib.N4_3
