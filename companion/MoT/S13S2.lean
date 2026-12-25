import MoT.S13S2K
import MoT.S13S1

/-!
# 13.S2: the law of the inner cut (`S13S2.inner_cut_law`)

A chain of law `ρ`, any two rays. Take a Borel list of the pieces of `V` (right of the first ray) with charts chosen from the first ray, and fill the empty
places by independent chords (`S13S2D`, `S13S2I`). By 13.F the pieces of the second ray are then an i.i.d. sequence of chords, independent of the fields and of
the first rays; so the chain `V` cut by the second ray is a chain cut by independent chords. By 13.R1 its law depends only on the law of the chain of
surfaces `V`, also under each condition on `A` (`S13S2G`). By 13.S1 its two sectors are `B` and `C`. The mirror statement is the same with the side `left`.

The number of pieces may be finite: this is why the list is filled up. 13.C2 is not needed: the sectors are measurable by `S13S2A.law_drop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
open scoped ENNReal Classical

namespace MoT.S13S2

open MoT.Anc MoT.Sk13 MoT.S13F

variable {γ x y z : ℝ}

theorem pos_zero : pos (![x, y, z] : Fin 3 → ℝ) 0 = x := by
  unfold pos
  rw [show Finset.Iic (Fin.castSucc (0 : Fin 2)) = {0} by decide]; simp

theorem pos_one : pos (![x, y, z] : Fin 3 → ℝ) 1 = x + y := by
  unfold pos
  rw [show Finset.Iic (Fin.castSucc (1 : Fin 2)) = {0, 1} by decide]; simp

theorem sum3 : ∑ i, (![x, y, z] : Fin 3 → ℝ) i = x + y + z := by rw [Fin.sum_univ_three]; rfl

/-- The part right of the first ray, with any function `A` of the chain with the first ray. -/
theorem right_law (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r) {ρV : Measure (RawChain HField)} [IsProbabilityMeasure ρV] (hreg : ∀ᵐ r ∂ρV, RegChain γ r) {𝒜 : Type}
    [MeasurableSpace 𝒜] {A : RawChain (Dec hWin 1) → 𝒜} {α : Measure 𝒜} [IsProbabilityMeasure α]
    (hA : HasLawOn (cutAux γ x (y + z) ρ) (fun r => (A r, sector γ 1 r)) (α.prod (ρV.map (plainBeads γ)))) :
    HasLawOn (fan3 γ x y z ρ) (fun r => (A (keep 0 r), sector γ 1 (keep 0 r), sector γ 1 r, sector γ 2 r))
      (α.prod ((cutAux γ y z ρV).map (withSides γ))) := by
  have hl : ∀ᵐ r ∂ρ, S13C0.Labelled r := hρ.mono fun _ h => h.labels
  refine side_law (s := .right) (w := ![x, y, z]) (j := 0) (j' := 1) (i₀ := 1) (i₁ := 2) hγ (pos3 hx hy hz) ?_ hy hz ?_ ?_ hl ?_ hreg ?_
  · show pos _ 0 < pos _ 1
    rw [pos_zero, pos_one]; linarith
  · show pos _ 1 - pos _ 0 = y
    rw [pos_zero, pos_one]; ring
  · show ∑ i, _ - pos _ 0 = y + z
    rw [pos_zero, sum3]; ring
  · exact (MoT.S13S1.sectors_of_sector hγ hx hy hz hl).mono fun r h d hd => (h d hd).1
  · rw [pos_zero, sum3, show x + y + z - x = y + z by ring]; exact hA

/-- The part left of the second ray. -/
theorem left_law (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r) {ρU : Measure (RawChain HField)} [IsProbabilityMeasure ρU] (hreg : ∀ᵐ r ∂ρU, RegChain γ r) {𝒜 : Type}
    [MeasurableSpace 𝒜] {A : RawChain (Dec hWin 1) → 𝒜} {α : Measure 𝒜} [IsProbabilityMeasure α]
    (hA : HasLawOn (cutAux γ (x + y) z ρ) (fun r => (A r, sector γ 0 r)) (α.prod (ρU.map (plainBeads γ)))) :
    HasLawOn (fan3 γ x y z ρ) (fun r => (A (keep 1 r), sector γ 0 (keep 1 r), sector γ 0 r, sector γ 1 r))
      (α.prod ((cutAux γ x y ρU).map (withSides γ))) := by
  have hl : ∀ᵐ r ∂ρ, S13C0.Labelled r := hρ.mono fun _ h => h.labels
  refine side_law (s := .left) (w := ![x, y, z]) (j := 1) (j' := 0) (i₀ := 0) (i₁ := 1) hγ (pos3 hx hy hz) ?_ hx hy ?_ ?_ hl ?_ hreg ?_
  · show pos _ 0 < pos _ 1
    rw [pos_zero, pos_one]; linarith
  · exact pos_zero
  · exact pos_one
  · exact (MoT.S13S1.sectors_of_sector hγ hx hy hz hl).mono fun r h d hd => (h d hd).2
  · rw [pos_one, sum3, show x + y + z - (x + y) = z by ring]; exact hA

/-- A law with a constant in front. -/
theorem law_unit {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {F : Ω → X} {μ : Measure X} [SFinite μ] (h : HasLawOn P F μ) :
    HasLawOn P (fun ω => ((), F ω)) ((Measure.dirac ()).prod μ) := by
  rw [Measure.dirac_prod]
  exact law_comp h measurable_prodMk_left

theorem law_swap {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X × Y} {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] (h : HasLawOn P F (μ.prod ν)) : HasLawOn P (fun ω => ((F ω).2, (F ω).1)) (ν.prod μ) := by
  rw [← Measure.prod_swap]
  exact law_comp h measurable_swap

theorem prob_cut (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (cutAux γ a b ρ) := by
  have h := prob_adj hγ (T := a + b) (x := a) ⟨ha, by linarith⟩
  rw [add_sub_cancel_left] at h
  have := prob_oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))
  exact prob_decorate _ _

open scoped Topology NNReal Real in
/-- **13.S2, the law of the inner cut** (`17-splits.tex` 17 to 65, 84 to 90, 132 to 150). -/
theorem inner_cut_law : ∀ {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r),
    (∀ (ρV : Measure (RawChain HField)) [IsProbabilityMeasure ρV], (∀ᵐ r ∂ρV, RegChain γ r) →
      (HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (ρV.map (plainBeads γ)) →
        HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 1 (keep 0 r), sector γ 1 r, sector γ 2 r)) ((cutAux γ y z ρV).map (withSides γ))) ∧
      ∀ (α : Measure (Chain (Bead γ))) [IsProbabilityMeasure α],
        HasLawOn (cutAux γ x (y + z) ρ) (sides γ) (α.prod (ρV.map (plainBeads γ))) →
        HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 0 r, sector γ 1 (keep 0 r), sector γ 1 r, sector γ 2 r))
          (α.prod ((cutAux γ y z ρV).map (withSides γ)))) ∧
    ∀ (ρU : Measure (RawChain HField)) [IsProbabilityMeasure ρU], (∀ᵐ r ∂ρU, RegChain γ r) →
      (HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (ρU.map (plainBeads γ)) →
        HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 0 (keep 1 r), sector γ 0 r, sector γ 1 r)) ((cutAux γ x y ρU).map (withSides γ))) ∧
      ∀ (β : Measure (Chain (Bead γ))) [IsProbabilityMeasure β],
        HasLawOn (cutAux γ (x + y) z ρ) (sides γ) ((ρU.map (plainBeads γ)).prod β) →
        HasLawOn (fan3 γ x y z ρ) (fun r => ((sector γ 0 (keep 1 r), sector γ 0 r, sector γ 1 r), sector γ 2 r))
          (((cutAux γ x y ρU).map (withSides γ)).prod β) := by
  intro γ x y z hγ hx hy hz ρ _ hρ
  have hV := fun (ρ : Measure (RawChain HField)) (_ : IsProbabilityMeasure ρ) => prob_cut hγ hy hz ρ
  have hU := fun (ρ : Measure (RawChain HField)) (_ : IsProbabilityMeasure ρ) => prob_cut hγ hx hy ρ
  refine ⟨fun ρV _ hreg => ⟨fun h => ?_, fun α _ h => ?_⟩, fun ρU _ hreg => ⟨fun h => ?_, fun β _ h => ?_⟩⟩
  · have := hV ρV inferInstance
    exact law_snd (right_law hγ hx hy hz hρ hreg (law_unit h))
  · have := hV ρV inferInstance
    have h1 := right_law hγ hx hy hz hρ hreg (A := sector γ 0) h
    simpa only [sector_keep0] using h1
  · have := hU ρU inferInstance
    exact law_snd (left_law hγ hx hy hz hρ hreg (law_unit h))
  · have := hU ρU inferInstance
    have h1 := law_swap (left_law hγ hx hy hz hρ hreg (A := sector γ 1) (law_swap h))
    simpa only [sector_keep1] using h1

end MoT.S13S2
