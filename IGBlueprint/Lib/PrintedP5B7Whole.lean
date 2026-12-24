import IGBlueprint.Lib.PrintedP5B7c
import IGBlueprint.Lib.PrintedP5P8dCommon

/-!
# IG IV, Theorem 1.7, part B, step B7: a line made whole by a limit in its size

One statement for any line. At the `n`-th stop the walls are the closed sets `K i n x` (the line stopped, and
whatever else is held), and given `G n` the variable `Y` is normal with variance the Green covariance off the walls.
Then given all the `G n` together it is normal with variance the Green covariance off the closure of all the walls.

Nothing here knows what a line is: `nor_whole` and `nor_line` use it for lines off `0`, and the same statement serves
the line from `0`. The mean is not named; it is the one in `NorZ`, read from `⨆ n, G n` and determined up to `2π`.
The user of the statement still has to show that `⨆ n, G n` and the record of the whole line agree up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- **The law off a line made whole.** -/
theorem norZ_walls_limit {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Window} (hD : Greenian D ∨ D = ⊤) {ι : Type} [Finite ι] [Nonempty ι]
    (K : ι → ℕ → Ω → Set ℂ) (G : ℕ → MeasurableSpace Ω) (hG : Monotone G) (hle : ∀ n, G n ≤ mΩ)
    (E : Set Ω) (hE : MeasurableSet E) (Y : Ω → ℝ) (hY : AEMeasurable Y P) (φ : Test D)
    (hK : ∀ᵐ x ∂P, x ∈ E → (∀ i n, IsClosed (K i n x) ∧ IsConnected (K i n x)) ∧
      (∀ i, (K i 0 x).Nontrivial) ∧ ∀ i, Monotone fun n => K i n x)
    (h : ∀ n, NorZ P (G n) E Y (fun x => greenCov (points D \ ⋃ i, K i n x) φ φ)) :
    NorZ P (⨆ n, G n) E Y (fun x => greenCov (points D \ closure (⋃ i, ⋃ n, K i n x)) φ φ) := by
  refine limNorZ P G E Y _ (fun n x => greenCov (points D \ ⋃ i, K i n x) φ φ) hG hle hE hY h ?_
  filter_upwards [hK] with x hx hxE
  obtain ⟨h1, h2, h3⟩ := hx hxE
  exact IGBlueprint.PrintedIV.greenCov_walls_tendsto D hD (fun i n => K i n x) (fun i n => (h1 i n).1)
    (fun i n => (h1 i n).2) h2 h3 φ

/-- **The variance is read from the limit record**, when each stopped variance is read from its own stage. -/
theorem greenCov_walls_limit_measurable {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    {D : Window} (hD : Greenian D ∨ D = ⊤) {ι : Type} [Finite ι] [Nonempty ι]
    (K : ι → ℕ → Ω → Set ℂ) (G : ℕ → MeasurableSpace Ω) (φ : Test D)
    (hK : ∀ᵐ x ∂P, (∀ i n, IsClosed (K i n x) ∧ IsConnected (K i n x)) ∧
      (∀ i, (K i 0 x).Nontrivial) ∧ ∀ i, Monotone fun n => K i n x)
    (h : ∀ n, AEStronglyMeasurable[G n] (fun x => greenCov (points D \ ⋃ i, K i n x) φ φ) P) :
    AEStronglyMeasurable[⨆ n, G n]
      (fun x => greenCov (points D \ closure (⋃ i, ⋃ n, K i n x)) φ φ) P := by
  choose g hg he using h
  have hm : Measurable[⨆ n, G n] fun x => liminf (fun n => g n x) atTop := by
    let := ⨆ n, G n
    exact .liminf fun n => ((hg n).mono (le_iSup G n)).measurable
  refine ⟨_, hm.stronglyMeasurable, ?_⟩
  filter_upwards [hK, ae_all_iff.2 he] with x hx hex
  obtain ⟨h1, h2, h3⟩ := hx
  have ht := IGBlueprint.PrintedIV.greenCov_walls_tendsto D hD (fun i n => K i n x) (fun i n => (h1 i n).1)
    (fun i n => (h1 i n).2) h2 h3 φ
  exact (ht.congr hex).liminf_eq.symm

end IGBlueprint.PrintedP5
