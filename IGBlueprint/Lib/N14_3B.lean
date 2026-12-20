import IGBlueprint.Lib.N14_3
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 14.3: the right marginals from the driver laws

IG.tex 6933-6937. The right marginals of the two bichords are the chordal laws of
`W x = ⟨[(0, 2)], [(0, 0), (x, 1)]⟩`, `x = 1, 2`, at `κ = 2`. If the driver of the stage is a
measurable function `Φ` of the path (`ReadsDriver`), equal chordal laws give equal driver laws
(`map_W_eq`). So the inequality of the chordal laws (`marginals_ne_of`) follows from the
inequality of the two driver laws (`DriversDiffer`): before either swallowing the right drifts
`1/(W - g_t(x))` differ, while the left drift is the same driver functional.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace IGBlueprint.Lib.N14_3

open IGBlueprint IGBlueprint.Lib

theorem more_one_eq (x : ℝ) :
    (Word.one .right x 1).more 2 0 = ⟨[((0 : ℝ), (2 : ℝ))], [((0 : ℝ), (0 : ℝ)), (x, 1)]⟩ := rfl

theorem ordered_more_one {x : ℝ} (hx : 0 ≤ x) : ((Word.one .right x 1).more 2 0).ordered := by
  rw [more_one_eq]
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i; fin_cases j; exact le_rfl
  · fin_cases i; simp [Word.xL]
  · fin_cases i <;> fin_cases j <;> simp_all [Word.xR]
  · fin_cases i <;> simp [Word.xR, hx]

/-- **The driver is read off the path** by one measurable map, for both words. -/
def ReadsDriver : Prop :=
  ∃ Φ : Curve → (ℝ≥0 → ℝ), Measurable Φ ∧ ∀ x : ℝ, 0 < x →
    ∀ᵐ a ∂stageLaw 2 ((Word.one .right x 1).more 2 0), Φ a.path = a.W

/-- **The two driver laws differ.** -/
def DriversDiffer : Prop :=
  (stageLaw 2 ((Word.one .right 1 1).more 2 0)).map (fun a : Stage => a.W) ≠
    (stageLaw 2 ((Word.one .right 2 1).more 2 0)).map (fun a : Stage => a.W)

/-- The driver law is the image of the chordal law under a reading map. -/
theorem map_W_eq {Φ : Curve → (ℝ≥0 → ℝ)} (hΦ : Measurable Φ) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ᵐ a ∂stageLaw 2 ((Word.one .right x 1).more 2 0), Φ a.path = a.W) :
    (stageLaw 2 ((Word.one .right x 1).more 2 0)).map (fun a : Stage => a.W) =
      (chordal 2 ((Word.one .right x 1).more 2 0)).map Φ := by
  have he : (fun a : Stage => a.W) =ᵐ[stageLaw 2 ((Word.one .right x 1).more 2 0)]
      fun a => Φ a.path := h.mono fun a ha => ha.symm
  rw [Measure.map_congr he]
  show _ = ((stageLaw 2 ((Word.one .right x 1).more 2 0)).map Stage.path).map Φ
  rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
    (PathMeasurable.aemeasurable_path two_pos (ordered_more_one hx))]
  rfl

/-- **The inequality of the right marginals** from the reading of the driver and the inequality
of the driver laws. -/
theorem marginals_ne_of (hA : ReadsDriver) (hB : DriversDiffer) :
    chordal 2 ((Word.one .right 1 1).more 2 0) ≠ chordal 2 ((Word.one .right 2 1).more 2 0) := by
  obtain ⟨Φ, hΦ, hread⟩ := hA
  intro heq
  apply hB
  rw [map_W_eq hΦ zero_le_one (hread 1 one_pos), map_W_eq hΦ zero_le_two (hread 2 two_pos), heq]

/-- **Node 14.3** from 14.1 in the chart `id`, the reading of the driver and the inequality of
the driver laws. -/
theorem n14_3_of_drivers (h : Bichord14) (hA : ReadsDriver) (hB : DriversDiffer) :
    ∃ μ ν, Bichord 2 (.one .right 1 1) μ ∧ Bichord 2 (.one .right 2 1) ν ∧
      μ.map Prod.snd ≠ ν.map Prod.snd :=
  n14_3_of h (marginals_ne_of hA hB)

end IGBlueprint.Lib.N14_3
