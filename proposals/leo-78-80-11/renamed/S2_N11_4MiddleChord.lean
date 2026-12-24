import IGBlueprint.Lib.S2_N11_4MiddleAlt
import IGBlueprint.Lib.S2_N11_4AltWord
import IGBlueprint.Lib.N27_4FinEarly

/-!
# Node 11.4: the alternative chord of the middle comparison

The chart is the one of `exists_midChart`, moved back to the physical picture. The weights are those
of the reference: `ρ` on the two flanks and nothing on the completion and the recorded crossing. The
word is read off the boundary of the chart, so the chord is a Borel function of the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4

local instance : BorelSpace Sph := ⟨rfl⟩

variable (J₁ : Junction) (κ : Shape) (ρ : Side → Sph → ℝ) (N : ℕ) (Φ : MidRec → SphereMap)

/-- The chart of the alternative chord in the physical picture. -/
def midF (z : MidRec) : SphereMap := fun p => dilation (Real.exp (-midS J₁ κ z)) (Φ z p)

/-- The weight carried by the point at distance `r` from the tip along the side `s`. -/
def midG (z : MidRec) (s : Side) (r : ℝ) : ℝ :=
  open Classical in
  if midF J₁ κ Φ z (realPt (s.sign * r)) ∈ ⋃ t, (z.2.1 t).trace
  then ρ s (midF J₁ κ Φ z (realPt (s.sign * r))) else 0

/-- The alternative chord of the middle comparison. -/
def midAlt (z : MidRec) : ChordData :=
  ⟨Lib.N11_4W.stepWord N fun s => Lib.N11_4W.fromRight (midG J₁ κ ρ Φ z s), midF J₁ κ Φ z⟩

variable {J₁ κ ρ N Φ}

theorem measurable_dil {α : Type} [MeasurableSpace α] {a : α → ℝ} {f : α → Sph}
    (ha : Measurable a) (hf : Measurable f) :
    Measurable fun x => dilation (Real.exp (a x)) (f x) := by
  have h : Measurable fun x => (a x, f x) := ha.prodMk hf
  exact continuous_dilation_exp.measurable.comp h

theorem measurable_midF (hΦ : Measurable fun x : MidRec × Sph => Φ x.1 x.2) :
    Measurable fun x : MidRec × Sph => midF J₁ κ Φ x.1 x.2 := by
  have h1 : Measurable fun x : MidRec × Sph => -midS J₁ κ x.1 :=
    ((measurable_midS J₁ κ).comp measurable_fst).neg
  exact measurable_dil h1 hΦ

attribute [local irreducible] midF

theorem measurable_midG (hρ : ∀ s, Measurable (ρ s))
    (hΦ : Measurable fun x : MidRec × Sph => Φ x.1 x.2) (s : Side) :
    Measurable fun x : MidRec × ℝ => midG J₁ κ ρ Φ x.1 s x.2 := by
  classical
  have hr : Measurable fun r : ℝ => realPt (s.sign * r) :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))).measurable
  have hp : Measurable fun x : MidRec × ℝ => midF J₁ κ Φ x.1 (realPt (s.sign * x.2)) := by
    have h : Measurable fun x : MidRec × ℝ => (x.1, realPt (s.sign * x.2)) :=
      measurable_fst.prodMk (hr.comp measurable_snd)
    exact (measurable_midF (J₁ := J₁) (κ := κ) hΦ).comp h
  have : Countable Side :=
    Function.Surjective.countable
      (f := fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have hm : MeasurableSet {x : MidRec × ℝ |
      midF J₁ κ Φ x.1 (realPt (s.sign * x.2)) ∈ ⋃ t, (x.1.2.1 t).trace} := by
    have e : {x : MidRec × ℝ |
          midF J₁ κ Φ x.1 (realPt (s.sign * x.2)) ∈ ⋃ t, (x.1.2.1 t).trace} =
        ⋃ t, (fun x : MidRec × ℝ => (midF J₁ κ Φ x.1 (realPt (s.sign * x.2)), x.1.2.1 t)) ⁻¹'
          {q : Sph × Curve | q.1 ∈ q.2.trace} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [e]
    refine MeasurableSet.iUnion fun t => Lib.N27_4Fin.measurableSet_mem_trace.preimage
      (hp.prodMk ?_)
    exact (measurable_pi_apply t).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  exact Measurable.ite hm ((hρ s).comp hp) measurable_const

attribute [local irreducible] midG

theorem measurable_midAlt (hρ : ∀ s, Measurable (ρ s))
    (hΦ : Measurable fun x : MidRec × Sph => Φ x.1 x.2) : Measurable (midAlt J₁ κ ρ N Φ) := by
  have hw : Measurable fun z =>
      Lib.N11_4W.stepWord N fun s => Lib.N11_4W.fromRight (midG J₁ κ ρ Φ z s) :=
    Lib.N11_4W.measurable_stepWord N _ fun s =>
      Lib.N11_4W.measurable_fromRight (fun z => midG J₁ κ ρ Φ z s) (measurable_midG (J₁ := J₁) (κ := κ) (ρ := ρ) hρ hΦ s)
  have hf : Measurable (midF J₁ κ Φ) := measurable_pi_iff.2 fun p =>
    (measurable_midF (J₁ := J₁) (κ := κ) hΦ).comp (measurable_id.prodMk measurable_const)
  exact measurable_comap_iff.2 (hw.prodMk hf)

/-- The weights of the alternative chord are those of any word with at most `N` marks on a side which
adds up to the weight of the boundary outside finitely many points. -/
theorem midAlt_cum (z : MidRec) (w : Word) (hN : ∀ s, (w.atSide s).length ≤ N) (F : Finset ℝ)
    (h : ∀ s r, 0 ≤ r → r ∉ F → midG J₁ κ ρ Φ z s r = w.cum s r) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (midAlt J₁ κ ρ N Φ z).w.cum s r = w.cum s r :=
  Lib.N11_4W.cum_stepWord N _ w hN
    (fun s _ hx => Lib.N11_4W.fromRight_eq w s F (h s) hx) s hr

end Lib.N11_4F
end IGBlueprint
