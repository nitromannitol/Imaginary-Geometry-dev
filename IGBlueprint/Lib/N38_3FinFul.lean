import IGBlueprint.Lib.N38_3FinGrm
import IGBlueprint.Lib.N38_1FinAsm

/-!
# Node 38.3: all points are hit for `8 ≤ κ`

The chord of weight zero fills the closed half-plane (19.2), so it visits every real point; a visit of a point between `x` and
`y` gives a time at which `x` is swallowed and `y` is not.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu

theorem filling_zero {κ : ℝ} (hκ : 8 ≤ κ) : (⟨[], [(0, 0)]⟩ : Word).filling κ := by
  refine ⟨legal_right (by norm_num), fun s r _ => ?_⟩
  have h : (⟨[], [(0, 0)]⟩ : Word).cum s r = 0 := by
    cases s
    · exact Finset.sum_eq_zero fun i _ => i.elim0
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ((⟨[], [(0, 0)]⟩ : Word).atSide .right).get i = (0, 0) := by
        have := List.get_mem ((⟨[], [(0, 0)]⟩ : Word).atSide .right) i
        exact List.mem_singleton.1 this
      rw [hi]; simp
  rw [h]; unfold crit; linarith

/-- An almost sure property of a chord holds for its realisation on the path space. -/
theorem ae_path_of_chordal {κ ρ : ℝ} {μ : Measure CPath} {Y : CPath → Stage} (hY : Measurable Y)
    (hlaw : stageLaw κ ⟨[], [(0, ρ)]⟩ = μ.map Y) (hgood : ∀ᵐ f ∂μ, Y f ∈ StrongMarkov.GoodSt) {p : Curve → Prop}
    (h : ∀ᵐ c ∂chordal κ ⟨[], [(0, ρ)]⟩, p c) : ∀ᵐ f ∂μ, p (Y f).path := by
  have hlawc : chordal κ ⟨[], [(0, ρ)]⟩ = μ.map fun f => Curve.ofRaw (PathMeasurable.raw (Y f)) := by
    show (stageLaw κ ⟨[], [(0, ρ)]⟩).map Stage.path = _
    rw [hlaw]
    have h1 : ∀ᵐ x ∂μ.map Y, x ∈ PathMeasurable.good := by
      rw [ae_map_iff (p := fun x : Stage => x ∈ PathMeasurable.good) hY.aemeasurable PathMeasurable.measurableSet_good]
      exact hgood.mono fun f h => PathMeasurable.good_of_generated h.1
    rw [Measure.map_congr (h1.mono fun x hx => PathMeasurable.path_eq_raw hx),
      Measure.map_map PathMeasurable.measurable_path' hY]
    rfl
  rw [hlawc] at h
  filter_upwards [ae_of_ae_map (PathMeasurable.measurable_path'.comp hY).aemeasurable h, hgood] with f h1 h2
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h2.1)]
  exact h1

/-- **All points are hit.** -/
theorem fullStep : FullStep := by
  intro κ hκ ν hν
  have hκ0 : 0 < κ := by linarith
  obtain ⟨Y, hY, hlaw, hae⟩ := exists_stage (ρ := 0) hκ0 (by norm_num) hν
  filter_upwards [hae, ae_path_of_chordal hY hlaw (hae.mono fun _ h => h.1)
    (N38_1Fin.ae_fill hκ (filling_zero hκ))] with f h1 h2 x hx
  have hx' : (0 : ℝ) < x := hx
  refine ⟨hx', fun y hy => ?_⟩
  obtain ⟨c, hxc, hcy⟩ := exists_between hy
  have hc : c ∈ (Y f).path.realTrace := by
    show realPt c ∈ (Y f).path.trace
    rw [h2]; exact (N4_5B.realPt_mem_frontier c).1
  have h := swallow_of_hit h1.1.1 h1.1.2.1 h1.1.2.2.1.1 h1.1.2.2.2 hc hx' hxc hcy
  rwa [h1.2] at h

end IGBlueprint.Lib.N38_3Fin
