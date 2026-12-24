section File_w2_Cylinder
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-! ### w2: `harmonicCylinder` exists, is unique, and has its left data as a two dimensional limit -/

theorem edgeAngle_props {I : AnnularCut} (hI : I.marked) :
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.fill := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact h
  have h0' : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [ho.2.2.1]
    exact fun h => h.2 h0
  have h := ((stripDisk_edge hm hI.2.2.2.2.1 hc (show I.region ⊆ I.outer.region from sdiff_subset)
    h0' (pole_not_mem_region ho.1 _) hI.2.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.2.2 _ rfl).2
    I.edgeAngle rfl)
  exact ⟨h.1, h.2.1⟩

/-- `harmonicCylinder` is `IsCylinder`. -/
theorem harmonicCylinder_iff (p : PairParameters) (I : AnnularCut) (u : ℂ → ℝ) :
    harmonicCylinder p I u ↔ IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2)
      (-lam p.q) (lam p.q - p.r) I.rightBank u := by
  have hd (z : ℂ) : deck 1 z = z + (2 * π : ℝ) * Complex.I := by
    simp [deck, fullTurn]
  unfold harmonicCylinder IsCylinder Harmonic
  simp only [hd]
  rfl

theorem exists_harmonicCylinder (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ u, harmonicCylinder p I u := by
  obtain ⟨hc, hm⟩ := edgeAngle_props hI
  obtain ⟨u, hu⟩ := exists_isCylinder hI.2.2.2.1 p.r I.driver I.force (-π * chi p.q / 2)
    (-lam p.q) (lam p.q - p.r) I.outer.jumps hc hm.injective
  exact ⟨u, (harmonicCylinder_iff p I u).2 hu⟩

theorem regularMean_spec (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    harmonicCylinder p I (I.regularMean p) :=
  Classical.epsilon_spec (exists_harmonicCylinder p hI)

theorem harmonicCylinder_unique (p : PairParameters) {I : AnnularCut} (hI : I.marked)
    {u : ℂ → ℝ} (hu : harmonicCylinder p I u) : EqOn u (I.regularMean p) I.openStrip :=
  isCylinder_unique hI.2.2.2.1 ((harmonicCylinder_iff p I u).1 hu)
    ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI))

theorem regularMean_bounded (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C :=
  (regularMean_spec p hI).2.2.1

theorem regularMean_bank (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver + fullTurn * j ∧ y ≠ I.force + fullTurn * j) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ) * Complex.I))
        (𝓝 (leftHeight p I y + γ p * y)) := fun _ hy =>
  tendsto_cylinder_left hI.2.2.2.1 ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI)) hy

end AnnularCut
end IGBlueprint
end
end File_w2_Cylinder

