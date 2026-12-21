import IGBlueprint.Lib.N27_5SelectedFrontier
import IGBlueprint.Lib.N27_5CommonAccess

/-! Distinct physical rational launches have distinct access points
in the actual extended common disk chart. The argument needs no
injectivity of the boundary extension. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5DistinctAccess
open N27_5SelectedGeometry N27_5SelectedFrontier

/-- The two launch locations are distinct because each belongs to its
own full stopped history and avoids the opposite full past. -/
theorem launch_ne {a b : Passage} {A : ℕ→Passage} {J L : Set ℕ}
    {k r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a b A k r R s t v V c ρ J L) :
    (A g.i).pos g.cutA.q≠(A g.j).pos g.cutB.q := by
  have hOld : (A g.i).pos g.cutA.q∈(A g.i).earlier g.cutA.q :=
    subset_closure (mem_image_of_mem _ ⟨g.cutA.fresh.2.1 ⟨le_rfl,g.cutA.fresh.1.le⟩,le_rfl⟩)
  intro h
  exact (launch_frontiers g).2.2.2 (h ▸ hOld)

/-- Every limiting disk access reads the true physical limit through
the continuous extension of this same normalized map. -/
theorem extension_reads_access {X : Type} {l : Filter X} [NeBot l]
    {F : ℂ→ℂ} {G : ℂ→Sph} (hG : ContinuousOn G (closedBall (0:ℂ) 1))
    (hEq : EqOn G (pt∘F) (ball (0:ℂ) 1))
    {d : X→ℂ} {ξ y : ℂ} (hξ : ‖ξ‖=1)
    (hD : ∀ᶠ x in l,d x∈ball (0:ℂ) 1) (hT : Tendsto d l (𝓝 ξ))
    (hY : Tendsto (F∘d) l (𝓝 y)) : G ξ=pt y := by
  have hξB : ξ∈closedBall (0:ℂ) 1 := by rw [mem_closedBall_zero_iff,hξ]
  have hWithin : Tendsto d l (𝓝[closedBall (0:ℂ) 1] ξ) :=
    tendsto_nhdsWithin_iff.2 ⟨hT,hD.mono fun _ hx=>ball_subset_closedBall hx⟩
  have h₁ := (hG ξ hξB).tendsto.comp hWithin
  have h₂ : Tendsto (G∘d) l (𝓝 (pt y)) := by
    refine (OnePoint.continuous_coe.continuousAt.tendsto.comp hY).congr' ?_
    filter_upwards [hD] with w hw
    exact (hEq hw).symm
  exact tendsto_nhds_unique h₁ h₂

/-- Even when the extended map identifies other boundary accesses,
the two distinct actual launch locations require different disk
accesses for the common normalized gate. -/
theorem accesses_ne {X Y : Type} {l : Filter X} {l' : Filter Y} [NeBot l] [NeBot l']
    {F : ℂ→ℂ} {G : ℂ→Sph} (hG : ContinuousOn G (closedBall (0:ℂ) 1))
    (hEq : EqOn G (pt∘F) (ball (0:ℂ) 1))
    {d : X→ℂ} {e : Y→ℂ} {ξ η y z : ℂ} (hξ : ‖ξ‖=1) (hη : ‖η‖=1)
    (hD : ∀ᶠ x in l,d x∈ball (0:ℂ) 1) (hE : ∀ᶠ x in l',e x∈ball (0:ℂ) 1)
    (hT : Tendsto d l (𝓝 ξ)) (hT' : Tendsto e l' (𝓝 η))
    (hY : Tendsto (F∘d) l (𝓝 y)) (hZ : Tendsto (F∘e) l' (𝓝 z)) (hNe : y≠z) : ξ≠η := by
  have hy := extension_reads_access hG hEq hξ hD hT hY
  have hz := extension_reads_access hG hEq hη hE hT' hZ
  intro h
  rw [h,hz] at hy
  exact hNe (OnePoint.coe_injective hy.symm)

end IGBlueprint.Lib.N27_5DistinctAccess

#print axioms IGBlueprint.Lib.N27_5DistinctAccess.launch_ne
#print axioms IGBlueprint.Lib.N27_5DistinctAccess.extension_reads_access
#print axioms IGBlueprint.Lib.N27_5DistinctAccess.accesses_ne
