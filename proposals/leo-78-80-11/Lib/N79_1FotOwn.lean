import IGBlueprint.Lib.N79_1FotStb
import IGBlueprint.Lib.N79_1FogGap
import IGBlueprint.Lib.N74_0FinMar
import IGBlueprint.Lib.N31_1FinN7
import IGBlueprint.Lib.N23_1SeedAvoid

/-!
# Node 79.1, second line: the contacts of a plane line with its own past

`Own e s`: in every domain inside the outer domain of `e` at the time `s`, the points to which `e` comes back after `s` are not seen. `ae_own`: this holds for almost every line (23.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1

/-- The points of the past of the time `s` to which `e` comes back are null for every domain inside the outer domain. -/
def Own (e : PlaneRay) (s : ℝ) : Prop :=
  ∀ (g : SphereMap) (V : Region), Extended g disc V → V ⊆ e.domain s → volume {θ : ℝ | g (cpt θ) ∈ pt '' e.trace s ∧ ∃ u, s ≤ u ∧ g (cpt θ) = pt (e.η u)} = 0

theorem ae_own {p : Seed} (hp : p.good) (hq : p.q < 4) (s : ℝ) : ∀ᵐ e ∂p.rayLaw, Own e s := by
  have hP := N24_5.planeLaw_rayLaw hp
  have hn := ae_nonzero_rayLaw hp
  have h1 : ∀ᵐ e ∂p.rayLaw, ∀ o : ℚ × ℚ, rationalObserver o ∉ e.trace s →
      ∃ f : SphereMap, Extended f disc (connectedComponentIn (pt '' e.trace s)ᶜ (pt (rationalObserver o))) ∧
        ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn), ∀ t : ℝ≥0, pt (e.η (s + t)) ≠ f (cpt θ) :=
    ae_all_iff.2 fun o => ae_observer_harmonicAvoid ⟨hp.1, hq⟩ hp.2 hP hn (rationalObserver o) s
  filter_upwards [h1, hn, hP.2.1] with e a1 a2 a3 g V hg hV
  have hC := (prefix_continuum a3.1 s (a2 s)).1
  have hpole : pole ∈ (pt '' e.trace s)ᶜ := fun ⟨z, _, he⟩ => OnePoint.coe_ne_infty z he
  have hopen : IsOpen (e.domain s) := hC.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨o, ho⟩ := denseRange_rationalObserver.exists_mem_open hopen ⟨pole, mem_connectedComponentIn hpole⟩
  have ho' : pt (rationalObserver o) ∈ connectedComponentIn (pt '' e.trace s)ᶜ pole := ho
  obtain ⟨f, hf, hf'⟩ := a1 o fun h => connectedComponentIn_subset _ _ ho' (mem_image_of_mem pt h)
  rw [← connectedComponentIn_eq ho'] at hf
  have h0 : pt 0 ∉ e.domain s := fun h => connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert _ _))
  have hw : ∀ m : ℕ, volume {θ : ℝ | g (cpt θ) ∈ repeatedWindow e s m} = 0 := fun m =>
    N31_1Fin.null_periodic (P := fun x => g x ∈ repeatedWindow e s m)
      (volume_null_nested hf hg hV (isCompact_repeatedWindow a3.1 s (a2 s) m)
        (fun x hx h => connectedComponentIn_subset _ _ h hx.1) h0 (volume_repeatedWindow hf' m))
  refine measure_mono_null (fun θ ⟨h3, u, hu, h4⟩ => ?_) (measure_iUnion_null hw)
  obtain ⟨m, hm⟩ := exists_nat_ge (u - s)
  exact mem_iUnion.2 ⟨m, h3, u, ⟨hu, by linarith⟩, h4.symm⟩

end IGBlueprint.Lib.N79_1Fot
