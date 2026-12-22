import IGBlueprint.Lib.N26_3_EscapeCost
import IGBlueprint.Lib.N26_3_MoveTrace
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.S22Data

/-! 26.3: in a thick domain the exhaustion prefixes of a sampled ray have divergent capacity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem exit_escape {U : Window} {z : ℂ} (hu : U ≠ ⊤) (hz : z ∈ points U)
    (hb : thickBoundary U) {γ : Ray} (hE : Exhausts (around U z) (exhauster (around U z)))
    (hg : ∀ n, (γ n).stoppedAt (exhauster (around U z) n) ∧
      (γ n).geometricTo (Ray.endTime (around U z) γ n)) :
    divergent U (Ray.geometry U z γ) := by
  set W := exhauster (around U z) with hW
  have hfin : ∀ n, (Ray.geometry U z γ n).finiteTrace =
      (fun w : ℂ => w + z) '' (γ n).trace (Ray.endTime (around U z) γ n) ∧
      IsCompact ((γ n).trace (Ray.endTime (around U z) γ n)) ∧
      IsPreconnected ((γ n).trace (Ray.endTime (around U z) γ n)) :=
    fun n => move_trace (hg n).2 z
  have h0 : ∀ n, (0 : ℂ) ∈ points (W n) := fun n => (hE.1 n).1.1
  have hsub : ∀ n, (γ n).trace (Ray.endTime (around U z) γ n) ⊆ closure (points (W n)) := by
    intro n
    have hT : Ray.endTime (around U z) γ n = (γ n).exitTime (W n) := rfl
    rintro w (rfl | ⟨u, hu', rfl⟩)
    · exact subset_closure (h0 n)
    · rcases (Set.mem_Iic.1 hu').lt_or_eq with hlt | rfl
      · exact subset_closure ((hg n).1.2.1 u (hT ▸ hlt))
      · have hlim : Tendsto (γ n).η (𝓝[<] (Ray.endTime (around U z) γ n))
            (𝓝 ((γ n).η (Ray.endTime (around U z) γ n))) :=
          ((hg n).2.2.2.1 _ (Set.mem_Iic.2 le_rfl)).mono_left
            (nhdsWithin_mono _ Iio_subset_Iic_self)
        exact mem_closure_of_tendsto hlim
          (eventually_nhdsWithin_of_forall fun v hv => (hg n).1.2.1 v (hT ▸ hv))
  have hback : ∀ w, w ∈ points (around U z) → w + z ∈ points U := fun w hw => by
    rw [N30_2Around.points_around hu z] at hw
    exact hw
  have e : (fun n => capacity U (Ray.geometry U z γ n).finiteTrace) =
      fun n => capacity U ((fun w : ℂ => w + z) '' (γ n).trace (Ray.endTime (around U z) γ n)) :=
    funext fun n => by rw [(hfin n).1]
  unfold divergent
  rw [e]
  have hcont : Continuous (fun w : ℂ => w + z) := by fun_prop
  refine escape_cost hb hz (fun n => ?_) (fun L hL hLU => ?_)
  · refine ⟨(hfin n).2.1.image hcont, ?_, (hfin n).2.2.image _ hcont.continuousOn,
      ⟨0, Set.mem_insert _ _, zero_add z⟩⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hback w ((hE.1 n).1.2.2.2 (hsub n hw))
  · have hcont' : Continuous (fun w : ℂ => w - z) := by fun_prop
    have hL' : IsCompact ((fun w : ℂ => w - z) '' L) := hL.image hcont'
    have hmono : Monotone (fun n => points (W n)) :=
      monotone_nat_of_le_succ fun n => subset_closure.trans (hE.1 n).2.2
    have hcov : (fun w : ℂ => w - z) '' L ⊆ ⋃ n, points (W n) := by
      rw [hE.2, N30_2Around.points_around hu z]
      rintro _ ⟨w, hw, rfl⟩
      change w - z + z ∈ points U
      rw [sub_add_cancel]
      exact hLU hw
    obtain ⟨N, hN⟩ := hL'.elim_directed_cover (fun n => points (W n)) (fun n => (W n).isOpen)
      hcov hmono.directed_le
    filter_upwards [eventually_ge_atTop N] with n hn hKL
    have hmem : (γ n).η (Ray.endTime (around U z) γ n) ∈
        (γ n).trace (Ray.endTime (around U z) γ n) :=
      Set.mem_insert_of_mem _ ⟨_, Set.mem_Iic.2 le_rfl, rfl⟩
    have h1 := hKL ⟨_, hmem, rfl⟩
    have h2 : (γ n).η (Ray.endTime (around U z) γ n) ∈ (fun w : ℂ => w - z) '' L :=
      ⟨_, h1, add_sub_cancel_right _ _⟩
    exact (hg n).1.1 (hmono hn (hN h2))

end IGBlueprint.Lib.N26_3
