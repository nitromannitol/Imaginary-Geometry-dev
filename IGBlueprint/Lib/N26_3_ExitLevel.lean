import IGBlueprint.Lib.N26_3_Types
import IGBlueprint.Lib.N22_1Exhaust
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1CapacityLower

/-! 26.3: a deterministic exhaustion level lies beyond a given capacity time for every generated ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem exit_level {U : Window} {W : ℕ → Window} (hw : Exhausts U W)
    {K : Set ℂ} (hc : IsCompact K) (hs : K ⊆ points U) :
    ∃ n, K ⊆ points (W n) := by
  have hmono : Monotone fun n => points (W n) := monotone_nat_of_le_succ fun n =>
    subset_closure.trans (hw.1 n).2.2
  exact hc.elim_directed_cover (fun n => points (W n)) (fun n => (W n).isOpen)
    (by rw [hw.2]; exact hs) hmono.directed_le

theorem plane_levels : Exhausts ⊤ (exhauster ⊤) := by
  have hconn : IsConnected (points (⊤ : Window)) := by
    show IsConnected (univ : Set ℂ)
    exact isConnected_univ
  exact Classical.epsilon_spec (N22_1.exists_exhausts hconn (mem_univ (0 : ℂ)))

theorem plane_level (t : ℝ) :
    ∃ n, ∀ e : PlaneRay, e.generated → Continuous e.η →
      t ≤ e.exitTime (exhauster ⊤ n) := by
  obtain ⟨n, hn⟩ := exit_level plane_levels
    (isCompact_closedBall (0 : ℂ) (Real.exp t / QuantumZipper.CA.Koebe.koebeCovConst))
    (show _ ⊆ points (⊤ : Window) from subset_univ _)
  refine ⟨n, fun e he hc => ?_⟩
  have hW := (plane_levels.1 n).1
  have hb : Bornology.IsBounded (points (exhauster ⊤ n)) :=
    hW.2.2.1.isBounded.subset subset_closure
  have h0 : Tendsto e.η atBot (𝓝 0) := (he 0).1
  have hit := N22_1.generated_has_exit he hW.1 hb
  obtain ⟨h1, h2⟩ := N22_1.exitRay_stopped_of_hit hW.1 hc h0 hit
  set T := e.exitTime (exhauster ⊤ n) with hT
  have hout : e.η T ∉ points (exhauster ⊤ n) := by
    have h3 : (e.exitRay (exhauster ⊤ n)).η ((e.exitRay (exhauster ⊤ n)).exitTime (exhauster ⊤ n))
        ∉ points (exhauster ⊤ n) := h2.1
    rw [h1] at h3
    have h4 : (e.exitRay (exhauster ⊤ n)).η T = e.η T := by
      show e.η (min T T) = e.η T
      rw [min_self]
    rwa [h4] at h3
  have hfar : Real.exp t / QuantumZipper.CA.Koebe.koebeCovConst < ‖e.η T‖ := by
    by_contra h
    exact hout (hn (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  have hmem : e.η T ∈ e.trace T := mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  have hup := N22_1.trace_norm_le_capacity (((he T).2.2.2 T le_rfl).2.1.1) hmem
  have := (div_lt_div_iff_of_pos_right QuantumZipper.CA.Koebe.koebeCovConst_pos).1
    (hfar.trans_le hup)
  exact (Real.exp_lt_exp.1 this).le

end IGBlueprint.Lib.N26_3
