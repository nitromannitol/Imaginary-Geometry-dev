import IGBlueprint.Lib.N31_7FinDefs

/-!
# Node 31.7: traces of paths

`pathStep`: the frozen curve has the trace of the path with its seed. `tr_closed`: this set is closed. `meets_of_joined`: two
paths which are joined in a disc meet before their exits from any larger disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin (Joined)

variable {x y : ℝ → ℂ} {z w o : ℂ}

/-- The points of the curve of a path. -/
theorem trace_crv (hx : Ridge x z) : (crv x z).trace = insert pole (pt '' tr x z) := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inr ⟨z, mem_insert _ _, (run_zero hx).symm⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inl (run_one hx)
    obtain ⟨s, rfl⟩ := exists_ck hx ⟨h0, h1⟩
    exact Or.inr ⟨x s, mem_insert_of_mem _ ⟨s, rfl⟩, (run_ck hx s).symm⟩
  · rintro (rfl | ⟨q, rfl | ⟨s, rfl⟩, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, run_one hx⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, run_zero hx⟩
    · exact ⟨ck hx s, ⟨(ck_mem hx s).1.le, (ck_mem hx s).2.le⟩, run_ck hx s⟩

theorem finite_crv (hx : Ridge x z) : (crv x z).finiteTrace = tr x z := by
  have hinj : Function.Injective pt := OnePoint.coe_injective
  show pt ⁻¹' (crv x z).trace = _
  rw [trace_crv hx]
  ext p
  constructor
  · rintro (h | h)
    · exact absurd h (OnePoint.coe_ne_infty p)
    · exact (hinj.mem_set_image).1 h
  · exact fun h => Or.inr ⟨p, h, rfl⟩

/-- **The trace of the frozen curve.** -/
theorem pathStep : PathStep := by
  intro e z he
  have h0 := he.ridge 0
  have h1 : e.path = crv (pos e 0) 0 := by
    unfold PlaneRay.path crv
    congr 1
    funext t
    unfold pathX pos
    rw [add_zero]
  have h2 := N7_1C.trace_map (crv (pos e 0) 0) (N5_2.continuous_translate z)
  rw [← h1, h1, trace_crv h0] at h2
  have hinj : Function.Injective pt := OnePoint.coe_injective
  have hp : translate z pole = pole := rfl
  have hq : ∀ p : ℂ, translate z (pt p) = pt (p + z) := fun p => rfl
  show pt ⁻¹' (e.path.map (translate z)).trace = _
  rw [h1, h2]
  ext p
  constructor
  · rintro ⟨q, rfl | ⟨u, hu, rfl⟩, h⟩
    · rw [hp] at h; exact absurd h.symm (OnePoint.coe_ne_infty p)
    · rw [hq] at h
      obtain rfl := hinj h
      rcases hu with rfl | ⟨s, rfl⟩
      · rw [zero_add]; exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨s, ?_⟩
        show e.η s + z = e.η s + 0 + z
        rw [add_zero]
  · rintro (rfl | ⟨s, rfl⟩)
    · exact ⟨pt 0, Or.inr ⟨0, mem_insert _ _, rfl⟩, by rw [hq, zero_add]⟩
    · refine ⟨pt (e.η s + 0), Or.inr ⟨_, mem_insert_of_mem _ ⟨s, rfl⟩, rfl⟩, ?_⟩
      rw [hq, add_zero]; rfl

theorem tr_closed (hx : Ridge x z) : IsClosed (tr x z) := by
  rw [← finite_crv hx]
  refine IsClosed.preimage OnePoint.continuous_coe ?_
  rw [N17_2Ends.trace_eq_range]
  exact (isCompact_range (crv x z).rep.continuous).isClosed

/-- Two paths which are joined in a disc meet before their exits from a larger disc. -/
theorem meets_of_joined {r R : ℝ} (h : Joined x y (ball o r)) (hr : r ≤ R) :
    (pst x z o R ∩ pst y w o R).Nonempty := by
  obtain ⟨s, t, hm, h1, h2⟩ := h
  refine ⟨x s, mem_insert_of_mem _ ⟨s, fun q hq => ball_subset_ball hr (h1 q hq.le), rfl⟩,
    mem_insert_of_mem _ ⟨t, fun q hq => ball_subset_ball hr (h2 q hq.le), hm.pos.symm⟩⟩

theorem pst_sub {R : ℝ} : pst x z o R ⊆ tr x z :=
  insert_subset_insert (image_subset_range _ _)

theorem meets_self {R : ℝ} : (pst x z o R ∩ pst x z o R).Nonempty := ⟨z, mem_insert _ _, mem_insert _ _⟩

end IGBlueprint.Lib.N31_7Fin
