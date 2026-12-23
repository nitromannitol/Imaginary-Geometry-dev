import IGBlueprint.Lib.N40_3FinAsm
import IGBlueprint.Lib.N40_3FinStr

/-!
# Node 40.3: strands from recruiting and persistence

`strand_of`: `StrandPart` follows from `RecruitPart`, `PersistPart` and the shared statement of node 40.2 (which gives the
continuity of the ray). `near_of_delay`: `NearPart` follows from `DelayPart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_2Rep (run step change sector_q_lt Repaired40_2)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {p : Seed} {K : ℝ}

/-- Every labelled disc of almost every conic field carries a good plane field. -/
theorem ae_charts (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {F : WPField (sd p.q).r → PlaneRay}
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) : ∀ᵐ h ∂wpField p.r, Charts hk hG F φ w h.rep :=
  of_plaw hp (ae_lift hk hp (fits_conic hp) (ae_gd frozen27_3 frozen27_5 @N28_2Proof.n28_2 hk hG hF φ w))

/-- The angles of a plan. -/
theorem angles_countable (u : StrictPlan) : (insert u.first {x | x ∈ u.changes.map Prod.snd} : Set ℝ).Countable :=
  (List.finite_toSet _).countable.insert _

theorem angle_in (u : StrictPlan) (h : PlaneField) :
    (run u p h).angle ∈ (insert u.first {x | x ∈ u.changes.map Prod.snd} : Set ℝ) := by
  rcases angle_mem (p := p) (h := h) u with h4 | ⟨j, hj, h4⟩
  · rw [h4]; exact mem_insert _ _
  · rw [h4]; exact mem_insert_of_mem _ (List.mem_map_of_mem hj)

/-- The time of the last switch. -/
theorem exists_last {l : List (ℝ × ℝ)} (h : l ≠ []) : ∃ a, (∃ i ∈ l, i.2 = a) ∧ ∀ i ∈ l, i.2 ≤ a := by
  obtain ⟨i, hi, hm⟩ := l.toFinset.exists_max_image Prod.snd (by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l h
    exact ⟨x, List.mem_toFinset.2 hx⟩)
  exact ⟨i.2, ⟨i, List.mem_toFinset.1 hi, rfl⟩, fun k hk => hm k (List.mem_toFinset.2 hk)⟩

/-- **The switched ray is a strand**, from helpers right after the switch and persistence. -/
theorem strand_of (h2 : Repaired40_2) (hr : RecruitPart) (hs : PersistPart) : StrandPart := by
  intro K p u hp hu hk hG F hF w
  filter_upwards [hr K p u hp hu hk hG F hF w, hs K p u hp hu hk hG F hF w, ae_ln h2 hp hu,
    (ae_ball_iff (angles_countable u)).2 fun φ _ => ae_charts hp.2.2.1 hk hG hF φ w] with h a1 a2 a3 a4 hne t ht
  obtain ⟨a, ⟨i, hi, hia⟩, hmax⟩ := exists_last hne
  exact strand_after (a := a) (a4 _ (angle_in u h.rep)) (fun r _ => a3.line.cont.continuousAt)
    (fun r hr => a2 hne r fun j hj => (hmax j hj).trans_lt hr) (a1 a ⟨i, hi, hia⟩ hmax) (hia ▸ ht i hi)

/-- **Convergence in probability gives nearness.** -/
theorem near_of_delay (h2 : Repaired40_2) (h3 : DelayPart) : NearPart := by
  intro K p θ₀ v T θ hp hu q hq hq0
  have a1 : ∀ᵐ h ∂wpField p.r, ∀ t : ℚ, (run (snoc θ₀ v T θ) p h.rep).e.tipLog t ∈
      closure (⋃ n, range (run (snoc θ₀ v (delay T (q n)) θ) p h.rep).e.tipLog) := by
    refine ae_all_iff.2 fun t => ?_
    obtain ⟨ns, -, h5⟩ := (h3 K p θ₀ v T θ hp hu q hq hq0 t).exists_seq_tendsto_ae
    filter_upwards [h5] with h b2
    exact mem_closure_of_tendsto b2 (Eventually.of_forall fun n => mem_iUnion.2 ⟨ns n, (t : ℝ), rfl⟩)
  filter_upwards [a1, ae_ln h2 hp hu] with h b1 b2
  intro c _ s _
  refine ⟨s + 1, by linarith, fun t _ => ?_⟩
  have h6 := (isClosed_closure (s := ⋃ n, range (run (snoc θ₀ v (delay T (q n)) θ) p h.rep).e.tipLog)).preimage b2.line.cont
  have h7 : closure (range ((↑) : ℚ → ℝ)) ⊆ _ := closure_minimal (by rintro _ ⟨r, rfl⟩; exact b1 r) h6
  exact h7 (Rat.denseRange_cast t)

end IGBlueprint.Lib.N40_3Fin
