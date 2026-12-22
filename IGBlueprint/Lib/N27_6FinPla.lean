import IGBlueprint.Lib.N27_6FinRte
import IGBlueprint.Lib.N27_1Q15
import IGBlueprint.Lib.N39_2FinTest
import IGBlueprint.Lib.N28_2FinMove

/-!
# Node 27.6: the ray up to a live time is a fine plane ray

`planes`: part 2. The proof is that of `N27_1Q15.ae_plane`, for every good seed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

/-- The canonical sample of the maximal pair. -/
theorem sample_max {p : Seed} {U : Window} {m : ℂ → ℝ} (hU : properData U m) :
    RaySample (.proper U m) p (maximal p U m) 0 0 Prod.snd Prod.fst := by
  refine ⟨hU.2.2.1, measurable_fst.aemeasurable, ?_⟩
  refine Eq.mpr (ite_eq_right hU.2.2.2.1) ?_
  have key : ∀ (V : Window) (_ : V = U) (c : ℝ) (_ : c = 0) (m' : ℂ → ℝ) (_ : m' = m),
      HasLawOn (maximal p U m) (fun x : Ray × Fld U => (x.1, moveField V 0 c x.2))
        (maximal p V m') := by
    rintro V rfl c rfl m' rfl
    have e2 : (fun x : Ray × Fld V => (x.1, moveField V 0 0 x.2)) = id := by
      funext x
      rw [N39_2Fin.moveField_zero' le_rfl, N28_2Fin.restrict_self]; rfl
    rw [e2]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  exact key _ (N25_6Fin.around_zero U) _ (zero_mul _) _ (by funext w; show m (w + 0) + 0 * p.σ = m w; rw [add_zero, zero_mul, add_zero])

/-- **Part 2.** -/
theorem planes : Planes := by
  intro p U m hp hq hU
  obtain ⟨hstd, hstdQ, hnice⟩ := max_std hp hq hU
  obtain ⟨hprob, hfine, -⟩ := rec_lawG hp hq hU 0 0
  have hs := sample_max (p := p) hU
  have hfits : (Background.proper U m).fits p := ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.2.1⟩
  have e0 : around U 0 = U := N25_6Fin.around_zero U
  have hr : ∀ᵐ x ∂maximal p U m, N25_1Fin.Rg p (around U 0) x.1 := N43_1Fin.ae_rg_one hp hfits hs
  obtain ⟨V, hV⟩ := N25_1Fin.exists_wins (O := U) (z := 0) hU.2.2.1
  have hstop : ∀ᵐ x ∂maximal p U m, ∀ n, ∃ e, N29_7Fin.Fine e ∧ Ray.stop (around U 0) (V n) x.1 = e.exitRay (V n) := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨O, -, -, hO, -⟩ := N27_3K8.exists_windows (b := .proper U m) (z := fun _ => 0) (V := fun _ => V n)
      (fun _ => hV.zero n) (fun _ => hV.conn n) (fun _ => hV.cpt n) (fun _ => hV.sub n)
    exact N27_3K8.upper hp hfits hs (hO 0) (N27_1Q15.refAe_fine hp hq (V n) (around O 0))
  have key : ∀ᵐ x ∂maximal p U m, Plane U x.1 := by
    filter_upwards [hr, hfine, hstop] with x h1 h2 h3 q hq'
    have h2' : N28_2Fin.Fine (around U 0) x.1 := by rw [e0]; exact h2.1
    have hq'' : (q : ℝ) ∈ Alive (around U 0) x.1 := by rw [e0]; exact hq'
    obtain ⟨n, hn⟩ := N27_3K8.exists_window h1 h2' hV hq''
    obtain ⟨e, he, h4⟩ := h3 n
    refine ⟨e, he, ?_⟩
    have hin : insideCompactly (V n) (around U 0) :=
      ⟨hV.cpt n, fun w hw => (N28_2Fin.points_around' U 0).2 (hV.sub n w hw)⟩
    have hl := N27_1Q15.fine_leaves he (hV.zero n) (hV.cpt n)
    have h6 := N27_3K8.clock_stop h1 (hV.zero n) hin hn.le
    rw [h4] at h6 hn
    have h5 : (e.exitRay (V n)).exitTime (V n) = e.exitTime (V n) :=
      N22_1Fin.exitTime_congr (N22_1Fin.SamePast.absolute e _) hl le_rfl
    rw [h5] at hn
    rw [e0] at h6
    rw [h6]
    exact N22_1Fin.absolute_absolute e hn.le
  exact N22_1Fin.ae_map_of_ae' measurable_fst hstd hstdQ key

end IGBlueprint.Lib.N27_6Fin
