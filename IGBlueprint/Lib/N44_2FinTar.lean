import IGBlueprint.Lib.N44_2FinTarGeo
import IGBlueprint.Lib.N44_2FinTarMain
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N44_1FinExi

/-!
# Node 44.2: from the boundary targets to each target

`targetStep`: a curve whose projections to the real targets are the branches of the field projects to the branch at each target. The
branches to the target and to the countably many rational targets agree up to the split (35.3), each component of the future has a rational
target (`exists_real`), and the rest is deterministic (`Tar.Setup.det`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Prj Link projects_iff exists_link graph_end' radial_end inj_toHalf)

local notation "I" => unitInterval

variable {K : ℝ} {w : Word} {v : Sph}

theorem branching_of (hK : 8 ≤ K) (hw : w.twoEnded K) : w.branching K :=
  ⟨hw.1, fun e r hr => (hw.2 e r hr).trans_le (by unfold avoid; linarith)⟩

/-- **The branch to the pole or to an interior target ends there** and is not there before. -/
theorem branch_end (h : Open35_3) (hK : 4 < K) (hw : w.branching K) (hv0 : v ≠ pt 0) (hv : v = pole ∨ v ∈ half) :
    ∀ᵐ g ∂w.field K, N36_2Fin.Ends (targetBranch K w v g) v := by
  have hK0 : 0 < K := by linarith
  obtain ⟨a1, a2, -, -⟩ := h K w hK hw half (pt 0) pole id N17_2Close.stripChart_id
  by_cases hp : v = pole
  · subst hp
    filter_upwards [graph_end' hK0 hw.1 a1] with g hg
    unfold N36_2Fin.targetBranch
    rwa [ite_eq_right hv0, ite_eq_left rfl]
  obtain ⟨u, hu, rfl⟩ := hv.resolve_left hp
  obtain ⟨-, -, -, -, -, h1⟩ := (a2 u hu).1
  filter_upwards [h1] with g ⟨h2, h3, h4⟩
  unfold N36_2Fin.targetBranch
  rw [ite_eq_right hv0, ite_eq_right hp, ite_eq_left (show pt u ∈ half from ⟨u, hu, rfl⟩)]
  have h5 := (radial_end h2 h3 h4).map (N59_2Fin.continuous_diskToHalf u hu) (inj_toHalf hu)
  have h6 : diskToHalf u (pt 0) = pt u := by simp [diskToHalf, pt]
  rwa [h6] at h5

theorem real_not_half (e : ℝ) : realPt e ∉ half := by
  rintro ⟨z, hz, he⟩
  have h1 : z = (e : ℂ) := OnePoint.coe_injective he
  have h2 : 0 < z.im := hz
  rw [h1, Complex.ofReal_im] at h2
  exact lt_irrefl _ h2

/-- The branch to a real target. -/
theorem branch_real {e : ℝ} (he : e ≠ 0) (g : HField) : targetBranch K w (realPt e) g = boundaryTarget K w e g := by
  have h0 : realPt e ≠ pt 0 := fun h => he (by exact_mod_cast (OnePoint.coe_injective h : (e : ℂ) = 0))
  unfold N36_2Fin.targetBranch
  rw [ite_eq_right h0, ite_eq_right (show realPt e ≠ pole from OnePoint.coe_ne_infty _), ite_eq_right (real_not_half e)]
  congr 1

/-- **From the boundary targets to each target.** -/
theorem targetStep : TargetStep := by
  intro h K w G hK hw hG he v hv
  have hb := branching_of hK hw
  have hK4 : 4 < K := by linarith
  obtain ⟨z, hz, -⟩ := N44_1Fin.list_through (v := Complex.I) (show 0 < Complex.I.im by simp)
  have hLF := hG.2 z hz
  by_cases hv0 : v = pt 0
  · filter_upwards [hLF] with g hg
    have e : targetBranch K w v g = Curve.const (pt 0) := by unfold N36_2Fin.targetBranch; rw [ite_eq_left hv0]
    rw [e, hv0]
    refine ⟨by rw [hg.2.cross.2.2, ← hv0]; exact hv, ?_⟩
    rw [ite_eq_left hg.2.cross.1.symm]
  by_cases hve : v = pole ∨ v ∈ half
  swap
  · rw [not_or] at hve
    obtain ⟨u, rfl⟩ : ∃ u : ℂ, v = pt u := (OnePoint.ne_infty_iff_exists.1 hve.1).imp fun _ h => h.symm
    have hu : u.im = 0 := le_antisymm (not_lt.1 fun h' => hve.2 ⟨u, h', rfl⟩) (N9_4Fin.mem_shut.1 hv)
    have e : pt u = realPt u.re := congrArg pt (Complex.ext (by simp) (by simp [hu]))
    rw [e] at hv0 ⊢
    have h0 : u.re ≠ 0 := fun h' => hv0 (by rw [h']; simp [realPt])
    filter_upwards [he _ h0] with g hg
    rw [branch_real h0]; exact hg
  obtain ⟨-, -, -, a4⟩ := h K w hK4 hb half (pt 0) pole id N17_2Close.stripChart_id
  let y : {q : ℚ // q ≠ 0} → Sph := fun q => realPt q
  have hq0 : ∀ q : {q : ℚ // q ≠ 0}, ((q : ℚ) : ℝ) ≠ 0 := fun q => by exact_mod_cast q.2
  have hy0 : ∀ q, y q ≠ pt 0 := fun q h => hq0 q (by exact_mod_cast (OnePoint.coe_injective h : (((q : ℚ) : ℝ) : ℂ) = 0))
  have hyc : ∀ q, y q ∈ closure half := fun q => N9_8.realPt_mem_closure_half _
  have hyv : ∀ q, y q ≠ v := fun q e => by
    rcases hve with h | h
    · exact OnePoint.coe_ne_infty _ (e.trans h)
    · exact real_not_half _ (e ▸ h)
  have hag : ∀ᵐ g ∂w.field K, ∀ q, (targetBranch K w v g).toSplit half v (y q) = (boundaryTarget K w (q : ℚ) g).toSplit half v (y q) := by
    refine ae_all_iff.2 fun q => ?_
    filter_upwards [a4 v hv (y q) (hyc q) (hyv q)] with g hg
    have h1 : (targetBranch K w v g).map id = _ := N1_1.map_id _
    have h2 : (targetBranch K w (y q) g).map id = _ := N1_1.map_id _
    rw [h1, h2, branch_real (hq0 q)] at hg
    exact hg
  filter_upwards [hLF, ae_all_iff.2 fun q : {q : ℚ // q ≠ 0} => he _ (hq0 q), hag, branch_end h hK4 hb hv0 hve] with g ⟨L, F⟩ h3 h4 h5
  have hst : (G g).run 0 = pt 0 := F.cross.1
  have htr := F.cross.2.2
  have hq : ∀ q : {q : ℚ // q ≠ 0}, ∃ Q, Prj (G g) (boundaryTarget K w (q : ℚ) g) (y q) ((G g).firstTime {y q}) Q := fun q =>
    (projects_iff (by rw [htr]; exact hyc q) (by rw [F.cross.1]; exact hy0 q)).1 (h3 q)
  choose Qy hQy using hq
  have hl : ∀ q : {q : ℚ // q ≠ 0}, ∃ σ σ', Link (targetBranch K w v g) (boundaryTarget K w (q : ℚ) g) v (y q) σ σ' := fun q => exists_link (h4 q)
  choose σ σ' hσ using hl
  have hS : Tar.Setup (G g) (targetBranch K w v g) y (fun q => boundaryTarget K w (q : ℚ) g) v Qy σ σ' := by
    refine ⟨hst, htr, F.visits.2.trans (closure_mono ?_), hyc, fun t ht hvt => ?_, hv, hv0, hQy, hσ, h5.1, h5.2⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨h1, h2, -⟩ := N44_1Fin.vis_spec F.visits i
      refine ⟨h1, ?_⟩
      show (G g).run (N44_1Fin.vis (G g) z i) ∈ half
      rw [h2]; exact N44_1Fin.Legs.seed_half L i
    · obtain ⟨q, q0, q1, q2⟩ := exists_real L F hv ht hvt
      exact ⟨⟨q, q0⟩, q1, q2⟩
  exact (projects_iff (by rw [htr]; exact hv) (by rw [F.cross.1]; exact hv0)).2 hS.det

end IGBlueprint.Lib.N44_2Fin
