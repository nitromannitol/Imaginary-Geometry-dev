import IGBlueprint.Lib.N28_2CleanFlanks
import IGBlueprint.Lib.N28_2SingleClearance

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The full earlier geometric trace is closed since its remote
past tends to the seed included in the trace. -/
theorem closed_trace_before {e : PlaneRay} {s T : ℝ}
    (hg : e.geometricTo T) (hs : s≤T) : IsClosed (e.trace s) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.2
  intro z hz
  have hn : z≠0 := fun h=>hz (h.symm ▸ mem_insert _ _)
  let R := ‖z‖/2
  have hR : 0<R := half_pos (norm_pos_iff.2 hn)
  obtain ⟨L,hL⟩ := eventually_atBot.1 (hg.1.eventually (ball_mem_nhds (0:ℂ) hR))
  let K := closedBall (0:ℂ) R ∪ e.η '' Icc L s
  have hK : IsClosed K := isClosed_closedBall.union
    (isCompact_Icc.image_of_continuousOn (hg.2.2.1.mono (fun _ hx => hx.2.trans hs))).isClosed
  have hSub : e.trace s⊆K := by
    rintro _ (rfl|⟨t,ht,rfl⟩)
    · exact Or.inl (mem_closedBall_self hR.le)
    · by_cases htL : L≤t
      · exact Or.inr ⟨t,⟨htL,ht⟩,rfl⟩
      · exact Or.inl (ball_subset_closedBall (hL t (le_of_not_ge htL)))
  have hzK : z∉K := by
    rintro (h|⟨t,ht,he⟩)
    · rw [mem_closedBall,dist_zero_right] at h
      dsimp [R] at h
      exact (norm_pos_iff.2 hn).not_ge (by linarith)
    · exact hz (Or.inr ⟨t,ht.2,he⟩)
  exact mem_of_superset (hK.isOpen_compl.mem_nhds hzK) (compl_subset_compl.2 hSub)

/-- At a clean loop closure, a whole short first approach and the
loop before its closing endpoint consist of unique past visits.
The short first approach is obtained by the full remote-past
separation, rather than merely by injectivity of the loop itself. -/
theorem clean_approach_unique {e : PlaneRay} {T t : ℝ} (hg : e.geometricTo T) (ht : t≤T)
    (hc : e.clean t) : ∃ r u, r<u ∧ e.closes u t ∧
      ∀ v∈Ico r t,∀ w<v,e.η w≠e.η v := by
  obtain ⟨s,u,hsu,hClose,hD,hI,hLoop⟩ := hc
  have hut := hClose.1
  have huT := hut.le.trans ht
  have hbase : e.η u∉e.trace s := fun h =>
    disjoint_left.1 hD ⟨u,⟨le_rfl,hut.le⟩,rfl⟩ h
  have hsC := closed_trace_before hg (hsu.le.trans huT)
  have hCont := hg.2.2.1 u huT
  have hNear := hCont.eventually (hsC.isOpen_compl.mem_nhds hbase)
  obtain ⟨N,hN,hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hNear
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.1 hN
  let r := max ((s+u)/2) (u-δ/2)
  have hru : r<u := max_lt (by linarith) (by linarith)
  have hrs : s<r := (show s<(s+u)/2 by linarith).trans_le (le_max_left _ _)
  refine ⟨r,u,hru,hClose,?_⟩
  intro v hv w hw he
  by_cases huv : u≤v
  · by_cases huw : u≤w
    · exact hw.ne (hClose.2.2.1 ⟨huw,hw.trans hv.2⟩ ⟨huv,hv.2⟩ he)
    · rcases huv.lt_or_eq with hlt|heq
      · exact disjoint_left.1 hLoop ⟨v,⟨hlt,hv.2⟩,rfl⟩ (Or.inr ⟨w,(lt_of_not_ge huw).le,he⟩)
      · subst v
        by_cases hws : w≤s
        · exact hbase (Or.inr ⟨w,hws,he⟩)
        · exact hw.ne (hI ⟨(lt_of_not_ge hws).le,hw.le⟩ ⟨hsu.le,le_rfl⟩ he)
  · have hvu := lt_of_not_ge huv
    have hvnear : e.η v∉e.trace s := hNsub ⟨hδB (by
      rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.2 hvu)]
      have hmin := le_max_right ((s+u)/2) (u-δ/2)
      linarith [hv.1]),hvu.le.trans huT⟩
    by_cases hws : w≤s
    · exact hvnear (Or.inr ⟨w,hws,he⟩)
    · exact hw.ne (hI ⟨(lt_of_not_ge hws).le,hw.le.trans hvu.le⟩ ⟨hrs.le.trans hv.1,hvu.le⟩ he)

end IGBlueprint.Lib.N28_2
