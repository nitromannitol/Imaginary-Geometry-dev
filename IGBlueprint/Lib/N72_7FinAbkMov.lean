import IGBlueprint.Lib.N72_7FinAbkTop
import IGBlueprint.Lib.N72_7FinAbkKh
import IGBlueprint.Lib.N14_1Det

/-!
# Node 72.7, `AbsBankN`: the picture in the disc

`PicD W y Q N B O`: the picture of `Pic` for a path `Q` in the disc, with the point `cpt y` for `0`, the arc from the tip `W` to `y` for the negative half-line, and any set `O`
which contains the pocket of `cpt y`. `pic_of`: it gives `Pic` in the outward coordinate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Sv exists_cell)
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen)

/-- **The picture in the disc.** `Q` is a path, `B` an arc which `Q` runs backwards, `O` a set which contains the pocket of `y`, `N` a small set. -/
structure PicD (W y : ℝ) (Q : Curve) (N : Set Sph) (B : Curve) (O : Set Sph) : Prop where
  off : cpt y ∉ Q.trace
  full : ∀ V : Set Sph, IsPreconnected V → V ⊆ disc \ Q.trace → cpt y ∈ closure V → V ⊆ O
  back : BackwardsOn Q B
  left : ∀ a ∈ B.trace ∩ disc, ∃ U : Set Sph, IsPreconnected U ∧ U ⊆ disc \ Q.trace ∧ Disjoint U O ∧ a ∈ closure U ∧
    ∃ θ ∈ Ioo W y, cpt θ ∈ closure U ∧ cpt θ ∉ Q.trace ∧ cpt θ ∉ closure O
  dense : B.trace ⊆ closure (B.trace ∩ disc)
  pocket : closure O ⊆ N
  late : Q.run '' Icc (Q.firstTime {B.finish}) 1 ⊆ N

theorem cl_cpt : IsCompact (closure half) := isClosed_closure.isCompact

theorem real_mem (x : ℝ) : realPt x ∈ closure half := N4_1.pt_mem_closure_half (by simp)

/-- **From the disc to the outward coordinate.** -/
theorem pic_of {W y τ : ℝ} {P B : Curve} {M O : Set Sph} (hp : circ y τ pole = cpt W) (h1 : W < y) (h2 : y < W + 2 * π)
    (hP : P.trace ⊆ closure half) (hB : B.trace ⊆ closure half) (hM : M ⊆ closure half)
    (h : PicD W y (P.map (circ y τ)) (circ y τ '' M) (B.map (circ y τ)) O) : Pic P M B := by
  set g := circ y τ with hg
  have gc : ContinuousOn g (closure half) := circ_cont y τ
  have gi : InjOn g (closure half) := circ_inj y τ
  obtain ⟨θ, hθ⟩ := exists_seen (gc.mono hP) (gi.mono hP)
  obtain ⟨φ, hφ⟩ := exists_seen (gc.mono hB) (gi.mono hB)
  have hQt := hθ.trace
  have hBt := hφ.trace
  have g0 : g (pt 0) = cpt y := by rw [hg, circ_pt]; unfold mob; simp; rfl
  have hhc : half ⊆ closure half := subset_closure
  have h00 : pt 0 ∈ closure half := real_mem 0
  have hoff : pt 0 ∉ P.trace := fun h3 => h.off (by rw [hQt, ← g0]; exact ⟨_, h3, rfl⟩)
  have hoffQ : ∀ {z}, z ∈ closure half → g z ∈ (P.map g).trace → z ∈ P.trace := fun hz h3 => by
    rw [hQt] at h3
    obtain ⟨w, hw, e⟩ := h3
    exact gi (hP hw) hz e ▸ hw
  -- the pocket goes into `O`
  have hc := exists_cell (cl_trace P) h00 hoff
  have hcs : Sv P.trace (pt 0) ⊆ closure half := fun z hz => hhc (hc.sub hz).1
  have hcc : closure (Sv P.trace (pt 0)) ⊆ closure half := closure_minimal hcs isClosed_closure
  have hO : g '' Sv P.trace (pt 0) ⊆ O := by
    refine h.full _ (hc.conn.image g (gc.mono hcs)) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨circ_maps y τ (hc.sub hz).1, fun h3 => (hc.sub hz).2 (hoffQ (hcs hz) h3)⟩
    · rw [← g0]; exact (gc.mono hcc).image_closure ⟨_, hc.mem_closure, rfl⟩
  have hO' : ∀ z ∈ closure (Sv P.trace (pt 0)), g z ∈ closure O := fun z hz => closure_mono hO ((gc.mono hcc).image_closure ⟨z, hz, rfl⟩)
  -- the inverse map
  set j := InverseOn g (closure half) with hj
  have jc : ContinuousOn j (g '' closure half) := N14_1.continuousOn_inverseOn cl_cpt gc gi
  have jg : ∀ z ∈ closure half, j (g z) = z := fun z hz => by
    have h3 := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ g x = g z) ⟨z, hz, rfl⟩
    exact gi h3.1 hz h3.2
  have jcl : ∀ {U : Set Sph}, U ⊆ disc → ∀ {z}, z ∈ closure half → g z ∈ closure U → z ∈ closure (j '' U) := fun {U} hU z hz h3 => by
    have h4 : closure U ⊆ g '' closure half :=
      closure_minimal (fun u hu => by obtain ⟨w, hw, e⟩ := circ_surj y τ (hU hu); exact ⟨w, hhc hw, e⟩) (cl_cpt.image_of_continuousOn gc).isClosed
    rw [← jg z hz]
    exact (jc.mono h4).image_closure ⟨_, h3, rfl⟩
  have jh : ∀ {u}, u ∈ disc → j u ∈ half ∧ g (j u) = u := fun hu => by
    obtain ⟨w, hw, rfl⟩ := circ_surj y τ hu
    rw [jg w (hhc hw)]; exact ⟨hw, rfl⟩
  have hfin : (B.map g).finish = g B.finish := hφ.finish
  have hBP : B.trace ⊆ P.trace := fun b hb => hoffQ (hB hb) (h.back.1 (by rw [hBt]; exact ⟨b, hb, rfl⟩))
  refine ⟨hoff, ⟨hBP, fun a ha b hb => ?_⟩, fun a ha => ?_, fun b hb => ?_, fun z hz => ?_, ?_⟩
  · rw [← hφ.precedes ha hb, ← hθ.precedes (hBP hb) (hBP ha)]
    exact h.back.2 _ (by rw [hBt]; exact ⟨a, ha, rfl⟩) _ (by rw [hBt]; exact ⟨b, hb, rfl⟩)
  · obtain ⟨U, u1, u2, u3, u4, α, hα, x1, x2, x3⟩ := h.left (g a) ⟨by rw [hBt]; exact ⟨a, ha.1, rfl⟩, circ_maps y τ ha.2⟩
    have hUd : U ⊆ disc := fun u hu => (u2 hu).1
    have hUg : U ⊆ g '' closure half := fun u hu => ⟨j u, hhc (jh (hUd hu)).1, (jh (hUd hu)).2⟩
    obtain ⟨x, hx, ex⟩ := neg_arc hp h1 h2 hα
    rw [← hg] at ex
    rw [← ex] at x1 x2 x3
    refine ⟨j '' U, u1.image j (jc.mono hUg), ?_, ?_, jcl hUd (hhc ha.2) u4, x, hx, jcl hUd (real_mem x) x1, fun h3 => x2 ?_, fun h3 => x3 (hO' _ h3)⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨(jh (hUd hu)).1, fun h3 => (u2 hu).2 ?_⟩
      rw [hQt]; exact ⟨_, h3, (jh (hUd hu)).2⟩
    · rw [disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ h3
      refine disjoint_left.1 u3 hu (hO ⟨_, h3, (jh (hUd hu)).2⟩)
    · rw [hQt]; exact ⟨_, h3, rfl⟩
  · have h3 := jcl (U := (B.map g).trace ∩ disc) inter_subset_right (hB hb) (h.dense (by rw [hBt]; exact ⟨b, hb, rfl⟩))
    refine closure_mono ?_ h3
    rintro _ ⟨u, hu, rfl⟩
    have h4 := hu.1
    rw [hBt] at h4
    obtain ⟨w, hw, rfl⟩ := h4
    refine ⟨by rw [jg w (hB hw)]; exact hw, (jh hu.2).1⟩
  · obtain ⟨m, hm, e⟩ := h.pocket (hO' z hz)
    exact gi (hM hm) (hcc hz) e ▸ hm
  · rintro _ ⟨r, hr, rfl⟩
    have hf := N4_1.firstTime_mem P {B.finish}
    have hr' : r ∈ unitInterval := ⟨hf.1.trans hr.1, hr.2⟩
    have h3 : (P.map g).run (θ r) ∈ g '' M := by
      refine h.late ⟨θ r, ⟨?_, (hθ.mem hr').2⟩, rfl⟩
      rw [hfin, hθ.first (hBP (N15_8Fin.finish_mem B))]
      exact hθ.mono.monotoneOn hf hr' hr.1
    rw [hθ.run r hr'] at h3
    obtain ⟨m, hm, e⟩ := h3
    exact gi (hM hm) (hP ⟨r, hr', rfl⟩) e ▸ hm

end IGBlueprint.Lib.N72_7Fin.Abk
