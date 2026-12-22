import IGBlueprint.Lib.N42_1FinTerm

/-!
# Node 42.1: the deterministic conclusions

`st_initial`: the initial state is good. `works_of`: along a good walk the program ends, the trace has
the stated shape, and every intermediate state avoids the vertices and has the stated heights.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField}

theorem translate_zero : translate ((0 : ℝ) : ℂ) = id := by
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + ((0 : ℝ) : ℂ)) = pt z
    rw [Complex.ofReal_zero, add_zero]

theorem fit_initial (hk : flowing k) (hb : b.valid) :
    Fit k b u (translate ((0 : ℝ) : ℂ)) (Curve.const (realPt 0)) (b.word k 0 0) 0 := by
  rw [translate_zero, realPt_zero]
  refine ⟨geo_id, N5_2.word_ordered b k 0 0, ⟨b.changes, b.changes.finite_toSet, fun s x hx hn y he _ => ?_⟩,
    ⟨∅, finite_empty, fun s x hx _ he => absurd (mem_const.1 he) (ray_ne hx)⟩, fun s x hx hm y he _ => ?_⟩
  · obtain rfl : x = y := realPt_inj he
    rw [N5_2Fin.heights_value hk.1 hb 0 0 (ray_ne hx) (by rw [add_zero]; exact hn)]
    ring_nf
  · obtain rfl : x = y := realPt_inj he
    rw [N5_2Fin.word_marks hb] at hm
    by_contra hc
    have h1 := N5_2Fin.lim_eq_of_notMem hb (y := x + 0) (by rw [add_zero]; exact hc)
    exact hm.resolve_left (ray_ne hx) (h1.1.trans h1.2.symm)

theorem st_initial (hk : flowing k) (hb : b.valid) : St k b u (Outward.atStage k b u h 0) := by
  have h1 : Fit k b u (translate ((0 : ℝ) : ℂ)) (Curve.const (realPt 0)) (b.word k 0 0) 0 :=
    fit_initial hk hb
  refine ⟨h1.geo.tame, fun _ => ⟨h1, ?_⟩, fun h => Bool.noConfusion h⟩
  show DifferentiableOn ℂ (localCoord (translate ((0 : ℝ) : ℂ))) IGBlueprint.H
  rw [translate_zero]
  exact differentiableOn_id

/-- With a final hold, a program which has used all its instructions is done. -/
theorem complete_done (hc : u.complete) (n : ℕ)
    (h1 : u.length ≤ (Outward.atStage k b u h n).index) :
    (Outward.atStage k b u h n).state.done = true := by
  obtain ⟨i, hi, hthr⟩ := hc
  have hne : u ≠ [] := by
    rintro rfl
    simp at hi
  induction n with
  | zero => exact absurd (Nat.le_zero.1 h1) (by simpa using hne)
  | succ n ih =>
    rw [atStage_succ] at h1 ⊢
    set c := Outward.atStage k b u h n
    by_cases he : c.ended u
    · rw [step_ended he] at h1 ⊢
      exact ih h1
    · obtain ⟨hd, j, hj, hidx⟩ := exists_turn he
      have hlt := index_lt he
      -- the current instruction is the last one
      have hlast : ∀ (m : Prop) [Decidable m], (if m then c.index + 1 else c.index) ≥ u.length → j = i ∧ m := by
        intro m _ hm
        have hm' : m := by
          by_contra h'
          rw [ite_eq_right h'] at hm
          omega
        rw [ite_eq_left hm'] at hm
        have h3 : u.length - 1 = c.index := by omega
        rw [List.getLast?_eq_getElem?, h3, hidx] at hi
        exact ⟨Option.some_injective _ hi, hm'⟩
      by_cases hr : c.state.runs k j.θ
      · rw [step_flow he hidx hr] at h1 ⊢
        rcases lt_or_eq_of_le (le_top : ftime c k j ≤ ⊤) with ht | ht
        · rw [flow_fin ht] at h1
          obtain ⟨hji, hm⟩ := hlast (j.test c.log (c.state.strand k j.θ) ≤ (c.state.strand k j.θ).life) h1
          rw [hji, hthr.1] at hm
          exfalso
          refine ht.ne ?_
          unfold ftime
          rw [hji, hthr.1, top_le_iff.1 hm, min_self]
        · rw [flow_top ht]
      · rw [step_walk he hidx hr] at h1 ⊢
        rcases lt_or_eq_of_le (le_top : wtime c k j ≤ ⊤) with ht | ht
        · rw [walk_fin ht] at h1
          obtain ⟨hji, hm⟩ := hlast (j.walk c.log (wside c k j) ≤
            Outward.lengthToVertex (c.state.turn k j.θ) (wside c k j)) h1
          rw [hji, hthr.2] at hm
          exfalso
          refine ht.ne ?_
          unfold wtime
          rw [hji, hthr.2, top_le_iff.1 hm, min_self]
        · rw [walk_top ht]

theorem avoids_of {c : Outward} (h : St k b u c) (hg : Launch k u c) :
    c.avoidsVertices k u := by
  intro i hidx hr a t ht hle
  obtain ⟨hfit, -⟩ := h.live hr.1
  have hS := (hg i hidx hr).ok
  have ho : (c.state.turn k i.θ).ordered := turnW_ordered hfit.ord _
  rintro ⟨x, hx, he⟩
  have hl : (t : ℝ≥0∞) ≤ a.life := hle.trans (min_le_right _ _)
  rcases eq_or_ne x 0 with h0 | h0
  · have h1 : a.η t = a.η 0 := by
      rw [← he, h0, hS.reg.gen.1.1, Complex.ofReal_zero]
    exact ht.ne' (hS.reg.inj hl (bot_le : (0 : ℝ≥0∞) ≤ a.life) h1)
  · obtain ⟨s, hs⟩ := exists_side h0
    exact (hS.visit t ht hl s x hs he.symm).1 (site_of_mark ho hs hx)

theorem heights_of {c : Outward} (hk : 0 < k) (hb : b.valid) (h : St k b u c)
    (hd : c.state.done = false) : c.heights k b u := by
  obtain ⟨hfit, -⟩ := h.live hd
  refine ⟨fun x hx y hy he hq => hfit.shown hb hx hy he hq, fun i hi s x hx hn hq => ?_⟩
  refine hfit.hidden hk hi hx (fun hm => hn ?_) hq
  exact site_of_mark (turnW_ordered hfit.ord _) hx (by rw [turnW_marks]; exact hm)

/-- **The deterministic conclusions.** -/
theorem works_of (hk : flowing k) (hb : b.valid) (hu : u.valid) (hp : Path k b u h) :
    Outward.works k b u h := by
  have hr := result_eq hk hu.2.2 hp
  have he := ended_bound hk hu.2.2 hp
  have hs := hp.st (bound b u)
  unfold Outward.works
  rw [hr]
  refine ⟨he, hs.tame.start, hs.tame.sub, hs.tame.simple, (rec_iff hs.tame.simple hs.tame.start).2 hs.tame.inc,
    fun hc => hs.dead ?_, fun n => ⟨avoids_of (hp.st n) (hp.launch n), heights_of hk.1 hb (hp.st n)⟩⟩
  rcases he with h1 | h1
  · exact h1
  · exact complete_done hc _ h1

end IGBlueprint.Lib.N42_1Fin
