import IGBlueprint.Lib.N32_3FinBd

/-!
# Node 34.5, step `SameStep`: the index of the opposite wall

`Gp n`: the region above the line `n` of the opposite ray and below the line `0` of the first ray. Only for one index is this region the
band `Bd` between two consecutive lines. `pin_inj`: if the exponential is injective on `Gp n`, which is not empty, the index is this
one. `pin_comp`: the same if one component of `Gp n` has the image of the band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_3Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {v : ℂ} {d n m : ℤ}

def Gp (e e' : ℂ → PlaneRay) (v : ℂ) (n : ℤ) : Set ℂ := upSet (line (e' v) n) ∩ downSet (line (e v) 0)

def Bd (e e' : ℂ → PlaneRay) (d : ℤ) (v : ℂ) (m : ℤ) : Set ℂ := upSet (line (e' v) m) ∩ downSet (line (e v) (m + d))

theorem bd_eq (m : ℤ) : Bd e e' d v m = Bnd e' e (1 - d) m v := by
  unfold Bd Bnd
  rw [show m + 1 - (1 - d) = m + d by ring]

variable (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d)
include W hv

theorem bd_shift (m : ℤ) {p : ℂ} : p + turn m ∈ Bd e e' d v (n + m) ↔ p ∈ Bd e e' d v n := by
  have h1 := (shift_sides (W.nR v hv) n m p).1
  have h2 := (shift_sides (W.nL v hv) (n + d) m p).2
  rw [show n + d + m = n + m + d by ring] at h2
  exact and_congr h1 h2

theorem bd_open (m : ℤ) : IsOpen (Bd e e' d v m) :=
  (properLine (W.nR v hv) _).sides.1.inter (properLine (W.nL v hv) _).sides.2.1

include hd

theorem bd_ne (m : ℤ) : (Bd e e' d v m).Nonempty := by
  rw [bd_eq]
  exact closure_nonempty_iff.1 ⟨_, lower_wall W.sw hv (alt_symm hd) 0⟩

omit W hv in
theorem mono_r {a b : ℤ} (h : a ≤ b) : downSet (line (e' v) a) ⊆ downSet (line (e' v) b) := hd.mono h

omit W hv in
theorem mono_l {a b : ℤ} (h : a ≤ b) : downSet (line (e v) a) ⊆ downSet (line (e v) b) := (alt_symm hd).mono h

theorem ups {a b : ℤ} (h : a ≤ b) : upSet (line (e' v) b) ⊆ upSet (line (e' v) a) :=
  up_sub (properLine (W.nR v hv) _) (properLine (W.nR v hv) _) (mono_r hd h)

omit hd in
theorem not_both {i : ℤ} {p : ℂ} (h : p ∈ upSet (line (e' v) i)) (h' : p ∈ downSet (line (e' v) i)) : False :=
  not_up_down (W.nR v hv) h (subset_closure h')

/-- The bands are disjoint. -/
theorem bd_disj {a b : ℤ} {p : ℂ} (ha : p ∈ Bd e e' d v a) (hb : p ∈ Bd e e' d v b) : a = b := by
  have key : ∀ {a b : ℤ}, p ∈ Bd e e' d v a → p ∈ Bd e e' d v b → ¬ a < b := fun {a b} ha hb h =>
    not_both W hv hb.1 (mono_r hd (Int.add_one_le_iff.2 h) ((hd a).2 ha.2))
  exact le_antisymm (not_lt.1 (key hb ha)) (not_lt.1 (key ha hb))

theorem gp_le (h : (Gp e e' v n).Nonempty) : n ≤ -d := by
  obtain ⟨p, h1, h2⟩ := h
  by_contra h3
  have h4 := (hd (-d)).2
  rw [neg_add_cancel] at h4
  exact not_both W hv h1 (mono_r hd (by omega) (h4 h2))

theorem bd_sub (h1 : n ≤ m) (h2 : m ≤ -d) : Bd e e' d v m ⊆ Gp e e' v n := fun _ hp =>
  ⟨ups W hv hd h1 hp.1, mono_l hd (by omega) hp.2⟩

/-- **The index from the injectivity of the exponential.** -/
theorem pin_inj (hne : (Gp e e' v n).Nonempty) (hi : InjOn Complex.exp (Gp e e' v n)) : n = -d := by
  refine le_antisymm (gp_le W hv hd hne) (not_lt.1 fun h => ?_)
  obtain ⟨p, hp⟩ := bd_ne W hv hd (-d - 1)
  have h1 : p + turn 1 ∈ Bd e e' d v (-d - 1 + 1) := (bd_shift W hv 1).2 hp
  have h2 := hi (bd_sub W hv hd (by omega) (by omega) hp) (bd_sub W hv hd (by omega) (by omega) h1) (exp_turn p 1).symm
  rw [← h2] at h1
  have := bd_disj W hv hd hp h1
  omega

/-- A component with the image of a band is a band. -/
theorem comp_eq {C : Set ℂ} (hC : IsPreconnected C) (hne : C.Nonempty)
    (h : Complex.exp '' C = Complex.exp '' Bd e e' d v (-d)) : ∃ m, C = Bd e e' d v m := by
  have cov : ∀ p ∈ C, ∃ m, p ∈ Bd e e' d v m := fun p hp => by
    obtain ⟨q, hq, h1⟩ := h.subset (mem_image_of_mem _ hp)
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1.symm
    refine ⟨-d + j, ?_⟩
    rw [show p = q + turn j by rw [hj]; unfold turn fullTurn; push_cast; ring]
    exact (bd_shift W hv j).2 hq
  obtain ⟨p, hp⟩ := hne
  obtain ⟨m, hm⟩ := cov p hp
  have h1 : C ⊆ Bd e e' d v m := by
    refine hC.subset_left_of_subset_union (v := ⋃ i : {i : ℤ // i ≠ m}, Bd e e' d v i) (bd_open W hv m)
      (isOpen_iUnion fun i => bd_open W hv _) ?_ ?_ ⟨p, hp, hm⟩
    · refine disjoint_left.2 fun q hq hq' => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq'
      exact i.2 (bd_disj W hv hd hi hq)
    · intro q hq
      obtain ⟨i, hi⟩ := cov q hq
      by_cases hc : i = m
      · exact Or.inl (hc ▸ hi)
      · exact Or.inr (mem_iUnion.2 ⟨⟨i, hc⟩, hi⟩)
  refine ⟨m, h1.antisymm fun q hq => ?_⟩
  have h2 : Complex.exp q ∈ Complex.exp '' C := by
    rw [h]
    refine ⟨q + turn (-d - m), ?_, exp_turn _ _⟩
    have := (bd_shift W hv (d := d) (-d - m)).2 hq
    rwa [show m + (-d - m) = -d by ring] at this
  obtain ⟨q', hq', h3⟩ := h2
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  have h4 : q' = q + turn j := by rw [hj]; unfold turn fullTurn; push_cast; ring
  have h5 := bd_disj W hv hd (h1 hq') (h4 ▸ (bd_shift W hv j).2 hq)
  have h6 : j = 0 := by omega
  rw [h4, h6] at hq'
  simpa [turn] using hq'

/-- **The index from one component.** -/
theorem pin_comp {C : Set ℂ} (hC : IsComp (Gp e e' v n) C) (h : Complex.exp '' C = Complex.exp '' Bd e e' d v (-d)) :
    n = -d := by
  obtain ⟨p, hp, hCp⟩ := hC
  have hpC : p ∈ C := hCp ▸ mem_connectedComponentIn hp
  obtain ⟨m, hm⟩ := comp_eq W hv hd (hCp ▸ isPreconnected_connectedComponentIn) ⟨p, hpC⟩ h
  have nR := W.nR v hv
  have nL := W.nL v hv
  have hGo : IsOpen (Gp e e' v n) := (properLine nR _).sides.1.inter (properLine nL _).sides.2.1
  have hCG : C ⊆ Gp e e' v n := hCp ▸ connectedComponentIn_subset _ _
  -- a wall of the band is not in the region
  have wall : ∀ q ∈ closure C, q ∉ C → q ∈ range (line (e' v) n) ∨ q ∈ range (line (e v) 0) := fun q hq hqC => by
    by_contra hc
    push Not at hc
    have h1 : q ∈ upSet (line (e' v) n) := by
      have h2 : q ∈ upSet (line (e' v) n) ∪ downSet (line (e' v) n) := by
        rw [(properLine nR _).sides.2.2.2.1]; exact hc.1
      exact h2.resolve_right fun h3 => not_down_up nR h3 (closure_mono (hCG.trans inter_subset_left) hq)
    have h2 : q ∈ downSet (line (e v) 0) := by
      have h2 : q ∈ upSet (line (e v) 0) ∪ downSet (line (e v) 0) := by
        rw [(properLine nL _).sides.2.2.2.1]; exact hc.2
      exact h2.resolve_left fun h3 => not_up_down nL h3 (closure_mono (hCG.trans inter_subset_right) hq)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hGo q ⟨h1, h2⟩
    obtain ⟨r, hr, hrC⟩ := mem_closure_iff.1 hq _ Metric.isOpen_ball (Metric.mem_ball_self hε)
    refine hqC ?_
    have h4 : connectedComponentIn (Gp e e' v n) r = C := by
      rw [hCp] at hrC ⊢
      exact (connectedComponentIn_eq hrC).symm
    rw [← h4]
    exact (convex_ball q ε).isPreconnected.subset_connectedComponentIn hr hb (Metric.mem_ball_self hε)
  have hnm : n ≤ m := not_lt.1 fun h1 => by
    have h2 := hCG hpC
    rw [hm] at hpC
    exact not_both W hv h2.1 (mono_r hd (Int.add_one_le_iff.2 h1) ((hd m).2 hpC.2))
  have hmd : m ≤ -d := gp_le W hv hd ⟨p, by rw [hm] at hpC; exact hpC.1, hp.2⟩
  -- the upper wall
  have hm1 : m = -d := by
    refine le_antisymm hmd (not_lt.1 fun h1 => ?_)
    have h2 : ∀ r, line (e v) (m + d) r ∈ range (line (e v) 0) := by
      refine path_closure (properLine nL (m + d)).cont (closed_line nL 0)
        (W.sw.noRun hv hv _ (properLine nL (m + d)).cont (prj_line nL _ v) n) fun r hr => ?_
      refine (wall _ ?_ ?_).resolve_left hr
      · rw [hm, bd_eq]
        have := upper_wall W.sw hv (alt_symm hd) (c := m) r
        rwa [show m + 1 - (1 - d) = m + d by ring] at this
      · rw [hm]
        exact fun h3 => not_down_up nL h3.2 ((properLine nL _).subset_closure_sides (mem_range_self r)).1
    have h3 := down_sub_of_up (properLine nL 0) (properLine nL (m + d)) (by
      rintro _ ⟨r, rfl⟩
      exact ((properLine nL _).subset_closure_sides (h2 r)).1)
    obtain ⟨q, hq⟩ := bd_ne W hv hd (-d)
    have h4 := hq.2
    rw [neg_add_cancel] at h4
    exact not_both W hv hq.1 (mono_r hd (Int.add_one_le_iff.2 h1) ((hd m).2 (h3 h4)))
  -- the lower wall
  refine (le_antisymm hnm (not_lt.1 fun h1 => ?_)).trans hm1
  have h2 : ∀ r, line (e' v) m r ∈ range (line (e' v) n) := by
    refine path_closure (properLine nR m).cont (closed_line nR n)
      (W.noRun hv hv _ (properLine nR m).cont (prj_line nR _ v) 0) fun r hr => ?_
    refine (wall _ ?_ ?_).resolve_right hr
    · rw [hm, bd_eq]
      exact lower_wall W.sw hv (alt_symm hd) r
    · rw [hm]
      exact fun h3 => not_up_down nR h3.1 ((properLine nR _).subset_closure_sides (mem_range_self r)).2
  have h3 := down_sub_of_down (properLine nR m) (properLine nR n) (by
    rintro _ ⟨r, rfl⟩
    exact ((properLine nR _).subset_closure_sides (h2 r)).2)
  obtain ⟨q, hq⟩ := bd_ne W hv hd n
  exact not_both W hv hq.1 (h3 (mono_r hd (Int.add_one_le_iff.2 h1) ((hd n).2 hq.2)))

end IGBlueprint.Lib.N34_5Fin
