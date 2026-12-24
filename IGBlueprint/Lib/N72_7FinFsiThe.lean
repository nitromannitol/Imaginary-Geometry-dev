import InteractingSLE.Foundations.Topology.ThetaCurve

/-!
# Node 72.7, `SideStep`: an arc has two sides

`theta_free`: three disjoint connected subsets of the half-plane which have a boundary point of the half-plane in their closures are given, and an arc in
the half-plane. If two of the sets contain arcs with the ends of the given arc, then the closure of the third set does not meet the open arc.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Bornology Topology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N72_7Fin.Fot.The

/-- The closed lower half-plane. -/
def Low : Set ℂ := {z | z.im ≤ 0}

theorem low_conn : IsPreconnected Low := (convex_halfSpace_im_le 0).isPreconnected

theorem low_unb : ¬ IsBounded Low := fun h => by
  obtain ⟨M, hM⟩ := h.subset_closedBall 0
  have h1 : ((|M| + 1 : ℝ) : ℂ) ∈ Low := by simp [Low]
  have h2 := hM h1
  rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h2
  linarith [le_abs_self (|M| + 1), le_abs_self M]

/-- A connected set with a boundary point is outside. -/
theorem outside {S J : Set ℂ} (hS : IsPreconnected S) (hc : (closure S ∩ Low).Nonempty) (hJ : Disjoint J Low) (hd : Disjoint S J) :
    S ⊆ jordanOut J := by
  obtain ⟨x, hx, hl⟩ := hc
  have h1 : IsPreconnected (insert x S) := hS.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
  have h2 : IsPreconnected (insert x S ∪ Low) := h1.union x (mem_insert _ _) hl low_conn
  have h3 : insert x S ∪ Low ⊆ Jᶜ := by
    rintro z ((rfl | hz) | hz)
    · exact fun h => disjoint_left.1 hJ h hl
    · exact fun h => disjoint_left.1 hd hz h
    · exact fun h => disjoint_left.1 hJ h hz
  exact ((subset_insert _ _).trans subset_union_left).trans
    (subset_jordanOut_of_not_isBounded h2 h3 fun h => low_unb (h.subset subset_union_right))

/-- **An arc has two sides.** -/
theorem theta_free {P Q D : Set ℂ} {α β γ : ℝ → ℂ} {a b : ℂ} (hP : IsPreconnected P) (hQ : IsPreconnected Q) (hD : IsPreconnected D)
    (cP : (closure P ∩ Low).Nonempty) (cQ : (closure Q ∩ Low).Nonempty) (cD : (closure D ∩ Low).Nonempty)
    (lP : Disjoint P Low) (lQ : Disjoint Q Low) (lγ : Disjoint (arc γ) Low)
    (hPQ : Disjoint P Q) (hPD : Disjoint P D) (hQD : Disjoint Q D)
    (gP : Disjoint P (arc γ)) (gQ : Disjoint Q (arc γ)) (gD : Disjoint D (arc γ))
    (hα : IsArcFrom α a b) (hβ : IsArcFrom β a b) (hγ : IsArcFrom γ a b) (iα : arcInt α ⊆ P) (iβ : arcInt β ⊆ Q) :
    ∀ z ∈ arcInt γ, z ∉ closure D := by
  have ha : a ∈ arc γ := hγ.left_mem
  have hb : b ∈ arc γ := hγ.right_mem
  have sα : arc α ⊆ P ∪ arc γ := fun z hz => by
    rcases hα.mem_arc hz with h | rfl | rfl
    exacts [Or.inl (iα h), Or.inr ha, Or.inr hb]
  have sβ : arc β ⊆ Q ∪ arc γ := fun z hz => by
    rcases hβ.mem_arc hz with h | rfl | rfl
    exacts [Or.inl (iβ h), Or.inr ha, Or.inr hb]
  have e1 : arc α ∩ arc β ⊆ {a, b} := by
    rintro z ⟨h1, h2⟩
    rcases hα.mem_arc h1 with h | h
    · rcases sβ h2 with h3 | h3
      · exact absurd h3 (disjoint_left.1 hPQ (iα h))
      · exact absurd h3 (disjoint_left.1 gP (iα h))
    · exact h
  have e2 : arc α ∩ arc γ ⊆ {a, b} := by
    rintro z ⟨h1, h2⟩
    rcases hα.mem_arc h1 with h | h
    · exact absurd h2 (disjoint_left.1 gP (iα h))
    · exact h
  have e3 : arc β ∩ arc γ ⊆ {a, b} := by
    rintro z ⟨h1, h2⟩
    rcases hβ.mem_arc h1 with h | h
    · exact absurd h2 (disjoint_left.1 gQ (iβ h))
    · exact h
  have lα : Disjoint (arc α) Low := (lP.union_left lγ).mono_left sα
  have lβ : Disjoint (arc β) Low := (lQ.union_left lγ).mono_left sβ
  have key : ∀ {S J : Set ℂ}, S ⊆ jordanIn J → S ⊆ jordanOut J → S.Nonempty → False := fun h1 h2 ⟨z, hz⟩ =>
    disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) (h1 hz) (h2 hz)
  have hJ := isJordanCurve_arc_union hα hβ e1
  have hin : arcInt γ ⊆ jordanIn (arc α ∪ arc β) := by
    rcases exists_arcInt_subset_jordanIn hα hβ hγ e1 e2 e3 with h | h | h
    · exact h
    · exact (key h (iα.trans (outside hP cP (lβ.union_left lγ) (((hPQ.union_right gP).mono_right sβ).union_right gP))) nonempty_arcInt).elim
    · exact (key h (iβ.trans (outside hQ cQ (lα.union_left lγ) (((hPQ.symm.union_right gQ).mono_right sα).union_right gQ))) nonempty_arcInt).elim
  have hout := outside hD cD (lα.union_left lβ) (((hPD.symm.union_right gD).mono_right sα).union_right ((hQD.symm.union_right gD).mono_right sβ))
  intro z hz hc
  have h1 := hin hz
  have h2 : IsOpen (jordanIn (arc α ∪ arc β)) := (InteractingSLE.WangWu.JordanSides hJ).1
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hc _ h2 h1
  exact disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw1 (hout hw2)

end IGBlueprint.Lib.N72_7Fin.Fot.The
