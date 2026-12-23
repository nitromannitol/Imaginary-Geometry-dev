import IGBlueprint.Lib.N48_3FinCelGeo
import IGBlueprint.Lib.N48_2FinFwd
import IGBlueprint.Lib.N17_3FinComp
import IGBlueprint.Lib.N48_3FinCur

/-!
# Node 48.3, the last clause: the detached labels of a cut

`det_iff`: a label off the cut is detached if and only if it is not in the exterior. `cell_eq`: its component in the coordinates.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_2Fin (Cut Ex Fc vp Ex_comp)
open IGBlueprint.Lib.N29_4Fin (Kf Kf_subset)

variable {A : Curve} {y : ℂ}

theorem pre_eq (h : Cut A) : half \ A.trace = pt '' (H \ (vp A).track 1) := by
  ext p
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hn⟩
    exact ⟨w, ⟨hw, fun h1 => hn (h.mem_track.1 h1)⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, fun h1 => hn (h.mem_track.2 h1)⟩

theorem mem_free (h : Cut A) (hy : y ∈ H) (hn : pt y ∉ A.trace) : y ∈ H \ (vp A).track 1 := ⟨hy, fun h1 => hn (h.mem_track.1 h1)⟩

/-- The component of a label in the coordinates. -/
theorem cell_eq (h : Cut A) (hy : y ∈ H) (hn : pt y ∉ A.trace) : A.offCell y = pt '' connectedComponentIn (H \ (vp A).track 1) y := by
  unfold Curve.offCell
  rw [pre_eq h]
  exact (N17_3Fin.pt_comp (mem_free h hy hn)).symm

theorem ex_bdd (h : Cut A) : ¬ Bornology.IsBounded (Ex A) := by
  rw [h.ex]
  intro hb
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : NNReal)) (b := 1)).exists_bound_of_continuousOn h.valid.1.continuousOn
  have h1 : Kf (vp A) 1 ⊆ Metric.closedBall 0 (max M 0) := Kf_subset (le_max_right _ _) fun s hs => (hM s ⟨bot_le, hs⟩).trans (le_max_left _ _)
  have h2 : Bornology.IsBounded H := (hb.union (Metric.isBounded_closedBall.subset h1)).subset fun z hz => by
    by_cases h3 : z ∈ Kf (vp A) 1
    · exact .inr h3
    · exact .inl ⟨hz, h3⟩
  obtain ⟨R, hR⟩ := h2.exists_norm_le
  have h3 := hR (((|R| + 1 : ℝ) : ℂ) * Complex.I) (by
    show 0 < (((|R| + 1 : ℝ) : ℂ) * Complex.I).im
    simp; positivity)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  linarith [le_abs_self R]

/-- **The detached labels are the labels off the exterior.** -/
theorem det_iff (h : Cut A) (hy : y ∈ H) (hn : pt y ∉ A.trace) : A.detachedAt y ↔ y ∉ Ex A := by
  obtain ⟨z, hz⟩ := Ex_comp h
  have hm := mem_free h hy hn
  have h0 : pt y ∈ half \ A.trace := ⟨⟨y, hy, rfl⟩, hn⟩
  unfold Curve.detachedAt
  rw [cell_eq h hy hn, pole_closure_iff, not_not]
  constructor
  · rintro ⟨-, hb⟩ h1
    rw [hz] at h1
    rw [← connectedComponentIn_eq h1, ← hz] at hb
    exact ex_bdd h hb
  · refine fun h1 => ⟨h0, ?_⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : NNReal)) (b := 1)).exists_bound_of_continuousOn h.valid.1.continuousOn
    have h2 : Kf (vp A) 1 ⊆ Metric.closedBall 0 (max M 0) := Kf_subset (le_max_right _ _) fun s hs => (hM s ⟨bot_le, hs⟩).trans (le_max_left _ _)
    refine Metric.isBounded_closedBall.subset fun w hw => h2 ?_
    by_contra hk
    have hw1 : w ∈ Ex A := by rw [h.ex]; exact ⟨(connectedComponentIn_subset _ _ hw).1, hk⟩
    rw [hz] at hw1 h1
    refine h1 ?_
    rw [connectedComponentIn_eq hw1, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hm

end IGBlueprint.Lib.N48_3Fin
