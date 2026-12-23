import IGBlueprint.Lib.N79_1RulWalFrm

/-!
# `WallStep` (step 1b of 79.1): the frame if the second line is held

As `N79_1RulHld.frame_second`, with the two joints and the position of the lines on the inner edge. `Set2.contact`: if the second line is
held then a common point of the two new lines is their beginning, or it is behind both joints.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint N29_1 N29_2 N29_5Fin N79_1RulHld
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (rail baseRange line_spec between_spec)

variable {I : AnnularCut} {A : Curve} {Y : ℝ}

theorem set_second (hs : I.separated) (P : Arm A I.force I.modulus Y) (h : Tame I A false) :
    ∃ φ φ' s₀ s₀', Set2 I A false (ext (AnnularCut.liftShift A (-1))) (ext A) φ φ' (I.force + fullTurn * (-1 : ℤ)) I.force s₀ s₀' I.driver
      (Y + fullTurn * (-1 : ℤ)) Y := by
  have h2π : 0 < fullTurn := by unfold fullTurn; positivity
  have P' := P.shift (-1)
  have hr := P.range_shift (-1)
  have hb0 : Below (ext A) (deck 1 ∘ ext A) := ⟨h.1.1, h.1.2.1⟩
  have hb : Below (ext (AnnularCut.liftShift A (-1))) (ext A) := by
    have h3 := below_deck_succ P.proper hb0 (-1)
    rw [show (-1 + 1 : ℤ) = 0 by norm_num, deck_zero_comp] at h3
    unfold Below; rw [up_congr hr, down_congr hr]; exact h3
  have h0 : I.driver < I.force := by have := hs.1; linarith
  have h1 : I.force < I.driver + fullTurn := by have := hs.2; linarith
  have hoff := h.2
  simp only [forbidden] at hoff
  rw [if_neg (by decide)] at hoff
  have hsub : ∀ y : ℝ, pt ((y : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A (-1)).trace →
      pt (((y + fullTurn : ℝ) : ℂ) * Complex.I) ∈ A.trace := fun y hy => by
    have := copy_mem P (-1) hy
    rwa [show y - fullTurn * ((-1 : ℤ) : ℝ) = y + fullTurn by push_cast; ring] at this
  obtain ⟨φ, hφ⟩ := rep_shift P (-1)
  have hG : I.gap A false = Gap (ext (AnnularCut.liftShift A (-1))) (ext A) := by unfold Gap; rw [up_congr hr]; rfl
  set A' := AnnularCut.liftShift A (-1) with hA'
  have hstart' : A'.start = pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) := by
    rw [P'.start]; congr 2; push_cast; ring
  -- the two nearest contacts
  set S : Set ℝ := {y ∈ Icc (I.force - fullTurn) I.driver | pt ((y : ℂ) * Complex.I) ∈ A'.trace} with hS
  set S' : Set ℝ := {y ∈ Icc I.driver I.force | pt ((y : ℂ) * Complex.I) ∈ A.trace} with hS'
  have hSn : S.Nonempty := ⟨I.force - fullTurn, ⟨le_rfl, by linarith⟩, hstart' ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hSn' : S'.Nonempty := ⟨I.force, ⟨h0.le, le_rfl⟩, P.start ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hSb : BddAbove S := ⟨I.driver, fun y hy => hy.1.2⟩
  have hSb' : BddBelow S' := ⟨I.driver, fun y hy => hy.1.1⟩
  have hu := (N79_1Rul.closed_base (N79_1Rul.isClosed_trace A') _ _).csSup_mem hSn hSb
  have hv := (N79_1Rul.closed_base (N79_1Rul.isClosed_trace A) _ _).csInf_mem hSn' hSb'
  have eu : I.nearestBase A .right = sSup S := rfl
  have ev : I.nearestBase A .left = sInf S' := rfl
  set u := sSup S
  set v := sInf S'
  have hu1 : u < I.driver := by
    refine lt_of_le_of_ne hu.1.2 fun he => ?_
    refine hoff (u + fullTurn) (Or.inr ⟨by linarith, by linarith⟩) (hsub u hu.2)
  have hv1 : I.driver < v := by
    refine lt_of_le_of_ne hv.1.1 fun he => ?_
    exact hoff v (Or.inl ⟨by linarith, he.ge⟩) hv.2
  have su := N17_2Step.firstTime_spec hu.2
  have sv := N17_2Step.firstTime_spec hv.2
  have nu : ∀ y ∈ uIcc u I.driver, pt ((y : ℂ) * Complex.I) ∈ A'.trace → y = u := fun y hy hyA => by
    rw [uIcc_of_le hu1.le] at hy
    exact le_antisymm (le_csSup hSb ⟨⟨hu.1.1.trans hy.1, hy.2⟩, hyA⟩) hy.1
  have nv : ∀ y ∈ uIcc v I.driver, pt ((y : ℂ) * Complex.I) ∈ A.trace → y = v := fun y hy hyA => by
    rw [uIcc_of_ge hv1.le] at hy
    exact le_antisymm hy.2 (csInf_le hSb' ⟨⟨hy.1, hy.2.trans hv.1.2⟩, hyA⟩)
  have iu := run_im su.1 su.2
  have iv := run_im sv.1 sv.2
  have cu := (line_spec I.driver u).2.1.trans (between_spec hu.2 A'.finish).1.symm
  have cv := (line_spec I.driver v).2.1.trans (between_spec hv.2 A.finish).1.symm
  refine ⟨φ, id, A'.firstTime {pt ((u : ℂ) * Complex.I)}, A.firstTime {pt ((v : ℂ) * Complex.I)},
    frame_of P' P hb (by push_cast; linarith) su.1 sv.1 su.2 sv.2 (by push_cast; linarith [hu.1.1]) hu1 hv1 hv.1.2 ?_ ?_ ?_ ?_
      (Or.inr ?_), ?_, fun _ => rfl, ?_, ?_, hG, hφ, rep_self P, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ⟨?_, ?_⟩, ?_⟩
  · intro s hsI hs0 y hy he
    rw [nu y hy ⟨s, hsI, he⟩, ← su.2] at he
    exact hs0.ne' (P'.simple hsI su.1 he)
  · intro s hsI hs0 y hy he
    rw [nv y hy ⟨s, hsI, he⟩, ← sv.2] at he
    exact hs0.ne' (P.simple hsI sv.1 he)
  · intro x
    show x ∈ (((linePiece I.driver (I.nearestBase A .right)).map _).join
      (A'.between (pt ((I.nearestBase A .right : ℝ) * Complex.I)) A'.finish)).trace ↔ _
    rw [eu, N7_3Fin.trace_join cu, mem_union, line_trace, between_trace P'.simple]
  · intro x
    show x ∈ (((linePiece I.driver (I.nearestBase A .left)).map _).join
      (A.between (pt ((I.nearestBase A .left : ℝ) * Complex.I)) A.finish)).trace ↔ _
    rw [ev, N7_3Fin.trace_join cv, mem_union, line_trace, between_trace P.simple]
  · intro y hy
    exact hoff y (Or.inl ⟨hu.1.1.trans hy.1, hy.2⟩)
  · exact (join_start cu).trans (line_spec I.driver u).1
  · rw [iu]; exact joint_of P' su.1 su.2 nu
  · rw [iv]; exact joint_of P sv.1 sv.2 nv
  · rw [iu]; exact fun y hy => ⟨hu.1.1.trans_lt hy.1, hy.2⟩
  · rw [iv]; exact fun y hy => ⟨hy.1, hy.2.trans_le hv.1.2⟩
  · intro s h2 h3
    obtain ⟨h4, h5⟩ := hit P h2
    rw [iu] at h3
    exact hoff _ (Or.inl ⟨hu.1.1.trans h3.1, h3.2⟩) ⟨s, h4, h5⟩
  · intro s h2 h3
    obtain ⟨h4, h5⟩ := hit P' h2
    rw [iv] at h3
    exact hoff _ (Or.inr ⟨by linarith [h3.1], by linarith [h3.2, hv.1.2]⟩) (hsub _ ⟨s, h4, h5⟩)
  · rw [iu]; exact eu
  · rw [iv]; exact ev
  · intro z hz n hn
    have e1 : ∀ w, w ∈ Gap (ext A') (ext A) → deck 1 w ∈ Gap (ext A) (deck 1 ∘ ext A) := fun w hw => by
      have h3 := (side_deck P.proper (-1) 1 w).1
      have h4 := (side_deck P.proper 0 1 w).2
      rw [show (-1 + 1 : ℤ) = 0 by norm_num, deck_zero_comp] at h3
      rw [zero_add, deck_zero_comp] at h4
      exact ⟨h3.2 (by rw [← up_congr hr]; exact hw.1), h4.2 hw.2⟩
    refine gap_shift P.proper hb0 (e1 z hz) ?_
    have : deck n (deck 1 z) = deck 1 (deck n z) := by simp only [deck]; ring
    rw [this]; exact e1 _ hn

end IGBlueprint.Lib.N79_1RulWal
