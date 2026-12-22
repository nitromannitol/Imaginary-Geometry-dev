import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4_MeshLast

/-!
# Node 27.4: the rational turn read is the pair lift at the two boundary points (card 31)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

theorem turn_read {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}
    {q : ℚ} {y : ℝ} (hy : |y| < 2) (hne : y ≠ 0)
    (hc : ContinuousOn (localRec_Fext Ψ j w) (closure (halfDisk 2)))
    (hi : InjOn (localRec_Fext Ψ j w) (closure (halfDisk 2)))
    (hd : DifferentiableOn ℂ (localRec_Fext Ψ j w) (halfDisk 2))
    (hl : Lift (halfDisk 2) (localRec_Fext Ψ j w) (localRec_arg Ψ j w))
    (hyq : localRec_Fext Ψ j w y = value ((Ψ w).2.run q))
    (h0 : localRec_Fext Ψ j w 0 = value ((Ψ w).2.run (localRec_tRec Ψ j w)))
    {T : ℂ → ℂ → ℝ} (hT : PairLift (closure (halfDisk 2)) (localRec_Fext Ψ j w) T)
    (ht : ∀ z ∈ halfDisk 2, Tendsto (T z) (𝓝[≠] z) (𝓝 (localRec_arg Ψ j w z))) :
    localRec_turnLift Ψ j w q = T y 0 := by
  have hcl : closure (halfDisk 2) = N27_4CapBoundary.closedHalf 2 := closure_halfDisk_eq two_pos
  have hopen : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hconv : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hnormy : ‖(y : ℂ)‖ = |y| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hyC : (y : ℂ) ∈ closure (halfDisk 2) := by
    rw [hcl]; exact ⟨by simp, by rw [hnormy]; exact hy.le⟩
  have h0C : (0 : ℂ) ∈ closure (halfDisk 2) := by rw [hcl]; exact ⟨by simp, by simp⟩
  have hIU : Complex.I ∈ halfDisk 2 := by
    refine ⟨?_, ?_⟩
    · change 0 < Complex.I.im; simp
    · rw [mem_ball_zero_iff, Complex.norm_I]; norm_num
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hne
  have hinv : localRec_invExt Ψ j w (value ((Ψ w).2.run q)) = (y : ℂ) := by
    rw [← hyq]
    exact invExt_Fext (by rw [← hcl]; exact hc) (by rw [← hcl]; exact hi) (by rw [← hcl]; exact hyC)
  obtain ⟨ℓ, hℓ⟩ := N27_4LandingAngle.exists_diagLift (f := localRec_Fext Ψ j w)
    (α := localRec_arg Ψ j w) (U := halfDisk 2) (K := {(y : ℂ)}) (C := closure (halfDisk 2))
    (a := Complex.I) (c := 0) hopen hconv hIU (singleton_subset_iff.2 hyC) h0C hl hd
    (hi.mono subset_closure) hc subset_closure (singleton_subset_iff.2 hyC) h0C
    (fun z hz h => by
      rw [mem_singleton_iff] at hz
      subst hz
      exact hy0 (hi hyC h0C h))
  let P : ℝ → ℂ × ℂ := fun t =>
    (((1 - t : ℝ) : ℂ) * Complex.I + (t : ℂ) * (y : ℂ), ((1 - t : ℝ) : ℂ) * Complex.I)
  have him₁ : ∀ t : ℝ, (P t).1.im = 1 - t := fun t => by simp [P]
  have him₂ : ∀ t : ℝ, (P t).2.im = 1 - t := fun t => by simp [P]
  have hU₂ : ∀ t : ℝ, 0 ≤ t → t < 1 → (P t).2 ∈ halfDisk 2 := fun t ht0 ht1 => by
    refine ⟨?_, ?_⟩
    · change 0 < (P t).2.im; rw [him₂]; linarith
    · rw [mem_ball_zero_iff]
      change ‖((1 - t : ℝ) : ℂ) * Complex.I‖ < 2
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hU₁ : ∀ t : ℝ, 0 ≤ t → t < 1 → (P t).1 ∈ halfDisk 2 := fun t ht0 ht1 => by
    refine ⟨?_, ?_⟩
    · change 0 < (P t).1.im; rw [him₁]; linarith
    · rw [mem_ball_zero_iff]
      change ‖((1 - t : ℝ) : ℂ) * Complex.I + (t : ℂ) * (y : ℂ)‖ < 2
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, hnormy, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ 1 - t by linarith), Real.norm_of_nonneg ht0]
      have h1 : t * |y| ≤ t * 2 := mul_le_mul_of_nonneg_left hy.le ht0
      linarith
  have hP1 : P 1 = ((y : ℂ), 0) := by simp [P]
  have hPmem : MapsTo P (Icc 0 1) (N27_4LandingAngle.Pairs (halfDisk 2) {(y : ℂ)} 0) := by
    intro t htI
    rcases htI.2.lt_or_eq with h1 | h1
    · exact Or.inl ⟨hU₁ t htI.1 h1, hU₂ t htI.1 h1⟩
    · subst h1
      rw [hP1]
      exact Or.inr ⟨rfl, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun t => ℓ (P t) := ⟨_, rfl⟩
  have hPc : Continuous P := by
    simp only [P]; fun_prop
  have hAc : ContinuousOn A (Icc 0 1) := by rw [hA]; exact hℓ.cont.comp hPc.continuousOn hPmem
  have hA0 : A 0 = localRec_arg Ψ j w Complex.I := by
    have hP0 : P 0 = (Complex.I, Complex.I) := by simp [P]
    rw [hA]
    change ℓ (P 0) = _
    rw [hP0]
    exact hℓ.diag _ hIU
  have hA1 : A 1 = T y 0 := by
    rw [hA]
    change ℓ (P 1) = _
    rw [hP1]
    exact (N27_4LandingAngle.pairLift_eq (K' := closure (halfDisk 2)) hopen hconv hIU
      subset_closure Subset.rfl hT ht hℓ (singleton_subset_iff.2 hyC) rfl h0C hy0).symm
  have hgrid : ∀ z ∈ halfDisk 2, localRec_Fgrid Ψ j w z = localRec_Fext Ψ j w z := fun z hz => by
    have hev : ∀ᶠ r : ℕ in atTop, localRec_Fext Ψ j w (gridPt r z) =
        localRec_F Ψ j w (gridPt r z) :=
      ((tendsto_gridPt z).eventually (hopen.mem_nhds hz)).mono fun r hr => if_pos hr.1
    have hlim : Tendsto (fun r : ℕ => localRec_Fext Ψ j w (gridPt r z)) atTop
        (𝓝 (localRec_Fext Ψ j w z)) :=
      (hd.continuousOn.continuousAt (hopen.mem_nhds hz)).tendsto.comp (tendsto_gridPt z)
    exact (hlim.congr' hev).limUnder_eq
  have hzq : localRec_Fext Ψ j w y = value ((Ψ w).2.run q) := hyq
  have key := mesh_last (a := A) (d := fun N m =>
    if m = N + 1 then
      (value ((Ψ w).2.run (localRec_tRec Ψ j w)) - value ((Ψ w).2.run q)) / (0 - (y : ℂ))
    else
      (localRec_Fgrid Ψ j w (P (((m : ℝ) + 1) / ((N : ℝ) + 2))).2 -
          localRec_Fgrid Ψ j w (P (((m : ℝ) + 1) / ((N : ℝ) + 2))).1) /
        ((P (((m : ℝ) + 1) / ((N : ℝ) + 2))).2 - (P (((m : ℝ) + 1) / ((N : ℝ) + 2))).1)) hAc
    (fun N m hm => by
      by_cases hmN : m = N + 1
      · have h1 : ((m : ℝ) + 1) / ((N : ℝ) + 2) = 1 := by
          rw [hmN]; push_cast
          rw [div_eq_one_iff_eq (by positivity)]; ring
        rw [if_pos hmN, h1, hA]
        change ArgOf (ℓ (P 1)) _
        have h2 := hℓ.arg (P 1) (hPmem ⟨zero_le_one, le_rfl⟩)
        rw [hP1] at h2 ⊢
        rw [N27_4LandingAngle.dd_of_ne' hy0, h0, hzq] at h2
        exact h2
      · set t : ℝ := ((m : ℝ) + 1) / ((N : ℝ) + 2) with htdef
        have ht0 : 0 < t := by positivity
        have ht1 : t < 1 := by
          have hm' : m ≤ N := by omega
          rw [htdef, div_lt_one (by positivity)]
          have : (m : ℝ) ≤ N := by exact_mod_cast hm'
          linarith
        have hne12 : (P t).1 ≠ (P t).2 := fun h => by
          have h' : (t : ℂ) * (y : ℂ) = 0 := by
            have := h
            change ((1 - t : ℝ) : ℂ) * Complex.I + (t : ℂ) * (y : ℂ) = ((1 - t : ℝ) : ℂ) * Complex.I at this
            exact add_left_cancel (this.trans (add_zero _).symm)
          exact (mul_ne_zero (Complex.ofReal_ne_zero.2 ht0.ne') hy0) h'
        rw [if_neg hmN, hgrid _ (hU₂ t ht0.le ht1), hgrid _ (hU₁ t ht0.le ht1), hA]
        have h2 := hℓ.arg (P t) (hPmem ⟨ht0.le, ht1.le⟩)
        rwa [N27_4LandingAngle.dd_of_ne' hne12] at h2)
  rw [hA0, hA1] at key
  unfold localRec_turnLift
  dsimp only
  rw [hinv]
  exact key

end IGBlueprint.Lib.N27_4
