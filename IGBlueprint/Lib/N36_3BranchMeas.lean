import IGBlueprint.Lib.N33_1FinDsk
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N27_3_MeanBoundary
import IGBlueprint.Lib.N35_3InteriorGraph

/-!
# Node 36.3: the branch of the bare word is jointly measurable

The branch of the bare word toward `u` is a measurable function of the pair `(u, h)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin

theorem hd_mem_D {u y : ℂ} (hu : u ∈ H) (hy : y ∈ H) : N33_1Fin.hd u y ∈ D := by
  have hne : y - star u ≠ 0 := sub_star_ne' hu (subset_closure hy)
  rw [mem_D, N33_1Fin.hd, norm_div, div_lt_one (norm_pos_iff.2 hne)]
  have h1 : Complex.normSq (y - u) < Complex.normSq (y - star u) := by
    have h2 : Complex.normSq (y - star u) - Complex.normSq (y - u) = 4 * y.im * u.im := by
      simp [Complex.normSq_apply]; ring
    have h3 : 0 < 4 * y.im * u.im := mul_pos (mul_pos (by norm_num) hy) hu
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

/-- The field of the interior target is jointly measurable in the target and the field. -/
theorem measurable_target_joint (K : ℝ) :
    Measurable fun p : H × HField => diskTargetField K p.1.1 p.2 := by
  have hd1 (u : H) : DifferentiableOn ℂ (localCoord (diskToHalf u.1)) (points dWin) := by
    rw [points_dWin]
    intro z hz
    have e : localCoord (diskToHalf u.1) =ᶠ[𝓝 z] dh u.1 := eventuallyEq_dh hz
    have h1 : DifferentiableAt ℂ (dh u.1) z := by
      unfold dh
      exact ((differentiableAt_const _).sub (differentiableAt_id.mul (differentiableAt_const _))).div
        ((differentiableAt_const _).sub differentiableAt_id) (one_sub_ne hz)
    exact (h1.congr_of_eventuallyEq e).differentiableWithinAt
  have key := N4_6FieldRandom.measurable_pullAdd_family (Ω := H) (U := hWin) (V := dWin)
    (F := fun u => localCoord (diskToHalf u.1)) (G := fun u y => N33_1Fin.hd u.1 y)
    (b := fun _ z => -(chi K) * (π / 2 - 2 * (1 - z).arg)) hd1
    (fun u a ha b hb h => by
      rw [points_dWin] at ha hb
      exact injOn_dh u.2 ha hb (by rwa [localCoord_diskToHalf ha, localCoord_diskToHalf hb] at h))
    (fun u z hz => by
      rw [points_dWin] at hz
      rw [localCoord_diskToHalf hz]
      exact dh_mem u.2 hz)
    (fun _ => by
      rw [points_dWin]
      exact continuousOn_const.mul continuousOn_turn)
    (fun u z hz => by
      rw [points_dWin] at hz
      show N33_1Fin.hd u.1 (localCoord (diskToHalf u.1) z) = z
      rw [localCoord_diskToHalf hz]
      exact hd_dh u.2 (one_sub_ne hz))
    (fun z => by
      have e : {u : H | z ∈ localCoord (diskToHalf u.1) '' points dWin} = {_u | z ∈ H} := by
        ext u
        rw [points_dWin]
        constructor
        · rintro ⟨w, hw, rfl⟩
          show localCoord (diskToHalf u.1) w ∈ H
          rw [localCoord_diskToHalf hw]
          exact dh_mem u.2 hw
        · intro (hz : z ∈ H)
          refine ⟨N33_1Fin.hd u.1 z, hd_mem_D u.2 hz, ?_⟩
          rw [localCoord_diskToHalf (hd_mem_D u.2 hz)]
          exact dh_hd u.2 (sub_star_ne' u.2 (subset_closure hz))
      rw [e]
      exact MeasurableSet.const _)
    (fun z => by
      unfold N33_1Fin.hd
      exact (measurable_const.sub measurable_subtype_coe).div
        (measurable_const.sub (Complex.continuous_conj.measurable.comp measurable_subtype_coe)))
    ((measurable_const.mul (measurable_const.sub (measurable_const.mul
      (Complex.measurable_arg.comp (measurable_const.sub measurable_snd))))))
  exact key

/-- The circle word of the bare word, written out. -/
theorem circular_bare (K : ℝ) (u : ℂ) : Word.bare.circular K u =
    ⟨2 * (u - ((0 : ℝ) : ℂ)).arg,
      [(2 * (u - ((0 : ℝ) : ℂ)).arg, 0, 0), (fullTurn, Word.bare.balance K, 0),
        (2 * (u - ((0 : ℝ) : ℂ)).arg + fullTurn, 0, 0)]⟩ := rfl

theorem harmonic_origin (w : ℝ) (data : List (ℝ × ℝ × ℤ)) (q C : ℝ) :
    (⟨w, data⟩ : CircleWord).harmonic q C 0 =
      C - (w + (data.map fun p => p.2.1 * p.1).sum / 2) / Real.sqrt q := by
  have e : (∑ i : (⟨w, data⟩ : CircleWord).Idx,
      (⟨w, data⟩ : CircleWord).ρ i * (⟨w, data⟩ : CircleWord).v i) =
      (data.map fun p => p.2.1 * p.1).sum :=
    Fin.sum_univ_fun_getElem data fun p => p.2.1 * p.1
  unfold CircleWord.harmonic
  rw [e]
  simp

theorem measurable_some {α : Type} [MeasurableSpace α] :
    Measurable (some : α → Option α) := by
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · have e : (some : α → Option α) ⁻¹' {none} = ∅ := by ext; simp
    rw [e]; exact MeasurableSet.empty
  · rw [preimage_image_eq _ (Option.some_injective α)]; exact hA

theorem measurable_circular_bare (K : ℝ) :
    Measurable fun u : H => Word.bare.circular K u.1 := by
  have hloc : Measurable fun u : H => 2 * (u.1 - ((0 : ℝ) : ℂ)).arg :=
    measurable_const.mul (Complex.measurable_arg.comp (measurable_subtype_coe.sub measurable_const))
  simp only [circular_bare]
  refine measurable_comap_iff.2 (hloc.prodMk (measurable_comap_iff.2 ?_))
  refine Measurable.of_eval fun i => ?_
  match i with
  | 0 => exact measurable_some.comp (hloc.prodMk measurable_const)
  | 1 => exact measurable_const
  | 2 => exact measurable_some.comp ((hloc.add measurable_const).prodMk measurable_const)
  | _ + 3 => exact measurable_const

theorem measurable_constant_bare (K : ℝ) :
    Measurable fun u : H => Word.bare.diskConstant K u.1 := by
  have harg : Measurable fun u : H => (u.1 - ((0 : ℝ) : ℂ)).arg :=
    Complex.measurable_arg.comp (measurable_subtype_coe.sub measurable_const)
  have e : (fun u : H => Word.bare.diskConstant K u.1) = fun u : H =>
      (lam K - 2 * lam K * (u.1 - ((0 : ℝ) : ℂ)).arg / π) - chi K * (π / 2) -
        (0 - (2 * (u.1 - ((0 : ℝ) : ℂ)).arg +
          (Word.bare.balance K * fullTurn) / 2) / Real.sqrt K) := by
    funext u
    unfold Word.diskConstant
    dsimp only
    rw [N27_3.bare_mean_formula K u.2, circular_bare, harmonic_origin]
    simp
  rw [e]
  exact (((measurable_const.sub ((measurable_const.mul harg).div_const _)).sub measurable_const).sub
    (measurable_const.sub (((measurable_const.mul harg).add measurable_const).div_const _)))

/-- The branch of the bare word toward `u` is jointly measurable in `(u, h)`. -/
theorem measurable_branch_bare (K : ℝ) (hK : 0 < K) :
    Measurable fun p : H × HField => radialTarget K .bare p.1.1 p.2 :=
  (N35_3.jointDisk_spec K hK).1.comp
    ((((measurable_constant_bare K).comp measurable_fst).prodMk
      ((measurable_circular_bare K).comp measurable_fst)).prodMk (measurable_target_joint K))

end IGBlueprint.Lib.N36_3
