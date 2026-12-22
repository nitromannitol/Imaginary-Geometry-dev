import IGBlueprint.Lib.N43_2FinChd
import IGBlueprint.Lib.N33_1FinBdWord
import IGBlueprint.Lib.N8_3FinEnd
import IGBlueprint.Lib.N43_3FinWord

/-!
# Node 43.4: the chord from a boundary point as a stage

`chord_stage`: the boundary chord from `y` is the path of a stage moved by `y`; the pieces of the stage in the half-plane are represented
by the rays of the same angle. `height_small`: the condition on the height at a point of the wrong shore.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open IGBlueprint.Lib.N43_2Fin (isProb_law ready_root law_stepsOf frozen27_3 frozen28_3 version)
open IGBlueprint.Lib.N43_1Fin (half_fits half_greenian cell version_of)
open IGBlueprint.Lib.N42_1Fin (Reg)

variable {k θ : ℝ} {b : Steps} {y : ℝ} {d : ℕ → ℂ}

/-- **The pieces of the boundary sample in the translated field.** -/
theorem moved_pieces (hk : flowing k) (hb : b.valid) (hd : denseList hWin d)
    (hr : ((N7_1H.stepsOf k (b.word k y 0)).word k 0 θ).ready) :
    ∀ᵐ h ∂b.law, (boundarySample k θ (N7_1H.stepsOf k (b.word k y 0)) (pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0) h)).interiorPieces
      (translate y) (geometries hWin d fun i => halfRay k θ b (d i) h) := by
  set b' := N7_1H.stepsOf k (b.word k y 0) with hb'
  have hv : b'.valid := N7_1H.stepsOf_valid _ _
  have hP := isProb_law hk hb
  let Y : HField → HField := pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0)
  have hYm : Measurable Y := (N42_1Fin.conf_shift y).meas_pull continuousOn_const
  have hY : b.law.map Y = b'.law := (N40_1Fin.map_start hk.1 hb y).trans (law_stepsOf _).symm
  have hC : conditionalHelpers k θ := cell hk (frozen27_3 k hk).1 (version_of frozen28_3 hk) θ
  have hHt := half_greenian.2.1
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right hHt
  have hSF : SameField (.proper hWin b.mean) k b.law d (fun _ => θ) id fun h i => halfRay k θ b (d i) h :=
    ⟨hk, half_fits hb, hP, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun i => (version hk hb (hd.1 ⟨i, rfl⟩)).2⟩
  have hG : Given b.law (fun _ => ()) id fun _ => b.law := by
    refine ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const, ae_of_all _ fun _ => hP, fun A S _ _ => ?_⟩
    by_cases hA : () ∈ A
    · have e : (fun _ : HField => ()) ⁻¹' A = univ := eq_univ_of_forall fun _ => hA
      rw [e, Measure.restrict_univ, lintegral_const, measure_univ, mul_one]
      congr 1
      ext h; simp [hA]
    · have e : (fun _ : HField => ()) ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun _ => hA
      rw [e, Measure.restrict_empty, lintegral_zero_measure]
      have : {h : HField | () ∈ A ∧ id h ∈ S} = ∅ := eq_empty_of_forall_notMem fun h hh => hA hh.1
      rw [this, measure_empty]
  have e0 : localCoord (translate (y : ℂ)) = fun z => z + (y : ℂ) := rfl
  have e2 : translate (y : ℂ) '' half = half := by
    show translate (y : ℂ) '' (pt '' H) = pt '' H
    rw [image_image]
    show (fun z => pt (z + (y : ℂ))) '' H = _
    rw [← image_image pt (fun z : ℂ => z + (y : ℂ)), N42_1Fin.image_shift]
  have h1 := hC b.law (.proper hWin b.mean) id d (fun h i => halfRay k θ b (d i) h) (fun _ => ())
    (fun _ => b.law) (fun _ => b') (fun _ => translate y) (fun _ _ => 0) Y hSF hd hG hYm.aemeasurable
    (ae_of_all _ fun _ => by
      refine ⟨?_, ?_, ⟨continuousOn_const, fun x _ => ?_⟩, hv, hr, ⟨hYm.aemeasurable, hY⟩, ae_of_all _ fun h => ?_⟩
      · rw [e2]
        refine ⟨N1_2.isRegion_half, N1_2.isRegion_half, ⟨fun x hx => e2 ▸ mem_image_of_mem _ hx, ?_, ?_⟩,
          (N5_2.continuous_translate _).continuousOn, fun x _ _ => ?_⟩
        · exact (Function.LeftInverse.injective (g := translate (-(y : ℂ))) fun q => congrFun (N15_4Fin.translate_back (y : ℂ)) q).injOn
        · exact fun x hx => by rw [e2]; exact hx
        · rw [e0]; fun_prop
      · rw [e2]; exact subset_rfl
      · rw [e0]
        have : deriv (fun z : ℂ => z + (y : ℂ)) x = 1 := by simp
        refine ⟨by rw [this]; exact one_ne_zero, ?_⟩
        rw [this]; simp [cis]
      · show Y h = pullAdd hWin (localCoord (translate (y : ℂ))) (fun _ => -chi k * 0) h
        rw [e0]
        simp only [mul_zero]
        rfl)
  have hne : NeZero (b.law.map fun _ => ()) := ⟨fun h => by
    have h2 := ((Measure.isProbabilityMeasure_map_iff (μ := b.law) (f := fun _ : HField => ())
      aemeasurable_const).2 hP).measure_univ
    rw [h] at h2; simp at h2⟩
  obtain ⟨_, h2⟩ := h1.exists
  exact h2

/-- The graph of a chord depends only on the heights. -/
theorem graph_eq (hk : flowing k) (hb : b.valid) :
    graphPath k ((N7_1H.stepsOf k (b.word k y 0)).word k 0 θ) = graphPath k (b.word k y θ) := by
  have hv : (N7_1H.stepsOf k (b.word k y 0)).valid := N7_1H.stepsOf_valid _ _
  have h1 : paired k ((N7_1H.stepsOf k (b.word k y 0)).word k 0 θ) = paired k (b.word k y θ) := by
    refine N33_1FinBd.paired_eq_of_heights hk.1 (N5_2.word_ordered _ _ _ _) (N5_2.word_ordered _ _ _ _)
      (S := insert 0 ((fun x : ℝ => x + y) ⁻¹' (b.changes : Set ℝ) ∪ ((N7_1H.stepsOf k (b.word k y 0)).changes : Set ℝ))) ?_ fun x hx => ?_
    · exact ((b.changes.finite_toSet.preimage (add_left_injective y).injOn).union (Finset.finite_toSet _)).insert _
    · rw [mem_insert_iff, mem_union, not_or, not_or] at hx
      rw [N5_2Fin.heights_value hk.1 hv 0 θ hx.1 (by rw [add_zero]; exact hx.2.2), N5_2Fin.heights_value hk.1 hb y θ hx.1 hx.2.1, add_zero]
      show (b.word k y 0).heights k x + _ = _
      rw [N5_2Fin.heights_value hk.1 hb y 0 hx.1 hx.2.1, zero_mul, add_zero]
  unfold graphPath FieldGraph
  rw [h1]

theorem shift_moved (y c : ℝ) (h : HField) : shift (pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0) h) c =
    pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => c) h := by
  have hc := N42_1Fin.conf_shift y
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, hc.pull continuousOn_const, hc.pull continuousOn_const]
  simp only [zero_mul, integral_zero, add_zero]
  rw [integral_const_mul]; rfl

/-- **The chord from a boundary point.** -/
theorem chord_stage (hk : flowing k) (hb : b.valid) (hd : denseList hWin d) (hy : y ∉ (b.changes : Set ℝ))
    (hφ : |b.value y + θ * chi k| < lam k) :
    ∀ᵐ h ∂b.law, ∃ (v : Word) (a : Stage), Reg v a ∧ 0 < a.life ∧ b.line k y θ h = a.path.map (translate y) ∧
      (a.path.finish ≠ pole → ∃ x : ℝ, a.path.finish = realPt x) ∧
      a.interiorPieces (translate y) (geometries hWin d fun i => halfRay k θ b (d i) h) := by
  have hr := ready_root hk hb hy hφ
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  set b' := N7_1H.stepsOf k (b.word k y 0) with hb'
  have hv : b'.valid := N7_1H.stepsOf_valid _ _
  let Y : HField → HField := pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0)
  have hYm : Measurable Y := (N42_1Fin.conf_shift y).meas_pull continuousOn_const
  have hY : b.law.map Y = b'.law := (N40_1Fin.map_start hk.1 hb y).trans (law_stepsOf _).symm
  have h1 := N40_1Fin.ae_reg hk hr
  have h2 := ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hr.1) (N8_3Fin.ae_finish hko hr)
  rw [← N15_6.coupled_fst hk.1 hr.1] at h1 h2
  have h3 : ∀ᵐ p ∂coupled k (b'.word k 0 θ), graphPath k (b'.word k 0 θ) p.2 = p.1.path :=
    ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hr.1) (N15_6.fieldGraph_graphPath hk.1 hr.1).2
  have h4 := N43_1Fin.ae_sample hk hv hr
    (Q := fun p => (Reg (b'.word k 0 θ) p.1 ∧ 0 < p.1.life) ∧ (p.1.path.finish ≠ pole → ∃ z : ℂ, p.1.path.finish = pt z ∧
      InteractingSLE.Theorem14.SB.Vq.IsBadPoint _ _ _ _ z) ∧ graphPath k (b'.word k 0 θ) p.2 = p.1.path)
    ((ae_of_ae_map measurable_fst.aemeasurable h1).and ((ae_of_ae_map measurable_fst.aemeasurable h2).and h3))
  rw [← hY] at h4
  filter_upwards [ae_of_ae_map hYm.aemeasurable h4, moved_pieces (θ := θ) hk hb hd hr] with h ⟨⟨g1, g2⟩, g3, g4⟩ g5
  refine ⟨_, _, g1, g2, ?_, fun hf => ?_, g5⟩
  · show (graphPath k (b.word k y θ) (pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => θ * chi k) h)).map (translate y) = _
    rw [← g4, graph_eq hk hb]
    show _ = (graphPath k (b.word k y θ) (shift (pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0) h) (θ * chi k))).map _
    rw [shift_moved]
  · obtain ⟨z, h5, h6⟩ := g3 hf
    refine ⟨z.re, h5.trans (congrArg pt (Complex.ext rfl ?_))⟩
    rw [h6.1]; simp

/-- **The height on the wrong shore.** -/
theorem height_small {K : ℝ} {w : Word} {s : Side} (hK : 8 ≤ K) (hw : w.twoEnded K) (hy : y ∈ s.opp.ray) (hyb : y ∉ w.breaks) :
    |(w.unsigned K).value y + s.θ * chi (dual K)| < lam (dual K) := by
  have hK0 := N43_3Fin.K_pos hK
  have hk := N43_3Fin.dual_flowing hK
  have hl := N4_3.lam_pos hk.1.1
  have hkK : dual K * K = 16 := by unfold dual; field_simp
  have h1 := hw.1.2 s.opp |y| (abs_nonneg y)
  have h2 := hw.2 s.opp |y| (abs_nonneg y)
  unfold avoid at h2
  set c := w.cum s.opp |y| with hc
  have h3 : 0 < dual K * (2 + c) := mul_pos hk.1.1 (by linarith)
  have h4 : dual K * (2 + c) < 8 := by nlinarith [hk.1.1]
  have h5 := N43_3Fin.period_dual (dual K) hk.1.1
  have h6 : π * chi (dual K) = (4 - dual K) / 2 * lam (dual K) := by
    have : period (dual K) = 2 * π * chi (dual K) := rfl
    rw [this] at h5; linarith
  have h7 : (w.unsigned K).value y + s.θ * chi (dual K) = s.sign * ((dual K * (2 + c) / 4 - 1) * lam (dual K)) := by
    rw [N43_3Fin.value_unsigned hw.1.1 hy hyb, N43_3Fin.lam_K hK0]
    have e1 : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
    have e2 : s.θ * chi (dual K) = -s.sign / 2 * (π * chi (dual K)) := by unfold Side.θ; ring
    rw [e1, e2, h6]; ring
  have h8 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  rw [h7, abs_mul, h8, one_mul, abs_mul, abs_of_pos hl]
  have h9 : |dual K * (2 + c) / 4 - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  nlinarith

end IGBlueprint.Lib.N43_4Fin
