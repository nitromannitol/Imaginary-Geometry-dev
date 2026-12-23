import IGBlueprint.Lib.N56_8FinDefs
import IGBlueprint.Lib.N15_6P
import IGBlueprint.Lib.N62_6FinRid
import IGBlueprint.Lib.N62_6FinGst

/-!
# Node 56.8: a boundary line of a legal word runs along rays

`ready_steps`: the word at the new root is legal when the word of the line is. `chord_stage'` is `N43_4Fin.chord_stage` for every legal
word, also for a root at a step. `rideStep`: near each time in the half-plane the line runs along a ray of its field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (outL limL_eq limR_eq eventually_limL eventually_limR heights_value cum_out tendsto_add_lt tendsto_add_gt)
open IGBlueprint.Lib.N43_2Fin (law_stepsOf)
open IGBlueprint.Lib.N43_4Fin (moved_pieces graph_eq shift_moved)
open IGBlueprint.Lib.N42_1Fin (Reg)

variable {k : ℝ} {b : Steps} {y θ : ℝ}

/-- The heights next to the new root. -/
theorem out_steps (hk : 0 < k) (hb : b.valid) (y : ℝ) (s : Side) :
    outL (N7_1H.stepsOf k (b.word k y 0)).value s 0 = outL b.value s y := by
  cases s
  · refine limL_eq ?_
    have h1 := (tendsto_add_lt y 0).eventually ((zero_add y).symm ▸ eventually_limL hb y)
    filter_upwards [h1, self_mem_nhdsWithin] with x h2 h3
    show (b.word k y 0).heights k x = _
    rw [heights_value hk hb y 0 (ne_of_lt h3) h2.1, h2.2, zero_mul, add_zero, zero_add]; rfl
  · refine limR_eq ?_
    have h1 := (tendsto_add_gt y 0).eventually ((zero_add y).symm ▸ eventually_limR hb y)
    filter_upwards [h1, self_mem_nhdsWithin] with x h2 h3
    show (b.word k y 0).heights k x = _
    rw [heights_value hk hb y 0 (ne_of_gt h3) h2.1, h2.2, zero_mul, add_zero, zero_add]; rfl

/-- The word at the new root is legal. -/
theorem ready_steps (hk : flowing k) (hb : b.valid) (hr : (b.word k y θ).ready) :
    ((N7_1H.stepsOf k (b.word k y 0)).word k 0 θ).ready := by
  have hv := N7_1H.stepsOf_valid k (b.word k y 0)
  refine N42_1Fin.ready_iff.2 ⟨N5_2.word_ordered _ _ _ _, fun s => ?_⟩
  have h1 := cum_out hk.1 hv 0 θ s le_rfl
  have h2 := cum_out hk.1 hb y θ s le_rfl
  rw [mul_zero, add_zero, out_steps hk.1 hb y s] at h1
  rw [mul_zero, zero_add, ← h1] at h2
  have hl := N4_3.lam_pos hk.1
  have h3 : s.sign * lam k ≠ 0 := by cases s <;> simp [Side.sign, hl.ne']
  have h4 := (N42_1Fin.ready_iff.1 hr).2 s
  have h5 := mul_left_cancel₀ h3 h2
  linarith

/-- **The chord of a legal word as a stage.** After `N43_4Fin.chord_stage`. -/
theorem chord_stage' {d : ℕ → ℂ} (hk : flowing k) (hb : b.valid) (hd : denseList hWin d) (hr0 : (b.word k y θ).ready) :
    ∀ᵐ h ∂b.law, ∃ (v : Word) (a : Stage), Reg v a ∧ 0 < a.life ∧ b.line k y θ h = a.path.map (translate y) ∧
      (a.path.finish ≠ pole → ∃ x : ℝ, a.path.finish = realPt x) ∧
      a.interiorPieces (translate y) (geometries hWin d fun i => halfRay k θ b (d i) h) := by
  have hr := ready_steps hk hb hr0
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

/-- **A boundary line of a legal word runs along the rays of its field.** -/
theorem rideStep : RideStep := by
  intro b x θ d hb hd hr
  have hk := flowing_two
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  filter_upwards [chord_stage' hk hb hd hr, N62_6Fin.ae_fine hk hb hdH θ] with h ⟨v, a, h1, h2, h3, h4, h5⟩ h6 t ht hh
  have hT := N5_2.continuous_translate (x : ℂ)
  have hs : (b.line 2 x θ h).Simple := by rw [h3]; exact N62_6Fin.simple_trn (N59_1Fin.reg_simple h1 h2) _
  have hu : (b.line 2 x θ h).trace ⊆ closure half := by
    rw [h3, N30_2Trace.trace_map _ hT]
    rintro _ ⟨p, hp, rfl⟩
    exact N5_2L.translate_closure (Complex.ofReal_im x) (N4_1.trace_path_subset h1.gen hp)
  have hF : N47_2Fin.Pie.Fol half (b.line 2 x θ h).run (N62_6Fin.QC.rays 2 θ b d h) := by
    rw [h3]; exact N62_6Fin.stage_fol h1 h2 h5 fun i n => ⟨(i, n), rfl⟩
  have tr : ∀ r : ℝ, translate (x : ℂ) (realPt r) ∉ half := fun r => by
    have : translate (x : ℂ) (realPt r) = realPt (r + x) := by
      show pt ((r : ℂ) + (x : ℂ)) = pt ((r + x : ℝ) : ℂ)
      push_cast; rfl
    rw [this]; exact N15_6P.realPt_not_half _
  have ht0 : t ≠ 0 := by
    rintro rfl
    have e : (b.line 2 x θ h).run 0 = translate (x : ℂ) (realPt 0) := by
      show (b.line 2 x θ h).start = _
      rw [h3, N6_3Fin.map_start_of hT, N4_3Start.path_start h1.gen]
    exact tr 0 (e ▸ hh)
  have ht1 : t ≠ 1 := by
    rintro rfl
    have e : (b.line 2 x θ h).run 1 = translate (x : ℂ) a.path.finish := by
      show (b.line 2 x θ h).finish = _
      rw [h3, N6_3Fin.map_finish_of hT]
    rw [e] at hh
    by_cases hp : a.path.finish = pole
    · rw [hp] at hh; exact N17_2Comp.pole_not_mem_half hh
    · obtain ⟨r, e'⟩ := h4 hp
      rw [e'] at hh; exact tr r hh
  obtain ⟨j, τ, h7⟩ := N62_6Fin.rides hdH h6 hs hu hF ⟨ht.1.lt_of_ne ht0.symm, ht.2.lt_of_ne ht1⟩ hh
  exact ⟨j, τ, h7.mem, h7.germ⟩

end IGBlueprint.Lib.N56_8Fin
