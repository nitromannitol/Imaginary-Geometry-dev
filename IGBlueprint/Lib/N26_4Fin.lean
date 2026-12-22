import IGBlueprint.Lib.N26_4FinSeed
import IGBlueprint.Lib.N26_1Final
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.S21Entrance

/-!
# Node 26.4: the deterministic ordinary seed

The zero-boundary field on the unit disk with an ordinary ray from zero, stopped at the exit from
the disk of radius one half. `hidden`: given the stopped trace every integer has positive
probability, and the plateau reading is a lattice mixture of one Gaussian law, which is not normal.
`n26_4`: node 26.4, without hypotheses on other nodes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_4Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N26_3Fin
  LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

/-! ### The disk and its windows -/

theorem disk_data : properData dWin 0 := by
  refine ⟨⟨?_, N21_1Pair.diskWin_admissible⟩, ?_, ?_, ?_, ?_⟩
  · rw [points_dWin]; exact ⟨0, Metric.mem_ball_self one_pos⟩
  · rw [points_dWin]
    exact ⟨⟨0, Metric.mem_ball_self one_pos⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  · rw [points_dWin]; exact Metric.mem_ball_self one_pos
  · intro h
    have h1 : (1 : ℂ) ∈ points dWin := by rw [h]; exact mem_univ _
    rw [points_dWin] at h1
    have h2 := mem_ball_zero_iff.1 h1
    rw [norm_one] at h2
    exact lt_irrefl _ h2
  · exact InnerProductSpace.harmonicOnNhd_const 0

theorem points_ball (ρ : ℝ) : points (ballWin 0 ρ) = Metric.ball 0 ρ :=
  Metric.isOpen_ball.interior_eq

theorem ball_exit {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : exitWindow (ballWin 0 ρ) dWin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [points_ball]; exact Metric.mem_ball_self h0
  · rw [points_ball]
    exact ⟨⟨0, Metric.mem_ball_self h0⟩, (convex_ball (0 : ℂ) ρ).isPreconnected⟩
  · rw [points_ball, closure_ball _ h0.ne']; exact isCompact_closedBall _ _
  · rw [points_ball, closure_ball _ h0.ne', points_dWin]
    exact Metric.closedBall_subset_ball h1

theorem half_exit : exitWindow halfWin dWin := ball_exit (by norm_num) (by norm_num)

theorem closure_half : closure (points halfWin) = Metric.closedBall 0 (1/2) := by
  show closure (points (ballWin 0 (1/2))) = _
  rw [points_ball, closure_ball _ (by norm_num)]

/-- A plateau near the closed half disk is one near a larger disk. -/
theorem wider {g : ℂ → ℝ} (hg : plateau (Metric.closedBall 0 (1/2)) dWin g 1) :
    ∃ ρ : ℝ, 1 / 2 < ρ ∧ ρ < 1 ∧ plateau (closure (points (ballWin 0 ρ))) dWin g 1 := by
  obtain ⟨h1, h2, h3, W, hW, hKW, hgW⟩ := hg
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall (0 : ℂ) (1/2)).exists_cthickening_subset_open hW hKW
  have h4 : 0 < min δ (1/4) := lt_min hδ (by norm_num)
  refine ⟨1/2 + min δ (1/4), by linarith, ?_, h1, h2, h3, W, hW, ?_, hgW⟩
  · have := min_le_right δ (1/4); linarith
  · rw [points_ball, closure_ball _ (by linarith)]
    refine Subset.trans ?_ hδW
    rw [cthickening_closedBall hδ.le (by norm_num)]
    exact Metric.closedBall_subset_closedBall (by linarith [min_le_left δ (1/4)])

/-- The charge of a plateau lies off the plateau. -/
theorem charge_off {K : Set ℂ} {U : Window} {g : ℂ → ℝ} {c : ℝ} (hg : plateau K U g c) :
    Disjoint (tsupport (negLap g)) K := by
  obtain ⟨-, -, -, W, hW, hKW, hgW⟩ := hg
  have h : tsupport (negLap g) ⊆ Wᶜ := by
    refine closure_minimal (fun z hz hzW => hz ?_) hW.isClosed_compl
    refine negLap_harmonic ((InnerProductSpace.harmonicAt_congr_nhds ?_).2
      (InnerProductSpace.harmonicAt_const c))
    filter_upwards [hW.mem_nhds hzW] with w hw using hgW hw
  exact disjoint_left.2 fun z h1 h2 => h h1 (hKW h2)

/-! ### The stopped pair -/

section Half

variable {k : ℝ}

theorem half_spec (hk : flowing k) :
    ExitPrescription (Seed.flow k 0 0) 0 halfWin (halfExit (Seed.flow k 0 0)) :=
  exitJoint_spec
    ((N22_1Fin.n22_1_of _ dWin 0 (flow_good k hk) disk_data).1 halfWin half_exit).1.exists

theorem half_posterior (hk : flowing k) {g : ℂ → ℝ}
    (hg : plateau (Metric.closedBall 0 (1/2)) dWin g 1) :
    BankPosterior (halfExit (Seed.flow k 0 0)) (fun e => e.exitTime halfWin)
      (Seed.flow k 0 0).r 0 g := by
  obtain ⟨ρ, h1, h2, hgρ⟩ := wider hg
  rw [flow_r k hk]
  refine (n26_1_of (@IGBlueprint.n21_2) k hk dWin 0 disk_data).1 halfWin (ballWin 0 ρ)
    half_exit (ball_exit (by linarith) h2) ⟨half_exit.2.2.1, ?_⟩ _
    (geometricExit_exit half_exit (half_spec hk)) g hgρ
  rw [closure_half, points_ball]
  exact Metric.closedBall_subset_ball h1

theorem half_label (hk : flowing k) :
    AEMeasurable halfCurve (halfExit (Seed.flow k 0 0)) ∧
      AEMeasurable halfIndex (halfExit (Seed.flow k 0 0)) := by
  obtain ⟨g, hg⟩ := exists_plateau (U := dWin) (isCompact_closedBall (0 : ℂ) (1/2))
    (by rw [points_dWin]; exact Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨M, -, K, hK, -⟩ := half_posterior hk hg
  exact ⟨hK.1, measurable_fst.comp_aemeasurable hK.2.1⟩

/-- The stopped trace is a closed subset of the closed half disk. -/
theorem half_trace (hk : flowing k) : ∀ᵐ z ∂(halfExit (Seed.flow k 0 0)).map halfCurve,
    IsClosed z.finiteTrace ∧ z.finiteTrace ⊆ Metric.closedBall 0 (1/2) := by
  have hJ := half_spec hk
  have hprob := hJ.1.1
  refine ae_push (stdAe_pair (ae_good hJ)) (half_label hk).1
    (q := fun z : Curve => IsClosed z.finiteTrace ∧ z.finiteTrace ⊆ Metric.closedBall 0 (1/2)) ?_
  filter_upwards [ae_adm hJ] with x hx
  show IsClosed (x.1.prefixTo (x.1.exitTime halfWin)).finiteTrace ∧
    (x.1.prefixTo (x.1.exitTime halfWin)).finiteTrace ⊆ Metric.closedBall 0 (1/2)
  rw [finiteTrace_prefix (hx.geometricTo_le le_rfl)]
  exact ⟨(compact_trace (starts_of_adm hx) _).isClosed,
    (hx.trace_subset half_exit.1 le_rfl).trans closure_half.subset⟩

/-- **The hidden integer.** -/
theorem hidden (hk : flowing k) : HiddenIndex (Seed.flow k 0 0) false := by
  refine ⟨exists_plateau (isCompact_closedBall _ _)
    (by rw [points_dWin]; exact Metric.closedBall_subset_ball (by norm_num)), fun g hg => ?_⟩
  have hJ := half_spec hk
  have hprob := hJ.1.1
  have hadm : ZBAdmissible dWin := disk_data.1.2
  obtain ⟨hZ, hN⟩ := half_label hk
  obtain ⟨M, hM, K₀, hK₀, hB⟩ := half_posterior hk hg
  let f : zsSub (dWin : Set ℂ) := ⟨g, zs_plateau hg⟩
  have hY : AEMeasurable (fun x : ExitPair dWin => x.2 (cmTestOn f)) (halfExit (Seed.flow k 0 0)) :=
    apply_aemeasurable measurable_snd.aemeasurable _
  have main := hidden_of_posterior (S := Curve.finiteTrace) (stdAe_pair (ae_good hJ)) hadm
    disk_data.1.1 measurable_snd.aemeasurable hZ hN f (r_pos (flow_good k hk))
    ((half_trace hk).mono fun z hz => hz.1) hM hK₀ hB
  have e : (fun x : ExitPair dWin => (((if false = true then (-1 : ℤ) else 1) * halfIndex x,
      ((if false = true then (-1 : ℤ) else 1 : ℤ) : ℝ) * x.2 (asTest dWin (negLap g))) : ℤ × ℝ)) =
      fun x => (halfIndex x, x.2 (cmTestOn f)) := by
    funext x
    rw [show asTest dWin (negLap g) = cmTestOn f from asTest_negLap f]
    simp
  show Conditional _ _ (fun x : ExitPair dWin => (((if false = true then (-1 : ℤ) else 1) *
    halfIndex x, ((if false = true then (-1 : ℤ) else 1 : ℤ) : ℝ) *
      x.2 (asTest dWin (negLap g))) : ℤ × ℝ)) _
  rw [e]
  refine ⟨_, given_condDistrib hZ (hN.prodMk hY), ?_⟩
  filter_upwards [main, half_trace hk] with z h1 h2
  exact ⟨h1.1, (charge_off hg).mono_right h2.2, h1.2⟩

/-- Every label is charged. -/
theorem half_pos (hk : flowing k) (i : ℤ) : 0 < halfExit (Seed.flow k 0 0) {x | halfIndex x = i} := by
  obtain ⟨⟨g, hg⟩, -⟩ := hidden hk
  have hprob := (half_spec hk).1.1
  obtain ⟨M, -, K₀, hK₀, hB⟩ := half_posterior hk hg
  have hm : MeasurableSet {y : ℤ × Fld dWin | y.1 = i} :=
    measurable_fst (measurableSet_singleton i)
  have h1 := hK₀.2.2.2.2 univ _ MeasurableSet.univ hm
  rw [preimage_univ, Measure.restrict_univ] at h1
  have h2 : {x : ExitPair dWin | halfIndex x = i} = {x | halfCurve x ∈ univ ∧
      (halfIndex x, M x) ∈ {y : ℤ × Fld dWin | y.1 = i}} := by
    ext x; exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  rw [h2]
  refine lt_of_lt_of_eq ?_ h1.symm
  have h3 : AEMeasurable (fun x => K₀ (halfCurve x) {y | y.1 = i}) (halfExit (Seed.flow k 0 0)) :=
    ((Measure.measurable_coe hm).comp_aemeasurable hK₀.2.2.1).comp_aemeasurable hK₀.1
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h4 := (lintegral_eq_zero_iff' h3).1 h0
  obtain ⟨x, h5, h6⟩ := (h4.and (ae_of_ae_map hK₀.1 hB)).exists
  obtain ⟨M₀, -, h7, -⟩ := h6.2.2 0
  exact (h7 i).ne' h5

/-- **The request reveals the integer zero.** -/
theorem request (hk : flowing k) : selectZero (Seed.flow k 0 0) := by
  have hprob := (half_spec hk).1.1
  obtain ⟨hZ, hN⟩ := half_label hk
  refine ⟨half_pos hk 0, (half_pos hk 1).trans_le (measure_mono fun x hx => ?_), ?_⟩
  · have hx' : halfIndex x = 1 := hx
    show halfIndex x ≠ 0
    rw [hx']; exact one_ne_zero
  · intro Ω _ P X other hX ho _
    have : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff hX.1).1 (by rw [hX.2]; exact hprob)
    rw [← hX.2] at hZ hN
    exact select_zero (hZ.comp_aemeasurable hX.1) (hN.comp_aemeasurable hX.1) ho

end Half

/-- **Node 26.4.** -/
theorem n26_4 (k : ℝ) (hk : flowing k) :
    let p := Seed.flow k 0 0
    HiddenIndex p false ∧ selectZero p ∧
    TrivialAt (halfExit p) (germ (.proper dWin 0) (halfExit p) Prod.snd
      (fun _ => ()) (fun _ => punctured)) := by
  have hJ := half_spec hk
  have hprob := hJ.1.1
  exact ⟨hidden hk, request hk, trivial_germ disk_data.1 disk_data.2.2.2.2 hJ.1⟩

end IGBlueprint.Lib.N26_4Fin
