import IGBlueprint.Lib.N69_1FinRun
import IGBlueprint.Lib.N42_4FinGtp
import IGBlueprint.Lib.N47_4FinVInS
import IGBlueprint.Lib.N50_2FinLnu
import IGBlueprint.Lib.N64_2FinTyp

/-!
# Node 69.1: the programs in a gap run on the chord

`on_chord`: the programs of the pool stay on the chord of the gap (from 42.2, for the plans which stop at one more rational time); all steps are active, so
no piece along the real line occurs. `chord_ae`: this in the wording of `GapGood`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_3Fin (planOf after mv shiftT)
open IGBlueprint.Lib.N42_3Fin (hK_dual chord)
open IGBlueprint.Lib.N47_4Fin (run_in capP capP_strict capP_caps cap_tip qt qt_dense)
open IGBlueprint.Lib.N47_2Fin (runOf)

variable {K : ℝ} {v : BoundaryPlan} {D : HitBook} {F : SphereMap} {q : HitProgram} {G : HField}

theorem after_nil (v : BoundaryPlan) : after v [] = v := (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

theorem run_ini (v : BoundaryPlan) (G : HField) (n : ℕ) : runOf (dual K) v (ini K G) n = sg K v G n := by
  unfold N47_2Fin.runOf; rw [ini_h]; rfl

/-- The two ways to write the start give the same stages. -/
theorem sg_wall (hK : 4 < K) (v : BoundaryPlan) (G : HField) (n : ℕ) : Outward.atStage (dual K) (wallB K) v G n = sg K v G n := by
  have h := reset hK G
  rw [ini_h] at h
  show (Outward.step (dual K) v)^[n] (Outward.initial (dual K) (wallB K) G) = (Outward.step (dual K) v)^[n] (Outward.initial (dual K) (tb K) G)
  exact congrArg _ h.symm

theorem strict_of (hv : v.valid) (ha : ∀ i ∈ v, |i.θ| < π / 2) : v.strict := ⟨hv, fun i hi => abs_lt.1 (ha i hi)⟩

theorem wall_chord (hK : 4 < K) : ∀ᵐ G ∂(wallB K).law, ChordOK K (chord K (criticalPair K) G) := by
  rw [wallB, ← gap_law hK]
  have := prob_law (hK_dual hK) (N40_4Fin.heights_valid (dual K))
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine N27_3Fin.ae_map_std' (N24_2Fin.stdAe_std _) (meas_shift _).aemeasurable (N24_2Fin.stdAe_std _) ?_
  filter_upwards [chordStep K hK] with g hg
  rwa [gchord_eq] at hg

/-- **The stages of a strict plan stay on the chord.** -/
theorem on_chord (h42 : Open42_2) (hK : 4 < K) (hv : v.valid) (ha : ∀ i ∈ v, |i.θ| < π / 2) : ∀ᵐ G ∂(wallB K).law,
    pt 0 ∈ (chord K (criticalPair K) G).trace → pole ∈ (chord K (criticalPair K) G).trace →
      ∀ n, (sg K v G n).state.past.trace ⊆ (chord K (criticalPair K) G).trace := by
  have h1 : ∀ᵐ G ∂(wallB K).law, ∀ (j m : ℕ) (r : ℚ) (i : BoundaryTurn), v[j]? = some i → Prg K (capP v j i m (qt r)) G ∧
      ((Outward.result (dual K) (wallB K) (capP v j i m (qt r)) G).state.past.trace ⊆ closure half →
        (chord K (criticalPair K) G).trace ⊆ closure half → (Outward.result (dual K) (wallB K) (capP v j i m (qt r)) G).insideTip →
          (Outward.result (dual K) (wallB K) (capP v j i m (qt r)) G).state.past.finish ∈ (chord K (criticalPair K) G).trace) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 fun r => ?_
    cases hj : v[j]? with
    | none => exact ae_of_all _ fun g i h => absurd h (by simp)
    | some i₀ =>
      have hs := capP_strict (strict_of hv ha) hj (m := m) (q := qt r)
      filter_upwards [ae_plan hK hs.1 fun i hi => abs_lt.2 (hs.2 i hi), outer_tip h42 hK hs] with G a1 a2 i h3
      rw [← Option.some_injective _ h3]; exact ⟨a1, fun b1 b2 b3 => a2 b2 b1 b3⟩
  filter_upwards [ae_plan hK hv ha, h1, wall_chord hK] with G hP a2 a3 h0 hp n
  refine run_in (hK_dual hK) (ang_pi ha) hP.path (N9_8.isClosed_trace _) h0 hp ?_ ?_ n
  · intro n i he hidx hr r hr1 hH
    set x := sg K v G n with hx
    have hg : StrandOK (dual K) (x.state.turn (dual K) i.θ) (x.state.strand (dual K) i.θ) := (hP.path.launch n _ hidx hr).ok
    have hfit := ((hP.path.st n).live (exists_turn he).1).1
    set X := x.state.strand (dual K) i.θ with hX
    have hcont : Continuous fun s : ℝ≥0 => x.state.chart (pt (X.η s)) :=
      hfit.geo.cont.comp_continuous (OnePoint.continuous_coe.comp hg.reg.cont) fun s => N47_3Fin.mem_cl (N47_3Fin.eta_im hg.reg s)
    have hr0 : 0 < r := by
      refine pos_iff_ne_zero.2 fun e => ?_
      change X.η r ∈ H at hH
      rw [e, hg.reg.gen.1.1] at hH
      exact absurd (show (0 : ℝ) < (0 : ℂ).im from hH) (by simp)
    refine (N9_8.isClosed_trace _).closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
    have e1 : ∀ᶠ s : ℝ≥0 in 𝓝 r, x.state.chart (pt (X.η s)) ∈ U := hcont.continuousAt.eventually hU
    have e2 : ∀ᶠ s : ℝ≥0 in 𝓝 r, X.η s ∈ H := hg.reg.cont.continuousAt.eventually (QuantumZipper.isOpen_H.mem_nhds hH)
    have e3 : ∀ᶠ s : ℝ≥0 in 𝓝 r, (s : ℝ≥0∞) < ftime x (dual K) i := ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hr1)
    obtain ⟨O, hO1, hO2, hO3⟩ := eventually_nhds_iff.1 (((e1.and e2).and e3).and (lt_mem_nhds hr0))
    obtain ⟨s, hs⟩ := qt_dense.exists_mem_open hO2 ⟨r, hO3⟩
    obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := hO1 _ hs
    refine ⟨_, f1, ?_⟩
    have hc := capP_caps (V := v) hidx [] n (q := qt s)
    rw [after_nil, after_nil] at hc
    have hPi : Path (dual K) ((ini K G).stepMean (dual K)) v (ini K G).state.h := by rw [ini_h]; exact hP.path
    have hxi : runOf (dual K) v (ini K G) n = x := run_ini v G n
    obtain ⟨g1, g2, g3⟩ := cap_tip hc hPi (by rw [hxi]; exact he) (by rw [hxi]) (by rw [hxi]; exact hr) f4 (by rw [hxi]; exact f3)
      (by rw [hxi]; exact f2)
    rw [run_ini, List.length_nil] at g1 g2 g3
    rw [hxi] at g3
    obtain ⟨b1, b2⟩ := a2 x.index (0 + n) s i hidx
    have hres : Outward.result (dual K) (wallB K) (capP v x.index i (0 + n) (qt s)) G = sg K (capP v x.index i (0 + n) (qt s)) G (n + 1) := by
      unfold Outward.result
      have h5 : (Outward.atStage (dual K) (wallB K) (capP v x.index i (0 + n) (qt s)) G (n + 1)).ended (capP v x.index i (0 + n) (qt s)) := by
        rw [sg_wall hK]; exact g1
      have h6 := atStage_ended (Nat.sInf_le h5) (Nat.sInf_mem (s := {m | (Outward.atStage (dual K) (wallB K) (capP v x.index i (0 + n) (qt s)) G m).ended
        (capP v x.index i (0 + n) (qt s))}) ⟨n + 1, h5⟩)
      rw [← sg_wall hK, h6]; rfl
    rw [hres] at b2
    have h7 := b2 (b1.path.st _).tame.sub a3.half g2
    rw [g3] at h7; exact h7
  · intro n i he hidx hr
    obtain ⟨i', -, h1, -, h2, -⟩ := hP.go hK he
    rw [Option.some_injective _ (hidx.symm.trans h1)] at hr
    exact absurd h2 hr

/-- The chord of the definition is the chord of 42.4. -/
theorem chord_same (hK : narrow K) : ∀ᵐ h ∂(criticalPair K).field K, chordG K h = chord K (criticalPair K) (centeredOut (dual K) h) ∧
    pt 0 ∈ (chordG K h).trace ∧ pole ∈ (chordG K h).trace := by
  have hK4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have hP := N7_1F.isProb_word K (criticalPair K)
  filter_upwards [N64_2Fin.same_ae hK4 (N57_2Fin.crit_legal hK) (A := fun g => g) ⟨aemeasurable_id, Measure.map_id⟩, N50_2Fin.joint_ae hK,
    N9_4Fin.ae_field hK0 (N3_2.ordered_adj (crit K) (crit K)) (N38_4Fin.critical_facts hK)] with h a1 a2 a3
  have hc := N48_4Fin.chd_of_facts a3
  have e : chordG K h = (graphPath K (criticalPair K) h).map exchange := by
    unfold chordG wallB
    exact congrArg (fun Y : Curve => Y.map exchange) (a1.trans a2)
  have t1 : (chordG K h).trace = exchange '' (graphPath K (criticalPair K) h).trace := by
    rw [e]; exact N6_3Fin.map_trace_of N17_2Rev.continuous_exchange _
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    unfold N42_3Fin.chord
    rw [N42_3Fin.signedIn_eq]
    exact congrArg (fun x => (graphPath K (criticalPair K) x).map exchange) (N47_2Fin.ret_out (dual K) h).symm
  · rw [t1]; exact ⟨pole, by rw [← hc.fn]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, N59_2Fin.exchange_pole⟩
  · rw [t1]; exact ⟨pt 0, by rw [← hc.st]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, N59_2Fin.exchange_zero⟩

theorem ae_out {P : HField → Prop} (h : ∀ᵐ G ∂(wallB K).law, P G) : ∀ᵐ h ∂(criticalPair K).field K, P (centeredOut (dual K) h) := by
  obtain ⟨m1, m2⟩ := N47_2Fin.Pie.out_law K (criticalPair K)
  unfold wallB at h
  rw [← m2] at h
  exact ae_of_ae_map m1 h

/-- **The programs run on the chord.** -/
theorem chord_ae (h42 : Open42_2) (hK : narrow K) (hF : Chart F) : ∀ᵐ h ∂(criticalPair K).field K, (chordG K h).trace ⊆ closure half ∧
    ∀ q ∈ Pool, (wayG D K F q h).trace ⊆ (chordG K h).trace := by
  have hK4 : 4 < K := hK.1
  have hF' : ContinuousOn F half := hF.cont.mono subset_closure
  have h1 := ae_out ((ae_ball_iff countable_pool).2 fun q hq => on_chord h42 hK4 (pool_valid (D := D) hF' hq) (plan_abs hq))
  filter_upwards [h1, ae_out (ae_prg (D := D) hK4 hF'), ae_out (wall_chord hK4), chord_same hK] with h a1 a2 a3 ⟨b1, b2, b3⟩
  refine ⟨b1 ▸ a3.half, fun q hq => ?_⟩
  obtain ⟨N, h2, -⟩ := run_at hK4 hF (a2 q hq)
  unfold wayG
  rw [h2, b1]
  exact a1 q hq (b1 ▸ b2) (b1 ▸ b3) N

end IGBlueprint.Lib.N69_1Fin
