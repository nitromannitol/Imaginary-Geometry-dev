import IGBlueprint.Lib.N72_9FinSwpLaw
import IGBlueprint.Lib.N72_9FinSwpDet

/-!
# Node 72.9: `SweepStep`

`sweepStep`: at the full fusion the path of `boundaryConeExample` has visited every point of the circle. No hypothesis is used.
`fused_at`: the full fusion happens at the collision time. `fl_rest`: `Fl` holds almost surely for the driver after every rational time.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinSwp
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin
open IGBlueprint.Lib.N35_2Fin (ae_good exists_cls gap_start)
open IGBlueprint.Lib.N47_2Fin (run_force)
open IGBlueprint.ConeProfile (markedWord markedLaw)
open IGBlueprint.ConeCollision (collisionTime)
open IGBlueprint.Lib.N72_9FinCov (SweepStep ex_c ex_avoid)

theorem good8 : boundaryConeExample.good := N72_9Fin.Cut.ex_good (half_pos N72_9Fin.Cut.period_pos)

theorem c8 : -2 < boundaryConeExample.c := by rw [ex_c]; norm_num

theorem drift8 : drift boundaryConeExample = 0 := by simp [drift, boundaryConeExample]

/-- The weights of the marked word of the example vanish. -/
theorem weight8 (i : (markedWord boundaryConeExample).Idx) : (markedWord boundaryConeExample).ρ i = 0 := by
  have h : ∀ d ∈ (markedWord boundaryConeExample).data, d.2.1 = 0 := by
    have e : boundaryConeExample.circular = .one 0 π boundaryConeExample.c := N72_9Fin.Cut.ex_circular _
    intro d hd
    change d ∈ [(0, 0, 0)] ++ boundaryConeExample.circular.data ++ [(fullTurn, 0, 0)] at hd
    rw [e, ex_c] at hd
    simp only [CircleWord.one, List.mem_append, List.mem_singleton] at hd
    rcases hd with (rfl | rfl) | rfl <;> rfl
  exact h _ (List.get_mem _ _)

/-- **`Fl` after every rational time.** -/
theorem fl_rest : ∀ᵐ x ∂markedLaw boundaryConeExample, ∀ s : ℚ, Fl fun t => x.1.W ((s : ℝ).toNNReal + t) - x.1.W (s : ℝ).toNNReal := by
  have hq : (0 : ℝ) < 8 := by norm_num
  obtain ⟨ε, hε, hcl⟩ := exists_cls (marked_legal good8 c8)
  have hfst : (markedLaw boundaryConeExample).map Prod.fst = radial 8 0 (markedWord boundaryConeExample) := by
    rw [marked_fst good8, drift8]; rfl
  have hprob : IsProbabilityMeasure (radial 8 0 (markedWord boundaryConeExample)) := by
    obtain ⟨P, hP, G, X, hX, -, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := 0) hq hcl.ord (hcl.not_killed hε)
    refine ⟨?_⟩
    rw [← hL, Measure.map_apply hX.2.1 MeasurableSet.univ, preimage_univ]
    exact measure_univ
  have hfin : IsFiniteMeasure (markedLaw boundaryConeExample) := ⟨by
    have h1 : (markedLaw boundaryConeExample).map Prod.fst univ = 1 := by rw [hfst]; exact measure_univ
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h1
    rw [h1]; exact ENNReal.one_lt_top⟩
  have hSB : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have h1 : ∀ᵐ r ∂radial 8 0 (markedWord boundaryConeExample), Fl r.W := by
    rw [← hfst]
    exact ae_fst fl_marked
  have h2 : ∀ᵐ r ∂radial 8 0 (markedWord boundaryConeExample), ∀ s : ℚ, Fl fun t => r.W ((s : ℝ).toNNReal + t) - r.W (s : ℝ).toNNReal :=
    ae_all_iff.2 fun s => rest_all hq hcl.ord (hcl.not_killed hε) rfl weight8
      ((ae_good (μ := 0) hq hε hcl).mono fun r hr => hr.1.life) h1 _
  rw [← hfst] at h2
  exact ae_of_ae_map measurable_fst.aemeasurable h2

/-- **The full fusion happens at the collision time.** -/
theorem fused_at {p : ConeProfile} {x : DiskPair} (hc : ∀ i, Continuous (x.1.gap (markedWord p) i)) (h : p.fusionTime x.1 < ⊤) :
    x.1.allFused (markedWord p) (collisionTime p x) := by
  let S : Set ℝ≥0 := {t | x.1.allFused (markedWord p) t}
  have hS : IsClosed S := by
    have e : S = (⋂ i, {t | x.1.gap (markedWord p) i t = 0}) ∪ ⋂ i, {t | x.1.gap (markedWord p) i t = fullTurn} := by
      ext t; simp [S, Radial.allFused, Radial.fullFusion]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_eq (hc i) continuous_const).union (isClosed_iInter fun i => isClosed_eq (hc i) continuous_const)
  have hn : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have : p.fusionTime x.1 = ⊤ := by
      unfold ConeProfile.fusionTime
      rw [sInf_eq_top]
      rintro _ ⟨t, -, ht⟩
      exact (hn ▸ (show t ∈ S from ht) : t ∈ (∅ : Set ℝ≥0)).elim
    exact h.ne this
  have h1 := hS.csInf_mem hn (OrderBot.bddBelow S)
  have h2 : p.fusionTime x.1 = ((sInf S : ℝ≥0) : ℝ≥0∞) := by
    refine le_antisymm (sInf_le ⟨_, rfl, h1⟩) (le_sInf ?_)
    rintro _ ⟨t, rfl, ht⟩
    exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow S) ht)
  unfold collisionTime
  rw [h2, ENNReal.toNNReal_coe]
  exact h1

/-- **`SweepStep`**: at the full fusion the path has visited every point of the circle. -/
theorem sweepStep : SweepStep := by
  have hK : (0 : ℝ) < boundaryConeExample.K := by show (0 : ℝ) < 8; norm_num
  have hleg := marked_legal good8 c8
  obtain ⟨ε, hε, hcl⟩ := exists_cls hleg
  have hgood := ae_of_radial good8 ((ae_good (μ := drift boundaryConeExample) hK hε hcl).and (N21_1Pair.ae_radialValidityEvent (μ := drift boundaryConeExample) hK hleg.1))
  filter_upwards [fl_rest, hgood, lifeStep _ good8 c8, spanStep _ good8 c8] with x hFl ⟨hr, hv⟩ ⟨hw, hfin⟩ hspan y
  have hA : N23_1Fin.AllGen x.1.W := N40_2Cor.allGen_of_event hr.1.life ⟨hr.1.contW, hr.1.contV⟩ hv
  obtain ⟨B, hB0, hBc, hrun, hWB⟩ := hr.1.run
  have hF := run_force hrun hWB
  have hT := fused_at (fun i => (hF i).cont) (hfin ex_avoid)
  have h0 : x.1.W 0 = 0 := congrArg CircleWord.w hr.2
  have hfree : ∀ t < collisionTime boundaryConeExample x, ∃ e : ℝ, cis e ∈ closure (radialDomain x.1.W t) \ radialTip x.1.W '' Icc 0 t := fun t ht => by
    have h1 : (t : ℝ≥0∞) < boundaryConeExample.fusionTime x.1 := by
      rw [← ENNReal.coe_toNNReal (hfin ex_avoid).ne]; exact ENNReal.coe_lt_coe.2 ht
    obtain ⟨e, -, -, he⟩ := Fo.w_angle hw (hspan t (before_of_lt h1)) dense_univ
    exact ⟨e, he⟩
  have hP0 : x.1.gap (markedWord boundaryConeExample) (first _) 0 = 0 := (gap_start hr.2 hcl.sib _).trans gap_first
  have hQ0 : x.1.gap (markedWord boundaryConeExample) (last _) 0 = 2 * π := (gap_start hr.2 hcl.sib _).trans gap_last
  rcases hT with h | h
  · exact full_trace hA h0 hFl (hF (last _)) (.inr ⟨hQ0, h _⟩) hfree y
  · exact full_trace hA h0 hFl (hF (first _)) (.inl ⟨hP0, h _⟩) hfree y

end IGBlueprint.Lib.N72_9FinSwp
