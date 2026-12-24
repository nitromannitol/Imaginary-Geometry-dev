import IGBlueprint.Lib.PrintedCrossSwap
import IGBlueprint.S29Three
import IGBlueprint.Lib.N25_6FinRay

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.PrintedIV

theorem apex_boundary_ray_selfCrossings (k α β : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → HField) (z : ℂ) (θ : ℝ) (γ : Ω → Ray)
    (hlaw : HasLawOn P h
      (gffLaw hWin (fun w => b.mean w - α * w.arg - β * Real.log ‖w‖)))
    (hγ : RaySample (.proper hWin (fun w => b.mean w - α * w.arg - β * Real.log ‖w‖))
      (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, (Passage.ray hWin z (γ ω) k θ).selfCrossings = ∅ := by
  have hHm : Harmonic (points hWin) b.mean := (IGBlueprint.Lib.N25_6Fin.mean_spec hb).1
  have hslit : ∀ w ∈ points hWin, w ∈ Complex.slitPlane := fun w hw =>
    Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt (show (0 : ℝ) < w.im from hw)))
  have hm : Harmonic (points hWin) (fun w => b.mean w - α * w.arg - β * Real.log ‖w‖) := by
    intro w hw
    have hlog : AnalyticAt ℂ Complex.log w := analyticAt_clog (hslit w hw)
    have ha : InnerProductSpace.HarmonicAt (fun v : ℂ => v.arg) w := by
      have := hlog.harmonicAt_im
      simpa only [Complex.log_im] using this
    have hl : InnerProductSpace.HarmonicAt (fun v : ℂ => Real.log ‖v‖) w := by
      have := hlog.harmonicAt_re
      simpa only [Complex.log_re] using this
    exact ((hHm w hw).sub (ha.const_smul (c := α))).sub (hl.const_smul (c := β))
  have hG : Greenian hWin := ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩,
    LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩
  have hc : IsConnected (points hWin) := InteractingSLE.convex_H.isConnected
    ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩
  have hne : (hWin : Window) ≠ ⊤ := IGBlueprint.Lib.N25_6Fin.hWin_ne_top
  set m := fun w : ℂ => b.mean w - α * w.arg - β * Real.log ‖w‖ with hmdef
  have hf : SameField (.proper hWin m) k P ![z, z] ![θ, θ] h (fun x => ![γ x, γ x]) := by
    refine ⟨hk, ⟨Or.inl ⟨hG, hne, hm, rfl⟩, hc, fun h => (hne h).elim⟩, inferInstance, ?_, ?_⟩
    · have : (Background.proper hWin m).law = gffLaw hWin m := if_neg hne
      rw [this]; exact hlaw
    · intro i
      fin_cases i <;> exact hγ
  filter_upwards [n29_11 (Background.proper hWin m) k P ![z, z] ![θ, θ] h (fun x => ![γ x, γ x]) hf] with x hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨hp1, hlt⟩ := hp
  have hsw : (p.2, p.1) ∈ (Passage.ray hWin z (γ x) k θ).crossPairs
      (Passage.ray hWin z (γ x) k θ) := mem_crossPairs_swap hp1
  have heq := encard_le_one_iff.1 hx p (p.2, p.1) hp1 hsw
  have : p.1 = p.2 := congrArg Prod.fst heq
  exact hlt.ne this


end IGBlueprint.PrintedIV
