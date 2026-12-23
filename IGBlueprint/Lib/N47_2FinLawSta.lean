import IGBlueprint.Lib.N47_2FinLawPre
import IGBlueprint.Lib.N47_2FinPieLft

/-!
# Node 47.2, step `LawStep`: the chart of a state is a normalized chart

`norm_path`: for all states of a program the chart on the half-plane is the inverse of a normalized chart of the first paper, and the field
of the state is the first field in this chart. So the chart is near the identity at infinity (`Far`), with the lift which vanishes there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin
open InteractingSLE.Theorem14.WalkIntCanon (IsNormalized isNormalized_id)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {c : Outward} {ω : HField}

/-- The chart of a state from the first paper. -/
def NormAt (k : ℝ) (c : Outward) (ω : HField) : Prop :=
  ∃ ch : InteractingSLE.Chart, IsNormalized ch ∧ (∀ z ∈ H, localCoord c.state.chart z = ch.2.1 z) ∧
    c.state.h = coordField hWin ch.2.1 (fun z => -ch.2.2 (ch.2.1 z)) (chi k) ω

theorem norm_conf {ch : InteractingSLE.Chart} (h : IsNormalized ch) : Conf ch.2.1 :=
  ⟨(far_of h).hol, (far_of h).inj, (far_of h).up⟩

theorem norm_start (h : HField) : NormAt k (Outward.atStage k b u h 0) h := by
  refine ⟨InteractingSLE.Chart.id.recenter 0, isNormalized_id.recenter 0, fun z _ => rfl, ?_⟩
  show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h = pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun z => -chi k * -0) h
  simp only [neg_zero, mul_zero]

/-- **One more chart.** -/
theorem norm_comp {ch ch' : InteractingSLE.Chart} (h : IsNormalized ch) {g : ℂ → ℂ} (hg : Conf g) {m : ℂ → ℝ} (hm : ContinuousOn m H)
    (h1 : ∀ z ∈ H, ch'.2.1 z = ch.2.1 (g z)) (h2 : ∀ z ∈ H, ch'.2.2 (ch'.2.1 z) = ch.2.2 (ch.2.1 (g z)) + m z) :
    pullAdd hWin g (fun z => chi k * m z) (coordField hWin ch.2.1 (fun z => -ch.2.2 (ch.2.1 z)) (chi k) ω) =
      coordField hWin ch'.2.1 (fun z => -ch'.2.2 (ch'.2.1 z)) (chi k) ω := by
  unfold coordField
  have e1 : ContinuousOn (fun z => -chi k * -ch.2.2 (ch.2.1 z)) H := continuousOn_const.mul (far_of h).lift.1
  have e2 : ContinuousOn (fun z => chi k * m z) H := continuousOn_const.mul hm
  rw [(norm_conf h).pullAdd_comp hg e1 e2]
  refine pullAdd_congr (fun z hz => (h1 z hz).symm) (fun z hz => ?_) ω
  show _ = -chi k * -ch'.2.2 (ch'.2.1 z)
  rw [h2 z hz]; ring

/-- **One step.** -/
theorem norm_step (hg : N42_1Fin.Launch k u c) (hl : NormAt k c ω) : NormAt k (c.step k u) ω := by
  by_cases he : c.ended u
  · rwa [step_ended he]
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  by_cases hr : c.state.runs k i.θ
  · rw [step_flow he hidx hr]
    have hs := (hg i hidx hr).ok
    rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
    · rw [flow_fin ht]
      have ht' : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by
        rw [ENNReal.coe_toNNReal ht.ne]; exact min_le_right _ _
      obtain ⟨ch, h1, h2, h3⟩ := hl
      set W := (c.state.strand k i.θ).toDrive.realDriver with hW
      set t := (ftime c k i).toNNReal with htt
      have hmaps := (N40_1Fin.conf_unzip hs.reg ht').maps
      refine ⟨ch.loewner W t, h1.loewner hs.reg.drv hs.reg.drv0 t.2, fun z hz => ?_, ?_⟩
      · show value (c.state.chart (((c.state.strand k i.θ).zipChart t) (pt z))) = _
        rw [(hs.reg.unzip ht').1 z hz]
        exact h2 _ (hmaps hz)
      · show Stage.active _ _ _ _ = _
        rw [N40_1Fin.active_eq]
        have e : c.state.h = _ := h3
        rw [e]
        refine norm_comp h1 (N40_1Fin.conf_unzip hs.reg ht') (N37_3.continuousOn_logTerm hs.reg.drv hs.reg.drv0 t.2) (fun z _ => rfl)
          fun z hz => ?_
        have e1 : ch.1 (ch.2.1 (QuantumZipper.fwdMapInv W t z)) = QuantumZipper.fwdMapInv W t z := h1.conformal.2.2 _ (hmaps hz)
        show (QuantumZipper.logDerivFwd W t (ch.1 (ch.2.1 (QuantumZipper.fwdMapInv W t z)))).im + ch.2.2 _ = ch.2.2 _ + _
        rw [e1, add_comm]
        rfl
    · rw [flow_top ht]; exact hl
  · rw [step_walk he hidx hr]
    rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
    · rw [walk_fin ht]
      obtain ⟨ch, h1, h2, h3⟩ := hl
      have hmaps := (conf_shift (wend c k i)).maps
      refine ⟨ch.recenter (wend c k i), h1.recenter _, fun z hz => h2 _ (hmaps hz), ?_⟩
      have e : pullAdd hWin (fun z => z + (wend c k i : ℂ)) (fun _ => 0) c.state.h =
          pullAdd hWin (fun z => z + (wend c k i : ℂ)) (fun z => chi k * (fun _ => 0) z) c.state.h := by simp only [mul_zero]
      refine e.trans ?_
      rw [h3]
      exact norm_comp h1 (conf_shift _) continuousOn_const (fun z _ => rfl) fun z _ => (add_zero _).symm
    · rw [walk_top ht]; exact hl

/-- **All states of a program.** -/
theorem norm_path {h : HField} (hP : N42_1Fin.Path k b u h) (n : ℕ) : NormAt k (Outward.atStage k b u h n) h := by
  induction n with
  | zero => exact norm_start h
  | succ n ih => rw [atStage_succ]; exact norm_step (hP.launch n) ih

end IGBlueprint.Lib.N47_2FinLaw
