import IGBlueprint.Lib.N78_MxuRec
import IGBlueprint.Lib.N78_MvtFin

/-!
# Node 78.1, `StopStep`: the clauses at the three lines

`head_lines`: the values and ties at the two seed lines and the continuation, read from the small records as in `N78_Mvt.linesValuedOnce_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxu

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mse IGBlueprint.Lib.N78_Mvt
open IGBlueprint.Lib.N78_Mct (SetRec Loc setRec_trace)

attribute [-instance] IGBlueprint.curveTopology

/-- **The clauses at the three lines**, on the large record. -/
theorem head_lines {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) {Cn : HField → Curve}
    (hone : N78_Mwk.OneContinued' p j zm Cn) (hae : ∀ᵐ h ∂(movingWord p j).field p.q, Cn h = N78_Moc.contLine p.q (movingWord p j) zm h)
    {S : PrefixStop} {g : (Ray × Curve × Ray) × Curve → ℂ → ℝ}
    (R : Rec ((movingWord p j).field p.q) (headRec p j σ zm zh Cn S) (cutSet zm zh) g) :
    ∀ᵐ h ∂(movingWord p j).field p.q,
      RaySides p.q 0 zm (cutSet zm zh (headRec p j σ zm zh Cn S h)) (g (headRec p j σ zm zh Cn S h)) (headRec p j σ zm zh Cn S h).1.1 ∧
      ContSides p.q zm (cutSet zm zh (headRec p j σ zm zh Cn S h)) (g (headRec p j σ zm zh Cn S h)) (headRec p j σ zm zh Cn S h).1.1
        (headRec p j σ zm zh Cn S h).1.2.1 ∧
      RaySides p.q (turn p j σ) zh (cutSet zm zh (headRec p j σ zm zh Cn S h)) (g (headRec p j σ zm zh Cn S h)) (headRec p j σ zm zh Cn S h).1.2.2 := by
  have hT : SeedThinStep := N78_Mth.seedThin
  have hF : N78_Mva.FollowStep := followStep
  have hq : flowing p.q := hp.1
  have hchi : chi p.q ≠ 0 := (N27_5Fin.chi_pos hq).ne'
  have hleg := N78_Moc.moving_legal hp j
  have hone' := hone
  obtain ⟨hCn, -, ⟨T₁, k₁⟩, -⟩ := hone'
  obtain ⟨g₁, R₁⟩ := ray_rec (w := movingWord p j) (θ := 0) hT hq hm
  obtain ⟨g₃, R₃⟩ := ray_rec (w := movingWord p j) (θ := turn p j σ) hT hq hh
  have hray := (N78_Msp.seedLine_all hq (movingWord p j) hm 0).1
  obtain ⟨g₂, R₂, -⟩ := rec_of_kern (hray.prodMk hCn) (fun O hO => contSet_meas zm hO)
    (fun y => QuantumZipper.isOpen_H.sdiff ((ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _))) k₁ (by
      filter_upwards [hone.2.2.2, hT p.q hq (movingWord p j) zm hm 0, seedCurve_eq (w := movingWord p j) (θ := 0) hq hm] with h a b c
      refine ⟨?_, a.2⟩
      show ThinIn ((N62_2Fin.curveOf zm (seedLine p.q (movingWord p j) zm 0 h)).finiteTrace ∪ (Cn h).finiteTrace)
      rw [c]
      exact b.union a.1)
  have v₁ := N78_Mvr.raySidesStep p.q (movingWord p j) zm 0 hq hleg hm g₁ R₁
  have v₂ := N78_Mvc.contSidesStep p.q (movingWord p j) zm hq hleg hm Cn hCn hae g₂ R₂
  have v₃ := N78_Mvr.raySidesStep p.q (movingWord p j) zh (turn p j σ) hq hleg hh g₃ R₃
  have f₁ := hF p.q (movingWord p j) hq _ _ _ _ _ _ g g₁ univ (fun k => k.1.1) .univ (by fun_prop) R R₁
    (ae_of_all _ fun h _ => ⟨rfl, fun x hx => .inl (.inl (.inl hx))⟩)
  have f₂ := hF p.q (movingWord p j) hq _ _ _ _ _ _ g g₂ univ (fun k => (k.1.1, k.1.2.1)) .univ (by fun_prop) R R₂
    (ae_of_all _ fun h _ => ⟨rfl, fun x hx => .inl (.inl hx)⟩)
  have f₃ := hF p.q (movingWord p j) hq _ _ _ _ _ _ g g₃ univ (fun k => k.1.2.2) .univ (by fun_prop) R R₃
    (ae_of_all _ fun h _ => ⟨rfl, fun x hx => .inl (.inr hx)⟩)
  have eL := seedCurve_eq (w := movingWord p j) (θ := 0) hq hm
  have eH := seedCurve_eq (w := movingWord p j) (θ := turn p j σ) hq hh
  filter_upwards [v₁, v₂, v₃, f₁, f₂, f₃, eL, eH] with h w₁ w₂ w₃ F₁ F₂ F₃ e₁ e₃
  have s₁ : (Ray.limitPath hWin zm (seedLine p.q (movingWord p j) zm 0 h)).finiteTrace ⊆
      (N62_2Fin.curveOf zm (seedLine p.q (movingWord p j) zm 0 h)).finiteTrace := by rw [e₁]; exact subset_rfl
  have s₃ : (Ray.limitPath hWin zh (seedLine p.q (movingWord p j) zh (turn p j σ) h)).finiteTrace ⊆
      (N62_2Fin.curveOf zh (seedLine p.q (movingWord p j) zh (turn p j σ) h)).finiteTrace := by rw [e₃]; exact subset_rfl
  exact ⟨(F₁ trivial).ray hchi s₁ w₁, (F₂ trivial).cont hchi (fun x hx => .inl (s₁ hx)) (fun x hx => .inr hx) w₂, (F₃ trivial).ray hchi s₃ w₃⟩

end IGBlueprint.Lib.N78_Mxu
