import IGBlueprint.Lib.N78_MvtTxt
import IGBlueprint.Lib.N78_MvtMrg
import IGBlueprint.Lib.N78_MvaAll
import IGBlueprint.Lib.N78_MvcFin

/-!
# Node 78.1: `LinesValuedOnce` from `CornerStep`

`linesValuedOnce_of`. All other parts are theorems and are put in. The proof is that of `N78_Mva.linesValued_of` with the weaker merge clause.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mvt

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mse

/-- The clauses of `CutValuedOnce` at one field: `k` is the record, `X` the whole boundary line. -/
def OnceSides (q θ : ℝ) (zm zh : ℂ) (T : Set ℂ) (g : ℂ → ℝ) (X : Curve) (k : (Ray × Curve × Ray) × Curve) : Prop :=
  SideValues q T g (Ray.limitPath hWin zm k.1.1) 0 ∧ SideValues q T g k.1.2.1 0 ∧ SideValues q T g (Ray.limitPath hWin zh k.1.2.2) θ ∧
    SideValues q T g k.2 0 ∧
      TiesOnce q θ T g X k.2 (Ray.limitPath hWin zm k.1.1) k.1.2.1 (Ray.limitPath hWin zh k.1.2.2) zm k.1.1 zh k.1.2.2

/-- The clauses, line by line. -/
theorem all_of {q θ : ℝ} {zm zh : ℂ} {T : Set ℂ} {g : ℂ → ℝ} {X : Curve} {k : (Ray × Curve × Ray) × Curve}
    (h1 : RaySides q 0 zm T g k.1.1) (h2 : ContSides q zm T g k.1.1 k.1.2.1) (h3 : RaySides q θ zh T g k.1.2.2) (h4 : PathSides q T g k.2)
    (h5 : MergeOnce q T g X k.2 (Ray.limitPath hWin zm k.1.1)) : OnceSides q θ zm zh T g X k :=
  ⟨h1.1, h2.1, h3.1, h4.1, h4.2.1, h1.2.1, h3.2.1, h4.2.2, fun y hy => ⟨h1.2.2 y hy, h2.2.2 y hy⟩, h3.2.2, h2.2.1, h5⟩

/-- **`LinesValuedOnce`** from `CornerStep` alone: the proof of `N78_Mva.linesValued_of` with `mergeOnce_of`. -/
theorem linesValuedOnce_of (hC₀ : N78_Mvm.CornerStep) : LinesValuedOnce := by
  have hT : SeedThinStep := N78_Mth.seedThin
  have hO : N78_Mwk.OneContinueStep' := N78_Mwk.oneContinueStep' N78_Mcc.catchContStep
  have hJ : JoinReadStep := N78_Mwk.joinReadStep
  have hR : RaySidesStep := N78_Mvr.raySidesStep
  have hCS : ContSidesStep := N78_Mvc.contSidesStep
  have hF : FollowStep := followStep
  have hX : CutSidesStep := N78_Mvk.cutSidesStep_of N78_Mvp.pathSidesStep hF
  have hG : MergeOnceStep := mergeOnce_of hC₀
  intro p hp j σ zm zh hm hh
  have hq : flowing p.q := hp.1
  have hchi : chi p.q ≠ 0 := (N27_5Fin.chi_pos hq).ne'
  have hleg := N78_Moc.moving_legal hp j
  have hrd := N78_Mst.moving_ready p hp j
  obtain ⟨Cn, hone, hae⟩ := hO p hp j zm hm
  have hone' := hone
  obtain ⟨hCn, -, ⟨T₁, k₁⟩, -⟩ := hone'
  obtain ⟨hcon, hk⟩ := three_kern hT hJ hp j σ hm hh hone
  refine ⟨Cn, hcon, fun C hC => ?_⟩
  -- the records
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
  obtain ⟨g, R, hwall⟩ := cut_rec j σ hJ hCn hk hC hp hm hh
  -- the values on the small records, and the way to the large one
  have v₁ := hR p.q (movingWord p j) zm 0 hq hleg hm g₁ R₁
  have v₂ := hCS p.q (movingWord p j) zm hq hleg hm Cn hCn hae g₂ R₂
  have v₃ := hR p.q (movingWord p j) zh (turn p j σ) hq hleg hh g₃ R₃
  have f₁ := hF p.q (movingWord p j) hq _ _ _ _ _ _ g g₁ univ (fun k => k.1.1) .univ (by fun_prop) R R₁
    (ae_of_all _ fun h _ => ⟨rfl, fun x hx => .inl (.inl (.inl hx))⟩)
  have f₂ := hF p.q (movingWord p j) hq _ _ _ _ _ _ g g₂ univ (fun k => (k.1.1, k.1.2.1)) .univ (by fun_prop) R R₂
    (ae_of_all _ fun h _ => ⟨rfl, fun x hx => .inl (.inl hx)⟩)
  have f₃ := hF p.q (movingWord p j) hq _ _ _ _ _ _ g g₃ univ (fun k => k.1.2.2) .univ (by fun_prop) R R₃
    (ae_of_all _ fun h _ => ⟨rfl, fun x hx => .inl (.inr hx)⟩)
  have hK := three_meas hp j σ hm hh hCn
  have hD := setRec_stop zm zh hC
  have v₄ := hX p.q (movingWord p j) hq hrd _ (three p j σ zm zh Cn) (threeSet zm zh) (stopSet zm zh C) hK hD g R
  have eL := seedCurve_eq (w := movingWord p j) (θ := 0) hq hm
  have eH := seedCurve_eq (w := movingWord p j) (θ := turn p j σ) hq hh
  have v₅ := hG p.q (movingWord p j) zm hq hleg hm _ (three p j σ zm zh Cn) (threeSet zm zh) (stopSet zm zh C) hK hD (by
    filter_upwards [eL] with h a
    rw [← a]
    exact ⟨fun x hx => .inr (.inl (.inl hx)), fun x hx => .inl (.inl hx)⟩) g R
  have hte := text_eq (Cn := Cn) (C := C) hp j σ hm hh
  have hTT : ∀ᵐ h ∂(movingWord p j).field p.q, lineSet zm zh (textRec p j σ zm zh Cn C h).1 ∪ (textRec p j σ zm zh Cn C h).2.finiteTrace =
      cutSet zm zh (cutRec p j σ zm zh Cn C h) := hte.mono fun h a => by
    rw [a.1]
    exact congrArg (· ∪ (cutRec p j σ zm zh Cn C h).2.finiteTrace) a.2
  refine ⟨g, ⟨?_, cutRec p j σ zm zh Cn C, R.meas, hte.mono fun h a => a.1.symm, R.green.1, R.green.2.1, fun φ => (R.green.2.2 φ).trans ?_⟩, ?_⟩
  · filter_upwards [R.harm, hte, hTT] with h a b c
    show Harmonic (H \ (lineSet zm zh (textRec p j σ zm zh Cn C h).1 ∪ (textRec p j σ zm zh Cn C h).2.finiteTrace)) (g (textRec p j σ zm zh Cn C h))
    rw [c, b.1]
    exact a
  · filter_upwards [hte, hTT] with h b c
    rw [b.1] at c
    show _ = charGaussian _ (greenCov (H \ (lineSet zm zh (cutRec p j σ zm zh Cn C h).1 ∪ (cutRec p j σ zm zh Cn C h).2.finiteTrace)) φ φ)
    rw [c]
  · filter_upwards [hwall, v₁, v₂, v₃, v₄, v₅, f₁, f₂, f₃, eL, eH, hte, hTT] with h a w₁ w₂ w₃ w₄ w₅ F₁ F₂ F₃ e₁ e₃ b c
    show WallValues p.q (movingWord p j) (lineSet zm zh (textRec p j σ zm zh Cn C h).1 ∪ (textRec p j σ zm zh Cn C h).2.finiteTrace)
        (g (textRec p j σ zm zh Cn C h)) ∧
      OnceSides p.q (turn p j σ) zm zh (lineSet zm zh (textRec p j σ zm zh Cn C h).1 ∪ (textRec p j σ zm zh Cn C h).2.finiteTrace)
        (g (textRec p j σ zm zh Cn C h)) (graphPath p.q (movingWord p j) h) (textRec p j σ zm zh Cn C h)
    rw [c, b.1]
    have s₁ : (Ray.limitPath hWin zm (seedLine p.q (movingWord p j) zm 0 h)).finiteTrace ⊆
        (N62_2Fin.curveOf zm (seedLine p.q (movingWord p j) zm 0 h)).finiteTrace := by rw [e₁]; exact subset_rfl
    have s₃ : (Ray.limitPath hWin zh (seedLine p.q (movingWord p j) zh (turn p j σ) h)).finiteTrace ⊆
        (N62_2Fin.curveOf zh (seedLine p.q (movingWord p j) zh (turn p j σ) h)).finiteTrace := by rw [e₃]; exact subset_rfl
    exact ⟨a, all_of ((F₁ trivial).ray hchi s₁ w₁) ((F₂ trivial).cont hchi (fun x hx => .inl (s₁ hx)) (fun x hx => .inr hx) w₂)
      ((F₃ trivial).ray hchi s₃ w₃) w₄ w₅⟩

end IGBlueprint.Lib.N78_Mvt
