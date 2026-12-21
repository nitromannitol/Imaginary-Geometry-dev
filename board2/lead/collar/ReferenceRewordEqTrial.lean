import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1MeanExpansion
import IGBlueprint.Lib.N61_1S
import IGBlueprint.Lib.N15_1Markov
import InteractingSLE.Spec.Ito.Loewner

set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 N15_1M

/-- The actual stopped force word is read from the same driver prefix,
including the closed terminal collision. -/
theorem reference_stopped_reword_eq {q : ℝ} {w : Word} {a b : Stage} {β β' : ℝ≥0 → ℝ}
    (ha : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) β a.life)
    (hb : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR b.W
      (fun i => b.toDrive.left w i) (fun i => b.toDrive.right w i) β' b.life)
    (haw : Continuous a.W) (hbw : Continuous b.W)
    (haL : ∀ i, Continuous (a.toDrive.left w i)) (haR : ∀ i, Continuous (a.toDrive.right w i))
    (hbL : ∀ i, Continuous (b.toDrive.left w i)) (hbR : ∀ i, Continuous (b.toDrive.right w i))
    {T : ℝ≥0} (hT : 0<T) (hTa : (T:ℝ≥0∞)≤a.life) (hTb : (T:ℝ≥0∞)≤b.life)
    (he : EqOn a.W b.W (Icc 0 T)) : a.reword w T=b.reword w T := by
  obtain ⟨hLa,hRa⟩ := stopped_force_read ha haw haL haR hT hTa haw (fun _ _ => rfl)
  obtain ⟨hLb,hRb⟩ := stopped_force_read hb hbw hbL hbR hT hTb haw he
  have hWT : a.W T=b.W T := he ⟨bot_le,le_rfl⟩
  have hL (i : Fin w.left.length) : a.toDrive.left w i T=b.toDrive.left w i T :=
    (hLa i ⟨bot_le,le_rfl⟩).trans (hLb i ⟨bot_le,le_rfl⟩).symm
  have hR (i : Fin w.right.length) : a.toDrive.right w i T=b.toDrive.right w i T :=
    (hRa i ⟨bot_le,le_rfl⟩).trans (hRb i ⟨bot_le,le_rfl⟩).symm
  unfold Stage.reword
  congr 1 <;> congr 1 <;> funext i <;> simp only [hWT,hL,hR]

/-- The canonical transported derivative logarithm depends only on the
same closed driver prefix. -/
theorem reference_stopped_chart_eq {a b : Stage} {T : ℝ≥0}
    (he : EqOn a.W b.W (Icc 0 T)) :
    let W₁ := fun t : ℝ => a.W t.toNNReal
    let W₂ := fun t : ℝ => b.W t.toNNReal
    fwdMap W₁ T=fwdMap W₂ T ∧
      (∀ z∈H\fwdHull W₁ T,logDerivFwd W₁ T z=logDerivFwd W₂ T z) := by
  intro W₁ W₂
  have he' : EqOn W₁ W₂ (Icc 0 (T:ℝ)) := fun t ht =>
    he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩
  exact ⟨funext fun _ => Ito.fwdMap_congr_of_eqOn he',fun _ _ => Ito.logDerivFwd_congr_of_eqOn he' T.coe_nonneg le_rfl⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.reference_stopped_reword_eq
#print axioms IGBlueprint.Lib.N4_1.reference_stopped_chart_eq
