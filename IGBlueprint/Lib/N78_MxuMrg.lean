import IGBlueprint.Lib.N78_MxuRec
import IGBlueprint.Lib.N78_MvtFin

/-!
# Node 78.1, `StopStep`: the merge clause

`head_merge`: the merge clause for the head of a prefix stop. It is empty where the head does not meet the three lines; where it meets them the record is
that of `CutValuedOnce` for the empty set, and the clause is moved from there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxu

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mse IGBlueprint.Lib.N78_Mvt
open IGBlueprint.Lib.N78_Mct (SetRec Loc setRec_trace)

attribute [-instance] IGBlueprint.curveTopology

/-- **The merge clause for the head.** Where the head does not meet the three lines it is empty; else the record is that of the whole line. -/
theorem head_merge {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) {Cn : HField → Curve} (hCn : Measurable Cn)
    (hk : ThreeKern p j σ zm zh Cn) {S : PrefixStop} (hS : S.Valid) {g : (Ray × Curve × Ray) × Curve → ℂ → ℝ}
    (R : Rec ((movingWord p j).field p.q) (headRec p j σ zm zh Cn S) (cutSet zm zh) g) :
    ∀ᵐ h ∂(movingWord p j).field p.q, MergeOnce p.q (cutSet zm zh (headRec p j σ zm zh Cn S h)) (g (headRec p j σ zm zh Cn S h))
      (graphPath p.q (movingWord p j) h) (headRec p j σ zm zh Cn S h).2 (Ray.limitPath hWin zm (headRec p j σ zm zh Cn S h).1.1) := by
  have hq : flowing p.q := hp.1
  have hchi : chi p.q ≠ 0 := (N27_5Fin.chi_pos hq).ne'
  obtain ⟨g₀, R₀, -⟩ := cut_rec j σ N78_Mwk.joinReadStep hCn hk isClosed_empty hp hm hh
  have hsame : ∀ h, ((headRec p j σ zm zh Cn S h).2.trace ∩ triSet zm zh (three p j σ zm zh Cn h)).Nonempty →
      cutRec p j σ zm zh Cn ∅ h = headRec p j σ zm zh Cn S h := fun h hne => by
    have hcl := (setRec_triSet zm zh).1 (three p j σ zm zh Cn h)
    have h1 : ((headOf S (graphPath p.q (movingWord p j) h)).trace ∩ triSet zm zh (three p j σ zm zh Cn h)).Nonempty :=
      hne.mono (inter_subset_inter_left _ (N78_Mct.trace_through _ _))
    unfold cutRec headRec stopSet
    rw [empty_union, prefix_through hcl (head_prefix hS _) h1]
  have f₀ := followStep p.q (movingWord p j) hq _ _ _ _ _ _ g g₀ {k | (k.2.trace ∩ triSet zm zh k.1).Nonempty} id
    (meet_meas (setRec_trace.comp measurable_snd) ((setRec_triSet zm zh).comp measurable_fst)) measurable_id R R₀
    (ae_of_all _ fun h hh' => ⟨hsame h hh', by rw [hsame h hh']⟩)
  have eL := seedCurve_eq (w := movingWord p j) (θ := 0) hq hm
  have v₅ := mergeOnce_of N78_Mvq.cornerStep p.q (movingWord p j) zm hq (N78_Moc.moving_legal hp j) hm _ (three p j σ zm zh Cn) (threeSet zm zh) (stopSet zm zh ∅) (three_meas hp j σ hm hh hCn)
    (setRec_stop zm zh isClosed_empty) (by
      filter_upwards [eL] with h a
      rw [← a]
      exact ⟨fun x hx => .inr (.inl (.inl hx)), fun x hx => .inl (.inl hx)⟩) g₀ R₀
  filter_upwards [v₅, f₀, eL] with h w₅ F₀ e₁
  have s₁ : (Ray.limitPath hWin zm (seedLine p.q (movingWord p j) zm 0 h)).finiteTrace ⊆
      (N62_2Fin.curveOf zm (seedLine p.q (movingWord p j) zm 0 h)).finiteTrace := by rw [e₁]; exact subset_rfl
  intro t ht he hne hLX hfst
  have hL : (Ray.limitPath hWin zm (seedLine p.q (movingWord p j) zm 0 h)).run t ∈ triSet zm zh (three p j σ zm zh Cn h) := by
    refine .inl (.inl ?_)
    show _ ∈ (N62_2Fin.curveOf zm (seedLine p.q (movingWord p j) zm 0 h)).trace
    rw [e₁]
    exact ⟨t, Ico_subset_Icc_self ht, rfl⟩
  have hne' : ((headRec p j σ zm zh Cn S h).2.trace ∩ triSet zm zh (three p j σ zm zh Cn h)).Nonempty :=
    ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by rw [show (headRec p j σ zm zh Cn S h).2.run 1 = _ from he.symm]; exact hL⟩
  have hs := hsame h hne'
  have F := F₀ hne'
  have w₅' : MergeOnce p.q (cutSet zm zh (cutRec p j σ zm zh Cn ∅ h)) (g₀ (cutRec p j σ zm zh Cn ∅ h)) (graphPath p.q (movingWord p j) h)
      (cutRec p j σ zm zh Cn ∅ h).2 (seedCurve p.q (movingWord p j) zm 0 h) := w₅
  rw [hs] at w₅' F
  obtain ⟨c1, c2, c3⟩ := w₅' t ht he hne hLX hfst
  have n1 : (headRec p j σ zm zh Cn S h).2.finiteTrace ⊆ cutSet zm zh (headRec p j σ zm zh Cn S h) := subset_union_right
  have n2 : (seedCurve p.q (movingWord p j) zm 0 h).finiteTrace ⊆ cutSet zm zh (headRec p j σ zm zh Cn S h) := fun x hx => .inl (.inl (.inl (s₁ hx)))
  have hz : ∀ x : ℂ, pt x = (headRec p j σ zm zh Cn S h).2.finish → x ∈ cutSet zm zh (headRec p j σ zm zh Cn S h) ∨ x.im = 0 := fun x hx =>
    .inl (n1 ⟨1, ⟨zero_le_one, le_rfl⟩, hx.symm⟩)
  exact ⟨F.cusp hchi n1 n2 hz c1, F.cusp hchi n2 n1 hz c2, F.join hchi n1 n2 hz c3⟩

end IGBlueprint.Lib.N78_Mxu
