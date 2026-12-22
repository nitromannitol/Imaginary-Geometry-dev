import IGBlueprint.Lib.N31_3FinOSLaw

/-!
# Node 31.3: the difference of the two fields near one seed

`oneSeed`: the step `OneSeed`. Both stopped rays have the exit law of `exit_split` and the same stopped trace, so the
functions `B` and `u` of the trace agree and only the two indices and the two small errors remain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin

/-- **One seed.** -/
theorem oneSeed : OneSeed := by
  intro Ω _ P U m k θ z h₁ h₂ γ₁ γ₂ S A O hA hO hAO g hg q a b ha hq hb hq1 t ht
  have hprob := S.prob
  have hk := S.flow
  have hU : U ≠ ⊤ := S.mean.2.1
  have hD := N30_2Around.properData_around (θ * (sd k).σ) S.mean.1 hU S.mean.2.2.1 S.mean.2.2.2 S.one.1
  have hE := N25_1Fin.exitLaws_of IGBlueprint.n22_1 (flow_good k hk) hD
  have law : ∀ {h : Ω → Fld U} {γ : Ω → Ray}, RaySample (.proper U m) (sd k) P z θ h γ →
      HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * (sd k).σ) (h x)))
        (maximal (sd k) (around U z) fun w => m (w + z) + θ * (sd k).σ) := fun hs => by
    have h1 := hs.2.2
    dsimp only at h1
    rwa [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hU)] at h1
  have l₁ := law S.one
  have l₂ := law S.two
  have s₁ := N25_1Fin.law_stop hE l₁ hA
  have s₂ := N25_1Fin.law_stop hE l₂ hA
  have hgA : plateau (closure (points A)) (around U z) g 1 := by
    obtain ⟨g1, g2, g3, V, hV, hOV, hgV⟩ := hg
    exact ⟨g1, g2, g3, V, hV, (hAO.2.trans subset_closure).trans hOV, hgV⟩
  have hqW : tsupport (q : ℂ → ℝ) ⊆ points (around U z) := fun w hw =>
    hA.2.2.2 (subset_closure (hb (mem_closedBall_zero_iff.2 (show ‖w‖ ∈ Ioo a b from hq hw).2.le)))
  set φ := N26_3Fin.cut (around U z) q hqW with hφ
  obtain ⟨D, B, u, hDm, hD2, hsp⟩ := exit_split hk hD hA hgA q ha hq hb hq1 φ fun _ => rfl
  have pull : ∀ {F : Ω → ExitPair (around U z)},
      HasLawOn P F (exitJoint (sd k) (fun w => m (w + z) + θ * (sd k).σ) A (around U z)) →
      AEMeasurable (fun x => D (F x)) P ∧ eLpNorm (fun x => D (F x)) 2 P ≤ ENNReal.ofReal (err q) := fun {F} hF => by
    rw [← hF.2] at hDm hD2
    refine ⟨hDm.comp_aemeasurable hF.1, ?_⟩
    rwa [eLpNorm_map_measure hDm.aestronglyMeasurable hF.1] at hD2
  obtain ⟨a₁, b₁⟩ := pull s₁
  obtain ⟨a₂, b₂⟩ := pull s₂
  have c₁ := hsp
  have c₂ := hsp
  rw [← s₁.2] at c₁
  rw [← s₂.2] at c₂
  refine ⟨fun x => u ((Ray.stop (around U z) A (γ₁ x)).exitPath A), _, a₁.sub a₂, ?_, ?_⟩
  · refine (eLpNorm_sub_le a₁.aestronglyMeasurable a₂.aestronglyMeasurable (by norm_num)).trans ((add_le_add b₁ b₂).trans ?_)
    have h0 : 0 ≤ err q := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_add h0 h0, two_mul]
  · filter_upwards [ae_of_ae_map s₁.1 c₁, ae_of_ae_map s₂.1 c₂, N25_1Fin.rg_proper hE l₁, N25_1Fin.rg_proper hE l₂,
      S.same] with x d₁ d₂ r₁ r₂ hz
    have hZ := stop_exitPath_eq r₁ r₂ hA.1 hA.2.2 (code_of_geometry hz)
    refine ⟨d₁.1, ?_⟩
    have e₁ := d₁.2
    have e₂ := d₂.2
    rw [← hZ] at e₂
    have hW := N30_2Around.points_around hU z
    rw [N26_3Fin.move_apply hW _ _ φ t ht] at e₁ e₂
    show h₁ x t - h₂ x t = _
    unfold idxAt
    push_cast
    show _ = _ + (D _ - D _)
    linear_combination e₁ - e₂

end IGBlueprint.Lib.N31_3Fin
