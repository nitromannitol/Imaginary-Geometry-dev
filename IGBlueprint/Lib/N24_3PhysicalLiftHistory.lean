import IGBlueprint.Lib.N24_3PhysicalChartHistory
import IGBlueprint.Lib.N24_3JointMarks

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The canonical closed read of an actual continuous extension
agrees with that extension at every closed-disk point. -/
theorem closedTransition_eq_self {A : ℂ→ℂ} (hc : ContinuousOn A (closure D)) :
    EqOn (closedTransition A) A (closure D) := by
  intro q hq
  unfold closedTransition
  split_ifs with hqD
  · rfl
  · letI := mem_closure_iff_nhdsWithin_neBot.1 hq
    exact ((hc q hq).mono subset_closure).tendsto.limUnder_eq

/-- Full real lifts of the actual chart history, with the integer
argument determined by the specified inverse derivative lift. -/
theorem physical_chart_lift_history {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    {c : InteriorChart} (hc : c.good) {W : ℂ≃ₜℂ} {O : Set ℂ} (hO : IsOpen O)
    (hOU : O⊆points c.U) (hWF : EqOn W c.f O)
    {A B : ℝ→ℂ→ℂ} (h : PhysicalChartHistory e y T σ W c O A B)
    (he : e.geometricTo T) (hy : ∀ u≤σ T,reciprocalDisk (y.trace u) u (y.inv u)) :
    ∀ s≤T,
      let ell := fun x=>x+closedArgument (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)
      Continuous ell ∧ (∀ x,cis (ell x)=A s (cis x)) ∧
      (∀ x,ell (x+fullTurn)=ell x+fullTurn) ∧ StrictMono ell := by
  intro s hs ell
  obtain ⟨r,hr,hr1,hAd,hAi,hAn,hclear⟩ := h.collar s hs
  have hOV : W '' O⊆points c.V := by
    rintro z ⟨x,hx,rfl⟩
    rw [hWF hx]
    exact (chart_bijections hc).1.2.mapsTo (hOU hx)
  have ha : ContinuousOn (totalChartArgument c) (W '' O) :=
    (hc.2.2.2.2.2.2.1.mono hOV).congr (fun z hz=>totalChartArgument_eq c (hOV hz))
  have harg (x : ℂ) (hx : x∈O) := chart_argument_inverse_deriv hc (hOU hx)
  obtain ⟨hb,hbarg⟩ := relative_argument_collar_spec ((he.2.2.2 s hs).2.1).1 (hy _ (σ.monotone hs))
    W hO (hc.2.2.2.1.mono hOU) hWF ha harg (h.bijA s hs).mapsTo (h.chart s hs) hr hr1 hAd hAi hclear
  have hunit (q : ℂ) (hq : ‖q‖=1) : ‖reflectedTransition (A s) q‖=1 := by
    rw [reflectedTransition,if_neg (by rw [hq];exact lt_irrefl _),
      closedTransition_eq_self (h.contA s hs) (N20_2.mem_closure_D hq)]
    exact h.unit s hs q hq
  have hins (z : ℂ) (hz : r<‖z‖) (hz1 : ‖z‖<1) : ‖reflectedTransition (A s) z‖<1 := by
    have hzD := mem_ball_zero_iff.2 hz1
    rw [reflectedTransition,if_neg (not_lt_of_ge hz1.le),closedTransition,if_pos (show z∈D from hzD)]
    exact mem_ball_zero_iff.1 ((h.bijA s hs).mapsTo hzD)
  obtain ⟨hc',hp,ht,hm⟩ := closed_circle_lift hr hr1 hAd hAi hAn hunit hins hb hbarg
  refine ⟨hc',fun x=>?_,ht,hm⟩
  rw [hp x,reflectedTransition,if_neg (by rw [norm_cis];exact lt_irrefl _)]
  exact closedTransition_eq_self (h.contA s hs) (N20_2.mem_closure_D (norm_cis x))

end IGBlueprint.Lib.N24_3
