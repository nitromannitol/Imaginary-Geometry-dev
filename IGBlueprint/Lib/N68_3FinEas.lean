import IGBlueprint.Lib.N68_3FinDefs
import IGBlueprint.Lib.N44_1FinCod
import IGBlueprint.Lib.N49_2FinAsm
import IGBlueprint.Lib.N37_4FinPsC
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N4_3Rep

/-!
# Node 68.3: the two easy steps

`sameStep`: two fillings with the same order of visits at a dense list are equal. `closeStep`: the segment between the feet of the arms is a closing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **Order fixes the curve.** -/
theorem sameStep : SameStep := by
  intro K w G G' _ _ hG hG' h
  obtain ⟨z, hz⟩ := N49_2Fin.exists_inHalf
  filter_upwards [h z hz, hG.1.2.2.2.2 z hz, hG'.1.2.2.2.2 z hz] with g h1 h2 h3
  refine N44_1Fin.Cod.same_of_order h2 h3 (funext fun i => funext fun j => propext ?_)
  by_cases hij : i = j
  · subst hij; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact h1 i j hij

/-- The end of a stopped arm. -/
theorem arm_foot {K : ℝ} {w : Word} {u : ℂ} {g : HField} (h : stoppingLaw K w u g) (s : Side) :
    ∃ x ∈ s.opp.ray, (stoppedArm K w u g s).finish = realPt x := by
  obtain ⟨⟨⟨-, -, h1, h2, h3, -⟩, -⟩, -, -⟩ := h s
  exact ⟨_, h3, (N1_1J.part_finish _ _ _).trans (h1.trans h2)⟩

/-- **A closing exists**: the segment between the feet. -/
theorem closeStep : CloseStep := by
  intro K w u g h
  obtain ⟨a, ha, ea⟩ := arm_foot h .right
  obtain ⟨b, hb, eb⟩ := arm_foot h .left
  have ha' : a < 0 := by have : 0 < Side.sign .left * a := ha; simp only [Side.sign] at this; linarith
  have hb' : 0 < b := by have : 0 < Side.sign .right * b := hb; simpa only [Side.sign, one_mul] using this
  set f : ℝ → Sph := fun t => realPt (a + t * (b - a)) with hf
  have hc : ContinuousOn f unitInterval := by
    have : Continuous f := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (by fun_prop)
    exact this.continuousOn
  have hsub : (Curve.ofFun f).trace ⊆ range realPt := by
    rw [N5_2.trace_ofFun hc]; rintro _ ⟨t, -, rfl⟩; exact ⟨_, rfl⟩
  refine ⟨Curve.ofFun f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N4_3Rep.start_ofFun hc, ea]; simp [hf]
  · rw [N37_4Fin.finish_ofFun hc, eb]; simp [hf]
  · rintro _ ⟨t, ht, rfl⟩ hx
    obtain ⟨y, hy⟩ := hsub ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    rw [← hy] at hx
    obtain ⟨v, hv, e⟩ := hx
    have h1 : v = (y : ℂ) := OnePoint.coe_injective e
    have h2 : 0 < v.im := hv
    rw [h1] at h2; simp at h2
  · rw [N5_2.trace_ofFun hc]
    have hab : 0 < b - a := by linarith
    refine ⟨-a / (b - a), ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
    show realPt _ = pt 0
    rw [div_mul_cancel₀ _ hab.ne']; simp [realPt]
  · intro hx
    obtain ⟨y, hy⟩ := hsub hx
    exact OnePoint.coe_ne_infty _ hy

end IGBlueprint.Lib.N68_3Fin
