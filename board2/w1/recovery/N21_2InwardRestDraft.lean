import IGBlueprint.Lib.N21_2KernelTurn
import IGBlueprint.Lib.N21_2AnchorRestrict

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N20_1R

/-- The normalization at the next plane cut differs from the raw
radial continuing lift by an integer turn of both angles. -/
theorem inward_rest_turn (e : PlaneRay) (ρ s : ℝ) (T : ℝ≥0) :
    ∃ k : ℤ, e.inward (s+T)=turnRadial (2*π*k) ((e.inward s).rest T) ∧
      e.initial ρ (s+T)=CircleWord.reciprocal ((e.inward s).W T+2*π*k)
        ((e.inward s).V 0 T+2*π*k) ρ := by
  have hw (u : ℝ) : cis (e.w u)=cis (-e.U u) := by
    unfold PlaneRay.w
    have h := N21_3.cis_fracTurn' (e.U u)
    have hn (x : ℝ) : cis (-x)=(cis x)⁻¹ := by unfold cis;rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    rw [hn,hn,h]
  have he : cis (e.w (s+T))=cis ((e.inward s).W T) := by
    rw [hw]
    change cis (-e.U (s+T))=cis (e.w s-(e.U (s+T)-e.U s))
    rw [show e.w s-(e.U (s+T)-e.U s)=e.w s+(-e.U (s+T)+e.U s) by ring,cis_add,hw,← cis_add]
    congr 1
    ring
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hk' := congrArg Complex.im hk
  norm_num [cis,Complex.mul_re,Complex.mul_im] at hk'
  have hW : e.w (s+T)=(e.inward s).W T+2*π*k := by linarith
  refine ⟨k,?_,?_⟩
  · simp only [PlaneRay.inward,Radial.rest,turnRadial,Radial.mk.injEq]
    refine ⟨?_,?_,by simp [PlaneRay.inward,Radial.rest,turnRadial]⟩
    · funext t
      change e.w (s+T)-(e.U (s+T+t)-e.U (s+T))=
        e.w s-(e.U (s+(T+t:ℝ≥0))-e.U s)+2*π*k
      change e.w (s+T)=e.w s-(e.U (s+T)-e.U s)+2*π*k at hW
      rw [hW,NNReal.coe_add,← add_assoc]
      ring
    · funext i t
      by_cases hi : i=0
      · subst i
        simp only [PlaneRay.inward,Radial.rest,turnRadial,Sh,ite_true,NNReal.coe_add]
        change e.w (s+T)=e.w s-(e.U (s+T)-e.U s)+2*π*k at hW
        rw [hW,← add_assoc]
        ring
      · simp [PlaneRay.inward,Radial.rest,turnRadial,Sh,hi]
  · unfold PlaneRay.initial PlaneRay.v
    rw [hW]
    congr 1
    change _=(e.inward s).W T-e.X (s+T)+2*π*k
    ring

theorem diskReduction_shift_turn (p : Seed) (g : DiskField) (k : ℤ) :
    reduceField p.r (restrictField punctured (shift g (-(k:ℝ)*p.r)))=
      reduceField p.r (restrictField punctured g) := by
  have hsub : punctured≤dWin := by
    intro z hz
    change z ∈ interior D
    rw [RadGen.isOpen_D.interior_eq]
    exact (interior_subset hz).1
  rw [restrict_shift hsub]
  apply reduce_eq_iff_window.mpr
  refine ⟨k,?_⟩
  rw [shift_shift_window,show -(k:ℝ)*p.r+(k:ℝ)*p.r=0 by ring,shift_zero_window]

end IGBlueprint.Lib.N21_2
