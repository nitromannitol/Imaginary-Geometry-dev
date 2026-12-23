import IGBlueprint.Lib.N72_9FinHitCmn
import IGBlueprint.Lib.N72_9FinHitFrm
import IGBlueprint.Lib.N72_9FinArc

/-!
# Node 72.9, `HitStep`: the assembly

`NextStep`: the left bank and the right bank on the next sheet go on together over the half-plane. `hitStep_of`: `HitStep` from 72.7 and `NextStep`; of the two hypotheses of
`HitStep` only 72.1 is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9FinHit
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N62_7Fin (Clk)
open IGBlueprint.Lib.N72_9FinArc (start_ae)

/-- `A` and the image of `R` on the next sheet go on together over the half-plane. -/
def Next (A R : Curve) : Prop := ∀ κ, Clk κ → StrictMonoOn κ (Icc 0 1) →
  (∀ r ∈ Icc (0 : ℝ) 1, (R.map (coverShift 1)).run (κ r) = coverShift 1 (R.run r)) → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1,
    A.part 0 t = (R.map (coverShift 1)).part 0 (κ w) → A.run t ∈ half → Ahead A (R.map (coverShift 1)) t (κ w)

/-- **The banks of the example go on together.** -/
def NextStep : Prop := ∀ᵐ x ∂boundaryConeExample.markedLaw, (boundaryConeExample.shape x (boundaryConeExample.banks x)) →
  Next (boundaryConeExample.banks x .left) (boundaryConeExample.banks x .right)

/-- One turn on the axis. -/
theorem tw_ax : kp tw = N72_9FinCov.ax (2 * π) ∧ kp (-tw) = N72_9FinCov.ax (-(2 * π)) := by
  unfold N72_9FinCov.ax tw
  constructor <;> congr 1 <;> push_cast <;> ring

/-- **`HitStep`** from 72.7 and `NextStep`. -/
theorem hitStep_of (h7 : type_of% @IGBlueprint.n72_7) (n : NextStep) : HitStep := by
  intro h1 _
  have h0 := period_pos
  have hp : boundaryConeExample.good := ex_good (r := period (dual 8)/2) (by linarith)
  have hσ : 0 < boundaryConeExample.sourceSeed.σ := N28_4Fin.chi_pos' (Src.dual_pos (K := 8) (by norm_num))
  have hq : boundaryConeExample.sourceSeed.r / boundaryConeExample.sourceSeed.σ = π := by
    rw [src_r hp, div_eq_iff hσ.ne']
    show period (dual 8)/2 = π * chi (dual 8)
    unfold period; ring
  filter_upwards [start_ae h1 hp le_rfl hq, far_ae h1 h7, n] with x ⟨hs, ℓ, S, hℓ, gR, gL⟩ hfar hn
  have hn := hn hs
  obtain ⟨hli, hfi, hocc⟩ := hs
  obtain ⟨hord, -, hcl, -⟩ := hocc.1
  set Z := boundaryConeExample.banks x
  have hF : ContinuousOn coneProjection Z.closed := (N61_1.continuous_dilation (k := -1) (by norm_num)).comp_continuousOn hocc.2.1
  have hrim : ∀ s, (Z s).trace ⊆ Z.closed := fun s => by
    cases s
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right
  have hpi := Real.two_pi_pos
  have c1 : ∀ n : ℤ, cpt (n * (2 * π)) = pt 1 := fun n => by
    show pt (Complex.exp _) = _
    rw [Complex.exp_eq_one_iff.2 ⟨n, by push_cast; ring⟩]
  have f1 : kp tw ∉ (Z .left).trace := fun h => by
    rw [tw_ax.1] at h
    have := N72_9FinCov.ax_inj ((hfar _ (by simpa using c1 1) (Or.inl h)).trans N72_9FinCov.ax_zero.symm)
    exact hpi.ne' this
  have f2 : kp (-tw) ∉ (Z .right).trace := fun h => by
    rw [tw_ax.2] at h
    have := N72_9FinCov.ax_inj ((hfar _ (by simpa using c1 (-1)) (Or.inr h)).trans N72_9FinCov.ax_zero.symm)
    exact hpi.ne' (neg_eq_zero.1 this)
  exact joint_of_go rfl rfl (hord.1 .left).1 (hord.1 .right).1 ((hord.1 .left).2.1.trans hfi) ((hord.1 .right).2.1.trans hfi) ((hord.1 .left).2.2.trans hli.2.1)
    ((hord.1 .right).2.2.trans hli.2.1) (hF.mono (hrim _)) (hF.mono (hrim _)) f1 f2 hℓ gR gL hn

end IGBlueprint.Lib.N72_9FinHit
