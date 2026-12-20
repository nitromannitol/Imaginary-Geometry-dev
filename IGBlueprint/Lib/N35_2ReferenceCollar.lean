import IGBlueprint.Lib.N20_2Force
import IGBlueprint.Lib.N35_2Coincident

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.LbHit IGBlueprint.Lib.OneRad
  IGBlueprint.Lib.OneLaw IGBlueprint.Lib.LbFin IGBlueprint.Lib.N20_2

/-- In the noncolliding one-force range the antipodal reference gap
satisfies the collar estimate with any strictly positive exponent. -/
theorem ae_reference_collar {q ρ μ w E : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hsub : q/2-2 ≤ ρ) (hE : 0 < E) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, (∀ t, r.oneGap t ∈ Ioo 0 (2*π)) ∧
      ∃ c > 0, ∀ t : ℝ≥0, c ≤ Real.sin (r.oneGap t/2)*Real.exp (E*atr r.oneGap t) := by
  have hx : π ∈ Icc 0 (2*π) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  have hxI : π ∈ Ioo 0 (2*π) := ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩
  obtain ⟨P,hP,hB,hP0⟩ := RadTransfer.exists_wiener
  letI := hP
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  have hB0 := RadTransfer.canonBM0_zero
  unfold OneRadial
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  have hH := lbHyp (q := q) (μ := μ) hB hBm hBc hB0 hρ hx
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB hBm hBc hρ hx
  have hae : ∀ᵐ f ∂P, f∈Gd q ρ μ π RadTransfer.canonBM0 P := ae_iff.2 hnull
  have hn := hH.ae_noCollision (by linarith) (by rw [neg_sq,Real.sq_sqrt hq.le]; linarith) hxI
  have hc := hH.ae_collar hxI hE (by rw [neg_sq,Real.sq_sqrt hq.le]; linarith)
  filter_upwards [hae,hn,hc] with f hf hnf hcf
  have hgap : (radProc q ρ μ w π RadTransfer.canonBM0 f).oneGap =
      fun t => Xg q ρ μ π RadTransfer.canonBM0 P t f := by
    funext t
    rw [radProc_of_mem hf,oneGap_build,Xg_of_mem hf]
  rw [hgap]
  exact ⟨hnf hf,by
    obtain ⟨c,hc0,hc'⟩ := hcf hf
    exact ⟨c,hc0,fun t => hc' t (fun u _ => hnf hf u)⟩⟩

end IGBlueprint.Lib.N35_2
