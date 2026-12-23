import IGBlueprint.Lib.N65_3FinWal
import IGBlueprint.Lib.N65_4FinISpl

/-!
# Node 65.4, `RideStep`: the old lap is a wall

`wall_real`: near each real point `y` of the next level whose image is in the open half-plane, the chart `outChart d` carries the reals along a listed ray. The ray runs to the
side `(Fusion.side d).opp`. This is `N65_3Fin.wall_joint` at an arbitrary real point: each real point is a point of the lap (`lapCo`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_3Fin (lapCo lapCo_cont lapCo_mono lapCo_mem lap_clock lapAt_cl OldRay Runs lray emb)
open IGBlueprint.Lib.N65_2Fin (upp)

/-- Near `y` the chart of `d` carries the reals along the listed ray `i`, to the side `(Fusion.side d).opp`. -/
def WallAt (d : Fusion) (y : ℝ) (i : ℕ) : Prop :=
  ∃ δ > 0, ∃ b : ℝ → ℝ, (lray d (Fusion.side d) i).localArc (b y) ∧ ContinuousOn b (Ioo (y - δ) (y + δ)) ∧
    StrictMonoOn (fun x => (Fusion.side d).opp.sign * b x) (Ioo (y - δ) (y + δ)) ∧
    ∀ x ∈ Ioo (y - δ) (y + δ), pt ((lray d (Fusion.side d) i).pos (b x)) = N64_3Fin.outChart d (realPt x)

theorem wall_real {d : Fusion} (h : glue d) (hO : OldRay d) {y : ℝ} (hy : N64_3Fin.outChart d (realPt y) ∈ half) :
    ∃ i, planeList i ∈ H ∧ WallAt d y i := by
  set σ := Fusion.side d with hσ
  obtain ⟨ξ, c1, c2, c3⟩ := lap_clock h
  have hcl : ∀ y, lapCo σ y ∈ Icc (-1 : ℝ) 0 := fun y => Ioo_subset_Icc_self (lapCo_mem σ y).1
  have him : ∀ y, coverOut d.u ((oldBanks d σ).run (ξ (lapCo σ y))) = N64_3Fin.outChart d (realPt y) := fun y => by
    rw [(c3 _ (hcl y)).2]
    have h5 := (emb h).2.2.2.2.2.2.2.2 (N63_6Fin.toRight_cl σ (lapAt_cl (lapCo σ y)))
    have h6 : coverIn d.u (inclusion d (σ.toRight (lapAt (lapCo σ y)))) = Fusion.chart d (coverOut Complex.I (σ.toRight (lapAt (lapCo σ y)))) := h5
    show exchange (coverIn d.u (inclusion d (σ.toRight (lapAt (lapCo σ y))))) = exchange (Fusion.chart d (realPt y))
    rw [h6, (lapCo_mem σ y).2]
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have m1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨le_rfl, by norm_num⟩
  have hx : ξ (lapCo σ y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(c3 _ m0).1.1.trans_lt (c2 (hcl y) m0 (lapCo_mem σ y).1.2), (c2 m1 (hcl y) (lapCo_mem σ y).1.1).trans_le (c3 _ m1).1.2⟩
  obtain ⟨i, hi, τ, hτ, ε, hε, μ, e1, e2, e3, e4⟩ := hO σ _ hx (by rw [him]; exact hy)
  have hc : Continuous fun y => ξ (lapCo σ y) := c1.comp_continuous (lapCo_cont σ) hcl
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually (Icc_mem_nhds
    (show ξ (lapCo σ y) - ε < ξ (lapCo σ y) by linarith) (show ξ (lapCo σ y) < ξ (lapCo σ y) + ε by linarith)))
  have h3 : ∀ x ∈ Ioo (y - δ) (y + δ), ξ (lapCo σ x) ∈ Icc (ξ (lapCo σ y) - ε) (ξ (lapCo σ y) + ε) := fun x hx => h2 (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine ⟨i, hi, δ, hδ, fun x => μ (ξ (lapCo σ x)), by simp only [e3]; exact hτ, e1.comp hc.continuousOn h3, fun a ha b hb hab => ?_, fun x hx => ?_⟩
  · have h4 := lapCo_mono σ hab
    have h5 : ∀ a ∈ Ioo (y - δ) (y + δ), ∀ b ∈ Ioo (y - δ) (y + δ), lapCo σ a < lapCo σ b → μ (ξ (lapCo σ b)) < μ (ξ (lapCo σ a)) := fun a ha b hb h =>
      e2 (h3 b hb) (h3 a ha) (c2 (hcl a) (hcl b) h)
    have h6 := h5 a ha b hb
    have h7 := h5 b hb a ha
    show (Fusion.side d).opp.sign * μ (ξ (lapCo σ a)) < (Fusion.side d).opp.sign * μ (ξ (lapCo σ b))
    rw [← hσ]
    clear_value σ
    cases σ <;> simp only [Side.opp, Side.sign] at h4 ⊢
    · have h8 := h7 (by linarith)
      linarith
    · have h8 := h6 (by linarith)
      linarith
  · rw [← him x]; exact e4 _ (h3 x hx)

/-- **The wall, almost surely.** -/
theorem wall_ae (hi : N66_3Fin.Inp) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ y : ℝ, N64_3Fin.outChart (fusedAt K w g u) (realPt y) ∈ half → ∃ i, planeList i ∈ H ∧ WallAt (fusedAt K w g u) y i := by
  filter_upwards [N65_3Fin.oldRay hi.h47 hK hw hu, facts_ae hi hK hw hu] with g h1 h2 y hy
  exact wall_real h2.1.glue (h1 h2.1.glue) hy

end IGBlueprint.Lib.N65_4Fin
