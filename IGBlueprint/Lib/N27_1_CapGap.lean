import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_TrialTail
import IGBlueprint.Lib.N27_1_EqualBranches
import IGBlueprint.Lib.N27_1_CapFresh

/-! 27.1: the cap contact with equal turns from the calibrated data. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem CapGap {K : Set ℂ} {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {f : Flattening}
    {a b : Passage} {s t x : ℝ} {e : Side}
    (hc : ContinuousOn g K) (hi : InjOn g K) (hl : PairLift K g L)
    (hcv : Convex ℝ K) (hx : (x : ℂ) ∈ K)
    (hside : ∀ z ∈ K, 0 < z.im → 0 < e.sign * (-f.F (g z)).im)
    (hf : f.straight a s) (ha : a.localArc s) (hg : g x = a.pos s)
    (hcal : ∀ᶠ u in 𝓝[>] s, ∃ r : ℝ, (r : ℂ) ∈ K ∧ 0 < e.sign * (x-r) ∧
      g r = a.pos u ∧ a.arg s u = e.select 0 π + L x r)
    (hb : g x = b.pos t)
    {c : Passage} {k : ℝ} (hk : flowing k) (hc0 : c.offset = 0)
    (hw : c.wallGap k x (e.sign * lam k) e 0)
    {τ : ℝ → ℝ} (ht : Tendsto τ (𝓝[<] t) (late c.I))
    (hpos : ∀ᶠ v in 𝓝[<] t, c.pos (τ v) ∈ K ∧ g (c.pos (τ v)) = b.pos v)
    (hread : ∀ᶠ v in 𝓝[<] t, Tendsto (c.arg (τ v)) (late c.I)
      (𝓝 (b.arg v t - L (c.pos (τ v)) x)))
    {T : ℝ} {C : Set ℂ} (hT : s < T) (hiA : a.isolatedIn (a.I ∩ Iic T) s)
    (harc : b.localArc t) (htI : Iic t ⊆ b.I) (hbC : ContinuousOn b.pos (Iic t))
    {z : ℂ} (hstart : Tendsto b.pos atBot (𝓝 z)) (hne : b.pos t ≠ z)
    (hcap : b.pos '' (b.I ∩ Iio t) ⊆ C) (hd : Disjoint C (a.earlier T))
    (hoff : b.offset = a.offset) :
    capContact a b k e T C := by

  have hab : a.pos s = b.pos t := hg.symm.trans hb
  have hfresh := CapFresh hab hT hiA harc htI hbC hstart hne hcap hd
  obtain ⟨hh, m, hbr⟩ :=
    EqualBranches hc hi hl hcv hx hside hf ha hg hcal hb hk hc0 hw ht hpos hread
  refine ⟨s, t, f, m, m, hT, hiA, hfresh, hab, hcap, hd, hf, hh, hbr, ?_⟩
  rw [hoff]
  simp

end IGBlueprint.Lib.N27_1
