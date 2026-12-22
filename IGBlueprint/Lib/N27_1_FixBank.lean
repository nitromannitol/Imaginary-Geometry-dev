import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_TrialDisk
import IGBlueprint.Lib.N27_1_StripInverse
import IGBlueprint.Lib.N27_1_StripOrder
import IGBlueprint.Lib.N27_1_Calibrate
import IGBlueprint.Lib.N27_1_OldReading
import IGBlueprint.Lib.N27_1_StripFresh
import IGBlueprint.Lib.N27_1_StripStraight

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def readyBank (a : Passage) (T : ℝ) (e : Side) (g : ℂ → ℂ) (L : ℂ → ℂ → ℝ) : Prop :=
  PairLift (closure trialDisk) g L ∧
  ∀ x : ℝ, |x| < 2 → ∃ (u : ℝ) (F : Flattening),
    u < T ∧ a.isolatedIn (a.I ∩ Iic T) u ∧ F.straight a u ∧ g x = a.pos u ∧
    (∀ w ∈ closure trialDisk, 0 < w.im → 0 < e.sign * (-F.F (g w)).im) ∧
    ∀ᶠ v in 𝓝[>] u, ∃ r : ℝ, (r : ℂ) ∈ closure trialDisk ∧ 0 < e.sign * (x-r) ∧
      g r = a.pos v ∧ a.arg u v = e.select 0 π + L x r

theorem FixBank {a : Passage} {T : ℝ} {f : Flattening} {e : Side}
    {g : ℂ → ℂ} {l r : ℝ} (h : arcStrip a f T l r)
    (hf : PairLift univ f.F f.L) (hc : ContinuousOn g (closure trialDisk))
    (hi : InjOn g (closure trialDisk))
    (hd : DifferentiableOn ℂ g trialDisk)
    (hs : ∀ w ∈ closure trialDisk, 0 < w.im → 0 < e.sign * (-f.F (g w)).im)
    (hm : ∀ x ∈ Icc (-3 : ℝ) 3, g x ∈ a.pos '' Ioo l r ∧
      g x ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo l r))) :
    ∃ L, readyBank a T e g L := by
  obtain ⟨hDo, hDv, hDI, hDc, hDr⟩ := TrialDisk
  obtain ⟨L, hl⟩ := N27_2.lift_convex hDo hDv hDI hc hi hd
  have hj : ∀ x ∈ Icc (-3 : ℝ) 3, (x : ℂ) ∈ closure trialDisk := fun x hx => (hDr x).2 hx
  obtain ⟨p, hpc, hp⟩ := StripInverse h (J := Icc (-3 : ℝ) 3) (g := g)
    (hc.comp Complex.continuous_ofReal.continuousOn hj) (fun x hx => (hm x hx).1)
  have hr : ∀ z ∈ closure trialDisk, z.im = 0 → (f.F (g z)).im = 0 := fun z hz h0 => by
    have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
    have hJ : z.re ∈ Icc (-3 : ℝ) 3 := (hDr _).1 (by rw [hz']; exact hz)
    have h2 := hp _ hJ
    have h3 : (f.F (g (z.re : ℂ))).im = 0 := by
      rw [← h2.2]
      exact h.2.2.2.2.2 _ (Ioo_subset_Icc_self h2.1)
    rwa [hz'] at h3
  have ho := StripOrder h hc hi hl hf hDv.closure (subset_closure hDI) hr hs hj hp
  obtain ⟨L₀, hL, ha⟩ := Calibrate h hl hj hp ho hpc (convex_Icc _ _)
  refine ⟨L₀, hL, fun x hx => ?_⟩
  have hx' := abs_lt.1 hx
  have hxJ : x ∈ Icc (-3:ℝ) 3 := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hJn : Icc (-3:ℝ) 3 ∈ 𝓝 x := Icc_mem_nhds (by linarith [hx'.1]) (by linarith [hx'.2])
  obtain ⟨hpI, hpx⟩ := hp x hxJ
  obtain ⟨hiso, huT⟩ := StripFresh h hpI (by rw [hpx]; exact (hm x hxJ).2)
  obtain ⟨hstr, him⟩ := StripStraight h hf hpI
  refine ⟨p x, recenter f (a.pos (p x)), huT, hiso, hstr, hpx.symm, fun w hw h0 => ?_,
    OldReading hj (fun x hx => (hp x hx).2) ho hpc (convex_Icc _ _) ha hJn⟩
  rw [Complex.neg_im, him, ← Complex.neg_im]
  exact hs w hw h0

end IGBlueprint.Lib.N27_1
