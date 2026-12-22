import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N27_1_NormPairs
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1
namespace Items

variable {s x' : ℝ} {b : PlaneRay} {f g : ℂ → ℂ} {δ : ℂ → ℝ} {q ψ : ℂ → ℂ}

/-- IG 27.1 piece 2.08: the old logarithm is the exterior logarithm along the path. -/
theorem continueLog {l : Passage} {u : ℝ → ℂ}
    (hb : Before s b l) (hu : Along s x' f l u)
    (ho : OuterLog b s ψ) {v : ℂ}
    (hq : OpenLog b s x' g v δ q)
    (he : ∀ z ∈ IGBlueprint.H, Complex.exp (ψ (q z)) = f z) :
    ∀ r ∈ l.I ∩ Ici s, l.pos r = ψ (q (u r)) := by
  obtain ⟨hsI, hdown, -, -, hlc, -, hls, -, -, hpast⟩ := hb
  obtain ⟨hus, huc, huH, -, -, hexpu⟩ := hu
  obtain ⟨⟨O, hO, hsub, hqO⟩, -, -, hq0, hqm, -, -⟩ := hq
  have hψ0 : ψ 0 = b.tipLog s := ho.1.2.2.2.2.2
  set J : Set ℝ := l.I ∩ Ici s with hJ
  have hJpre : IsPreconnected J := by
    refine (Set.OrdConnected.isPreconnected ⟨fun x hx y hy z hz => ?_⟩)
    exact ⟨hdown y hy.1 hz.2, hx.2.trans hz.1⟩
  have huends : ∀ r ∈ J, u r ∈ ends x' ∧ q (u r) ∈ insert (0:ℂ) rightHP := by
    intro r hr
    rcases (show s ≤ r from hr.2).lt_or_eq with h | h
    · have h1 : u r ∈ IGBlueprint.H := huH r ⟨hr.1, h⟩
      exact ⟨Or.inr (Or.inr h1), Or.inr (hqm (Or.inr h1))⟩
    · rw [← h, hus]
      exact ⟨Or.inl rfl, Or.inl hq0⟩
  have hcomp : ContinuousOn (fun r => ψ (q (u r))) J := by
    have h1 : ContinuousOn (fun r => q (u r)) J :=
      hqO.continuousOn.comp huc fun r hr => hsub (huends r hr).1
    exact ho.2.1.comp h1 fun r hr => (huends r hr).2
  set D : ℝ → ℂ := fun r => l.pos r - ψ (q (u r)) with hD
  have hDc : ContinuousOn D J := (hlc.mono inter_subset_left).sub hcomp
  have hDs : D s = 0 := by
    rw [hD]
    simp only [hus, hq0, hψ0, hls, sub_self]
  have hD1 : ∀ r ∈ J, Complex.exp (D r) = 1 := by
    intro r hr
    rcases (show s ≤ r from hr.2).lt_or_eq with h | h
    · have h1 : u r ∈ IGBlueprint.H := huH r ⟨hr.1, h⟩
      rw [hD]
      simp only [Complex.exp_sub]
      rw [hexpu r ⟨hr.1, h⟩, he _ h1, div_self]
      rw [← hexpu r ⟨hr.1, h⟩]
      exact Complex.exp_ne_zero _
    · rw [← h, hDs, Complex.exp_zero]
  have hturn : ∀ r ∈ J, ∃ n : ℤ, (D r).im = n * (2*π) := by
    intro r hr
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hD1 r hr)
    refine ⟨n, ?_⟩
    rw [hn]
    simp
  intro r hr
  have hsJ : s ∈ J := ⟨hsI, le_refl s⟩
  have h1 : (D r).im = (D s).im :=
    const_of_turns hJpre (Complex.continuous_im.comp_continuousOn hDc) hturn hr hsJ
  rw [hDs, Complex.zero_im] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hD1 r hr)
  have hn0 : n = 0 := by
    rw [hn] at h1
    simp [Real.pi_ne_zero] at h1
    exact h1
  have h2 : D r = 0 := by
    rw [hn, hn0]
    simp
  exact sub_eq_zero.1 h2

end Items
end IGBlueprint.Lib.N27_1.Q025
