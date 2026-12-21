import IGBlueprint.Lib.N3_2SecondSeedAccess
import InteractingSLE.Spec.ZhanGT4.D9Gap

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- A fixed protected real disc has a uniformly sized image disc for
every hydrodynamically normalized hull enclosed by a fixed hull.
Derivative monotonicity and the holomorphic Koebe estimate fix the
radius before the actual two explored hulls are selected. -/
theorem protected_uniform_real_image {B : Set ℂ} (hB : IsHPHull B)
    {q d : ℝ} (hd : 0<d) (hqb : Disjoint (ball (q:ℂ) (2*d)) B) :
    ∃ r>0,∀ {K : Set ℂ} {g : ℂ→ℂ},IsHPHull K→K⊆B→IsMapOut K g→
      ∃ G : ℂ→ℂ,DifferentiableOn ℂ G (ball (q:ℂ) d) ∧ InjOn G (ball (q:ℂ) d) ∧
        EqOn G g (ball (q:ℂ) d∩H) ∧ (G q).im=0 ∧
        (∀ z∈ball (q:ℂ) d, (G z).im=0→z.im=0) ∧
        ball (G q) r⊆G '' ball (q:ℂ) d := by
  obtain ⟨gB,hgB⟩ := hB.exists_isMapOut
  obtain ⟨GB,hBd,hBe,-,-,-,hBi,hBup,hBlow,hBreal⟩ :=
    ConformalImageFull.IsMapOut.exists_reflection_full hB hgB (show 0<2*d by positivity) hqb
  have hhalf : 2*d/2=d := by ring
  rw [hhalf] at hBd hBe hBi hBreal
  have hsub : Disjoint (ball (q:ℂ) d) B := hqb.mono_left (ball_subset_ball (by linarith))
  have hm := (deriv_refl_re_pos hgB hd hBd hBi hBe hBreal hsub).2
  let r := 1/48*d*(deriv GB q).re
  have hr : 0<r := by dsimp [r];positivity
  refine ⟨r,hr,fun K g hK hKB hg=>?_⟩
  obtain ⟨G,hGd,hGe,-,-,-,hGi,hGup,hGlow,hGreal⟩ :=
    ConformalImageFull.IsMapOut.exists_reflection_full hK hg (show 0<2*d by positivity) (hqb.mono_right hKB)
  rw [hhalf] at hGd hGe hGi hGup hGlow hGreal
  have hq : (q:ℂ)∈ball (q:ℂ) d := mem_ball_self hd
  have hRe := re_deriv_le_of_subset hK hB hKB hg hgB hd hsub
    (hGd.differentiableAt (isOpen_ball.mem_nhds hq)) (hBd.differentiableAt (isOpen_ball.mem_nhds hq))
    (hGreal _ hq (by simp)) (hBreal _ hq (by simp)) hGe hBe
  have hnorm : (deriv GB q).re≤‖deriv G q‖ := hRe.trans (Complex.re_le_norm _)
  have hcov := QuantumZipper.CA.Koebe.ball_subset_image_koebe hGd hGi
  have hconst : QuantumZipper.CA.Koebe.koebeCovConst=1/48 := rfl
  rw [hconst] at hcov
  refine ⟨G,hGd,hGi,hGe,hGreal _ hq (by simp),?_,(ball_subset_ball ?_).trans hcov⟩
  · intro z hz hreal
    have hneg := fun hn : z.im<0 => (hGlow z hz hn).ne hreal
    have hpos := fun hp : 0<z.im => (hGup z hz hp).ne' hreal
    exact le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
  · dsimp [r]
    exact mul_le_mul_of_nonneg_left hnorm (by positivity)

/-- The two exposed bank values lie at least two protected image
radii apart if they straddle the image of the real separator and
neither is the image of a real point of its genuine protected disc. -/
theorem protected_two_bank_gap {G : ℂ→ℂ} {q d r B C : ℝ} (hr : 0<r)
    (hq : (G q).im=0) (hcov : ball (G q) r⊆G '' ball (q:ℂ) d)
    (hreal : ∀ z∈ball (q:ℂ) d,(G z).im=0→z.im=0)
    (hord : B≤(G q).re ∧ (G q).re≤C)
    (hB : ∀ x : ℝ,(x:ℂ)∈ball (q:ℂ) d→G x≠(B:ℂ))
    (hC : ∀ x : ℝ,(x:ℂ)∈ball (q:ℂ) d→G x≠(C:ℂ)) : 2*r≤C-B := by
  have hq' : G q=((G q).re:ℂ) := Complex.ext (by simp) (by simp [hq])
  have hm (v : ℝ) (hv : ∀ x : ℝ,(x:ℂ)∈ball (q:ℂ) d→G x≠(v:ℂ)) :
      r≤|v-(G q).re| := by
    by_contra hn
    have hball : (v:ℂ)∈ball (G q) r := by
      rw [hq',mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact lt_of_not_ge hn
    obtain ⟨z,hz,he⟩ := hcov hball
    have hz0 : z.im=0 := hreal z hz (by rw [he];simp)
    have hz' : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hz0])
    rw [hz'] at hz he
    exact hv z.re hz he
  have h₁ := hm B hB
  have h₂ := hm C hC
  rw [abs_of_nonpos (sub_nonpos.2 hord.1),abs_of_nonneg (sub_nonneg.2 hord.2)] at h₁ h₂
  linarith

end IGBlueprint.Lib.N3_2
