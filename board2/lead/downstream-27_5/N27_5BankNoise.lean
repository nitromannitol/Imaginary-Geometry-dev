import IGBlueprint.Lib.N27_5ReflectedProfiles

/-! Uniform norm control of the actual Jacobian-pushed bank tests
lets one full-measure local noise event handle all such readings.
The early finitely many tests may be replaced by zero for this limit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Real
open InteractingSLE.Sobolev LQGMetric ComplexConjugate

namespace IGBlueprint.Lib.N27_5BankNoise
open N28_3 N27_5CollarRescale N27_5CollarProfiles N59_2

/-- Eventual compact support and H³ control of the exact rescaled
tests imply vanishing of the original unrescaled readings. -/
theorem vanishing_pushed_tests {U V : Window} (g : Fld U) (N : ℕ)
    (hGeo : ∀ n : ℕ,(verticalScale ((2:ℝ)^(n+N)) (by positivity)) ⁻¹' points V⊆points U)
    (ζ : Test V) {c : ℝ} (hc : 0<c) {K : Set ℂ} (hK : IsCompact K) (hKV : K⊆points V)
    (hflat : ∀ z∈K,ζ z=c)
    (hN : Tendsto (fun n=>negSobolevSq 2
      (localRescale ((2:ℝ)^(n+N)) (by positivity) (hGeo n) g) ζ) atTop (𝓝 0))
    (ψ : ℕ→Test U) {B : ℝ}
    (hP : ∀ᶠ n in atTop,tsupport (rescaleTest (ψ n) (by positivity : 0<(2:ℝ)^n))⊆K ∧
      IGBlueprint.sobolevSq 3 (rescaleTest (ψ n) (by positivity : 0<(2:ℝ)^n))≤B) :
    Tendsto (fun n=>g (ψ n)) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 hP
  let Φ₀ (n : ℕ) := rescaleTest (ψ n) (by positivity : 0<(2:ℝ)^n)
  let Φ (n : ℕ) : PlaneTest := if m≤n then Φ₀ n else 0
  have hΦ (n : ℕ) : tsupport (Φ n)⊆K := by
    by_cases hn : m≤n
    · simpa [Φ,hn,Φ₀] using (hm n hn).1
    · simp [Φ,hn]
  have hB (n : ℕ) : IGBlueprint.sobolevSq 3 (Φ n)≤max B 0 := by
    by_cases hn : m≤n
    · exact (show IGBlueprint.sobolevSq 3 (Φ n)≤B by simpa [Φ,hn,Φ₀] using (hm n hn).2).trans (le_max_left _ _)
    · simp [Φ,hn,IGBlueprint.sobolevSq]
  have hB' (n : ℕ) : InteractingSLE.Sobolev.sobolevSq 2 (Φ n : ℂ→ℝ)≤ENNReal.ofReal (max B 0) :=
    (transverse_H2_le_real_H3 (Φ n)).trans (ENNReal.ofReal_le_ofReal (hB n))
  obtain ⟨hs,hl⟩ := all_local_profiles_zero g N hGeo ζ hc hK hKV hflat hN Φ hΦ
    (ENNReal.ofReal (max B 0)) ENNReal.ofReal_ne_top hB'
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop m,hs] with n hn hs'
  have he : asTest U (localThin (Φ n) n)=ψ n := by
    ext z
    have hd : 0<(2:ℝ)^n := by positivity
    change asTest U (fun w : ℂ=>(2:ℝ)^n*Φ n (w.re+((2:ℝ)^n*w.im:ℝ)*Complex.I)) z=ψ n z
    rw [thin_asTest_apply (Φ n) hd hs',show Φ n=Φ₀ n from if_pos hn]
    exact rescaleTest_thin (ψ n) hd z
  rw [he]

/-- The exact pushed bank tests, with their physical inverse
Jacobian, vanish on the same local noise event for every eligible
reflected chart and compact bounded profile family. -/
theorem reflected_vanishing {U V B : Window} (g : Fld U) (N : ℕ)
    (hGeo : ∀ n : ℕ,(verticalScale ((2:ℝ)^(n+N)) (by positivity)) ⁻¹' points V⊆points U)
    (ζ : Test V) {c : ℝ} (hc : 0<c) {L : Set ℂ} (hL : IsCompact L) (hLV : L⊆points V)
    (hflat : ∀ z∈L,ζ z=c)
    (hN : Tendsto (fun n=>negSobolevSq 2
      (localRescale ((2:ℝ)^(n+N)) (by positivity) (hGeo n) g) ζ) atTop (𝓝 0))
    {F G : ℂ→ℂ} {x ε : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball (x:ℂ) ε)) (hFi : InjOn F (Metric.ball (x:ℂ) ε))
    (href : ∀ z∈Metric.ball (x:ℂ) ε,F (conj z)=conj (F z))
    (hG : DifferentiableOn ℂ G (points B))
    (hFG : ∀ z∈points B,F (G z)=z)
    (hGF : ∀ w∈Metric.ball (x:ℂ) ε,F w∈points B → G (F w)=w)
    {P : Test B→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆G '' points B)
    (hPj : ∀ (φ : Test B) z,z∈points B → P φ (G z)*‖deriv G z‖^2=φ z)
    (hbase : ∀ z∈L,(z.re:ℂ)∈Metric.ball (x:ℂ) ε)
    (Φ : ℕ→PlaneTest) {D : ℝ} (hD : ∀ n,IGBlueprint.sobolevSq 3 (Φ n)≤D)
    (hS : ∀ᶠ n in atTop,tsupport (localThin (Φ n) n)⊆points B ∧
      tsupport (rescaleTest (P (asTest B (localThin (Φ n) n))) (by positivity : 0<(2:ℝ)^n))⊆L) :
    Tendsto (fun n=>g (P (asTest B (localThin (Φ n) n)))) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := N27_5ReflectedProfiles.local_reflected_profile_norm_uniform
    hF hFi href hG hFG hGF hPs hPj hL hbase Φ hD hS
  exact vanishing_pushed_tests g N hGeo ζ hc hL hLV hflat hN
    (fun n=>P (asTest B (localThin (Φ n) n))) ((hS.and hC).mono fun n hn=>⟨hn.1.2,hn.2⟩)

end IGBlueprint.Lib.N27_5BankNoise

#print axioms IGBlueprint.Lib.N27_5BankNoise.vanishing_pushed_tests
#print axioms IGBlueprint.Lib.N27_5BankNoise.reflected_vanishing
