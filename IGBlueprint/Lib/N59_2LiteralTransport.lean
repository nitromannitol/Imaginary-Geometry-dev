import IGBlueprint.RealReadings
import IGBlueprint.Lib.N59_2RescaleTest
import IGBlueprint.Lib.N59_2ThinTest
import IGBlueprint.Lib.N4_6FieldCompose

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N59_2

/-- Literal thin-strip readings transfer when the actual Jacobian-pushed
profiles have compact support and a uniform H³ bound. The same argument
handles every bounded family in the frozen boundaryValue definition. -/
theorem boundary_value_pullAdd {U V : Window} {F : ℂ→ℂ} {a : ℂ→ℝ}
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) (ha : ContinuousOn a (points V))
    {h : Fld U} {I J : Set ℝ} {b c : ℝ} (hb : boundaryValue h I b)
    (htransport : ∀ (P : Test V→Test U),
      (∀ φ, tsupport (P φ : ℂ→ℝ)⊆F '' points V) →
      (∀ (φ : Test V) z, z∈points V → P φ (F z)*‖deriv F z‖^2=φ z) →
      ∀ K : Set ℂ, IsCompact K → K⊆H → Complex.re '' K⊆J →
      ∀ Φ : ℕ→PlaneTest, (∀ n,tsupport (Φ n)⊆K) →
      (∃ B,∀ n,sobolevSq 3 (Φ n)≤B) →
      (∀ᶠ n in atTop,tsupport (thinTest (Φ n) n)⊆points V) ∧
      ∃ K' : Set ℂ, IsCompact K' ∧ K'⊆H ∧ Complex.re '' K'⊆I ∧
        ∃ B : ℝ, ∀ᶠ n in atTop,
          tsupport (rescaleTest (P (asTest V (thinTest (Φ n) n))) (by positivity : 0<(2:ℝ)^n))⊆K' ∧
          sobolevSq 3 (rescaleTest (P (asTest V (thinTest (Φ n) n))) (by positivity : 0<(2:ℝ)^n))≤B)
    (hcorrection : ∀ K : Set ℂ, IsCompact K → K⊆H → Complex.re '' K⊆J →
      ∀ Φ : ℕ→PlaneTest, (∀ n,tsupport (Φ n)⊆K) →
      (∃ B,∀ n,sobolevSq 3 (Φ n)≤B) →
      Tendsto (fun n => (∫ z,a z*asTest V (thinTest (Φ n) n) z)-c*∫ z : ℂ,Φ n z) atTop (𝓝 0)) :
    boundaryValue (pullAdd V F a h) J (b+c) := by
  obtain ⟨P,hPs,hPe,hPi,hPj⟩ := N4_6FieldCompose.pullAdd_rule hF hi hm ha
  intro K hK hKH hKJ Φ hΦ hB
  obtain ⟨hthin,K',hK',hK'H,hK'I,B,hprof⟩ := htransport P hPs hPj K hK hKH hKJ Φ hΦ hB
  let ψ (n : ℕ) := P (asTest V (thinTest (Φ n) n))
  let Ψ₀ (n : ℕ) : PlaneTest := rescaleTest (ψ n) (by positivity : 0<(2:ℝ)^n)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hprof
  let Ψ (n : ℕ) : PlaneTest := if N≤n then Ψ₀ n else 0
  have hΨ (n : ℕ) : tsupport (Ψ n)⊆K' := by
    by_cases hn : N≤n
    · simpa [Ψ,hn,Ψ₀,ψ] using (hN n hn).1
    · simp [Ψ,hn]
  have hnorm : ∃ B',∀ n,sobolevSq 3 (Ψ n)≤B' := by
    refine ⟨max B 0,fun n => ?_⟩
    by_cases hn : N≤n
    · exact (by simpa [Ψ,hn,Ψ₀,ψ] using (hN n hn).2 : sobolevSq 3 (Ψ n)≤B).trans (le_max_left _ _)
    · simp [Ψ,hn,sobolevSq]
  obtain ⟨hs,hl⟩ := hb K' hK' hK'H hK'I Ψ hΨ hnorm
  have htransfer : Tendsto (fun n => h (ψ n)-b*∫ z : ℂ,Φ n z) atTop (𝓝 0) := by
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop N,hthin,hs] with n hn hsV hsU
    have heΨ : Ψ n=Ψ₀ n := if_pos hn
    have heTest : asTest U (thinTest (Ψ n) n)=ψ n := by
      ext z
      change (asTest U (fun w : ℂ => (2:ℝ)^n*(Ψ n) (w.re+((2:ℝ)^n*w.im:ℝ)*Complex.I))) z=(ψ n) z
      rw [thin_asTest_apply (Ψ n) (d:=(2:ℝ)^n) (by positivity) hsU,heΨ]
      exact rescaleTest_thin (ψ n) (by positivity) z
    rw [heTest,heΨ]
    have hmass : (∫ z : ℂ,Ψ₀ n z)=∫ z : ℂ,Φ n z := by
      rw [show (∫ z : ℂ,Ψ₀ n z)=∫ z : ℂ,ψ n z from rescaleTest_mass (ψ n) (by positivity)]
      have h := hPi (fun _ => 1) (asTest V (thinTest (Φ n) n))
      simp only [one_mul] at h
      change (∫ z : ℂ,ψ n z)=∫ z : ℂ,asTest V (thinTest (Φ n) n) z at h
      rw [h]
      exact thin_asTest_mass (Φ n) (d:=(2:ℝ)^n) (by positivity) hsV
    rw [hmass]
  refine ⟨hthin,?_⟩
  have hc := hcorrection K hK hKH hKJ Φ hΦ hB
  have had := htransfer.add hc
  convert had using 2
  · rename_i n
    rw [hPe]
    change h (ψ n)+(∫ z,a z*asTest V (thinTest (Φ n) n) z)-(b+c)*(∫ z : ℂ,Φ n z)=_
    ring
  · simp

end IGBlueprint.Lib.N59_2
