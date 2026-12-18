import IGBlueprint.Lib.N30_2BoundaryMaximum
import IGBlueprint.Lib.N30_2ExteriorCutoff

/-! The deterministic original-boundary uniqueness argument of 30.2.
A harmonic difference that tends uniformly to zero at a compact trace
and has supported energy after exterior cutoff must vanish throughout
the complement. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric

namespace IGBlueprint.Lib.N30_2BoundaryUniqueness

open N30_2ExteriorCutoff N30_2BoundaryMaximum N30_2EnergyTesting N30_2CompletedMultiplier N30_2MultiplierRiesz

/-- A cutoff of a harmonic function off a compact trace is continuous
on the original domain, since the cutoff vanishes near that trace. -/
theorem continuousOn_exterior_mul {U K O : Set ℂ} {q : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd q (U \ K)) (ψ : ExteriorCutoff K O) :
    ContinuousOn (fun z => ψ.ψ z*q z) U := by
  intro z hz
  by_cases hs : z ∈ tsupport ψ.ψ
  · have hzK : z ∉ K := fun hk => (ψ.supported hs) (interior_subset (ψ.inside hk))
    exact ψ.smooth.continuous.continuousAt.continuousWithinAt.mul (hh z ⟨hz,hzK⟩).1.continuousAt.continuousWithinAt
  · have he : ψ.ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hs
    have he' : (fun w => ψ.ψ w*q w) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := he.mono fun w hw => by
      change ψ.ψ w = 0 at hw
      change ψ.ψ w*q w = 0
      rw [hw,zero_mul]
    have hc : ContinuousAt (fun w => ψ.ψ w*q w) z := continuousAt_const.congr he'.symm
    exact hc.continuousWithinAt

/-- The positive level estimate using two prescribed nested exterior
cutoffs. This form also permits countably chosen cutoffs. -/
theorem le_level_of_nested_cutoffs {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {K O : Set ℂ} {q : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd q ((U : Set ℂ) \ K)) {a : ℝ} (ha : 0 < a)
    (hnear : ∀ z ∈ ((U : Set ℂ) \ K) ∩ O, q z ≤ a)
    (θ : ExteriorCutoff K O) (ψ : ExteriorCutoff K (interior θ.F))
    (v : supportedEnergy U ψ.Fᶜ) (hv : EnergyRep v.1 (fun z => ψ.ψ z*q z)) :
    ∀ z ∈ (U : Set ℂ) \ K, q z ≤ a := by
  let B : TopologicalSpace.Opens ℂ := ⟨θ.Fᶜ,θ.compact.isClosed.isOpen_compl⟩
  let p (z : ℂ) := ψ.ψ z*q z
  have hp : ContinuousOn p U := continuousOn_exterior_mul hh ψ
  have hBψ : EqOn ψ.ψ 1 (B : Set ℂ) := fun z hz => ψ.outside (fun hs => hz (interior_subset hs))
  have hBh : InnerProductSpace.HarmonicOnNhd p ((U : Set ℂ) ∩ B) := by
    intro z hz
    have hzK : z ∉ K := fun hk => hz.2 (interior_subset (θ.inside hk))
    have hnb : ∀ᶠ w in 𝓝 z, w ∈ B := B.isOpen.mem_nhds hz.2
    have he : p =ᶠ[𝓝 z] q := hnb.mono fun w hw => by
      change ψ.ψ w*q w = q w
      have hw1 : ψ.ψ w = 1 := hBψ hw
      rw [hw1,one_mul]
    exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hh z ⟨hz.1,hzK⟩)
  have hpnear (z : ℂ) (hz : z ∈ U) (hzo : z ∈ O) : p z ≤ a := by
    by_cases hzK : z ∈ K
    · have hψ0 : ψ.ψ z = 0 := image_eq_zero_of_notMem_tsupport
        (fun hs => (ψ.supported hs) (interior_subset (ψ.inside hzK)))
      change ψ.ψ z*q z ≤ a
      rw [hψ0,zero_mul]
      exact ha.le
    · exact (mul_le_mul_of_nonneg_left (hnear z ⟨⟨hz,hzK⟩,hzo⟩) (ψ.bounds z).1).trans
        (by nlinarith [(ψ.bounds z).2])
  have hθone (z : ℂ) (hz : z ∈ U) (hlt : a < p z) : θ.ψ z = 1 :=
    θ.outside (fun hzo => (not_lt_of_ge (hpnear z hz hzo)) hlt)
  have hple : ∀ z ∈ U, p z ≤ a := le_level_of_harmonic_cutoff (B := B) hUne hU v hp hv hBh
    θ.smooth θ.supported θ.gradCompact zero_le_one (fun z => by rw [abs_of_nonneg (θ.bounds z).1]; exact (θ.bounds z).2) ha hθone
  intro z hz
  by_cases hzo : z ∈ O
  · exact hnear z ⟨hz,hzo⟩
  · have hψone : ψ.ψ z = 1 := ψ.outside (fun hs => hzo (θ.subset (interior_subset hs)))
    have hpz := hple z hz.1
    change ψ.ψ z*q z ≤ a at hpz
    rwa [hψone,one_mul] at hpz

/-- At each fixed positive level, select nested exterior cutoffs. The
inner cutoff's harmonic representative is below the level by the
completed positive-part test, and hence so is the original function. -/
theorem le_level_of_exterior_energy {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {K : Set ℂ} (hK : IsCompact K) {q : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd q ((U : Set ℂ) \ K)) {a : ℝ} (ha : 0 < a)
    {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) (hOU : O ⊆ U)
    (hnear : ∀ z ∈ ((U : Set ℂ) \ K) ∩ O, q z ≤ a)
    (hloc : ∀ {V : Set ℂ}, V ⊆ U → ∀ ψ : ExteriorCutoff K V,
      ∃ v : supportedEnergy U ψ.Fᶜ, EnergyRep v.1 (fun z => ψ.ψ z*q z)) :
    ∀ z ∈ (U : Set ℂ) \ K, q z ≤ a := by
  obtain ⟨θ⟩ := exists_exterior_cutoff hK hO hKO
  obtain ⟨ψ⟩ := exists_exterior_cutoff hK isOpen_interior θ.inside
  obtain ⟨v,hv⟩ := hloc (interior_subset.trans (θ.subset.trans hOU)) ψ
  exact le_level_of_nested_cutoffs hUne hU hh ha hnear θ ψ v hv

/-- Compact trace boundary values and the localized completed energy
estimates force the harmonic difference to vanish pointwise away from
the trace, in every nonempty admissible domain. -/
theorem harmonic_zero_of_exterior_energy {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {K : Set ℂ} (hK : IsCompact K) {q : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd q ((U : Set ℂ) \ K))
    (hnear : ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧
      ∀ z ∈ ((U : Set ℂ) \ K) ∩ O, |q z| ≤ a)
    (hloc : ∀ {V : Set ℂ}, V ⊆ U → ∀ ψ : ExteriorCutoff K V,
      ∃ v : supportedEnergy U ψ.Fᶜ, EnergyRep v.1 (fun z => ψ.ψ z*q z)) :
    ∀ z ∈ (U : Set ℂ) \ K, q z = 0 := by
  have hupper (a : ℝ) (ha : 0 < a) : ∀ z ∈ (U : Set ℂ) \ K, q z ≤ a := by
    obtain ⟨O,hO,hKO,hOU,hb⟩ := hnear a ha
    exact le_level_of_exterior_energy hUne hU hK hh ha hO hKO hOU
      (fun z hz => (le_abs_self _).trans (hb z hz)) hloc
  have hlocNeg {V : Set ℂ} (hVU : V ⊆ U) (ψ : ExteriorCutoff K V) :
      ∃ v : supportedEnergy U ψ.Fᶜ, EnergyRep v.1 (fun z => ψ.ψ z*(-q z)) := by
    obtain ⟨v,hv⟩ := hloc hVU ψ
    refine ⟨-v,fun φ => ?_⟩
    change ⟪testVector φ,-v.1⟫ = _
    rw [inner_neg_right,hv φ,← integral_neg]
    congr 1
    funext z
    ring
  have hlower (a : ℝ) (ha : 0 < a) : ∀ z ∈ (U : Set ℂ) \ K, -q z ≤ a := by
    obtain ⟨O,hO,hKO,hOU,hb⟩ := hnear a ha
    exact le_level_of_exterior_energy hUne hU hK hh.neg ha hO hKO hOU
      (fun z hz => (neg_le_abs _).trans (hb z hz)) hlocNeg
  intro z hz
  have hp : q z ≤ 0 := by
    by_contra h
    have hq : 0 < q z := lt_of_not_ge h
    have hhalf : 0 < q z/2 := by positivity
    linarith [hupper (q z/2) hhalf z hz]
  have hn : 0 ≤ q z := by
    by_contra h
    have hq : 0 < -q z := neg_pos.2 (lt_of_not_ge h)
    have hhalf : 0 < -q z/2 := by positivity
    linarith [hlower (-q z/2) hhalf z hz]
  exact le_antisymm hp hn

end IGBlueprint.Lib.N30_2BoundaryUniqueness
