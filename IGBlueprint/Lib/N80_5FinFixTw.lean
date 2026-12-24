import IGBlueprint.Lib.N80_5FinFixAsm

/-!
# Node 80.5: the remainder `twist` is harmonic on the region

`twistHarmonic : TwistHarmonic p`. The disk chart `F` is holomorphic and injective on the disk, so `F u / u` and `F' u` have
holomorphic logarithms there (`N21_1Pair.logAt_disk_spec`), and the inverse chart is holomorphic on the region.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N80_5FinFix

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
open scoped NNReal ENNReal Real Classical

/-- The facts on the disk chart which the remainder needs. -/
theorem chart_facts {M : OuterObservation} (hM : M.good) :
    IsOpen (pt ⁻¹' M.region) ∧ DifferentiableOn ℂ (localCoord M.diskChart) D ∧
      InjOn (localCoord M.diskChart) D ∧ localCoord M.diskChart 0 = 0 ∧
      (∀ z ∈ pt ⁻¹' M.region, localCoord (InverseOn M.diskChart disc) z ∈ D ∧
        localCoord M.diskChart (localCoord (InverseOn M.diskChart disc) z) = z) ∧
      DifferentiableOn ℂ (localCoord (InverseOn M.diskChart disc)) (pt ⁻¹' M.region) := by
  have h1 : pole ∈ M.paths.1.trace := ⟨1, unitInterval.one_mem, hM.1⟩
  have hpole : pole ∉ M.region := fun h => connectedComponentIn_subset _ _ h (Or.inl h1)
  have hc : Extended M.diskChart (pt '' Metric.ball (0 : ℂ) 1) M.region := hM.2.2.2.1
  obtain ⟨-, hpt, hFd, hFi⟩ := IGBlueprint.Lib.N79_2.plane_chart Metric.isOpen_ball hc hpole
  have hcl : ∀ a : Curve, IsClosed a.trace := fun a => by
    have e : a.trace = range a.rep := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [e]
    exact (isCompact_range a.rep.continuous).isClosed
  have hUo : IsOpen (pt ⁻¹' M.region) :=
    ((hcl _).union (hcl _)).isOpen_compl.connectedComponentIn.preimage OnePoint.continuous_coe
  have hF0 : localCoord M.diskChart 0 = 0 := by
    show value (M.diskChart (pt 0)) = 0
    rw [hM.2.2.1]
    rfl
  have hG : ∀ z ∈ pt ⁻¹' M.region, localCoord (InverseOn M.diskChart disc) z ∈ D ∧
      localCoord M.diskChart (localCoord (InverseOn M.diskChart disc) z) = z := by
    intro z hz
    obtain ⟨x, hx, hxz⟩ := hc.1.2.2.1.surjOn (show pt z ∈ M.region from hz)
    obtain ⟨⟨u, hu, hux⟩, h2⟩ := Classical.epsilon_spec
      (p := fun x => x ∈ disc ∧ M.diskChart x = pt z) ⟨x, hx, hxz⟩
    have e : localCoord (InverseOn M.diskChart disc) z = u := by
      show value (InverseOn M.diskChart disc (pt z)) = u
      unfold InverseOn
      rw [← hux]
      rfl
    rw [e]
    refine ⟨hu, ?_⟩
    have h3 : pt (localCoord M.diskChart u) = pt z := by
      rw [hpt u hu, hux]; exact h2
    exact OnePoint.coe_injective h3
  refine ⟨hUo, hFd, hFi, hF0, hG, fun z hz => ?_⟩
  obtain ⟨hb, hbz⟩ := hG z hz
  have hd := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn Metric.isOpen_ball hFd hFi hb
  rw [hbz] at hd
  refine (hd.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hUo.mem_nhds hz] with w hw
  obtain ⟨hwD, hwz⟩ := hG w hw
  have := hFi.leftInvOn_invFunOn hwD
  rw [hwz] at this
  exact this.symm

/-- The two logarithms of the remainder. -/
theorem logs_facts {M : OuterObservation} (hM : M.good) :
    let F := localCoord M.diskChart
    let t := Real.log (deriv F 0).re
    DifferentiableOn ℂ (logRatio D F t) D ∧ logRatio D F t 0 = (t : ℂ) ∧
      (∀ z ∈ D, z ≠ 0 → Complex.exp (logRatio D F t z) = F z / z) ∧
      DifferentiableOn ℂ (logDeriv D F t) D ∧ logDeriv D F t 0 = (t : ℂ) ∧
      ∀ z ∈ D, Complex.exp (logDeriv D F t z) = deriv F z := by
  intro F t
  obtain ⟨-, hFd, hFi, hF0, -, -⟩ := chart_facts hM
  have h00 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hF0' : F 0 = 0 := hF0
  have hne : ∀ w ∈ D, deriv F w ≠ 0 := fun w hw =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hFd hFi hw
  have h0 : deriv F 0 = Complex.exp (t : ℂ) := by
    have hre : 0 < (deriv F 0).re := hM.2.2.2.2.1
    have him : (deriv F 0).im = 0 := hM.2.2.2.2.2.1
    rw [← Complex.ofReal_exp, Real.exp_log hre]
    exact Complex.ext rfl (by simpa using him)
  have hq : DifferentiableOn ℂ (fun z => if z = 0 then deriv F 0 else F z / z) D := by
    have h1 : DifferentiableOn ℂ (dslope F 0) D :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hFd
    refine h1.congr fun z _ => ?_
    by_cases hz : z = 0
    · rw [if_pos hz, hz, dslope_same]
    · rw [if_neg hz, dslope_of_ne _ hz, slope_def_field, hF0', sub_zero, sub_zero]
  have k1 := N21_1Pair.logAt_disk_spec (v := (t : ℂ)) hq (fun w hw => by
    by_cases hz : w = 0
    · rw [if_pos hz]; exact hne 0 h00
    · rw [if_neg hz]
      exact div_ne_zero (fun e => hz (hFi hw h00 (e.trans hF0.symm))) hz) (by rw [if_pos rfl]; exact h0)
  have k2 := N21_1Pair.logAt_disk_spec (hFd.deriv isOpen_ball) hne h0
  exact ⟨k1.1, k1.2.1, fun z hz hz0 => (k1.2.2 z hz).trans (if_neg hz0), k2.1, k2.2.1, k2.2.2⟩

/-- **The remainder is harmonic on the region.** -/
theorem twistHarmonic (p : PairParameters) : TwistHarmonic p := by
  intro M hM
  obtain ⟨hUo, -, -, -, hG, hGd⟩ := chart_facts hM
  obtain ⟨hl1, -, -, hl2, -, -⟩ := logs_facts hM
  have hpU : points (win (pt ⁻¹' M.region)) = pt ⁻¹' M.region := hUo.interior_eq
  rw [hpU]
  have hmaps : MapsTo (localCoord (InverseOn M.diskChart disc)) (pt ⁻¹' M.region) D := fun z hz => (hG z hz).1
  have d1 := hl1.comp hGd hmaps
  have d2 := hl2.comp hGd hmaps
  have e1 := IGBlueprint.Lib.N21_3.harmonicOnNhd_im_of_differentiableOn hUo d1
  have e2 := IGBlueprint.Lib.N21_3.harmonicOnNhd_im_of_differentiableOn hUo d2
  exact (e1.const_smul (c := AnnularCut.γ p - chi p.q)).add (e2.const_smul (c := chi p.q))

/-- The remainder vanishes at the centre. -/
theorem twist_zero (p : PairParameters) {M : OuterObservation} (hM : M.good) : twist p M 0 = 0 := by
  obtain ⟨-, -, hFi, hF0, hG, -⟩ := chart_facts hM
  obtain ⟨-, hr0, -, -, hd0, -⟩ := logs_facts hM
  have h00 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have h0U : (0 : ℂ) ∈ pt ⁻¹' M.region := by
    show pt 0 ∈ M.region
    rw [← hM.2.2.1]
    exact hM.2.2.2.1.1.2.2.1.mapsTo ⟨0, h00, rfl⟩
  have hu : localCoord (InverseOn M.diskChart disc) 0 = 0 := by
    obtain ⟨hD, he⟩ := hG 0 h0U
    exact hFi hD h00 (he.trans hF0.symm)
  show (AnnularCut.γ p - chi p.q) * (logRatio D _ _ (localCoord (InverseOn M.diskChart disc) 0)).im +
    chi p.q * (logDeriv D _ _ (localCoord (InverseOn M.diskChart disc) 0)).im = 0
  rw [hu, hr0, hd0]
  simp

end IGBlueprint.Lib.N80_5FinFix

end
