import IGBlueprint.Lib.N4_1AmbientCommonTransportEnergy
import IGBlueprint.Lib.N4_1AmbientTestedPull
import InteractingSLE.Spec.Sec7.CounterflowProbDilation

/-! The actual reference tested stochastic integral is invariant under
deterministic positive dilation, with the test transported and the
Brownian innovation scaled in its corresponding capacity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand InteractingSLE.Sec7.Dilation
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F P]
    {B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

set_option maxHeartbeats 1000000 in
theorem ambient_reference_dilation_transport {c : ℝ≥0} (hc : c≠0)
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hσ : IsStoppingTime F (stopE σ)) {T : ℝ≥0} (hT : ∀ ω, σ ω≤T)
    {K : ℝ} (hK : 0≤K) (hBK : ∀ ω t, |B (min t (σ ω)) ω|≤K)
    {p : Ω → ℝ → ℝ} {Kp : ℝ}
    (hp : IsIntegrand (dilFiltration c F) p Kp)
    (hpCut : ∀ ω u, ((σ ω/c:ℝ≥0):ℝ)<u → p ω u=0)
    (hJoint : Measurable (fun q : Ω × ℝ => p q.1 (ambientRealClock (fun t => t/c) q.2)*(√(c:ℝ))⁻¹))
    (hSlab : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun q => p q.2 (ambientRealClock (fun t => t/c) (min q.1 (t:ℝ)))*(√(c:ℝ))⁻¹)) :
    let b := fun ω u => p ω (ambientRealClock (fun t => t/c) u)*(√(c:ℝ))⁻¹
    ∃ J : Ω → ℝ, MemLp J 2 P ∧ TendstoInMeasure P (predSum (stoppedProcess B (stopE σ)) b) atTop J ∧
      TendstoInMeasure P (predSum (stoppedProcess (dilProc c B) (stopE (fun ω => σ ω/c))) p) atTop J := by
  intro b
  let a (u : ℝ≥0) (_ : Ω) := c*u
  let s (t : ℝ≥0) (_ : Ω) := t/c
  let D (t : ℝ≥0) (_ : Ω) := (√(c:ℝ))⁻¹
  let X := stoppedProcess B (stopE σ)
  let G := fun t ω => (√(c:ℝ))⁻¹*X t ω
  let I := fun t ω => ((min t (σ ω):ℝ≥0):ℝ)/(c:ℝ)
  have hcpos : 0<c := pos_iff_ne_zero.2 hc
  have hDpos : 0<(√(c:ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 hcpos))
  have ha (u : ℝ≥0) : IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)) := isStoppingTime_const F (c*u)
  have ham (ω : Ω) : Monotone (a · ω) := fun u v h => mul_le_mul_of_nonneg_left h c.coe_nonneg
  have hs (ω : Ω) : StrictMono (s · ω) := fun u v h => (div_lt_div_iff_of_pos_right hcpos).2 h
  have hInv (u : ℝ≥0) (ω : Ω) : s (a u ω) ω=u := by simp [s,a,hc,mul_div_cancel_left₀]
  have hInv' (t : ℝ≥0) (ω : Ω) : a (s t ω) ω=t := by simp [s,a,hc,mul_comm c]
  have hF : samplingFiltration ha ham=dilFiltration c F := by
    apply Filtration.ext
    funext t
    exact IsStoppingTime.measurableSpace_const F (c*t)
  have hBd : IsFilteredBrownianReal (samplingFiltration ha ham) (dilProc c B) P := by
    rw [hF]
    exact hB.dilate hc
  have hBc' (ω : Ω) : Continuous (dilProc c B · ω) :=
    continuous_const.mul ((hBc ω).comp (continuous_const.mul continuous_id))
  have hX := ambient_continuous_brownian_sqMart hB hBc hσ
  have hG : Martingale G F P := Martingale.smul _ hX.mart
  have hGc (ω : Ω) : Continuous (G · ω) :=
    continuous_const.mul ((hBc ω).comp (continuous_id.min continuous_const))
  have hGB (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) : G t ω=dilProc c B (s t ω) ω := by
    change (√(c:ℝ))⁻¹*B (min t (σ ω)) ω=(√(c:ℝ))⁻¹*B (c*(t/c)) ω
    rw [min_eq_left ht,mul_comm c,div_mul_cancel₀ _ hc]
  have hcross : Martingale (fun t ω => G t ω*B (min t (σ ω)) ω-
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) F P := by
    convert Martingale.smul ((√(c:ℝ))⁻¹) hX.sq using 1
    funext t ω
    change (√(c:ℝ))⁻¹*B (min t (σ ω)) ω*B (min t (σ ω)) ω-
      (∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),(√(c:ℝ))⁻¹)=_
    simp only [Pi.smul_apply,smul_eq_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have hclock : clockA (stopE σ) t ω=((min t (σ ω):ℝ≥0):ℝ) := by
      simp [clockA,stopE,←ENNReal.coe_min]
    rw [hclock]
    change _=(√(c:ℝ))⁻¹*(B (min t (σ ω)) ω^2-((min t (σ ω):ℝ≥0):ℝ))
    ring
  have hIe (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) : I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2 := by
    simp only [I,D,min_eq_left ht,intervalIntegral.integral_const,sub_zero,smul_eq_mul,inv_pow,Real.sq_sqrt c.coe_nonneg]
    ring
  have hsi (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) : (s t ω:ℝ)=I t ω := by
    change ((t/c:ℝ≥0):ℝ)=((min t (σ ω):ℝ≥0):ℝ)/(c:ℝ)
    rw [min_eq_left ht,NNReal.coe_div]
  have hp' : IsIntegrand (samplingFiltration ha ham) p Kp := by rw [hF]; exact hp
  obtain ⟨_,J,hJ,hOld,hNew⟩ := ambient_common_transport_energy (P:=P) (F:=F) (M:=B) (B:=dilProc c B)
    (G:=G) (D:=D) (I:=I) (σ:=σ) (ρ:=σ) (p:=p) ha ham hs hInv hInv'
    (fun _ => by simp [s]) (fun _ => continuous_id.div_const c)
    (fun _ => continuous_const.mul continuous_id) (fun _ => measurable_const)
    (fun u => ⟨c*u,fun _ => le_rfl⟩) hT (N:=T/c) (U:=T/c)
    (fun ω => by change T≤c*(T/c); rw [mul_comm c,div_mul_cancel₀ _ hc])
    (fun ω => (div_le_div_iff_of_pos_right hcpos).2 (hT ω)) hσ (fun _ => le_rfl) hB hBc hBd hBc'
    hG hGc hGB (fun _ => measurable_const) (fun _ => continuous_const) hcross hIe hsi hK hDpos hBK
    (fun _ _ _ => le_rfl) hp'
    hpCut
    hJoint hSlab
  exact ⟨J,hJ,hOld,hNew⟩

end IGBlueprint.Lib.N4_1
