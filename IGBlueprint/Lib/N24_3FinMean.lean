import IGBlueprint.Lib.N24_3FinBdry
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.HarmRemovable
import IGBlueprint.Lib.N4_1CorrA

/-! # Node 24.3: the exterior mean in terms of the turn of the hull

For the seeds `Seed.flow k 0 0` the chart correction is a multiple of the turn (`chartTerm_eq`),
so the exterior mean is harmonic and explicit (`extMean_eq`, `extMean_harmonic`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- The seeds without insertion. -/
structure Flat (p : Seed) : Prop where
  q : 0 < p.q
  a : p.a = 2*p.σ
  b : p.b = 0
  s : (1+p.ρ/2)/Real.sqrt p.q = p.σ

theorem flat_flow {k : ℝ} (hk : 0 < k) : Flat (Seed.flow k 0 0) := by
  have h1 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
  have hρ : (Seed.flow k 0 0).ρ = 2-k := by simp [Seed.flow]
  have h3 : (1+(2-k)/2)/Real.sqrt k = chi k := by
    show _ = 2/Real.sqrt k - Real.sqrt k/2
    field_simp; nlinarith
  refine ⟨hk,?_,rfl,by rw [hρ]; exact h3⟩
  have h4 : (Seed.flow k 0 0).A = 0 := by
    show (Seed.flow k 0 0).r/fullTurn - chi k = 0
    unfold Seed.r
    rw [hρ]
    show (2-k+2)*lam k/fullTurn - chi k = 0
    rw [← h3]; unfold fullTurn
    show (2-k+2)*(π/Real.sqrt k)/(2*π) - _ = 0
    have := Real.pi_pos
    field_simp; ring
  show 2*(Seed.flow k 0 0).σ + (Seed.flow k 0 0).A = _
  rw [h4,add_zero]

theorem Hull.isPreconnected_ext {K : Set ℂ} (h : Hull K) : IsPreconnected (ext K) := by
  rw [← h.F_image]
  exact HarmRemovable.isPreconnected_ball_diff.image _ h.F_diff.continuousOn

theorem Hull.ext_cocompact {K : Set ℂ} (h : Hull K) : ∀ᶠ z in cocompact ℂ, z ∈ ext K := by
  obtain ⟨e,he⟩ := h.exists_ray
  obtain ⟨h1,h2,h3⟩ := Hull.ray_eq he
  have h4 : IsOpen (e.domain (capOf K)) := by
    unfold PlaneRay.domain
    rw [he]
    exact (h.isClosed_pt.isOpen_compl).connectedComponentIn
  have h6 : (e.domain (capOf K)) ∈ 𝓝 pole := h4.mem_nhds (by
    unfold PlaneRay.domain unboundedComp
    exact mem_connectedComponentIn (by rintro ⟨z,-,hz⟩; exact OnePoint.coe_ne_infty z hz))
  have h7 := (OnePoint.tendsto_coe_infty (X := ℂ)).eventually h6
  rw [coclosedCompact_eq_cocompact] at h7
  filter_upwards [h7] with z hz
  rw [← h2]; exact hz

/-- Two logarithms of inverse functions on the exterior, both zero at infinity. -/
theorem Hull.log_unique {K : Set ℂ} (h : Hull K) {G : ℂ → ℂ} {ℓ : ℂ → ℂ} (hG : ContinuousOn G (ext K))
    (hG0 : Tendsto G (cocompact ℂ) (𝓝 0)) (hℓ : DifferentiableOn ℂ ℓ (ball 0 1)) (hℓ0 : ℓ 0 = 0)
    (he : ∀ z ∈ ext K, Complex.exp (G z) * Complex.exp (ℓ (J K z)) = 1) :
    ∀ z ∈ ext K, G z = -ℓ (J K z) := by
  have hm : MapsTo (J K) (ext K) (ball 0 1) := fun z hz => (h.J_mem hz).1
  have hc : ContinuousOn (fun z => G z + ℓ (J K z)) (ext K) :=
    hG.add (hℓ.continuousOn.comp h.J_diff.continuousOn hm)
  have ht : Tendsto (fun z => G z + ℓ (J K z)) (cocompact ℂ) (𝓝 0) := by
    have h1 : ContinuousAt ℓ 0 := (hℓ.differentiableAt (isOpen_ball.mem_nhds (by simp))).continuousAt
    have h2 := h1.tendsto.comp h.J_tendsto_inf
    rw [hℓ0] at h2
    simpa using hG0.add h2
  intro z hz
  have h3 := eqOn_of_exp h.isPreconnected_ext hc (continuousOn_const (c := G z + ℓ (J K z))) (fun x hx => by
    rw [Complex.exp_add,Complex.exp_add,he x hx,he z hz]) hz rfl
  have h4 : Tendsto (fun z => G z + ℓ (J K z)) (cocompact ℂ) (𝓝 (G z + ℓ (J K z))) :=
    tendsto_const_nhds.congr' (h.ext_cocompact.mono fun x hx => (h3 hx).symm)
  have := tendsto_nhds_unique h4 ht
  exact eq_neg_of_add_eq_zero_left this

section Ray
variable {e : PlaneRay} {T s : ℝ} (hg : e.geometricTo T) (hs : s ≤ T)
include hg hs

theorem ray_trace : e.inv s = mapOf (e.trace s) ∧ e.exterior s = ext (e.trace s) ∧ e.jCoord s = J (e.trace s) := by
  have h := Hull.ray_eq (K := e.trace s) (e := e) (by rw [capOf_trace hg hs])
  rwa [capOf_trace hg hs] at h

theorem ray_spec : reciprocalDisk (e.trace s) s (e.inv s) := by
  rw [(ray_trace hg hs).1]
  have := (hull_trace hg hs).spec
  rwa [capOf_trace hg hs] at this

theorem chartTerm_eq {p : Seed} (hp : Flat p) {z : ℂ} (hz : z ∈ ext (e.trace s)) :
    e.chartTerm p s z = p.σ*turn (e.trace s) z - π*p.σ := by
  have h := hull_trace hg hs
  set K := e.trace s with hK
  obtain ⟨-,h2,h3⟩ := ray_trace hg hs
  obtain ⟨hQ1,hQ2,hQ3⟩ := N21_3.extLog_Q_spec (ray_spec hg hs)
  obtain ⟨hL1,hL2,hL3⟩ := N21_3.extLog_L_spec (ray_spec hg hs)
  rw [h2] at hQ1 hQ3 hL1 hL3
  have hc : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hcap : capOf K = s := capOf_trace hg hs
  have key : ∀ x ∈ ext K, x ≠ 0 ∧ J K x ≠ 0 ∧ deriv (F K) (J K x) ≠ 0 ∧ denQ K (J K x) = Real.exp s * (x⁻¹/J K x) ∧
      denL K (J K x) = Real.exp s * (-deriv (F K) (J K x)/x^2) := fun x hx => by
    have hw := h.J_mem hx
    have hF := h.F_ne hw
    have hFd : HasDerivAt (F K) (deriv (F K) (J K x)) (J K x) :=
      (h.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hw)).hasDerivAt
    have hRd : deriv (R K) (J K x) = -deriv (F K) (J K x)/(F K (J K x))^2 := by
      have h1 : R K =ᶠ[𝓝 (J K x)] fun v => (F K v)⁻¹ :=
        eventuallyEq_of_mem (N21_3.isOpen_puncDisc.mem_nhds hw) fun v hv => h.R_eq hv
      exact ((hFd.inv hF).congr_of_eventuallyEq h1).deriv
    rw [h.F_J hx] at hF hRd
    refine ⟨hF,hw.2,h.deriv_F_ne hw,?_,?_⟩
    · rw [denQ,dslope_of_ne _ hw.2,slope_def_field,h.R_zero,sub_zero,sub_zero,h.R_eq hw,h.F_J hx,hcap]
    · rw [denL,hRd,hcap]
  obtain ⟨q1,q2,q3⟩ := logD_spec h.denQ_props
  obtain ⟨l1,l2,l3⟩ := logD_spec h.denL_props
  have eQ := h.log_unique hQ1.continuousOn hQ2 q1 q2 (fun x hx => by
    obtain ⟨k1,k2,k3,k4,k5⟩ := key x hx
    rw [hQ3 x hx,q3 _ (h.J_mem hx).1,k4,h3,← hK]; field_simp) z hz
  have eL := h.log_unique hL1.continuousOn hL2 l1 l2 (fun x hx => by
    obtain ⟨k1,k2,k3,k4,k5⟩ := key x hx
    rw [hL3 x hx,l3 _ (h.J_mem hx).1,k5,h3,← hK,(h.J_deriv hx).deriv]; field_simp) z hz
  unfold PlaneRay.chartTerm
  simp only
  rw [eQ,eL,hp.a,hp.b]
  simp only [turn,turnD,Complex.neg_im]
  ring

theorem extMean_eq {p : Seed} (hp : Flat p) {z : ℂ} (hz : z ∈ ext (e.trace s)) :
    e.extMean p s z = p.C + (e.U s + p.ρ*e.V s/2)/Real.sqrt p.q -
      2/Real.sqrt p.q*(1 - J (e.trace s) z * cis (e.U s)).arg -
      p.ρ/Real.sqrt p.q*(1 - J (e.trace s) z * cis (e.V s)).arg + p.σ*turn (e.trace s) z - π*p.σ := by
  unfold PlaneRay.extMean PlaneRay.lifted
  rw [N26_1Fin.harmonic_reciprocal,chartTerm_eq hg hs hp hz,(ray_trace hg hs).2.2,neg_neg,neg_neg]
  ring

theorem extMean_harmonic {p : Seed} (hp : Flat p) : Harmonic (ext (e.trace s)) (e.extMean p s) := fun z hz => by
  have h := hull_trace hg hs
  have h1 : InnerProductSpace.HarmonicAt (fun z => (e.lifted p.ρ s).harmonic p.q p.C (J (e.trace s) z)) z := by
    have h2 := N21_3.harmonicOnNhd_harmonic (e.lifted p.ρ s) p.q p.C (J (e.trace s) z) (h.J_mem hz).1
    exact N4_1.harmonicAt_comp h2 (h.J_diff.analyticAt (h.isOpen_ext.mem_nhds hz))
  have h3 := (h1.add (N21_3.harmonicAt_const_mul (h.turn_harmonic z hz) p.σ)).add
    (N21_3.harmonicAt_const (-(π*p.σ)) z)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h3
  filter_upwards [h.isOpen_ext.mem_nhds hz] with x hx
  show (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s x) + e.chartTerm p s x = _ + _ + _
  rw [chartTerm_eq hg hs hp hx,(ray_trace hg hs).2.2]
  ring

end Ray

end IGBlueprint.Lib.N24_3Fin
