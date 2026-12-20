import IGBlueprint.Lib.N4_1AmbientClockCut
import IGBlueprint.Lib.N4_1AmbientClockIntegral

/-! Identify the two actual block-average limits under the common
localized capacity clock using the original mixed bracket. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} [Approximable F P]
  {X Y D : ℝ≥0 → Ω → ℝ} {σ η : Ω → ℝ≥0}

set_option maxHeartbeats 1000000 in
theorem ambient_clock_transport_integral
    (hx : IsSqMart F P X (clockA (fun ω => (σ ω:ℝ≥0∞)))) (hσ : Measurable σ)
    (hyOld : Martingale Y F P)
    (hXY : Martingale (fun t ω => X t ω*Y t ω-D t ω) F P)
    (hXc : ∀ ω, Continuous (X · ω)) (hYc : ∀ ω, Continuous (Y · ω))
    (hDc : ∀ ω, Continuous (D · ω))
    {K : ℝ} (hK : 0 ≤ K) (hXK : ∀ t ω, |X t ω| ≤ K)
    {T : ℝ≥0} (hσT : ∀ ω, σ ω ≤ T)
    (hXf : ∀ t ω, X (min t T) ω = X t ω)
    (hYf : ∀ t ω, Y (min t T) ω = Y t ω)
    {aS : ℝ≥0 → Ω → ℝ≥0}
    (hS : ∀ u, IsStoppingTime F (fun ω => (aS u ω : WithTop ℝ≥0)))
    (hSm : ∀ ω, Monotone (aS · ω)) (hSb : ∀ u, ∃ R, ∀ ω, aS u ω ≤ R)
    {N : ℝ≥0} (hSN : ∀ ω, T ≤ aS N ω)
    (hy : IsSqMart (samplingFiltration hS hSm) P (readAt Y aS)
      (clockA (fun ω => (η ω:ℝ≥0∞)))) (hη : Measurable η)
    {U : ℝ≥0} (hηU : ∀ ω, η ω ≤ U)
    {a r d : Ω → ℝ → ℝ}
    (ha : ∀ ω, StrictMono (a ω)) (ha0 : ∀ ω, a ω 0 = 0)
    (hac : ∀ ω, ContinuousOn (a ω) (Icc 0 (σ ω:ℝ)))
    (had : ∀ ω x, x ∈ Ioo 0 (σ ω:ℝ) → HasDerivAt (a ω) (d ω x^2) x)
    (hdc : ∀ ω, ContinuousOn (d ω) (Icc 0 (σ ω:ℝ)))
    {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ ω x, x ∈ Icc 0 (σ ω:ℝ) → ε ≤ d ω x)
    (hinv : ∀ ω, Function.LeftInverse (r ω) (a ω))
    (hr : ∀ ω, Function.RightInverse (r ω) (a ω))
    (hηa : ∀ ω, (η ω:ℝ) = a ω (σ ω))
    (hrS : ∀ u : ℝ≥0, ∀ ω, r ω u = (aS u ω:ℝ))
    (hD : ∀ t ω, D t ω = ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),d ω u)
    (ham : ∀ t : ℝ≥0, Measurable fun ω => a ω (min (t:ℝ) (σ ω)))
    (hrm : Measurable (fun p : Ω × ℝ => r p.1 p.2))
    (hdm : Measurable (fun p : Ω × ℝ => d p.1 p.2))
    {p q : Ω → ℝ → ℝ} {Kp Kq : ℝ}
    (hp : IsIntegrand (samplingFiltration hS hSm) p Kp)
    (hq : IsIntegrand F q Kq)
    (hqread : ∀ ω u, q ω u = p ω (a ω u)*d ω u)
    {I J : Ω → ℝ} (hI : MemLp I 2 P) (hJ : MemLp J 2 P)
    (hIL : Tendsto (fun n => eLpNorm (predSum X q n-I) 2 P) atTop (𝓝 0))
    (hJL : Tendsto (fun n => eLpNorm (predSum (readAt Y aS) p n-J) 2 P) atTop (𝓝 0))
    (hqint : ∀ ω b, IntegrableOn (q ω) (Ioc 0 b))
    (hqdrift : ∀ t, Integrable (driftT q (fun ω => (σ ω:ℝ≥0∞)) t) P) :
    I =ᵐ[P] J := by
  have hstop (t : ℝ≥0) (ω : Ω) :
      driftT q (fun ω => (σ ω:ℝ≥0∞)) (min t T) ω =
      driftT q (fun ω => (σ ω:ℝ≥0∞)) t ω := by
    rw [ambient_driftT_finite,ambient_driftT_finite,min_assoc,min_eq_right (hσT ω)]
  have hcross : HasCross F P J X q (fun ω => (σ ω:ℝ≥0∞)) := by
    apply ambient_clock_integral_hasCross hx.mart hyOld hXY hXc hYc hDc hK hXK
      hXf hYf hS hSm hSb hSN hy hp hJ hJL hstop
    intro s t hst htT c hc C hC hcC
    obtain ⟨θ,hread,hint,hθdrift,hLp,henergy,hpair⟩ := ambient_clock_cut_data (P := P) hη hηU
      ha ha0 hac had hdc hε hd hinv hr hηa ham hrm hdm hq.memLp hqread hst hc hC hcC
    refine ⟨θ,?_,hint,hθdrift,hLp,henergy,hpair⟩
    intro v ω
    rw [hD,hD]
    simpa only [NNReal.coe_min,hrS] using hread v ω
  refine ambient_clock_integral_eq hx hS hSm hy
      (measurable_coe_nnreal_ennreal.comp hσ) (measurable_coe_nnreal_ennreal.comp hη)
      hq hp hI hJ hIL hJL hcross hqint hqdrift ?_
  intro ω
  have hbelow (b : Ω → ℝ≥0) : below (fun ω => (b ω:ℝ≥0∞)) ω ∩ Ioi 0 = Ioo 0 (b ω:ℝ) := by
    ext u
    simp only [below,mem_setOf_eq,mem_inter_iff,mem_Ioi,mem_Ioo]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h2,(ENNReal.ofReal_lt_iff_lt_toReal h2.le ENNReal.coe_ne_top).1 h1⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ENNReal.coe_ne_top).2 h2,h1⟩
  simp only [hbelow,hqread,hηa]
  exact ambient_clock_energy_read (ha ω) (ha0 ω) (hac ω) (had ω)
    (fun x hx => hε.trans_le (hd ω x hx)) (hinv ω) (hr ω) (p ω)

end IGBlueprint.Lib.N4_1
