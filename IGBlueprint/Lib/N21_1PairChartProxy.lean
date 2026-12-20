import IGBlueprint.Lib.N21_1PairChartDriver
import IGBlueprint.Lib.N21_1PairInitial

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartInst
open IGBlueprint.Lib.RadialChordalLaw IGBlueprint.Lib.WinDet

/-- Use a nonzero proxy weight even when the actual total weight is
zero. The synthetic pole force is balanced in the driver equation by
the corresponding bounded angular primitive. -/
def radialProxyForce {Ω : Type} (a : CircleWord) (p : Prm) (w : ℝ≥0 → Ω → ℝ)
    (X : Ω → Radial) (t : ℝ≥0) (ω : Ω) : ℝ :=
  radialForceStopped a (X ω) t+(1-a.total)*Zt p w t ω

def radialProxyNoise {Ω : Type} (q : ℝ) (a : CircleWord) (p : Prm) (w B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω+(1-a.total)/(2*Real.sqrt q)*(∫ u in (0:ℝ)..t,Zt p w u.toNNReal ω)

/-- The one Girsanov shift uses the actual total weight. The chart
observable reads its nonzero proxy weight and the synthetic noise
primitive, whose extra terms cancel exactly. -/
theorem exists_radial_proxy_window {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0 < q) {a : CircleWord} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω,Continuous (B · ω)) (hB₀ : ∀ ω,B 0 ω=0)
    (hXa : Adapted F (fun t ω => (X ω).past t))
    (hXc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {G : Set Ω} (hG : MeasurableSet[F 0] G) (hX : ∀ ω∈G,(X ω).solves q μ a (B · ω))
    (p : Prm) (hε : 0 < p.ε) (hε4 : 4*p.ε ≤ π)
    (hy : p.x-a.w-2*π*p.k∈Icc (2*p.ε) (2*π-2*p.ε)) (cap : ℝ≥0) :
    let w := continuedRadialDriver q μ X B
    let Fp := radialProxyForce a p w X
    ∃ Q : Measure Ω,MathFin.IsEquivProbMeasure P Q ∧ ∃ βt : ℝ≥0 → Ω → ℝ,
      WinHypG F Q q μ 1 p cap (fun _ => 1) w (gArtP 1 Fp) (radialProxyNoise q a p w B) βt 1 G := by
  let w := continuedRadialDriver q μ X B
  let Fp := radialProxyForce a p w X
  let β := radialProxyNoise q a p w B
  have hεπ : p.ε < π := by linarith [Real.pi_pos]
  have hwc := continuous_continuedRadialDriver (fun ω => (hXc ω).1) hBc (q := q) (μ := μ)
  have hwm := adapted_continuedRadialDriver hXa hB.2.1 hBc (q := q) (μ := μ)
  have hZc := continuous_Zt (p := p) hwc hε hεπ
  have hZm := measurable_Zt (p := p) hwm hwc hε hεπ
  have hFp : IsStronglyProgressive F Fp := by
    exact (progressive_radialForceStopped a hXa hXc).add
      (prog_comp (prog_of_cont hZm hZc) (F := fun z => (1-a.total)*z) (by fun_prop))
  have hzi (ω : Ω) {r : ℝ≥0} : IntervalIntegrable (fun u : ℝ => Zt p w u.toNNReal ω) volume 0 r :=
    ((hZc ω).comp continuous_real_toNNReal).intervalIntegrable 0 r
  have hDriver (ω : Ω) (hω : ω∈G) (t : ℝ≥0) :
      w t ω = w 0 ω+Real.sqrt q*β t ω+q*μ*t-(∫ u in (0:ℝ)..t,Fp u.toNNReal ω)/2 := by
    have hi := (radialForceStopped_integral (hX ω hω) t).1
    have he : (∫ u in (0:ℝ)..t,Fp u.toNNReal ω)=
        (∫ u in (0:ℝ)..t,radialForceStopped a (X ω) u.toNNReal)+
          (1-a.total)*(∫ u in (0:ℝ)..t,Zt p w u.toNNReal ω) := by
      unfold Fp radialProxyForce
      rw [intervalIntegral.integral_add hi ((hzi ω).const_mul _),intervalIntegral.integral_const_mul]
    have hsq := (Real.sqrt_pos.2 hq).ne'
    change continuedRadialDriver q μ X B t ω=w 0 ω+Real.sqrt q*β t ω+q*μ*t-(∫ u in (0:ℝ)..t,Fp u.toNNReal ω)/2
    rw [continuedRadialDriver_equation (hX ω hω) (hB₀ ω) t,he]
    change w 0 ω+Real.sqrt q*B t ω+q*μ*t-(∫ u in (0:ℝ)..t,radialForceStopped a (X ω) u.toNNReal)/2=_
    dsimp [β,radialProxyNoise]
    field_simp
    ring
  have hFi (ω : Ω) (hω : ω∈G) (t : ℝ≥0) :
      IntervalIntegrable (fun u : ℝ => Fp u.toNNReal ω) volume 0 t :=
    ((radialForceStopped_integral (hX ω hω) t).1).add ((hzi ω).const_mul _)
  have hpath (ω : Ω) (hω : ω∈G) :
      GoodPath q μ 1 (rp w ω) (gArt 1 (rp Fp ω)) (rp β ω) := by
    apply goodPath_gArt one_ne_zero
    · intro r hr
      simpa only [rp,Real.toNNReal_zero,Real.coe_toNNReal _ hr] using hDriver ω hω r.toNNReal
    · intro r hr
      change IntervalIntegrable (fun u : ℝ => Fp u.toNNReal ω) volume 0 r
      simpa only [Real.coe_toNNReal _ hr] using hFi ω hω r.toNNReal
  obtain ⟨Q,hQ,βt,hβt,hβtc,hgir⟩ := IGBlueprint.Lib.ChartGirs.exists_girsanov hB hBc
    (Y := Yt p w) (measurable_Yt hwm hwc hε hεπ) (continuous_Yt hwc hε hεπ)
    (continuous_thG (q := q) (μ := μ) (ρ := a.total) hε hεπ)
    (abs_thG_le hq hε hεπ) cap
  refine ⟨Q,hQ,βt,?_⟩
  refine ⟨hq,hε,hε4,one_pos,hwm,hwc,prog_gArtP hFp 1,measurable_const,hβt,hβtc,
    fun ω => ?_,hG,fun ω hω => ?_⟩
  · rw [hgir ω 0 bot_le,hB₀]
    simp
  · refine ⟨?_,?_,?_,by simp⟩
    · simpa only [rp_gArtP] using hpath ω hω
    · intro t ht
      have h1 : (fun u : ℝ => thG q μ a.total p.ε (Yt p w u.toNNReal ω))=
          fun u => (1-a.total)/(2*Real.sqrt q)*Zt p w u.toNNReal ω+
              thG q μ 1 p.ε (Yt p w u.toNNReal ω) := by
        funext u
        unfold thG Zt Zp Yt
        field_simp [(Real.sqrt_pos.2 hq).ne']
        ring
      have hi : IntervalIntegrable (fun u : ℝ => thG q μ 1 p.ε (Yt p w u.toNNReal ω)) volume 0 t :=
        ((continuous_thG hε hεπ).comp ((continuous_Yt hwc hε hεπ ω).comp continuous_real_toNNReal)).intervalIntegrable 0 t
      rw [hgir ω t ht,h1,intervalIntegral.integral_add ((hzi ω).const_mul _) hi,
        intervalIntegral.integral_const_mul]
      simp only [β,radialProxyNoise]
      ring
    · have hw0 : w 0 ω=a.w := by
        rw [show w 0 ω=(X ω).W 0 from continuedRadialDriver_eq zero_le]
        exact (radial_initial_state (hX ω hω) (hB₀ ω)).1
      change p.x-w 0 ω-2*π*p.k∈Icc (2*p.ε) (2*π-2*p.ε)
      rw [hw0]
      exact hy

end IGBlueprint.Lib.N21_1Pair
