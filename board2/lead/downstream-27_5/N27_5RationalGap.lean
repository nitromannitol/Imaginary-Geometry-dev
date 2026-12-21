import IGBlueprint.Lib.N27_5ProperLogAssembly
import IGBlueprint.Lib.N20_0PhaseMarginal

/-! At every rational live cut of the ordinary proper array, the
actual stopped force gap is strictly interior. The original stationary
marked ray and the full 22.1 exit witness supply this one countable
event before any gate is selected. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5RationalGap
open N20_0 N29_1 N22_1 N27_5MarkedLogLaw N27_5ProperLogAssembly

/-- Each deterministic whole-plane clock has the exact stationary
interior gap marginal. -/
theorem ae_stationary_gap {p : Seed} (hp : p.good) (s : ℝ) :
    ∀ᵐ e∂p.rayLaw,e.X s∈Ioo 0 fullTurn := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  letI : IsProbabilityMeasure uniformPhase := circleAngleLaw_map_phase ▸
    (Measure.isProbabilityMeasure_map_iff measurable_circlePhase.aemeasurable).2 inferInstance
  have hGap := gapLaw_probability hp.1 hp.2
  letI : IsProbabilityMeasure (gapLaw p.q p.ρ p.μ) := hGap.1
  have hInterior : ∀ᵐ x∂gapLaw p.q p.ρ p.μ,x∈Ioo 0 fullTurn := by
    rw [ae_iff]
    exact hGap.2
  have hProd : ∀ᵐ x∂uniformPhase.prod (gapLaw p.q p.ρ p.μ),x.2∈Ioo 0 fullTurn := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    change ∀ᵐ x∂(uniformPhase.prod (gapLaw p.q p.ρ p.μ)).snd,x∈Ioo 0 fullTurn
    rw [Measure.snd_prod]
    exact hInterior
  obtain ⟨hMeas,hLaw⟩ := ((N24_5.planeLaw_rayLaw hp).2.2 s).2.1
  rw [←hLaw] at hProd
  exact ae_of_ae_map hMeas hProd

/-- A rational force gap at or before the reached exit clock is
preserved by the actual absolute lift and clipping in the full
proper-exit witness. -/
theorem ae_exit_rational_gap {p : Seed} (hp : p.good) (hq : p.q<4)
    {U V : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ y∂exitJoint p m V U,∀ s : ℚ,(s:ℝ)≤y.1.exitTime V→y.1.X s∈Ioo 0 fullTurn := by
  obtain ⟨Ω,mΩ,bΩ,nΩ,ν,hν,hν₀,Φ,g,hΦ,hg,hProb,hLaw,hgLaw,hMarked⟩ :=
    exitFullWitness p hp U V m hU hV
  letI := mΩ
  letI := bΩ
  letI := nΩ
  letI := hν
  letI := hν₀
  letI := hProb
  have hG := ae_of_ae_map hg.aemeasurable (hgLaw.ae_le (ae_marked_logProps hp hq))
  have hAll := ae_all_iff.2 fun s : ℚ=>ae_stationary_gap hp (s:ℝ)
  have hQ := ae_of_ae_map hg.aemeasurable (hgLaw.ae_le hAll)
  have hVB : Bornology.IsBounded (points V) := hV.2.2.1.isBounded.subset subset_closure
  have hData : ∀ᵐ x∂ν,∀ s : ℚ,(s:ℝ)≤(Φ x).1.exitTime V→(Φ x).1.X s∈Ioo 0 fullTurn := by
    filter_upwards [hG,hQ,hMarked] with x hGx hQx hMx
    obtain ⟨j,hj⟩ := hMx.2
    intro s hs
    have hExit := exitTime_absolute (tipProps_addIndex hGx.2.1.toTipProps j) hV.1 hVB
    have hs' : (s:ℝ)≤((g x).addIndex j).exitTime V := by
      rw [hj,PlaneRay.exitRay,hExit] at hs
      exact hs
    rw [hj]
    change (g x).X (min (((g x).addIndex j).exitTime V) (s:ℝ))∈Ioo 0 fullTurn
    rw [min_eq_right hs']
    exact hQx s
  letI : IsProbabilityMeasure (ν.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  rw [←hLaw]
  exact ae_map_continuous_pair_sigmaFinite hΦ.aemeasurable (hMarked.mono fun _ hx=>hx.1) hData

/-- On the original proper maximal sample every rational reached
clock in every compact member has strictly separated force marks. -/
theorem ae_proper_sample_gap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {p : Seed} {z : ℂ} {θ : ℝ} {h : Ω→Fld b.U} {γ : Ω→Ray}
    (hp : p.good) (hq : p.q<4) (hB : b.U≠⊤) (hs : RaySample b p P z θ h γ)
    (hPD : properData (around b.U z) (fun w=>b.m (w+z)+θ*p.σ)) :
    ∀ᵐ x∂P,∀ (n : ℕ) (s : ℚ),(s:ℝ)≤Ray.endTime (around b.U z) (γ x) n→
      (γ x n).X s∈Ioo 0 fullTurn := by
  let U := around b.U z
  let m := fun w=>b.m (w+z)+θ*p.σ
  obtain ⟨hEx,hMax,_⟩ := proper_sample_prefix_data hp hq hPD
  have hLaw : HasLawOn P (fun x=>(γ x,moveField U z (θ*p.σ) (h x))) (maximal p U m) := by
    simpa [hB,RaySample,U,m] using hs.2.2
  refine ae_all_iff.2 fun n=>?_
  obtain ⟨hm,he⟩ := hMax.2.2 n
  have hGood := ae_exit_rational_gap hp hq hPD (hEx.1 n).1
  rw [←he] at hGood
  have h' := ae_of_ae_map hm hGood
  rw [←hLaw.2] at h'
  exact ae_of_ae_map hLaw.1 h'

/-- The entire proper ordinary array carries the countable rational
interior-gap test on each of its actual labels. -/
theorem ae_ordinary_array_gap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {k : ℝ} {z : ℕ→ℂ} {θ : ℕ→ℝ} {h : Ω→Fld b.U} {γ : Ω→ℕ→Ray}
    (hB : b.U≠⊤) (hf : OrdinaryFamily b k P z θ h γ)
    (hPD : ∀ i,properData (around b.U (z i)) (fun w=>b.m (w+z i)+θ i*(Seed.flow k 0 0).σ)) :
    ∀ᵐ x∂P,∀ (i n : ℕ) (s : ℚ),(s:ℝ)≤Ray.endTime (around b.U (z i)) (γ x i) n→
      (γ x i n).X s∈Ioo 0 fullTurn := by
  have hp : (Seed.flow k 0 0).good := by
    refine ⟨hf.1.1,?_⟩
    simp only [Seed.flow,mul_zero,zero_div,add_zero]
    linarith [hf.1.2]
  exact ae_all_iff.2 fun i=>ae_proper_sample_gap hp hf.1.2 hB (hf.2.2.2.2.1 i) (hPD i)

end IGBlueprint.Lib.N27_5RationalGap

#print axioms IGBlueprint.Lib.N27_5RationalGap.ae_stationary_gap
#print axioms IGBlueprint.Lib.N27_5RationalGap.ae_exit_rational_gap
#print axioms IGBlueprint.Lib.N27_5RationalGap.ae_proper_sample_gap
#print axioms IGBlueprint.Lib.N27_5RationalGap.ae_ordinary_array_gap
