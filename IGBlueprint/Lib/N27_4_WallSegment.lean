import IGBlueprint.Lib.N4_6SegmentCode
import InteractingSLE.Spec.Supplement.GW2BiHull
import InteractingSLE.Spec.Supplement.GW2RzChain

/-! Segments read by launches which agree on the closed half plane (Node 27.4, card 157). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem wall_segment {Ω : Type} [MeasurableSpace Ω] {N : Nest} (hN : N.valid)
    {F : Ω → ℂ → ℂ} (hf : ∀ z ∈ H, Measurable fun ω => F ω z) :
    ∃ S : Ω × Curve → Curve, Measurable S ∧
      ∀ (ω : Ω) (L : Launch), L.valid N →
        (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ QuantumZipper.Hbar ∧
          Tendsto (fun u => pt (F ω u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
        ∀ c, c.start = pt 0 → c.trace ⊆ closure half → S (ω,c) = L.segment N c := by
  letI := CurveBorel.sphMetric
  haveI := CurveBorel.sph_secondCountable
  haveI := PathMeasurable.sph_borel
  let K := closure (onSphere N.outer.inside)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have h0 : pt 0 ∈ K := N4_1.realPt_mem_closure hN.2.2.1 ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  haveI : Nonempty K := ⟨⟨pt 0, h0⟩⟩
  classical
  let u : ℕ → K → ℂ := fun n z => value z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hu : ∀ n (z : K), value z ∈ QuantumZipper.Hbar → u n z ∈ H := fun n z hz => by
    have h1 : 0 ≤ (value (z : Sph)).im := hz
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    change 0 < (value (z : Sph) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    linarith
  let q : Ω → K → Sph := fun ω z =>
    if value z ∈ QuantumZipper.Hbar then limUnder atTop (fun n => pt (F ω (u n z))) else pt 0
  have hq : ∀ z, Measurable fun ω => q ω z := fun z => by
    by_cases hz : value (z : Sph) ∈ QuantumZipper.Hbar
    · have e : (fun ω => q ω z) = fun ω => limUnder atTop (fun n => pt (F ω (u n z))) :=
        funext fun ω => if_pos hz
      rw [e]
      have h1 : ∀ n, StronglyMeasurable fun ω => pt (F ω (u n z)) := fun n =>
        (OnePoint.continuous_coe.measurable.comp (hf _ (hu n z hz))).stronglyMeasurable
      exact (StronglyMeasurable.limUnder h1).measurable
    · have e : (fun ω => q ω z) = fun _ => pt 0 := funext fun ω => if_neg hz
      rw [e]
      exact measurable_const
  obtain ⟨G, hG, hGq⟩ := N4_6ChartCode.exists_continuous_code hq
  obtain ⟨S₀, hS₀, hs⟩ := N4_6SegmentCode.exists_segment_code hN
  refine ⟨fun p => S₀ (G p.1, p.2), hS₀.comp ((hG.comp measurable_fst).prodMk measurable_snd),
    fun ω L hL hlim c hc0 hc => ?_⟩
  have h1 : ∀ z : K, q ω z = L.embed z := fun z => by
    obtain ⟨z1, z2⟩ := hlim z z.2
    have h2 : Tendsto (fun n => u n z) atTop (𝓝[H] (value (z : Sph))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hu n z z1⟩
      have h3 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h4 := (h3.mul_const Complex.I).const_add (value (z : Sph))
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h4
      exact h4
    have h5 : q ω z = limUnder atTop (fun n => pt (F ω (u n z))) := if_pos z1
    rw [h5]
    exact (z2.comp h2).limUnder_eq
  have h2 : Continuous (q ω) := by
    have h3 : q ω = K.restrict L.embed := funext h1
    rw [h3]
    exact continuousOn_iff_continuous_restrict.1 hL.2.2.1
  exact hs (G ω) L hL (fun z => (hGq ω h2 z).trans (h1 z)) c hc0 hc

end IGBlueprint.Lib.N27_4
