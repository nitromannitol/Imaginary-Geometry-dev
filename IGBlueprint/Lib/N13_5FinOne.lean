import IGBlueprint.Lib.N13_5FinRead
import IGBlueprint.Lib.N13_4FinWeak
import IGBlueprint.Lib.N9_1Closed
import IGBlueprint.Lib.N13_1FinCon

/-!
# Node 13.5: a dominated law with the same conditional laws is the law of the profile

`fac`: if two laws have the same conditional law given a reading, the density of one with respect to the other is a
function of the reading. `zero_one`: an event which for every low level is read off the two end segments is trivial
(node 9.1). `one`: step 4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_5Fin

open IGBlueprint IGBlueprint.Lib

/-- Two laws with the same conditional law given a reading. -/
theorem fac {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] {ν Q : Measure X} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure Q] (hac : ν ≪ Q) {e : X → Y} (he : Measurable e) {κ : Y → Measure X} (h1 : Given ν e id κ)
    (h2 : Given Q e id κ) : ∃ h : Y → ℝ≥0∞, Measurable h ∧ ν = Q.withDensity (h ∘ e) := by
  have hac' : ν.map e ≪ Q.map e := hac.map he
  have p1 : IsProbabilityMeasure (ν.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (Q.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  set h := (ν.map e).rnDeriv (Q.map e) with hh
  have mh : Measurable h := Measure.measurable_rnDeriv _ _
  refine ⟨h, mh, Measure.ext fun S hS => ?_⟩
  have mκ : AEMeasurable (fun y => κ y S) (Q.map e) := (Measure.measurable_coe hS).comp_aemeasurable h2.2.2.1
  have e1 : ν S = ∫⁻ y, κ y S ∂ν.map e := by
    have h3 := h1.2.2.2.2 univ S MeasurableSet.univ hS
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h3
    rw [lintegral_map' (mκ.mono_ac hac') he.aemeasurable]
    exact h3
  have e2 := (N8_1Fin.given_lint h2 (Λ := fun z : Y × X => h z.1 * S.indicator 1 z.2)
    ((mh.comp he).mul ((measurable_one.indicator hS).comp measurable_id)).aemeasurable).2.2
  have e3 : ∀ y, ∫⁻ x, h y * S.indicator 1 x ∂κ y = h y * κ y S := fun y => by
    rw [lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS]
  simp only [e3] at e2
  rw [e1, ← Measure.withDensity_rnDeriv_eq _ _ hac', lintegral_withDensity_eq_lintegral_mul₀' mh.aemeasurable
    (by rw [Measure.withDensity_rnDeriv_eq _ _ hac']; exact mκ.mono_ac hac'),
    withDensity_apply _ hS, ← lintegral_indicator hS]
  show ∫⁻ y, h y * κ y S ∂Q.map e = _
  have mm : AEMeasurable (fun y => h y * κ y S) (Q.map e) := mh.aemeasurable.mul mκ
  rw [lintegral_map' mm he.aemeasurable]
  refine e2.trans (lintegral_congr fun x => ?_)
  by_cases hx : x ∈ S <;> simp [hx]

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- **Events read off the end segments at every low level are trivial.** -/
theorem zero_one (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {S : Set Curve} (hS : MeasurableSet S)
    (h : ∀ᶠ n : ℝ in atTop, ∃ D : Set StubPair, MeasurableSet D ∧ ∀ᵐ x ∂p.reference k, x ∈ S ↔ takeStubs n x ∈ D) :
    p.reference k S = 0 ∨ p.reference k Sᶜ = 0 := by
  have mt : Measurable fun c : Curve => (c, c.rev) := measurable_id.prodMk N17_2Rev.continuous_rev.measurable
  have hm := (N9_4Fin.ref_good hk hp hw).mono fun _ hc => hc.1
  have hfin : IsProbabilityMeasure (p.reference k) :=
    N9_4Fin.ref_prob hk.1 hp
  have mA : MeasurableSet {z : Curve × Curve | z.1 ∈ S} := measurable_fst hS
  have eA : twoEnds (p.reference k) {z | z.1 ∈ S} = p.reference k S := Measure.map_apply mt mA
  have hz := N9_1Fin.n9_1 k p hk hp {z | z.1 ∈ S} fun r hr => by
    obtain ⟨n, hn, D, hD, hDS⟩ := ((read r hr).and h).exists
    have mg : Measurable fun s : Curve × Curve => (s.1.through (atLevel (-n)), s.2.through (atLevel n)) :=
      ((N37_3.measurable_through (N14_1.isClosed_atLevel (-n))).comp measurable_fst).prodMk
        ((N37_3.measurable_through (N14_1.isClosed_atLevel n)).comp measurable_snd)
    refine ⟨stubs r ⁻¹' ((fun s : Curve × Curve => (s.1.through (atLevel (-n)), s.2.through (atLevel n))) ⁻¹' D),
      ⟨_, mg hD, rfl⟩, ?_⟩
    refine AeFactor.ae_map_of_ae mt ?_
    filter_upwards [hm, hDS] with x hx hxS
    rw [hn x hx] at hxS
    exact hxS
  rcases hz with h0 | h1
  · left; rwa [eA] at h0
  · right; rw [eA] at h1; exact (prob_compl_eq_zero_iff hS).2 h1

/-- **Step 4.** -/
theorem one (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hQ : ∀ n : ℝ, p.clearEnds n → whole.conditioned p k n (p.Q k))
    (hc : ∀ᶠ n : ℝ in atTop, p.clearEnds n) : One k p := by
  intro ν hν hac hC
  have hf := N13_4Fin.weight_fin hk hp hw
  have pQ := (N9_4Fin.Q_facts hk hp hf).1
  have hRQ := N9_4Fin.ref_Q hk hp hf
  have hQR := (N9_4Fin.Q_facts hk hp hf).2.1
  set g := ν.rnDeriv (p.Q k) with hg
  have mg : Measurable g := Measure.measurable_rnDeriv _ _
  have eg : (p.Q k).withDensity g = ν := Measure.withDensity_rnDeriv_eq _ _ hac
  have mS : MeasurableSet {x | 1 < g x} := measurableSet_lt measurable_const mg
  have h01 := zero_one hk hp hw mS (hc.mono fun n hn => by
    have ms := N13_1Fin.measurable_stubs n
    obtain ⟨h, mh, eh⟩ := fac hac ms (hC n hn).1 (hQ n hn).1
    have h2 : g =ᵐ[p.Q k] h ∘ takeStubs n := by
      rw [hg]; conv_lhs => rw [eh]
      exact Measure.rnDeriv_withDensity _ (mh.comp ms)
    refine ⟨{y | 1 < h y}, measurableSet_lt measurable_const mh, (show ∀ᵐ x ∂p.reference k, g x = (h ∘ takeStubs n) x from hRQ.ae_le h2).mono fun x hx => ?_⟩
    show 1 < g x ↔ 1 < h (takeStubs n x)
    rw [hx]; rfl)
  rcases h01 with h0 | h1
  · have hle : ν ≤ p.Q k := by
      rw [← eg]
      conv_rhs => rw [← withDensity_one (μ := p.Q k)]
      refine withDensity_mono ((measure_eq_zero_iff_ae_notMem.1 (hQR h0)).mono fun x hx => ?_)
      exact not_lt.1 hx
    exact Measure.eq_of_le_of_measure_univ_eq hle (by rw [measure_univ, measure_univ])
  · have hle : p.Q k ≤ ν := by
      rw [← eg]
      conv_lhs => rw [← withDensity_one (μ := p.Q k)]
      refine withDensity_mono ((measure_eq_zero_iff_ae_notMem.1 (hQR h1)).mono fun x hx => ?_)
      exact (not_not.1 hx).le
    exact (Measure.eq_of_le_of_measure_univ_eq hle (by rw [measure_univ, measure_univ])).symm

end IGBlueprint.Lib.N13_5Fin
