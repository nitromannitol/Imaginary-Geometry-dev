import IGBlueprint.Lib.N14_2FinReturn
import IGBlueprint.Lib.N16_2
import IGBlueprint.Lib.N1_1Mirror
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Path reversal followed by the reflection `z ↦ 1 / conj z` acts on chords read in charts of
complementary components: it conjugates the chart and leaves the half-plane law unchanged. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N14_2Fin

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.SphereTopology

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I'" => unitInterval

theorem star_star (c : Curve) : starPath (starPath c) = c := by
  have h1 : (starPath c).rev = c.rev.rev.map antiExchange :=
    rev_map isCompact_univ (subset_univ _) continuous_antiExchange.continuousOn
  have h2 : c.rev.rev = c := by
    rw [N17_2Rev.rev_eq c, N17_2Rev.rev_ofRaw]
    have he : N17_2Rev.revRaw (N17_2Rev.revRaw c.rep) = c.rep := by
      ext t
      simp only [N17_2Rev.revRaw_apply, unitInterval.symm_symm]
    rw [he, N17_2Chart.ofRaw_rep]
  have h3 : antiExchange ∘ antiExchange = id := funext anti_invol
  show (starPath c).rev.map antiExchange = c
  rw [h1, h2, N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
    continuous_antiExchange.continuousOn (mapsTo_univ _ _) continuous_antiExchange.continuousOn,
    h3, N1_1.map_id]

/-- The times of the transformed curve. -/
theorem star_time {c : Curve} (h0 : c.start = pt 0) (h1 : c.finish = pole) :
    ∃ φ : I' → I', φ 0 = 0 ∧ φ 1 = 1 ∧ Function.Surjective φ ∧
      ∀ t : I', (starPath c).run (φ t) = antiExchange (c.run (unitInterval.symm t)) := by
  set p : RawCurve := N1_1.rawMap iso_anti (N17_2Rev.revRaw c.rep) with hp
  have hpa (u : I') : p u = antiExchange (c.run (unitInterval.symm u)) := by
    rw [N1_2.run_eq_rep]; rfl
  have hp0 : p 0 = pt 0 := by
    rw [hpa, unitInterval.symm_zero]
    show antiExchange c.finish = _
    rw [h1, anti_pole]
  have hp1 : p 1 = pole := by
    rw [hpa, unitInterval.symm_one]
    show antiExchange c.start = _
    rw [h0, anti_zero]
  have hL : 0 < Curve.clock p 1 := by
    rcases (N4_3Rep.clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h01 := N4_3Rep.eq_of_clock_eq p (zero_le_one : (0 : I') ≤ 1)
        (by rw [N4_3Rep.clock_zero, ← h])
      rw [hp0, hp1] at h01
      exact OnePoint.coe_ne_infty _ h01
  refine ⟨N4_3Rep.Phi p, N4_3Rep.Phi_zero p hL, N4_3Rep.Phi_one p hL, N4_3Rep.Phi_surj p hL,
    fun t => ?_⟩
  rw [star_raw, N1_2.run_eq_rep, N1_1.rep_ofRaw hL, N4_3Rep.q_Phi, hpa]

/-- The end conditions survive when the curve does not return to its start. -/
theorem star_ends {c : Curve} (h0 : c.start = pt 0) (h1 : c.finish = pole)
    (h2 : pt 0 ∉ c.openTrace) : (starPath c).start = pt 0 ∧ (starPath c).finish = pole ∧
      pole ∉ (starPath c).openTrace := by
  obtain ⟨φ, hφ0, hφ1, hsurj, hφ⟩ := star_time h0 h1
  refine ⟨?_, ?_, ?_⟩
  · have h := hφ 0
    rw [hφ0, unitInterval.symm_zero] at h
    have h' : (starPath c).start = antiExchange c.finish := h
    rw [h', h1, anti_pole]
  · have h := hφ 1
    rw [hφ1, unitInterval.symm_one] at h
    have h' : (starPath c).finish = antiExchange c.start := h
    rw [h', h0, anti_zero]
  · rintro ⟨s, hs, hsp⟩
    obtain ⟨t, ht⟩ := hsurj ⟨s, hs.1.le, hs.2.le⟩
    have hts : ((φ t : I') : ℝ) = s := congrArg Subtype.val ht
    rw [← hts, hφ, ← anti_zero] at hsp
    have ht0 : (t : ℝ) ≠ 0 := fun h => by
      have : t = 0 := Subtype.ext h
      rw [this, hφ0] at hts
      exact hs.1.ne hts
    have ht1 : (t : ℝ) ≠ 1 := fun h => by
      have : t = 1 := Subtype.ext h
      rw [this, hφ1] at hts
      exact hs.2.ne hts.symm
    refine h2 ⟨unitInterval.symm t, ⟨?_, ?_⟩, anti_invol.injective hsp⟩
    · rw [unitInterval.coe_symm_eq]
      exact sub_pos.2 (lt_of_le_of_ne t.2.2 ht1)
    · rw [unitInterval.coe_symm_eq]
      exact sub_lt_self _ (lt_of_le_of_ne t.2.1 ht0.symm)

/-- The reflection as a homeomorphism of the sphere. -/
def antiHomeo : Sph ≃ₜ Sph where
  toFun := antiExchange
  invFun := antiExchange
  left_inv := anti_invol
  right_inv := anti_invol
  continuous_toFun := continuous_antiExchange
  continuous_invFun := continuous_antiExchange

theorem star_comp {c : Curve} {U : Region} (hU : IsComp c.traceᶜ U) :
    IsComp (starPath c).traceᶜ (antiExchange '' U) := by
  obtain ⟨z, hz, rfl⟩ := hU
  have he : (starPath c).traceᶜ = antiExchange '' c.traceᶜ := by
    rw [trace_star]
    exact (image_compl_eq (f := antiExchange) antiHomeo.bijective).symm
  refine ⟨antiExchange z, he ▸ mem_image_of_mem _ hz, ?_⟩
  rw [he]
  exact antiHomeo.image_connectedComponentIn hz

/-- The conjugated chart. -/
theorem star_chart {U : Region} {f : SphereMap} (h0 : pt 0 ∉ U) (hp : pole ∉ U)
    (hf : ChordChart f U (pt 0) pole) :
    ChordChart (antiExchange ∘ f ∘ antiExchange) (antiExchange '' U) (pt 0) pole := by
  obtain ⟨⟨⟨hh, hU, hbij, hfc, hhol⟩, hcl⟩, hf0, hf1⟩ := hf
  have hb1 : BijOn antiExchange half half :=
    ⟨anti_half, anti_invol.injective.injOn, fun z hz => ⟨_, anti_half hz, anti_invol z⟩⟩
  have hb3 : BijOn antiExchange U (antiExchange '' U) := anti_invol.injective.injOn.bijOn_image
  refine ⟨⟨⟨hh, ⟨antiHomeo.isOpenMap _ hU.1, hU.2.image _ continuous_antiExchange.continuousOn⟩,
    hb3.comp (hbij.comp hb1), ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact continuous_antiExchange.comp_continuousOn
      (hfc.comp continuous_antiExchange.continuousOn anti_half)
  · intro z hz _
    have hzH : z ∈ H := mem_half_iff.1 hz
    -- the planar form of the conjugated chart
    have hform (w : ℂ) (hw : w ∈ H) : localCoord (antiExchange ∘ f ∘ antiExchange) w =
        conj ((localCoord f (conj w)⁻¹)⁻¹) := by
      have h1 : antiExchange (pt w) = pt ((conj w)⁻¹) := by
        rw [anti_pt (upper_ne_zero hw), map_inv₀]
      have h2 : (conj w)⁻¹ ∈ H := by
        have := anti_upper hw
        rwa [map_inv₀] at this
      have h3 : f (pt ((conj w)⁻¹)) ∈ U := hbij.mapsTo (mem_half_iff.2 h2)
      have h4 : pt (localCoord f ((conj w)⁻¹)) = f (pt ((conj w)⁻¹)) :=
        pt_value_eq fun h => hp (h ▸ h3)
      have h5 : localCoord f ((conj w)⁻¹) ≠ 0 := fun h => by
        rw [h] at h4
        exact h0 (h4 ▸ h3)
      show value (antiExchange (f (antiExchange (pt w)))) = _
      rw [h1, ← h4, anti_pt h5]
      rfl
    have hz2 : (conj z)⁻¹ ∈ H := by
      have := anti_upper hzH
      rwa [map_inv₀] at this
    have hz3 : f (pt ((conj z)⁻¹)) ∈ U := hbij.mapsTo (mem_half_iff.2 hz2)
    have hz4 : f (pt ((conj z)⁻¹)) ≠ pole := fun h => hp (h ▸ hz3)
    have hz5 : localCoord f ((conj z)⁻¹) ≠ 0 := fun h => by
      have h4 : pt (localCoord f ((conj z)⁻¹)) = f (pt ((conj z)⁻¹)) := pt_value_eq hz4
      rw [h] at h4
      exact h0 (h4 ▸ hz3)
    have hG : DifferentiableAt ℂ (fun u : ℂ => (localCoord f u⁻¹)⁻¹) (conj z) := by
      have h1 : DifferentiableAt ℂ (localCoord f) ((conj z)⁻¹) :=
        hhol _ (mem_half_iff.2 hz2) hz4
      have h2 : DifferentiableAt ℂ (fun u : ℂ => u⁻¹) (conj z) :=
        differentiableAt_inv (by simpa using upper_ne_zero hzH)
      exact (DifferentiableAt.comp (conj z) h1 h2).inv hz5
    have hG' := hG.conj_conj
    rw [Complex.conj_conj] at hG'
    refine hG'.congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hzH] with w hw
    exact hform w hw
  · exact continuous_antiExchange.comp_continuousOn
      (hcl.comp continuous_antiExchange.continuousOn mapsTo_antiExchange)
  · show antiExchange (f (antiExchange (pt 0))) = pt 0
    rw [anti_zero, hf1, anti_pole]
  · show antiExchange (f (antiExchange pole)) = pole
    rw [anti_pole, hf0, anti_zero]

/-- The transformation of one curve read in a chart. -/
theorem star_map_chart {γ : Curve} {f : SphereMap} (hγ : γ.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half)) :
    starPath (γ.map f) = (starPath γ).map (antiExchange ∘ f ∘ antiExchange) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hr : γ.rev.trace ⊆ closure half := trace_rev_subset isClosed_closure hγ
  have ha := continuous_antiExchange
  have h1 : starPath (γ.map f) = γ.rev.map (antiExchange ∘ f) := by
    show ((γ.map f).rev).map antiExchange = _
    rw [rev_map hK hγ hf, N17_2Chart.map_map hK isCompact_univ hr hf (mapsTo_univ _ _)
      ha.continuousOn]
  have h2 : (starPath γ).map (antiExchange ∘ f ∘ antiExchange) = γ.rev.map (antiExchange ∘ f) := by
    show (γ.rev.map antiExchange).map _ = _
    rw [N17_2Chart.map_map hK hK hr ha.continuousOn mapsTo_antiExchange
      (ha.comp_continuousOn (hf.comp ha.continuousOn mapsTo_antiExchange))]
    congr 1
    funext x
    simp only [Function.comp_apply, anti_invol x]
  rw [h1, h2]

/-- **The transformed chord law in the conjugated chart.** -/
theorem star_law {P : Measure Curve} (htr : ∀ᵐ c ∂P, c.trace ⊆ closure half)
    (hP : P.map starPath = P) {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    (inChart f P).map starPath = inChart (antiExchange ∘ f ∘ antiExchange) P := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have ha := continuous_antiExchange
  have hg : ContinuousOn (antiExchange ∘ f ∘ antiExchange) (closure half) :=
    ha.comp_continuousOn (hf.comp ha.continuousOn mapsTo_antiExchange)
  have hm := N17_2Chart.aemeasurable_map hK hg (P := P.map starPath) (by rwa [hP])
  calc (inChart f P).map starPath = P.map fun c => starPath (c.map f) :=
        AEMeasurable.map_map_of_aemeasurable measurable_starPath.aemeasurable
          (N17_2Chart.aemeasurable_map hK hf htr)
    _ = P.map fun c => (starPath c).map (antiExchange ∘ f ∘ antiExchange) :=
        Measure.map_congr (htr.mono fun c hc => star_map_chart hc hf)
    _ = (P.map starPath).map fun c => c.map (antiExchange ∘ f ∘ antiExchange) :=
        (AEMeasurable.map_map_of_aemeasurable hm measurable_starPath.aemeasurable).symm
    _ = inChart (antiExchange ∘ f ∘ antiExchange) P := by rw [hP]; rfl

end IGBlueprint.Lib.N14_2Fin
