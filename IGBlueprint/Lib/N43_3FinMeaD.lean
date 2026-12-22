import IGBlueprint.Lib.N43_3FinMeaC
import IGBlueprint.Lib.N4_6ChartInverse
import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.Lib.N7_3FinWallB
import IGBlueprint.Lib.N15_3Good
import InteractingSLE.Spec.Supplement.SB2NcRpt

/-!
# Node 43.3: the slit chart is a measurable function of the first arc

`exists_inv`: the inverse of the mapping-out function of a random hull is jointly measurable. `exists_shift`: a real shift of
the slit chart is almost everywhere measurable at each point of the closed half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE (IsHPHull IsMapOut fillH)
open InteractingSLE.ConformalImage (mapOut isMapOut_mapOut)

section Inverse

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {G : Set Ω} {K : Ω → Set ℂ}

/-- **The inverse of the mapping-out function of a random hull** is jointly measurable. -/
theorem exists_inv (hK : ∀ ω ∈ G, IsHPHull (K ω))
    (hit : ∀ L : Set ℂ, IsCompact L → L ⊆ QuantumZipper.H → MeasurableSet {ω | ω ∈ G ∧ (L ∩ K ω).Nonempty}) :
    ∃ Ψ : Ω → ℂ → ℂ, Measurable (fun p : Ω × ℂ => Ψ p.1 p.2) ∧
      ∀ ω ∈ G, ∀ z ∈ QuantumZipper.H \ K ω, Ψ ω (mapOut (K ω) z) = z := by
  let K' : Ω × ℂ → Set ℂ := fun p => closure (N4_1Adapt.onEv G K p.1)
  have h1 : InteractingSLE.Restart.IsDyadicHitMeasurable K' := fun n k =>
    (N4_1Adapt.isDyadicHit_onEv hK hit n k).preimage measurable_fst
  have h2 : ∀ p, IsCompact (K' p) := fun p => N4_1Adapt.isCompact_onEv hK p.1
  have h3 : ∀ p, IsPreconnected (K' p ∪ InteractingSLE.Restart.lowerHalf) := fun p => N4_1Adapt.isPreconnected_onEv hK p.1
  have hhull : ∀ p, IsHPHull (fillH (K' p)) := fun p => by
    by_cases hω : p.1 ∈ G
    · show IsHPHull (fillH (closure (N4_1Adapt.onEv G K p.1)))
      rw [N4_1Adapt.fillH_onEv hK hω]; exact hK _ hω
    · have e : K' p = ∅ := by
        show closure (N4_1Adapt.onEv G K p.1) = ∅
        rw [N4_1Adapt.onEv_of_notMem hω, closure_empty]
      rw [e, InteractingSLE.isHPHull_empty.fillH_eq]
      exact InteractingSLE.isHPHull_empty
  have hD := InteractingSLE.Theorem14.SB.Nc.measurableSet_mem_H_diff_fillH_rand h1 h2 (z := Prod.snd) measurable_snd
  have hm := InteractingSLE.Theorem14.SB.Nc.measurable_indicator_mapOut_rand h1 h2 h3 (z := Prod.snd) measurable_snd
  obtain ⟨Ψ, m1, m2⟩ := N4_6ChartInverse.exists_measurable_chart_inverse
    (U := fun ω => QuantumZipper.H \ fillH (K' (ω, 0)))
    (Φ := fun ω z => {p : Ω × ℂ | p.2 ∈ QuantumZipper.H \ fillH (K' p)}.indicator (fun p => mapOut (fillH (K' p)) p.2) (ω, z))
    hD hm fun ω z hz w hw e => by
      have e1 : (ω, z) ∈ {p : Ω × ℂ | p.2 ∈ QuantumZipper.H \ fillH (K' p)} := hz
      have e2 : (ω, w) ∈ {p : Ω × ℂ | p.2 ∈ QuantumZipper.H \ fillH (K' p)} := hw
      simp only [indicator_of_mem e1, indicator_of_mem e2] at e
      exact (isMapOut_mapOut (hhull (ω, 0))).1.2.injOn hz hw e
  refine ⟨Ψ, m1, fun ω hω z hz => ?_⟩
  have e0 : fillH (K' (ω, 0)) = K ω := N4_1Adapt.fillH_onEv hK hω
  have hz' : z ∈ QuantumZipper.H \ fillH (K' (ω, 0)) := by rw [e0]; exact hz
  have h4 := m2 ω z hz'
  have e1 : (ω, z) ∈ {p : Ω × ℂ | p.2 ∈ QuantumZipper.H \ fillH (K' p)} := hz'
  simp only [indicator_of_mem e1] at h4
  rw [show fillH (K' (ω, z)) = K ω from e0] at h4
  exact h4

end Inverse

section Shift

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} {a : Ω → ArmInput} {l : Ω → ArmSlit}

/-- **A real shift of the slit chart is measurable** at each point of the closed half-plane. -/
theorem exists_shift (hc : AEMeasurable (fun ω => (a ω).first) P) (hA : ∀ᵐ ω ∂P, Arc (a ω) ∧ (l ω).valid (a ω)) :
    ∃ β : Ω → ℝ, (∀ᵐ ω ∂P, ContinuousOn ((l ω).f ∘ translate (-(β ω : ℂ))) (closure half)) ∧
      ∀ p ∈ closure half, AEMeasurable (fun ω => ((l ω).f ∘ translate (-(β ω : ℂ))) p) P := by
  rcases isEmpty_or_nonempty Ω with h0 | h0
  · exact ⟨fun _ => 0, ae_of_all _ fun ω => isEmptyElim ω, fun p _ => (measurable_of_empty _).aemeasurable⟩
  obtain ⟨G, hG, hGm, hGs⟩ := (hA.and hc.ae_eq_mk).exists_measurable_mem
  set c := hc.mk _
  have hcm : Measurable c := hc.measurable_mk
  have hcc : ∀ ω ∈ G, body (c ω) = body (a ω).first := fun ω hω => congrArg body (hGs ω hω).2.symm
  obtain ⟨Ψ, m1, m2⟩ := exists_inv (K := fun ω => body (c ω)) (G := G)
    (fun ω hω => by rw [hcc ω hω]; exact hull_of (hGs ω hω).1.1) fun L hL hLH => by
      have h1 := N15_3P.measurableSet_disjoint (hL.image OnePoint.continuous_coe)
      refine (hGm.inter (h1.compl.preimage hcm)).congr ?_
      ext ω
      refine and_congr Iff.rfl ?_
      show ¬ Disjoint (c ω).trace (pt '' L) ↔ _
      rw [Set.not_disjoint_iff]
      constructor
      · rintro ⟨_, h, z, hz, rfl⟩; exact ⟨z, hz, h, hLH hz⟩
      · rintro ⟨z, hz, h, -⟩; exact ⟨_, h, z, hz, rfl⟩
  have hβ : ∀ ω, ∃ β : ℝ, ω ∈ G → ∀ z ∈ H, (l ω).f (pt z) = pt (Ψ ω (z + β)) := fun ω => by
    by_cases hω : ω ∈ G
    · obtain ⟨⟨h1, h2⟩, -⟩ := hGs ω hω
      obtain ⟨Φ, τ, hP, hf⟩ := pln_of_valid h1 h2
      obtain ⟨β, hβ⟩ := shift_of h1 hP
      refine ⟨β, fun _ z hz => ?_⟩
      have h3 : Φ z ∈ QuantumZipper.H \ body (c ω) := by
        rw [hcc ω hω, show QuantumZipper.H \ body (a ω).first = _ from diff_body _]
        exact hP.conf.2.mapsTo hz
      have h4 := m2 ω hω _ h3
      rw [hcc ω hω, hβ z hz] at h4
      rw [h4]
      exact hf z (le_of_lt (show 0 < z.im from hz))
    · exact ⟨0, fun h => absurd h hω⟩
  choose β hβ using hβ
  have hcont : ∀ᵐ ω ∂P, ContinuousOn ((l ω).f ∘ translate (-(β ω : ℂ))) (closure half) := by
    filter_upwards [hA] with ω hω
    refine hω.2.1.2.comp (continuous_translate _).continuousOn ?_
    have h1 : MapsTo (translate (-(β ω : ℂ))) half half := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z + -(β ω : ℂ), by show 0 < (z + -(β ω : ℂ)).im; simpa using (show 0 < z.im from hz), rfl⟩
    exact h1.closure (continuous_translate _)
  refine ⟨β, hcont, fun p hp => N42_1Fin.aemeasurable_closure hcont (fun p hp => ?_) hp⟩
  obtain ⟨z, hz, rfl⟩ := hp
  refine ⟨fun ω => pt (Ψ ω z), OnePoint.continuous_coe.measurable.comp (m1.comp (measurable_id.prodMk measurable_const)), ?_⟩
  filter_upwards [hG] with ω hω
  have h1 : z + -(β ω : ℂ) ∈ H := by show 0 < (z + -(β ω : ℂ)).im; simpa using (show 0 < z.im from hz)
  show (l ω).f (pt (z + -(β ω : ℂ))) = _
  rw [hβ ω hω _ h1]
  congr 2; ring

end Shift

end IGBlueprint.Lib.N43_3Fin
