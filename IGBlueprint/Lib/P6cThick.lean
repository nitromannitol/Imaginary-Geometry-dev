import IGBlueprint.Lib.P6cLines

/-!
# The lines determine the field: the two cases in which the point at infinity is harmless

First, the component of the sphere complement through infinity has more than one point. Second, the
complement is not thin at infinity; here the divergence of the capacities of compact connected sets
which reach arbitrarily far is an argument of the statements.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.P6c

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV
  IGBlueprint.Lib.N39_4Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

/-- Divergence of the capacities along all the lines gives the determination. -/
theorem recovers_of_divergent {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (div : ∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, divergent U (Ray.geometry U z (γ x))) :
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h := by
  intro z γ hd
  obtain ⟨-, hl, hS⟩ := hd
  obtain ⟨-, h1, -, h2, h3⟩ := id hS
  refine (N26_3Fin.n26_3_of N21_2Fin.n21_2 N22_1Fin.n22_1_of (N26_1Fin.n26_1_of N21_2Fin.n21_2)
    (.proper U m) 2 P z θ h γ hl hS).1 (Or.inr ?_)
  exact ae_all_iff.2 fun i => div (z i) (fun x => γ x i) ⟨h1, h2, h3 i⟩

/-- **The component through infinity has more than one point.** -/
theorem thickAtInfinity {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hi : p6cThickAtInfinity U) (hu : properMean U m) (hM : boundedAtPunctures U m) :
    (∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, divergent U (Ray.geometry U z (γ x))) ∧
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h := by
  have div : ∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, divergent U (Ray.geometry U z (γ x)) := fun z γ hs =>
    (lines P U m θ h hu hM z γ hs).mono fun x hx =>
      hx.resolve_right fun hp => not_nontrivial_singleton (hi _ hp.2 (mem_singleton _))
  exact ⟨div, recovers_of_divergent P U m θ h div⟩

/-- The statement on compact connected sets which reach arbitrarily far. -/
abbrev Crossing : Prop :=
  ∀ (U : Window), notThinAtInfinity U → ∀ (z : ℂ) (K : ℕ → Set ℂ),
    (∀ n, IsCompact (K n) ∧ IsPreconnected (K n) ∧ K n ⊆ points U) →
    (∀ n, z ∈ K n) → Monotone K → (∀ R : ℝ, ∃ n, ∃ v ∈ K n, R < ‖v‖) →
    Tendsto (fun n => capacity U (K n)) atTop atTop

/-- **A line which tends to infinity has divergent capacity**, if the crossing statement holds. -/
theorem notThin_lines_of (hcross : Crossing) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hu : properMean U m) (ht : notThinAtInfinity U) :
    ∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, goesToInfinity U z (γ x) → divergent U (Ray.geometry U z (γ x)) := by
  intro z γ hs
  have hz : z ∈ points U := hs.2.2.1
  have hl : HasLawOn P h (gffLaw U m) := by
    have := hs.2.1
    rwa [show (Background.proper U m).law = gffLaw U m from ite_eq_right hu.2.1] at this
  filter_upwards [ae_tr hu hl hs.2.2] with x H hgo
  have hc := fun k => N30_5FinMov.geo_cont H.rg hz k
  refine hcross U ht z _ (fun n => ⟨(hc n).1, (hc n).2.1.isPreconnected, (hc n).2.2.2⟩)
    (fun n => (hc n).2.2.1) (N30_5FinMov.geo_mono H.rg) fun R => ?_
  obtain ⟨i, hi⟩ := hgo R
  have hiA : Ray.endTime (around U z) (γ x) i ∈ Alive (around U z) (γ x) := ⟨i, le_rfl⟩
  obtain ⟨n, T, h1, h2⟩ := H.esc (L := fr U z (γ x) (Ray.endTime (around U z) (γ x) i))
    (H.cpt _).1 (H.sub hz hiA)
  have hT : (T : ℝ) ∈ Alive (around U z) (γ x) := ⟨n, h1.le⟩
  have hiT : Ray.endTime (around U z) (γ x) i < (T : ℝ) :=
    not_le.1 fun hle => h2 (H.mono hiA hle).2
  have hfar := hi _ hT hiT
  refine ⟨n, _, ?_, hfar⟩
  rw [N30_5FinMov.geo_eq H.rg]
  refine (H.mono (T := Ray.endTime (around U z) (γ x) n) ⟨n, le_rfl⟩ h1.le).2 ?_
  rw [H.fr_eq hT]
  exact mem_insert_of_mem _ ⟨_, mem_Iic.2 le_rfl, rfl⟩

/-- **The complement is not thin at infinity**, if the crossing statement holds. -/
theorem notThin_of (hcross : Crossing) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hu : properMean U m) (hM : boundedAtPunctures U m) (ht : notThinAtInfinity U) :
    (∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, divergent U (Ray.geometry U z (γ x))) ∧
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h := by
  have div : ∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, divergent U (Ray.geometry U z (γ x)) := fun z γ hs => by
    filter_upwards [lines P U m θ h hu hM z γ hs, notThin_lines_of hcross P U m θ h hu ht z γ hs]
      with x h1 h2
    exact h1.elim id fun h3 => h2 h3.1
  exact ⟨div, recovers_of_divergent P U m θ h div⟩

end IGBlueprint.Lib.P6c
