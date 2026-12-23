import IGBlueprint.Lib.N29_12FinSelect

/-!
# Node 28.2, piece P2c: projections of measurable sets

`exists_trace`: a measurable set over a subset of the parameters is the trace of a measurable set. `exists_shadow`: up to
a null set of parameters the projection of a measurable set along the plane is measurable. The space of the parameters
is an arbitrary measurable space, and the parameters may be restricted to an arbitrary subset.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2P2c

/-- **Measurable sets over a subset are traces.** -/
theorem exists_trace {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : Set X} {S : Set (T × Y)}
    (hS : MeasurableSet S) : ∃ S' : Set (X × Y), MeasurableSet S' ∧ ∀ (t : T) (y : Y), (t, y) ∈ S ↔ (t.1, y) ∈ S' := by
  have h : (inferInstance : MeasurableSpace (T × Y)) =
      (inferInstance : MeasurableSpace (X × Y)).comap fun q : T × Y => (q.1.1, q.2) := by
    refine le_antisymm ?_ (Measurable.comap_le (by fun_prop))
    refine sup_le ?_ ?_
    · rintro s ⟨-, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨Prod.fst ⁻¹' u, measurable_fst hu, rfl⟩
    · rintro s ⟨u, hu, rfl⟩
      exact ⟨Prod.snd ⁻¹' u, measurable_snd hu, rfl⟩
  have hS1 : @MeasurableSet _ ((inferInstance : MeasurableSpace (X × Y)).comap fun q : T × Y => (q.1.1, q.2)) S :=
    h ▸ hS
  obtain ⟨S', h1, h2⟩ := hS1
  exact ⟨S', h1, fun t y => by rw [← h2]; rfl⟩

/-- A measurable set in a product uses countably many measurable sets of the parameters. -/
theorem exists_factor {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {S : Set (X × Y)} (hS : MeasurableSet S) :
    ∃ g : X → ℕ → Bool, Measurable g ∧ ∃ S' : Set ((ℕ → Bool) × Y), MeasurableSet S' ∧
      ∀ x y, (x, y) ∈ S ↔ (g x, y) ∈ S' := by
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => exact ⟨fun _ _ => false, measurable_const, ∅, MeasurableSet.empty, fun _ _ => Iff.rfl⟩
  | basic S hS =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hS
    classical
    refine ⟨fun x _ => decide (x ∈ s), measurable_pi_iff.2 fun _ => ?_, {b | b 0 = true} ×ˢ t, ?_, fun x y => ?_⟩
    · refine measurable_to_bool ?_
      rwa [show (fun x => decide (x ∈ s)) ⁻¹' {true} = s by ext x; simp]
    · exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).prod ht
    · simp
  | compl S hS ih =>
    obtain ⟨g, hg, S', hS', h⟩ := ih
    exact ⟨g, hg, S'ᶜ, hS'.compl, fun x y => not_congr (h x y)⟩
  | iUnion f hd hf ih =>
    choose g hg S' hS' h using ih
    refine ⟨fun x n => g n.unpair.1 x n.unpair.2, measurable_pi_iff.2 fun n =>
        (measurable_pi_apply _).comp (hg _),
      ⋃ n, (fun q : (ℕ → Bool) × Y => ((fun m => q.1 (Nat.pair n m)), q.2)) ⁻¹' S' n,
      MeasurableSet.iUnion fun n => ?_, fun x y => ?_⟩
    · refine Measurable.prodMk (measurable_pi_iff.2 fun m => ?_) measurable_snd (hS' n)
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [mem_iUnion, mem_preimage, Nat.unpair_pair]
      exact exists_congr fun n => h n x y

/-- **Projections are measurable up to a null set.** -/
theorem exists_shadow {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {T : Set X} {S : Set (T × ℂ)}
    (hS : MeasurableSet S) :
    ∃ M : Set X, MeasurableSet M ∧ ∀ᵐ x ∂μ, ∀ h : x ∈ T, (∃ w, ((⟨x, h⟩ : T), w) ∈ S) ↔ x ∈ M := by
  obtain ⟨S₁, hS₁, h₁⟩ := exists_trace hS
  obtain ⟨g, hg, S₂, hS₂, h₂⟩ := exists_factor hS₁
  have hB : PolishSpace Bool := inferInstance
  have hP : PolishSpace (ℕ → Bool) := inferInstance
  obtain ⟨G, hG, hs⟩ := N29_12Fin.exists_selection hS₂.analyticSet (μ.map g)
  refine ⟨g ⁻¹' {b | (b, G b) ∈ S₂}, hg ((measurable_id.prodMk hG) hS₂), ?_⟩
  filter_upwards [ae_of_ae_map hg.aemeasurable hs] with x hx hT
  constructor
  · rintro ⟨w, hw⟩
    exact hx ⟨w, (h₂ _ _).1 ((h₁ _ _).1 hw)⟩
  · exact fun h => ⟨_, (h₁ ⟨x, hT⟩ _).2 ((h₂ _ _).2 h)⟩

end IGBlueprint.Lib.N28_2P2c
