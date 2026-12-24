import IGBlueprint.Lib.N11_4SqlTst

/-! # Node 11.4, the gates of a walk: the Borel choice (4), `PickStep`

The candidates are countably many: a pair, a base point of the face in a countable dense set, and a gate of the half plane. Each of them is good on a Borel
set of pairs of arcs (`good_meas`), and the first good one is picked. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Sql
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Scw (long)
open IGBlueprint.Lib.N11_4 (rectA isOpen_rectA stretch_rectA rCenter_rectA)
open IGBlueprint.Lib.N11_4BorelChart (region)

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

/-- **The first good candidate** of a countable family; where there is none, a constant. -/
theorem first_choice {Z ι : Type} [MeasurableSpace Z] [Countable ι] (E : ι → Set Z) (hE : ∀ i, MeasurableSet (E i)) (φ : ι → Z → ℂ → Sph)
    (hφ : ∀ i, Measurable fun p : Z × ℂ => φ i p.1 p.2) (y : Sph) : ∃ g : Z → ℂ → Sph, (Measurable fun p : Z × ℂ => g p.1 p.2) ∧
      (∀ z, (∃ i, z ∈ E i ∧ g z = φ i z) ∨ ∀ p, g z p = y) ∧ ∀ z, (∃ i, z ∈ E i) → ∃ i, z ∈ E i ∧ g z = φ i z := by
  classical
  rcases isEmpty_or_nonempty ι with h0 | h0
  · exact ⟨fun _ _ => y, measurable_const, fun _ => Or.inr fun _ => rfl, fun z ⟨i, _⟩ => h0.elim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  set U : Set Z := ⋃ i, E i with hU
  have hUm : MeasurableSet U := .iUnion hE
  have hp : ∀ z, ∃ n, z ∈ E (e n) ∨ z ∉ U := fun z => by
    by_cases h : z ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨n, rfl⟩ := he i
      exact ⟨n, Or.inl hi⟩
    · exact ⟨0, Or.inr h⟩
  have hi : Measurable fun z => Nat.find (hp z) := measurable_find hp fun n => (hE (e n)).union hUm.compl
  have hg : ∀ z ∈ U, z ∈ E (e (Nat.find (hp z))) := fun z hz => (Nat.find_spec (hp z)).resolve_right fun h => h hz
  refine ⟨fun z p => if z ∈ U then φ (e (Nat.find (hp z))) z p else y, ?_, fun z => ?_, fun z hz => ?_⟩
  · have h1 : Measurable fun q : ℕ × (Z × ℂ) => φ (e q.1) q.2.1 q.2.2 := measurable_from_prod_countable_right fun n => hφ (e n)
    exact Measurable.ite (measurable_fst hUm) (h1.comp ((hi.comp measurable_fst).prodMk measurable_id)) measurable_const
  · by_cases h : z ∈ U
    · exact Or.inl ⟨_, hg z h, funext fun p => ite_eq_left h⟩
    · exact Or.inr fun p => ite_eq_right h
  · have h : z ∈ U := mem_iUnion.2 hz
    exact ⟨_, hg z h, funext fun p => ite_eq_left h⟩

/-- `Good` sees the gate on the closed rectangle only. -/
theorem good_congr {N C : Set Sph} {a b : Curve} {δ : ℝ} (hδ : 0 < δ) {g g' : ℂ → Sph} (h : Good N C a b δ g) (e : EqOn g' g long) : Good N C a b δ g' := by
  obtain ⟨s₀, s₁, t₀, t₁, h1, h2, α, β, a1, a2, a3, b1, b2, b3⟩ := h.rails
  obtain ⟨r, hr, c1, c2⟩ := h.conf
  have hr0 : 0 < r := (lt_min hδ one_pos).trans_le hr.1
  have e1 : EqOn (value ∘ g' ∘ N11_4.stretch r) (value ∘ g ∘ N11_4.stretch r) (rectA r) := fun z hz => by
    have h3 : N11_4.stretch r z ∈ rect := stretch_rectA hr0 hz
    exact congrArg value (e ⟨h3.1.le, h3.2.1.le, h3.2.2.le⟩)
  have hc : rCenter ∈ rectA r := rCenter_rectA hr0
  refine ⟨h.cont.congr e, h.inj.congr e.symm, fun p hp hi => e hp ▸ h.inside p hp hi, ⟨s₀, s₁, t₀, t₁, h1, h2, α, β, a1, a2, fun t ht => ?_, b1, b2, fun t ht => ?_⟩,
    r, hr, c1.congr e1, ?_⟩
  · rw [e (⟨abs_le.2 ht, le_rfl, zero_le_one⟩ : (⟨t, 0⟩ : ℂ) ∈ long), a3 t ht]
  · rw [e (⟨abs_le.2 ht, zero_le_one, le_rfl⟩ : (⟨t, 1⟩ : ℂ) ∈ long), b3 t ht]
  · rw [(e1.eventuallyEq_of_mem ((isOpen_rectA r).mem_nhds hc)).deriv_eq, e1 hc]
    exact c2

/-- A face with a chart has a base point in the dense sequence. -/
theorem exists_base {K O : Set Sph} (hO : IsComp Kᶜ O) (ho : IsOpen O) (hh : O ⊆ half) : ∃ l : ℕ, O = region K (TopologicalSpace.denseSeq ℂ l) := by
  obtain ⟨z, hz, rfl⟩ := hO
  obtain ⟨w, -, rfl⟩ := hh (mem_connectedComponentIn hz)
  obtain ⟨_, h1, l, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ (ho.preimage OnePoint.continuous_coe) ⟨w, mem_connectedComponentIn hz⟩
  exact ⟨l, connectedComponentIn_eq h1⟩

/-- **R4, the Borel choice.** -/
theorem pickStep : PickStep := by
  intro N C K₁ K₂ hS n N' C' hP δ γ hδ hγ
  have hcl : ∀ i, ∀ z : Curve × Curve, IsClosed (cutOf (N' i) (C' i) z.1 z.2) := fun i z => cutOf_closed (hP i).1.nClosed (hP i).1.cClosed _ _
  choose Φ G h1 h2 h3 h4 h5 using fun (i : Fin n) (l : ℕ) => exists_face_chart (fun z : Curve × Curve => cutOf (N' i) (C' i) z.1 z.2) (hcl i)
    (fun V hV => cutOf_meas _ _ hV) (TopologicalSpace.denseSeq ℂ l)
  have hlong : MeasurableSet long := long_cpt.isClosed.measurableSet
  choose k hkm hke using fun (i : Fin n) (m : ℕ) => N11_4Tfd.ext_meas pole hlong
    ((hγ i m).1.comp_continuous (f := fun p : long => (p : ℂ)) continuous_subtype_val fun p => p.2).measurable
  obtain ⟨g, g1, g2, g3⟩ := first_choice (ι := Fin n × ℕ × ℕ)
    (fun j => {z | z ∈ G j.1 j.2.1 ∧ (z.1.Simple ∧ z.2.Simple) ∧ Good (N' j.1) (C' j.1) z.1 z.2 δ (Φ j.1 j.2.1 z ∘ γ j.1 j.2.2)})
    (fun j => good_meas (hP j.1).1.nClosed (hP j.1).1.cClosed (hP j.1).1.disj (fun x => (h1 _ _).comp (measurable_id.prodMk measurable_const)) (h2 _ _) (h3 _ _)
      (h4 _ _) (hγ _ _).1 (hγ _ _).2 hδ)
    (fun j z p => Φ j.1 j.2.1 z (k j.1 j.2.2 p)) (fun j => (h1 _ _).comp (measurable_fst.prodMk ((hkm _ _).comp measurable_snd))) (pt 0)
  have key : ∀ (z : Curve × Curve) (j : Fin n × ℕ × ℕ), Good (N' j.1) (C' j.1) z.1 z.2 δ (Φ j.1 j.2.1 z ∘ γ j.1 j.2.2) →
      g z = (fun p => Φ j.1 j.2.1 z (k j.1 j.2.2 p)) → RefGate N C z.1 z.2 δ (g z) := fun z j h e =>
    ⟨N' j.1, C' j.1, (hP j.1).1, (hP j.1).2.1, (hP j.1).2.2, good_congr hδ h fun p hp => by
      rw [e]
      exact congrArg (Φ j.1 j.2.1 z) (hke _ _ hp)⟩
  refine ⟨g, g1, fun a b => ?_, fun a b ha hb hF hX => ?_⟩
  · exact (g2 (a, b)).imp (fun ⟨j, hj, e⟩ => key (a, b) j hj.2.2 e) id
  · obtain ⟨i, O, hO, ⟨f, hf⟩, hg⟩ := hX
    have hOh : O ⊆ half := by
      obtain ⟨z, -, rfl⟩ := hO
      intro p hp
      by_contra h
      exact connectedComponentIn_subset _ _ hp (Or.inl (Or.inl (Or.inl (Or.inl h))))
    obtain ⟨l, rfl⟩ := exists_base hO hf.1.2.1.1 hOh
    have hG : (a, b) ∈ G i l := h5 i l (a, b) ⟨f, hf⟩
    obtain ⟨m, hm⟩ := hg _ (h4 i l (a, b) hG)
    have hA := hF N C hS.pair Subset.rfl Subset.rfl
    obtain ⟨j, hj, e⟩ := g3 (a, b) ⟨(i, l, m), hG, ⟨hA.arc₁.simple, hA.arc₂.simple⟩, hm⟩
    exact key (a, b) j hj.2.2 e

end IGBlueprint.Lib.N11_4Sql
