import IGBlueprint.Lib.N34_5FinAsmS
import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.N30_4FinRel

/-!
# Node 34.5, assembly: options, restrictions and the first visits

Measurable functions on `Option`, the first index with a property, `Recovers` on a smaller event, and the law on the event of a visit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

section Opt

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

theorem meas_some : Measurable (some : A → Option A) := by
  refine measurable_generateFrom ?_
  rintro _ (rfl | ⟨S, hS, rfl⟩)
  · rw [show (some : A → Option A) ⁻¹' {none} = ∅ by ext; simp]
    exact MeasurableSet.empty
  · rwa [preimage_image_eq _ (Option.some_injective _)]

theorem meas_none : MeasurableSet ({none} : Set (Option A)) := MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)

theorem meas_opt {f : Option A → B} (h : Measurable fun a => f (some a)) : Measurable f := by
  intro S hS
  have e : f ⁻¹' S = some '' ((fun a => f (some a)) ⁻¹' S) ∪ ({none} ∩ {_o | f none ∈ S}) := by
    ext o
    cases o <;> simp
  rw [e]
  have h1 : MeasurableSet (some '' ((fun a => f (some a)) ⁻¹' S)) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, h hS, rfl⟩)
  exact h1.union (meas_none.inter (MeasurableSet.const _))

theorem meas_optB {C : Type} [MeasurableSpace C] {f : C → Option A} {G : C × A → B} {b : B} (hf : Measurable f)
    (hG : Measurable G) [Nonempty A] : Measurable fun c => (f c).elim b fun a => G (c, a) := by
  have h1 : Measurable fun o : Option A => o.getD (Classical.arbitrary A) := meas_opt measurable_id
  have h2 : Measurable fun o : Option A => o.isSome := meas_opt measurable_const
  have e : (fun c => (f c).elim b fun a => G (c, a)) =
      fun c => if (f c).isSome = true then G (c, (f c).getD (Classical.arbitrary A)) else b := by
    funext c
    cases f c <;> simp
  rw [e]
  exact Measurable.ite ((h2.comp hf) (measurableSet_singleton true)) (hG.comp (measurable_id.prodMk (h1.comp hf))) measurable_const

/-- A function which is given by a countable family of cases. -/
theorem meas_first {p : ℕ → A → Prop} (hp : ∀ n, MeasurableSet {a | p n a}) {f : ℕ → A → B} (hf : ∀ n, Measurable (f n)) (b : B) :
    ∃ G : A → B, Measurable G ∧ (∀ a, (∀ n, ¬ p n a) → G a = b) ∧ ∀ a n, p n a → (∀ i, p i a → i = n) → G a = f n a := by
  let P : ℕ → A → Prop := fun n a => p n a ∨ ∀ i, ¬ p i a
  let F : ℕ → A → B := fun n a => if p n a then f n a else b
  have hP : ∀ n, MeasurableSet {a | P n a} := fun n => by
    refine (hp n).union ?_
    have : {a | ∀ i, ¬ p i a} = ⋂ i, {a | p i a}ᶜ := by ext a; simp
    show MeasurableSet {a | ∀ i, ¬ p i a}
    rw [this]; exact MeasurableSet.iInter fun i => (hp i).compl
  have hE : ∀ a, ∃ n, P n a := fun a => by
    by_cases h : ∃ n, p n a
    · exact ⟨h.choose, Or.inl h.choose_spec⟩
    · exact ⟨0, Or.inr fun i hi => h ⟨i, hi⟩⟩
  have hF : ∀ n, Measurable (F n) := fun n => Measurable.ite (hp n) (hf n) measurable_const
  refine ⟨fun a => F (Nat.find (hE a)) a, Measurable.find hF hP hE, fun a h => ?_, fun a n h hu => ?_⟩
  · exact ite_eq_right (h _)
  · have h1 : p (Nat.find (hE a)) a := (Nat.find_spec (hE a)).resolve_right fun h1 => h1 n h
    show (if p (Nat.find (hE a)) a then f (Nat.find (hE a)) a else b) = _
    rw [ite_eq_left h1, hu _ h1]

/-- The value of a path at the first integer after a time. -/
theorem meas_after : Measurable fun x : ℝ × (ℝ → B) => x.2 ((⌈x.1⌉ : ℤ) : ℝ) := by
  have h : Measurable fun x : (ℝ → B) × ℤ => x.1 (x.2 : ℝ) := measurable_from_prod_countable_left fun n => measurable_pi_apply ((n : ℤ) : ℝ)
  exact h.comp (measurable_snd.prodMk (Int.measurable_ceil.comp measurable_fst))

end Opt

section Rec

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P Q : Measure Ω}

theorem rec_ac {F : Ω → X} {G : Ω → Y} (h : Recovers P F G) (hQ : Q ≪ P) : Recovers Q F G := by
  obtain ⟨h1, a, ha, hae⟩ := h
  exact ⟨h1.mono_ac hQ, a, ha, hQ.ae_le hae⟩

theorem rec_map {F : Ω → X} (hF : AEMeasurable F P) {f : X → Y} (hf : Measurable f) : Recovers P F fun x => f (F x) :=
  ⟨hF, f, hf, ae_of_all _ fun _ => rfl⟩

theorem rec_congr {F F' : Ω → X} {G G' : Ω → Y} (h : Recovers P F G) (h1 : ∀ᵐ x ∂P, F x = F' x) (h2 : ∀ᵐ x ∂P, G x = G' x) :
    Recovers P F' G' := N32_3Fin.recovers_ae h h1 h2

theorem sigma_eq {F : Ω → X} {G : Ω → Y} (h1 : Recovers P F G) (h2 : Recovers P G F) : readSigma P F = readSigma P G := by
  obtain ⟨-, a, ha, hae⟩ := h1
  obtain ⟨-, b, hb, hbe⟩ := h2
  exact le_antisymm (N42_1Fin.readSigma_mono_of hb (hbe.mono fun _ h => h.symm))
    (N42_1Fin.readSigma_mono_of ha (hae.mono fun _ h => h.symm))

end Rec

section Visit

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ}

theorem gd_ae (B : Base k u q L R) : ∀ᵐ h ∂plaw (sd k), ctr k h ∈ N32_3Fin.Gd := by
  filter_upwards [B.geo] with h h1
  obtain ⟨_, _, _, F, _, _⟩ := h1.world
  exact ⟨F.area.1, F.area.2.1⟩

theorem aem_through (B : Base k u q L R) (z : ℂ) : AEMeasurable (fun h => (ctr k h).through z) (plaw (sd k)) := by
  refine ⟨fun h => N32_3Fin.fst z (ctr k h), (N32_3Fin.meas_fst z).comp (N32_3Fin.measurable_ctr B.flow), ?_⟩
  filter_upwards [gd_ae B] with h h1
  exact (ite_eq_left h1).symm

theorem null_act (B : Base k u q L R) (j : ℕ) : NullMeasurableSet (act k u q j) (plaw (sd k)) :=
  nullMeasurableSet_lt (aem_through B (q j)) (aem_through B u)

theorem null_le (B : Base k u q L R) (i j : ℕ) : NullMeasurableSet {h | tm k q i h ≤ tm k q j h} (plaw (sd k)) :=
  nullMeasurableSet_le (aem_through B (q i)) (aem_through B (q j))

theorem ae_act (B : Base k u q L R) (j : ℕ) {p : PlaneField → Prop} :
    (∀ᵐ h ∂lawAt k u q j, p h) ↔ ∀ᵐ h ∂plaw (sd k), h ∈ act k u q j → p h := ae_restrict_iff'₀ (null_act B j)

theorem mem_act_ae (B : Base k u q L R) (j : ℕ) : ∀ᵐ h ∂lawAt k u q j, h ∈ act k u q j := (ae_act B j).2 (ae_of_all _ fun _ h => h)

theorem law_ac (j : ℕ) : lawAt k u q j ≪ plaw (sd k) := Measure.restrict_le_self.absolutelyContinuous

end Visit

end IGBlueprint.Lib.N34_5Fin
