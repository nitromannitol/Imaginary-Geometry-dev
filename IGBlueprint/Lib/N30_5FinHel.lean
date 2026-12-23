import IGBlueprint.Lib.N30_5FinHelStep
import IGBlueprint.Lib.N30_5FinDefs

/-!
# Node 30.5: relative integers for held schedules (`RelHeld`)

`two_lists`: for two lists of answers there is a geometric run which is almost surely equal to the held run on the two
events, over the records which are possible for both lists. `glue`: functions of a record for each pair of lists give
one function. `relHeld`: the relative integers of a held run are read from the geometric record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinHel

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_3FinTd
  IGBlueprint.Lib.N30_4FinJoi

variable {n m k : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

/-- **The geometric run for two lists of answers.** -/
theorem two_lists [NeZero n] (hs : d.samples P r.h r.γ) (hh : r.held P) (a b : ∀ j : Fin m, Fin j → ℤ)
    {W : Set (Reports n)} (hW : MeasurableSet W)
    (hA : ∀ S, MeasurableSet S → (∀ᵐ x ∂P, (∀ j, Ans r j.2.le x = a j) → r.Z x ∉ S) → ∀ᵐ x ∂P, r.Z x ∈ W → r.Z x ∉ S)
    (hB : ∀ S, MeasurableSet S → (∀ᵐ x ∂P, (∀ j, Ans r j.2.le x = b j) → r.Z x ∉ S) → ∀ᵐ x ∂P, r.Z x ∈ W → r.Z x ∉ S) :
    ∀ (k : ℕ) (hk : k ≤ m), ∃ s : Ω → Schedule n k, (wth r s).geometric P ∧ ∀ᵐ x ∂P,
      x ∈ {x | ∀ j, Ans r j.2.le x = a j} ∪ {x | ∀ j, Ans r j.2.le x = b j} → r.Z x ∈ W → Ag r hk s x
  | 0, hk => ⟨fun _ i => i.elim0, ⟨aemeasurable_const, fun j => j.elim0⟩, ae_of_all _ fun _ _ _ i => i.elim0⟩
  | k + 1, hk => by
    obtain ⟨s, h1, h2⟩ := two_lists hs hh a b hW hA hB k (Nat.le_of_succ_le hk)
    exact step hs hh ⟨k, hk⟩ (A := {x | ∀ j, Ans r j.2.le x = a j}) (B := {x | ∀ j, Ans r j.2.le x = b j})
      (v := a ⟨k, hk⟩) (w := b ⟨k, hk⟩) (fun x hx => hx _) (fun x hx => hx _) hW hA hB h1 h2

/-- **One function from the functions for all pairs of lists.** -/
theorem glue {ι X Y : Type} [Countable ι] [Nonempty ι] [MeasurableSpace X] [MeasurableSpace Y] [Countable Y]
    [MeasurableSingletonClass Y] {Z : Ω → X} {R : Ω → Y} {S : Set Ω} {K : Ω → ι → Prop} (hK0 : ∀ x, ∃ a, K x a)
    (C : ι → Set X) (hC : ∀ a, MeasurableSet (C a)) (hK : ∀ a, ∀ᵐ x ∂P, K x a → Z x ∈ C a)
    (h : ∀ a b, ∃ F : X → Y, Measurable F ∧ ∀ᵐ x ∂P, x ∈ S → K x a ∨ K x b → Z x ∈ C a ∩ C b → F (Z x) = R x) :
    ∃ F : X → Y, Measurable F ∧ ∀ᵐ x ∂P, x ∈ S → F (Z x) = R x := by
  choose F hF hFe using h
  have he : ∀ {f g : X → Y}, Measurable f → Measurable g → MeasurableSet {z | f z = g z} := fun {f g} hf hg => by
    have : {z | f z = g z} = ⋃ y, f ⁻¹' {y} ∩ g ⁻¹' {y} := by ext z; simp [eq_comm]
    rw [this]
    exact MeasurableSet.iUnion fun y => (hf (measurableSet_singleton y)).inter (hg (measurableSet_singleton y))
  let N : ι → Set X := fun a => C a ∩ ⋂ b, (C b)ᶜ ∪ ({z | F a b z = F a a z} ∩ {z | F b a z = F a a z})
  have hN : ∀ a, MeasurableSet (N a) := fun a => (hC a).inter (MeasurableSet.iInter fun b =>
    (hC b).compl.union ((he (hF a b) (hF a a)).inter (he (hF b a) (hF a a))))
  have hNe : ∀ a b z, z ∈ N a → z ∈ C b → F a b z = F a a z ∧ F b a z = F a a z := fun a b z hz hb =>
    (mem_iInter.1 hz.2 b).resolve_left fun h => h hb
  obtain ⟨G, hG, hGe⟩ := exists_measurable_piecewise N hN (fun a => F a a) (fun a => hF a a)
    fun a b _ z hz => ((hNe a b z hz.1 hz.2.1).1.symm.trans (hNe b a z hz.2 hz.1.1).2)
  refine ⟨G, hG, ?_⟩
  filter_upwards [ae_all_iff.2 hK, ae_all_iff.2 fun a => ae_all_iff.2 (hFe a)] with x h1 h2 hx
  obtain ⟨a, ha⟩ := hK0 x
  have h3 := h2 a a hx (Or.inl ha) ⟨h1 a ha, h1 a ha⟩
  have h4 : Z x ∈ N a := by
    refine ⟨h1 a ha, mem_iInter.2 fun b => ?_⟩
    by_cases hb : Z x ∈ C b
    · exact Or.inr ⟨(h2 a b hx (Or.inl ha) ⟨h1 a ha, hb⟩).trans h3.symm,
        (h2 b a hx (Or.inr ha) ⟨hb, h1 a ha⟩).trans h3.symm⟩
    · exact Or.inl hb
  exact (hGe a h4).trans h3

section Pure

omit [MeasurableSpace Ω]

/-- The relative integers inside the components. -/
def rel (r : SurveyRun d m Ω) (x : Ω) (i j : Fin m) : Option ℤ :=
  if r.sameComponent x i j then some (r.J x i - r.J x j) else none

theorem J_diff {x : Ω} {i j : Fin m} (hi : r.active x i) (hj : r.active x j) : r.J x i - r.J x j =
    (r.s x i).index d.b.U d.z (r.γ x) - (r.s x j).index d.b.U d.z (r.γ x) := by
  unfold SurveyRun.J
  rw [ite_eq_left hi, ite_eq_left hj]; ring

/-- The marks do not matter. -/
theorem rel_congr {s : Ω → Schedule n m} {x : Ω} (h : Ag r le_rfl s x) : rel (wth r s) x = rel r x := by
  have h0 : ∀ i, (s x i).label = (r.s x i).label ∧ (s x i).atCut = (r.s x i).atCut := h
  have h1 : ∀ i, (wth r s).active x i ↔ r.active x i := fun i => not_congr (by
    show (s x i).atCut = .seed ↔ _
    rw [(h0 i).2])
  have h2 : ∀ i, (wth r s).anchor x i = r.anchor x i := fun i => congrArg d.z (h0 i).1
  have h3 : ∀ i, (wth r s).pieces x i = r.pieces x i := fun i => by
    unfold SurveyRun.pieces
    have : ((wth r s).s x i).seen d.b.U d.z ((wth r s).γ x) = (r.s x i).seen d.b.U d.z (r.γ x) := by
      show (s x i).seen d.b.U d.z (r.γ x) = _
      unfold Request.seen
      rw [(h0 i).1, (h0 i).2]
    simp only [h1 i, this]
  have h4 : ∀ i, ((wth r s).s x i).index d.b.U d.z ((wth r s).γ x) = (r.s x i).index d.b.U d.z (r.γ x) := fun i => by
    show (s x i).index d.b.U d.z (r.γ x) = _
    unfold Request.index
    rw [(h0 i).1, (h0 i).2]
  have h5 : ∀ i j, (wth r s).sameComponent x i j ↔ r.sameComponent x i j := fun i j => by
    unfold SurveyRun.sameComponent
    rw [h1, h1, h2, h2, iUnion_congr h3]
  funext i j
  unfold rel
  by_cases h6 : r.sameComponent x i j
  · have h7 := (h5 i j).2 h6
    rw [ite_eq_left h6, ite_eq_left h7, J_diff h6.1 h6.2.1, J_diff h7.1 h7.2.1, h4, h4]
  · rw [ite_eq_right h6, ite_eq_right fun h => h6 ((h5 i j).1 h)]

theorem esc_congr {s : Ω → Schedule n m} {x : Ω} (h : Ag r le_rfl s x) (hx : x ∈ N30_5Fin.esc r) :
    x ∈ N30_5Fin.esc (wth r s) := by
  have h0 : ∀ i, (s x i).label = (r.s x i).label ∧ (s x i).atCut = (r.s x i).atCut := h
  refine hx.imp id fun h1 j hj => ?_
  show Ray.escapes d.b.U (d.z (s x j).label) (r.γ x (s x j).label)
  rw [(h0 j).1]
  exact h1 j ((h0 j).2.symm.trans hj)

end Pure

/-- **Relative integers for held schedules.** -/
theorem relHeld (d : Survey n) : N30_5Fin.RelHeld d := by
  intro hgeo m Ω _ P r hs hh
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ i => i.elim0, measurable_const, ae_of_all _ fun _ _ => funext fun i => i.elim0⟩
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨x₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : NeZero n := ⟨fun h => (h ▸ (r.s x₀ ⟨0, hm⟩).label).elim0⟩
  have hZ : AEMeasurable r.Z P := (N30_2FinJ.recovers_marks hs hh.1).1
  have hsing : MeasurableSingletonClass (Option ℤ) := ⟨fun o => by
    rcases o with _ | c
    · exact N2_3.measurableSet_none_opt
    · exact MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨{c}, measurableSet_singleton c, image_singleton.symm⟩)⟩
  choose C hC hC1 hC2 using fun a : ∀ j : Fin m, Fin j → ℤ => exists_hull hZ {x | ∀ j, Ans r j.2.le x = a j}
  let K : Ω → (∀ j : Fin m, Fin j → ℤ) → Prop := fun x a => ∀ j : Fin m, Ans r j.2.le x = a j
  have hK0 : ∀ x, ∃ a, K x a := fun x => ⟨fun j => Ans r j.2.le x, fun _ => rfl⟩
  refine glue (P := P) (Z := r.Z) (R := rel r) (S := N30_5Fin.esc r) (K := K) hK0 C hC hC1 fun a b => ?_
  · obtain ⟨s, h1, h2⟩ := two_lists hs hh a b ((hC a).inter (hC b))
      (fun S hS h => (hC2 a S hS h).mono fun x hx hw => hx hw.1)
      (fun S hS h => (hC2 b S hS h).mono fun x hx hw => hx hw.2) m le_rfl
    obtain ⟨F, hF, hFe⟩ := hgeo m P (wth r s) hs h1
    refine ⟨F, hF, ?_⟩
    filter_upwards [h2, hFe] with x h3 h4 hx hK hw
    have h5 := h3 hK hw
    have h6 : (wth r s).Z x = r.Z x := by
      rw [h5.rec]
      exact List.take_of_length_le (length_Z x).le
    have h7 : F ((wth r s).Z x) = rel (wth r s) x := h4 (esc_congr h5 hx)
    rw [← h6, h7, rel_congr h5]

end IGBlueprint.Lib.N30_5FinHel
