import IGBlueprint.Lib.StrongMarkovLive
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.AeFactor

/-!
# Node 78.1, `TipStep`: a Borel family of prefix stops

`D` is a Borel set of pairs of a parameter `u` and a curve which is not constant; for one `u` no curve of `D` is a proper prefix of another one.
Then "a prefix of `c` is in `D u`" is a valid prefix stop, `stop D`, measurable in `u` and `c` together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mxt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov

variable {U : Type} [MeasurableSpace U]

/-- The curves with a prefix in `D`. -/
def Hit (D : Set (U × Curve)) : Set (U × Curve) := {z | ∃ t ∈ unitInterval, (z.1, z.2.part 0 t) ∈ D}

structure Code (D : Set (U × Curve)) : Prop where
  meas : MeasurableSet D
  pos : ∀ z ∈ D, 0 < N1_1.Lc z.2
  anti : ∀ u y y', (u, y) ∈ D → (u, y') ∈ D → y.Prefix y' → y = y'

/-- The time of the prefix, `1` if there is none. -/
def tim (D : Set (U × Curve)) (z : U × Curve) : ℝ := if h : ∃ t ∈ unitInterval, (z.1, z.2.part 0 t) ∈ D then h.choose else 1

def stop (D : Set (U × Curve)) (u : U) : PrefixStop := ⟨{c | (u, c) ∈ Hit D}, fun c => c.part 0 (tim D (u, c))⟩

variable {D : Set (U × Curve)} (h : Code D)
include h

omit h [MeasurableSpace U] in
theorem tim_mem (z : U × Curve) : tim D z ∈ unitInterval := by
  unfold tim
  split_ifs with h
  · exact h.choose_spec.1
  · exact ⟨zero_le_one, le_rfl⟩

theorem Lc_pos {u : U} {c : Curve} {t : ℝ} (ht : t ∈ unitInterval) (hD : (u, c.part 0 t) ∈ D) : 0 < N1_1.Lc c := by
  have h1 := h.pos _ hD
  rw [N1_1.Lc_part c ht] at h1
  exact pos_of_mul_pos_right h1 ht.1

theorem uniq {u : U} {c : Curve} {s t : ℝ} (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) (h1 : (u, c.part 0 s) ∈ D) (h2 : (u, c.part 0 t) ∈ D) :
    s = t := by
  have e : c.part 0 s = c.part 0 t := by
    rcases le_total s t with k | k
    · exact h.anti u _ _ h1 h2 (prefix_part hs ht k)
    · exact (h.anti u _ _ h2 h1 (prefix_part ht hs k)).symm
  have e2 := congrArg N1_1.Lc e
  rw [N1_1.Lc_part c hs, N1_1.Lc_part c ht] at e2
  exact mul_right_cancel₀ (Lc_pos h hs h1).ne' e2

theorem tim_eq {u : U} {c : Curve} {t : ℝ} (ht : t ∈ unitInterval) (hD : (u, c.part 0 t) ∈ D) : tim D (u, c) = t := by
  have h1 : ∃ t ∈ unitInterval, ((u, c).1, (u, c).2.part 0 t) ∈ D := ⟨t, ht, hD⟩
  unfold tim
  rw [dite_eq_left h1]
  exact uniq h h1.choose_spec.1 ht h1.choose_spec.2 hD

theorem tim_hit {z : U × Curve} (hz : z ∈ Hit D) : (z.1, z.2.part 0 (tim D z)) ∈ D := by
  obtain ⟨t, ht, hD⟩ := hz
  rw [show tim D z = t from tim_eq h ht hD]
  exact hD

theorem meas_both [StandardBorelSpace U] : MeasurableSet (Hit D) ∧ Measurable (tim D) := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  set W : Set ((U × Curve) × ℝ) := {x | x.2 ∈ unitInterval ∧ (x.1.1, x.1.2.part 0 x.2) ∈ D} with hW
  have mW : MeasurableSet W := by
    refine (measurable_snd measurableSet_Icc).inter ?_
    have h1 : Measurable fun x : (U × Curve) × ℝ => (x.1.2, (0 : ℝ), x.2) := by fun_prop
    have h2 : Measurable fun x : (U × Curve) × ℝ => (x.1.1, x.1.2.part 0 x.2) :=
      (measurable_fst.comp measurable_fst).prodMk (CurveMeas.measurable_part.comp h1)
    exact h2 h.meas
  have iW : InjOn (Prod.fst : (U × Curve) × ℝ → U × Curve) W := by
    rintro ⟨⟨u, c⟩, s⟩ hs ⟨⟨u', c'⟩, t⟩ ht e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Prod.ext rfl (uniq h hs.1 ht.1 hs.2 ht.2)
  have mI : ∀ B : Set ℝ, MeasurableSet B → MeasurableSet (Prod.fst '' (W ∩ Prod.snd ⁻¹' B) : Set (U × Curve)) := fun B hB =>
    (mW.inter (measurable_snd hB)).image_of_measurable_injOn measurable_fst (iW.mono inter_subset_left)
  have eH : Hit D = Prod.fst '' (W ∩ Prod.snd ⁻¹' univ) := by
    ext z
    constructor
    · rintro ⟨t, ht, hD⟩; exact ⟨(z, t), ⟨⟨ht, hD⟩, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨z', t⟩, ⟨⟨ht, hD⟩, -⟩, rfl⟩; exact ⟨t, ht, hD⟩
  have mH : MeasurableSet (Hit D) := by rw [eH]; exact mI _ MeasurableSet.univ
  refine ⟨mH, fun B hB => ?_⟩
  have e : tim D ⁻¹' B = Prod.fst '' (W ∩ Prod.snd ⁻¹' B) ∪ ((Hit D)ᶜ ∩ {_z | (1 : ℝ) ∈ B}) := by
    ext z
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases hz : z ∈ Hit D
    · simp only [hz, not_true_eq_false, false_and, or_false]
      constructor
      · intro hB'; exact ⟨(z, tim D z), ⟨⟨tim_mem z, tim_hit h hz⟩, hB'⟩, rfl⟩
      · rintro ⟨⟨z', t⟩, ⟨⟨ht, hD⟩, hB'⟩, rfl⟩
        rw [show tim D z' = t from tim_eq h ht hD]; exact hB'
    · have e1 : tim D z = 1 := dite_eq_right hz
      simp only [hz, not_false_eq_true, true_and, e1]
      refine ⟨Or.inr, fun k => k.elim ?_ id⟩
      rintro ⟨⟨z', t⟩, ⟨⟨ht, hD⟩, -⟩, rfl⟩
      exact (hz ⟨t, ht, hD⟩).elim
  rw [e]
  exact (mI B hB).union (mH.compl.inter (MeasurableSet.const _))

theorem meas_cut [StandardBorelSpace U] : Measurable fun z : U × Curve => (stop D z.1).cut z.2 := by
  have h1 : Measurable fun z : U × Curve => (z.2, (0 : ℝ), tim D z) := measurable_snd.prodMk (measurable_const.prodMk (meas_both h).2)
  exact CurveMeas.measurable_part.comp h1

omit [MeasurableSpace U] h in
theorem cut_eq (u : U) (c : Curve) : (stop D u).cut c = c.part 0 (tim D (u, c)) := rfl
omit [MeasurableSpace U] h in
theorem hits_eq (u : U) : (stop D u).hits = Prod.mk u ⁻¹' Hit D := rfl

theorem stop_valid [StandardBorelSpace U] (u : U) : (stop D u).Valid := by
  have m1 : Measurable fun c : Curve => (u, c) := measurable_prodMk_left
  have m2 : MeasurableSet (stop D u).hits := by rw [hits_eq]; exact m1 (meas_both h).1
  have m3 : Measurable (stop D u).cut := by
    have e : (stop D u).cut = (fun z : U × Curve => (stop D z.1).cut z.2) ∘ fun c : Curve => (u, c) := rfl
    rw [e]; exact (meas_cut h).comp m1
  refine ⟨m2, m3, fun c hc => ⟨⟨_, tim_mem _, rfl⟩, ?_⟩⟩
  rintro d ⟨t, ht, e⟩
  have h0 : (u, (stop D u).cut c) ∈ D := by rw [cut_eq]; exact tim_hit h (z := (u, c)) hc
  have h1 : (u, d.part 0 t) ∈ D := by rw [e]; exact h0
  refine ⟨⟨t, ht, h1⟩, ?_⟩
  rw [cut_eq u d, tim_eq h ht h1, e]

theorem stop_c0 (u : U) : c0 ∉ (stop D u).hits := by
  rintro ⟨t, ht, hD⟩
  have h1 := Lc_pos h ht hD
  have h2 := N1_1.Lc_part c0 (s := 0) ⟨le_rfl, zero_le_one⟩
  rw [part_c0 ⟨le_rfl, zero_le_one⟩, zero_mul] at h2
  exact h1.ne' h2

/-- The tail of a curve with a hit. -/
theorem stop_tail {u : U} {c : Curve} (hc : (u, c) ∈ Hit D) : (stop D u).tail c = c.part (tim D (u, c)) 1 :=
  after_part (Lc_pos h (tim_mem (u, c)) (tim_hit h hc)) (tim_mem _)

end IGBlueprint.Lib.N78_Mxt
