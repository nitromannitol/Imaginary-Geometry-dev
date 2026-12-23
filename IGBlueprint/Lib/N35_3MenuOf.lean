import IGBlueprint.Lib.N35_3MenuDefs
import IGBlueprint.Lib.N35_3Max
import IGBlueprint.Lib.N35_3SplitAt

/-!
# Node 35.3: a list of tests from the advance property

* `exists_last`: two curves with the advance property have a common prefix that separates the
  targets, and it is longer than every common prefix that does not.
* `menu_of_advance`: if almost surely two random curves have the advance property and separate the
  targets at their ends, then one list of tests serves both of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N35_3

/-- The targets can be reached together after the whole curve. -/
def Together (U : Region) (v u : Sph) (p : Curve) := availableTogether U v u p 1

theorem together_prefix (U : Region) (v u : Sph) (a : Curve) (t : ℝ) (ht : t ∈ unitInterval) :
    Together U v u (a.part 0 t) ↔ availableTogether U v u a t := by
  refine available_congr U v u (a.part 0 t) a ?_
  rw [N1_1.part_part a ht unitInterval.one_mem, mul_one]

def IsPrefix (p a : Curve) := ∃ t ∈ unitInterval, a.part 0 t = p

theorem exists_last {U : Region} {v u : Sph} {a b : Curve} (h : Advance35 U v u a b) :
    ∃ q, IsPrefix q a ∧ IsPrefix q b ∧ ¬ Together U v u q := by
  obtain ⟨t, ht, s, hs, he, hn⟩ := max35 U v u a b h
  exact ⟨a.part 0 t, ⟨t, ht, rfl⟩, ⟨s, hs, he.symm⟩,
    fun hc => hn ((together_prefix U v u a t ht).1 hc)⟩

/-- A common prefix at whose end the targets are separated. -/
def lastCommon (U : Region) (v u : Sph) (a b : Curve) : Curve :=
  Classical.epsilon fun q => IsPrefix q a ∧ IsPrefix q b ∧ ¬ Together U v u q

/-- The next exit: the last common prefix on a common prefix, and the whole curve otherwise. -/
def nextExit (U : Region) (v u : Sph) (a b p : Curve) : Curve :=
  if IsPrefix p a ∧ IsPrefix p b then lastCommon U v u a b else if IsPrefix p a then a else b

theorem later_of_separated {U : Region} {v u : Sph} {a q : Curve} {t : ℝ} (ht : t ∈ unitInterval)
    (hav : availableTogether U v u a t) (hq : IsPrefix q a) (hn : ¬ Together U v u q) :
    ∃ r ∈ Icc t 1, a.part 0 r = q ∧ ¬ Together U v u (a.part 0 r) := by
  obtain ⟨r, hr, rfl⟩ := hq
  refine ⟨r, ⟨?_, hr.2⟩, rfl, hn⟩
  by_contra hc
  exact hn ((together_prefix U v u a r hr).2
    (available_mono U v u a hr.1 (not_le.1 hc).le ht.2 hav))

theorem isPrefix_self (a : Curve) : IsPrefix a a :=
  ⟨1, unitInterval.one_mem, N1_1.part_zero_one a⟩

theorem menu_of_advance (P : Measure HField) (U : Region) (v u : Sph) (a b : HField → Curve)
    (h : ∀ᵐ x ∂P, Advance35 U v u (a x) (b x) ∧
      ¬ availableTogether U v u (a x) 1 ∧ ¬ availableTogether U v u (b x) 1) :
    ∃ M : Menu35, ∀ᵐ x ∂P, (a x).start = (b x).start ∧ Predict35 M x (a x) ∧
      Predict35 M x (b x) ∧ Covers35 M U v u (a x) (b x) := by
  refine ⟨⟨fun _ p => Together U v u p, fun _ _ q => Together U v u q,
    fun _ p x => nextExit U v u (a x) (b x) p⟩, ?_⟩
  filter_upwards [h] with x hx
  obtain ⟨hadv, ha, hb⟩ := hx
  have hl : IsPrefix (lastCommon U v u (a x) (b x)) (a x) ∧
      IsPrefix (lastCommon U v u (a x) (b x)) (b x) ∧
      ¬ Together U v u (lastCommon U v u (a x) (b x)) :=
    Classical.epsilon_spec (exists_last hadv)
  refine ⟨hadv.1, ?_, ?_, ?_⟩
  · intro i t ht hacc
    have hav := (together_prefix U v u (a x) t ht).1 hacc
    have hpa : IsPrefix ((a x).part 0 t) (a x) := ⟨t, ht, rfl⟩
    show ∃ r ∈ Icc t 1, (a x).part 0 r = nextExit U v u (a x) (b x) ((a x).part 0 t) ∧
      ¬ Together U v u ((a x).part 0 r)
    by_cases hp : IsPrefix ((a x).part 0 t) (b x)
    · have e : nextExit U v u (a x) (b x) ((a x).part 0 t) = lastCommon U v u (a x) (b x) :=
        ite_cond_eq_true _ _ (eq_true ⟨hpa, hp⟩)
      rw [e]
      exact later_of_separated ht hav hl.1 hl.2.2
    · have e : nextExit U v u (a x) (b x) ((a x).part 0 t) = a x := by
        unfold nextExit
        rw [ite_cond_eq_false _ _ (eq_false fun hc => hp hc.2), ite_cond_eq_true _ _ (eq_true hpa)]
      rw [e]
      exact later_of_separated ht hav (isPrefix_self _) ha
  · intro i t ht hacc
    have hav := (together_prefix U v u (b x) t ht).1 hacc
    have hpb : IsPrefix ((b x).part 0 t) (b x) := ⟨t, ht, rfl⟩
    show ∃ r ∈ Icc t 1, (b x).part 0 r = nextExit U v u (a x) (b x) ((b x).part 0 t) ∧
      ¬ Together U v u ((b x).part 0 r)
    by_cases hp : IsPrefix ((b x).part 0 t) (a x)
    · have e : nextExit U v u (a x) (b x) ((b x).part 0 t) = lastCommon U v u (a x) (b x) :=
        ite_cond_eq_true _ _ (eq_true ⟨hp, hpb⟩)
      rw [e]
      exact later_of_separated ht hav hl.2.1 hl.2.2
    · have e : nextExit U v u (a x) (b x) ((b x).part 0 t) = b x := by
        unfold nextExit
        rw [ite_cond_eq_false _ _ (eq_false fun hc => hp hc.1), ite_cond_eq_false _ _ (eq_false hp)]
      rw [e]
      exact later_of_separated ht hav (isPrefix_self _) hb
  · intro t ht s hs he hav
    have hav' := (available_congr U v u (a x) (b x) he).1 hav
    have h1 := (together_prefix U v u (a x) t ht).2 hav
    have h2 := (together_prefix U v u (b x) s hs).2 hav'
    refine ⟨0, t, s, ht, hs, he, h1, ?_, ?_⟩
    · intro t' ht'
      rw [show t' = t from le_antisymm ht'.2 ht'.1]
      exact h1
    · intro s' hs'
      rw [show s' = s from le_antisymm hs'.2 hs'.1]
      exact h2

end IGBlueprint.Lib.N35_3
