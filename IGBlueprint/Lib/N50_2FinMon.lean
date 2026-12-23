import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Node 50.2: monotone changes of time

`Mon f a b c d`: `f` is a monotone map of `[a,b]` onto `[c,d]`. `Mon.quot`: two such maps of `[a,b]` with the same level sets differ by a strictly
increasing change of time; `Mon.inv`: the inverse of a strictly increasing one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin

/-- A monotone map of `[a,b]` onto `[c,d]`. -/
structure Mon (f : ℝ → ℝ) (a b c d : ℝ) : Prop where
  mono : MonotoneOn f (Icc a b)
  maps : ∀ x ∈ Icc a b, f x ∈ Icc c d
  surj : ∀ y ∈ Icc c d, ∃ x ∈ Icc a b, f x = y

variable {f g : ℝ → ℝ} {a b c d c' d' : ℝ}

theorem Mon.cont (h : Mon f a b c d) : ContinuousOn f (Icc a b) := by
  let ψ : Icc a b → Icc c d := fun u => ⟨f u, h.maps u u.2⟩
  have hm : Monotone ψ := fun u v huv => h.mono u.2 v.2 huv
  have hs : Function.Surjective ψ := fun v => by
    obtain ⟨u, hu, hu'⟩ := h.surj v v.2
    exact ⟨⟨u, hu⟩, Subtype.ext hu'⟩
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp (hm.continuous_of_surjective hs))

theorem Mon.left (h : Mon f a b c d) (hab : a ≤ b) : f a = c := by
  have h1 := h.maps a ⟨le_rfl, hab⟩
  obtain ⟨u, hu, e⟩ := h.surj c ⟨le_rfl, h1.1.trans h1.2⟩
  exact le_antisymm (e ▸ h.mono ⟨le_rfl, hab⟩ hu hu.1) h1.1

theorem Mon.right (h : Mon f a b c d) (hab : a ≤ b) : f b = d := by
  have h1 := h.maps b ⟨hab, le_rfl⟩
  obtain ⟨u, hu, e⟩ := h.surj d ⟨h1.1.trans h1.2, le_rfl⟩
  exact le_antisymm h1.2 (e ▸ h.mono hu ⟨hab, le_rfl⟩ hu.2)

theorem Mon.comp (h : Mon f a b c d) (h' : Mon g c d c' d') : Mon (g ∘ f) a b c' d' :=
  ⟨fun x hx y hy hxy => h'.mono (h.maps x hx) (h.maps y hy) (h.mono hx hy hxy), fun x hx => h'.maps _ (h.maps x hx), fun y hy => by
    obtain ⟨x, hx, rfl⟩ := h'.surj y hy
    obtain ⟨z, hz, rfl⟩ := h.surj x hx
    exact ⟨z, hz, rfl⟩⟩

/-- A continuous monotone function maps onto the interval between its values. -/
theorem Mon.of_cont (hm : MonotoneOn f (Icc a b)) (hc : ContinuousOn f (Icc a b)) (hab : a ≤ b) : Mon f a b (f a) (f b) :=
  ⟨hm, fun x hx => ⟨hm ⟨le_rfl, hab⟩ hx hx.1, hm hx ⟨hab, le_rfl⟩ hx.2⟩, fun _ hy => intermediate_value_Icc hab hc hy⟩

/-- **Two maps with the same level sets.** -/
theorem Mon.quot (h : Mon f a b c d) (h' : Mon g a b c' d') (e : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = f y ↔ g x = g y) :
    ∃ κ : ℝ → ℝ, Mon κ c d c' d' ∧ StrictMonoOn κ (Icc c d) ∧ ∀ x ∈ Icc a b, κ (f x) = g x := by
  classical
  let κ : ℝ → ℝ := fun y => if hy : y ∈ Icc c d then g (h.surj y hy).choose else 0
  have hκ : ∀ x ∈ Icc a b, κ (f x) = g x := fun x hx => by
    have hy := h.maps x hx
    show (if hy : f x ∈ Icc c d then g (h.surj (f x) hy).choose else 0) = _
    rw [dif_pos hy]
    exact (e _ (h.surj _ hy).choose_spec.1 _ hx).1 (h.surj _ hy).choose_spec.2
  have hs : StrictMonoOn κ (Icc c d) := by
    intro y hy z hz hyz
    obtain ⟨x, hx, rfl⟩ := h.surj y hy
    obtain ⟨w, hw, rfl⟩ := h.surj z hz
    have hxw : x < w := by
      by_contra hn
      exact absurd (h.mono hw hx (not_lt.1 hn)) (not_le.2 hyz)
    rw [hκ x hx, hκ w hw]
    exact lt_of_le_of_ne (h'.mono hx hw hxw.le) fun h1 => hyz.ne ((e x hx w hw).2 h1)
  refine ⟨κ, ⟨hs.monotoneOn, fun y hy => ?_, fun z hz => ?_⟩, hs, hκ⟩
  · obtain ⟨x, hx, rfl⟩ := h.surj y hy
    rw [hκ x hx]; exact h'.maps x hx
  · obtain ⟨x, hx, rfl⟩ := h'.surj z hz
    exact ⟨f x, h.maps x hx, hκ x hx⟩

theorem Mon.id (a b : ℝ) : Mon (fun x => x) a b a b := ⟨fun _ _ _ _ h => h, fun _ h => h, fun y h => ⟨y, h, rfl⟩⟩

/-- **The inverse of a strictly increasing map.** -/
theorem Mon.inv (h : Mon f a b c d) (hs : StrictMonoOn f (Icc a b)) :
    ∃ κ : ℝ → ℝ, Mon κ c d a b ∧ StrictMonoOn κ (Icc c d) ∧ ∀ x ∈ Icc a b, κ (f x) = x :=
  h.quot (Mon.id a b) fun _ hx _ hy => hs.injOn.eq_iff hx hy

/-- A strictly increasing change of time of `[a,b]` from `[0,1]`. -/
theorem Mon.scale (hab : a < b) : Mon (fun u => a + (b - a) * u) 0 1 a b ∧ StrictMonoOn (fun u => a + (b - a) * u) (Icc 0 1) := by
  have h : 0 < b - a := sub_pos.2 hab
  refine ⟨⟨fun x _ y _ hxy => by gcongr, fun x hx => ⟨?_, ?_⟩, fun y hy => ⟨(y - a) / (b - a), ⟨?_, ?_⟩, ?_⟩⟩, fun x _ y _ hxy => by
    show a + (b - a) * x < a + (b - a) * y
    nlinarith [mul_lt_mul_of_pos_left hxy h]⟩
  · have := mul_nonneg h.le hx.1; linarith
  · nlinarith [hx.2]
  · exact div_nonneg (by linarith [hy.1]) h.le
  · rw [div_le_one h]; linarith [hy.2]
  · field_simp; ring

end IGBlueprint.Lib.N50_2Fin
