import IGBlueprint.Lib.N10_2
import IGBlueprint.Lib.WeakReflect

/-!
# Node 10.2: the extension step

`exists_ext` proves `N10_2.Ext 808` from `WeakReflect.main` (reflection across the bank,
mollification, vertical Poincaré inequality).
-/

noncomputable section

open MeasureTheory Set
open scoped Real

namespace IGBlueprint.Lib.N10_2Ext

open IGBlueprint

theorem bank_of (s : Side) : bankCoord s = 0 ∨ bankCoord s = π := by
  cases s <;> simp [bankCoord, Side.select]

theorem bank_opp (s : Side) : bankCoord s.opp = π - bankCoord s := by
  cases s <;> simp [bankCoord, Side.select, Side.opp]

theorem exists_ext : ∃ C₀ : ℝ, 0 < C₀ ∧ N10_2.Ext C₀ := by
  refine ⟨808, by norm_num, fun R hR => ?_⟩
  obtain ⟨-, hA, -, hf, h1, hopp, -, ⟨B, hB⟩, -, -, hE⟩ := hR
  have hopp' : ∀ z ∈ Sclosed, z.im = π - bankCoord R.atBank → R.f z = 0 := fun z hz hzi =>
    hopp z hz (by rw [hzi, bank_opp])
  obtain ⟨v, E', h1', h2', h3', h4', h5'⟩ :=
    WeakReflect.main (bank_of R.atBank) hf hopp' hB hE
  exact ⟨v, E', h1', h2', h3', fun z hz => h4' z (hA hz) (h1 z hz), h5'⟩

end IGBlueprint.Lib.N10_2Ext
