import IGBlueprint.Lib.N29_7FinSlit

/-!
# Piece 8d, words: gaps of the repeat times and the loop between two contacts

`TimeGap R v₀ v₁`: a bounded component `(v₀, v₁)` of the complement of a closed set `R` of times (`timeGap_iff`).
`wallLoop l x y`: the closed curve in the logarithmic plane between two contact pairs `x = (s₀, u₀)` and `y = (s₁, u₁)`.
The complement of the seed and of the whole ray is the library word `N29_7Fin.slit a = ({0} ∪ a.η(ℝ))ᶜ`; a component is `IsComp`.
Text: `paper/parts/11-geometry.tex`, subsection "Two translates in the disk problem".
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Real

namespace MoT.S08D

/-- `(v₀, v₁)` is a bounded gap of the set `R`: the ends are in `R`, and there is no point of `R` in between. -/
structure TimeGap (R : Set ℝ) (v₀ v₁ : ℝ) : Prop where
  lt : v₀ < v₁
  left : v₀ ∈ R
  right : v₁ ∈ R
  free : ∀ v ∈ Ioo v₀ v₁, v ∉ R

/-- The curve `l[s₀, s₁] ∪ (l[u₀, u₁] + 2πi)` between the pairs `x = (s₀, u₀)` and `y = (s₁, u₁)`. -/
def wallLoop (l : ℝ → ℂ) (x y : ℝ × ℝ) : Set ℂ :=
  l '' Icc x.1 y.1 ∪ (fun u => l u + 2 * π * Complex.I) '' Icc x.2 y.2

/-- For a closed set the gaps are the bounded components of the complement. -/
theorem timeGap_iff {R : Set ℝ} (hR : IsClosed R) {v₀ v₁ : ℝ} (h : v₀ < v₁) :
    TimeGap R v₀ v₁ ↔ IGBlueprint.IsComp Rᶜ (Ioo v₀ v₁) := by
  constructor
  · intro g
    obtain ⟨m, hm⟩ := exists_between h
    have hmR : m ∈ Rᶜ := g.free m hm
    refine ⟨m, hmR, Subset.antisymm (isPreconnected_Ioo.subset_connectedComponentIn hm fun v hv => g.free v hv) fun v hv => ?_⟩
    have hc := (isPreconnected_connectedComponentIn (F := Rᶜ) (x := m)).ordConnected
    have hmc := mem_connectedComponentIn hmR
    constructor
    · by_contra! h1
      exact connectedComponentIn_subset _ _ (hc.out hv hmc ⟨h1, hm.1.le⟩) g.left
    · by_contra! h1
      exact connectedComponentIn_subset _ _ (hc.out hmc hv ⟨hm.2.le, h1⟩) g.right
  · rintro ⟨m, hmR, he⟩
    have hm : m ∈ Ioo v₀ v₁ := he ▸ mem_connectedComponentIn hmR
    have hfree : ∀ v ∈ Ioo v₀ v₁, v ∉ R := fun v hv => connectedComponentIn_subset _ _ (he ▸ hv)
    have key : ∀ v, v ∉ R → v ∈ closure (Ioo v₀ v₁) → v ∈ Ioo v₀ v₁ := by
      intro v hv hvc
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 hvc _
        (hR.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn (F := Rᶜ) hv))
      rw [he] at hw2 ⊢
      rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
      exact mem_connectedComponentIn hv
    rw [closure_Ioo h.ne] at key
    exact ⟨h, by_contra fun h1 => lt_irrefl _ (key v₀ h1 ⟨le_rfl, h.le⟩).1,
      by_contra fun h1 => lt_irrefl _ (key v₁ h1 ⟨h.le, le_rfl⟩).2, hfree⟩

end MoT.S08D
