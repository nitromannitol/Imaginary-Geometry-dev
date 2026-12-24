import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Node 11.4: from an analytic good set to a Borel one

`exists_hull`: a Borel function `g` which differs by at most `ε j` at the pairs of an analytic set `A` which are related by the
analytic relation `r j`, differs by at most `3 ε j` at the related pairs of a BOREL set `T ⊇ A`, for all `j` at once. So the good set
of the middle may be given as an analytic set: one which is described by "there is a path, a time, ... with". -/

set_option autoImplicit false
open MeasureTheory Set

namespace IGBlueprint.Lib.N11_4Rdd2

variable {Z : Type} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Analytic sets without related pairs have Borel hulls without related pairs. -/
theorem hulls {X Y : Set Z} (hX : AnalyticSet X) (hY : AnalyticSet Y) {r : Set (Z × Z)} (hr : AnalyticSet r)
    (h : ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∉ r) :
    ∃ X' Y' : Set Z, MeasurableSet X' ∧ MeasurableSet Y' ∧ X ⊆ X' ∧ Y ⊆ Y' ∧ ∀ x ∈ X', ∀ y ∈ Y', (x, y) ∉ r := by
  have a1 : AnalyticSet (Prod.snd '' (r ∩ Prod.fst ⁻¹' X)) := by
    refine AnalyticSet.image_of_continuous ?_ continuous_snd
    rw [inter_eq_iInter]
    exact AnalyticSet.iInter fun b => by cases b; exacts [hX.preimage continuous_fst, hr]
  obtain ⟨U, hU, dU, mU⟩ := a1.measurablySeparable hY (by
    rw [disjoint_left]
    rintro _ ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩ h3
    exact h x h2 y h3 h1)
  have a2 : AnalyticSet (Prod.fst '' (r ∩ Prod.snd ⁻¹' Uᶜ)) := by
    refine AnalyticSet.image_of_continuous ?_ continuous_fst
    rw [inter_eq_iInter]
    exact AnalyticSet.iInter fun b => by cases b; exacts [mU.compl.analyticSet.preimage continuous_snd, hr]
  obtain ⟨V, hV, dV, mV⟩ := a2.measurablySeparable hX (by
    rw [disjoint_left]
    rintro _ ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩ h3
    exact h2 (hU ⟨(x, y), ⟨h1, h3⟩, rfl⟩))
  refine ⟨Vᶜ, Uᶜ, mV.compl, mU.compl, fun x hx hxV => disjoint_left.1 dV hx hxV,
    fun y hy hyU => disjoint_left.1 dU hy hyU, fun x hx y hy hxy => hx (hV ⟨(x, y), ⟨hxy, hy⟩, rfl⟩)⟩

/-- One relation and one tolerance. -/
theorem exists_hull_one {A : Set Z} (hA : AnalyticSet A) {g : Z → ℝ} (hg : Measurable g) {r : Set (Z × Z)}
    (hr : AnalyticSet r) {ε : ℝ} (hε : 0 < ε) (h : ∀ x ∈ A, ∀ y ∈ A, (x, y) ∈ r → |g x - g y| ≤ ε) :
    ∃ T : Set Z, MeasurableSet T ∧ A ⊆ T ∧ ∀ x ∈ T, ∀ y ∈ T, (x, y) ∈ r → |g x - g y| ≤ 3 * ε := by
  -- the pairs of levels `n ε` and `(n + 2) ε` are separated, in both orders
  have cut : ∀ (n : ℤ) (s : Set (Z × Z)), AnalyticSet s → (∀ x ∈ A, ∀ y ∈ A, (x, y) ∈ s → |g x - g y| ≤ ε) →
      ∃ X Y : Set Z, MeasurableSet X ∧ MeasurableSet Y ∧ (∀ x ∈ A, g x ≤ n * ε → x ∈ X) ∧
        (∀ y ∈ A, (n + 1) * ε < g y → y ∈ Y) ∧ ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∉ s := by
    intro n s hs hcl
    have m1 : MeasurableSet {x | g x ≤ n * ε} := measurableSet_le hg measurable_const
    have m2 : MeasurableSet {x | (n + 1) * ε < g x} := measurableSet_lt measurable_const hg
    have int : ∀ B : Set Z, MeasurableSet B → AnalyticSet (A ∩ B) := fun B hB => by
      rw [inter_eq_iInter]
      exact AnalyticSet.iInter fun b => by cases b; exacts [hB.analyticSet, hA]
    obtain ⟨X, Y, a, b, c, d, e⟩ := hulls (int _ m1) (int _ m2) hs (by
      rintro x ⟨hx, h1⟩ y ⟨hy, h2⟩ hxy
      have h3 := (abs_le.1 (hcl x hx y hy hxy)).1
      have h1' : g x ≤ n * ε := h1
      have h2' : (n + 1) * ε < g y := h2
      linarith)
    exact ⟨X, Y, a, b, fun x hx h1 => c ⟨hx, h1⟩, fun y hy h2 => d ⟨hy, h2⟩, e⟩
  have hr' : AnalyticSet (Prod.swap ⁻¹' r) := hr.preimage continuous_swap
  choose X Y mX mY hX hY hXY using fun n => cut n r hr h
  choose X' Y' mX' mY' hX' hY' hXY' using fun n => cut n (Prod.swap ⁻¹' r) hr' fun x hx y hy hxy => by
    rw [abs_sub_comm]; exact h y hy x hx hxy
  set T : Set Z := ⋂ n : ℤ, (({x | g x ≤ n * ε}ᶜ ∪ (X n ∩ X' n)) ∩ ({x | (n + 1) * ε < g x}ᶜ ∪ (Y n ∩ Y' n))) with hT
  have key : ∀ s : Set (Z × Z), (∀ n : ℤ, ∀ x ∈ T, ∀ y ∈ T, g x ≤ n * ε → (n + 1) * ε < g y → (x, y) ∉ s) →
      ∀ x ∈ T, ∀ y ∈ T, (x, y) ∈ s → g y ≤ g x + 3 * ε := by
    intro s hs x hx y hy hxy
    by_contra hn
    push Not at hn
    have c1 : g x ≤ ⌈g x / ε⌉ * ε := (div_le_iff₀ hε).1 (Int.le_ceil _)
    have c2 : (⌈g x / ε⌉ : ℝ) < g x / ε + 1 := Int.ceil_lt_add_one _
    have c3 : (⌈g x / ε⌉ : ℝ) * ε < g x + ε := by
      have := mul_lt_mul_of_pos_right c2 hε
      rwa [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at this
    exact hs ⌈g x / ε⌉ x hx y hy c1 (by linarith) hxy
  have low : ∀ x ∈ T, ∀ n : ℤ, g x ≤ n * ε → x ∈ X n ∧ x ∈ X' n := fun x hx n hn => by
    rcases (mem_iInter.1 hx n).1 with h1 | h1
    · exact absurd hn h1
    · exact h1
  have up : ∀ x ∈ T, ∀ n : ℤ, (n + 1) * ε < g x → x ∈ Y n ∧ x ∈ Y' n := fun x hx n hn => by
    rcases (mem_iInter.1 hx n).2 with h1 | h1
    · exact absurd hn h1
    · exact h1
  refine ⟨T, MeasurableSet.iInter fun n => ?_, fun x hx => mem_iInter.2 fun n => ⟨?_, ?_⟩, fun x hx y hy hxy => ?_⟩
  · exact ((measurableSet_le hg measurable_const).compl.union ((mX n).inter (mX' n))).inter
      ((measurableSet_lt measurable_const hg).compl.union ((mY n).inter (mY' n)))
  · by_cases h1 : g x ≤ n * ε
    exacts [Or.inr ⟨hX n x hx h1, hX' n x hx h1⟩, Or.inl h1]
  · by_cases h1 : (n + 1) * ε < g x
    exacts [Or.inr ⟨hY n x hx h1, hY' n x hx h1⟩, Or.inl h1]
  · have k1 := key r (fun n x hx y hy h1 h2 => hXY n x (low x hx n h1).1 y (up y hy n h2).1) x hx y hy hxy
    have k2 := key (Prod.swap ⁻¹' r) (fun n x hx y hy h1 h2 => hXY' n x (low x hx n h1).2 y (up y hy n h2).2)
      y hy x hx hxy
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **From an analytic good set to a Borel one**, for countably many relations and tolerances at once. -/
theorem exists_hull {A : Set Z} (hA : AnalyticSet A) {g : Z → ℝ} (hg : Measurable g) {r : ℕ → Set (Z × Z)}
    (hr : ∀ j, AnalyticSet (r j)) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    (h : ∀ j, ∀ x ∈ A, ∀ y ∈ A, (x, y) ∈ r j → |g x - g y| ≤ ε j) :
    ∃ T : Set Z, MeasurableSet T ∧ A ⊆ T ∧ ∀ j, ∀ x ∈ T, ∀ y ∈ T, (x, y) ∈ r j → |g x - g y| ≤ 3 * ε j := by
  choose T m1 m2 m3 using fun j => exists_hull_one hA hg (hr j) (hε j) (h j)
  exact ⟨⋂ j, T j, MeasurableSet.iInter m1, subset_iInter m2,
    fun j x hx y hy => m3 j x (mem_iInter.1 hx j) y (mem_iInter.1 hy j)⟩

end IGBlueprint.Lib.N11_4Rdd2
