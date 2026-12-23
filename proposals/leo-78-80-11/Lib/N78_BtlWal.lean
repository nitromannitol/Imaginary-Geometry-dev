import IGBlueprint.Lib.N78_BtlDsk
import IGBlueprint.Lib.N29_5FinBank

/-!
# Node 78.1, `TailReads`: the time on a wall of a cell

`wall_times`: a path which runs injectively along the boundary curve of a cell stays on both sides of an angle on one open wall, and the time
on this wall is continuous and injective.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N78_Btl

open IGBlueprint N29_1 N29_2 N29_5Fin

/-- On `S` the path `P` runs on the line `k`, with a continuous injective time inside the unit interval. -/
def Runs (k : ℝ → ℂ) (P : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∃ σ : ℝ → ℝ, ContinuousOn σ S ∧ InjOn σ S ∧ ∀ s ∈ S, σ s ∈ Ioo (0 : ℝ) 1 ∧ lineArc k (σ s) = P s

theorem runs_of {k P : ℝ → ℂ} (hk : ProperLine k) {S : Set ℝ} (hP : ContinuousOn P S) (hi : InjOn P S)
    (h : ∀ s ∈ S, P s ∈ lineArc k '' Ioo 0 1) : Runs k P S := by
  have hc := lineArc_continuousOn hk
  have hj := lineArc_injOn hk
  have key : ∀ s ∈ S, invFunOn (lineArc k) (Icc 0 1) (P s) ∈ Ioo (0 : ℝ) 1 ∧
      lineArc k (invFunOn (lineArc k) (Icc 0 1) (P s)) = P s := fun s hs => by
    obtain ⟨t, ht, he⟩ := h s hs
    have h1 : invFunOn (lineArc k) (Icc 0 1) (P s) = t := by
      rw [← he]; exact hj.leftInvOn_invFunOn (Ioo_subset_Icc_self ht)
    rw [h1]; exact ⟨ht, he⟩
  refine ⟨fun s => invFunOn (lineArc k) (Icc 0 1) (P s), ?_, fun s hs t ht he => ?_, key⟩
  · exact (continuousOn_invFunOn isCompact_Icc hc hj).comp hP fun s hs => image_mono Ioo_subset_Icc_self (h s hs)
  · refine hi hs ht ?_
    rw [← (key s hs).2, ← (key t ht).2]; exact congrArg _ he

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

/-- A connected piece away from the two ends is on one wall. -/
theorem one_wall (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g) {P : ℝ → ℂ} {S : Set ℝ} (hS : IsPreconnected S)
    (hP : ContinuousOn P S) (hi : InjOn P S) (hJ : ∀ s ∈ S, P s ∈ loop f g s₀ s₁ t₀ t₁ ∧ P s ≠ lineArc f s₀ ∧ P s ≠ lineArc f s₁) :
    Runs f P S ∨ Runs g P S := by
  have c1 : IsClosed (lineArc f '' Icc s₀ s₁) := (isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn hf).mono h.sIcc)).isClosed
  have c2 : IsClosed (lineArc g '' Icc t₀ t₁) := (isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn hg).mono h.tIcc)).isClosed
  have h1 := (isPreconnected_closed_iff.1 (hS.image P hP)) _ _ c1 c2 (by rintro _ ⟨s, hs, rfl⟩; exact (hJ s hs).1)
  have hor : (∀ s ∈ S, P s ∈ lineArc f '' Icc s₀ s₁) ∨ ∀ s ∈ S, P s ∈ lineArc g '' Icc t₀ t₁ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    obtain ⟨_, ⟨c, hc, rfl⟩, h2, h3⟩ := h1 ⟨P b, mem_image_of_mem _ hb, (hJ b hb).1.resolve_right hb'⟩
      ⟨P a, mem_image_of_mem _ ha, (hJ a ha).1.resolve_left ha'⟩
    exact (h.walls_inter hf hg h2 h3).elim (hJ c hc).2.1 (hJ c hc).2.2
  rcases hor with h2 | h2
  · refine Or.inl (runs_of hf hP hi fun s hs => ?_)
    exact image_mono (Ioo_subset_Ioo h.s0 h.s1) (Cell.mem_open (h2 s hs) (hJ s hs).2.1 (hJ s hs).2.2)
  · refine Or.inr (runs_of hg hP hi fun s hs => ?_)
    exact image_mono (Ioo_subset_Ioo h.t0 h.t1) (Cell.mem_open (h2 s hs) (h.opening ▸ (hJ s hs).2.1) (h.closing ▸ (hJ s hs).2.2))

/-- **The two sides of an angle.** -/
theorem wall_times (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g) {P : ℝ → ℂ} {x r : ℝ} (hr : 0 < r)
    (hP : ContinuousOn P (Ioo (x - r) (x + r))) (hi : InjOn P (Ioo (x - r) (x + r)))
    (hJ : ∀ s ∈ Ioo (x - r) (x + r), P s ∈ loop f g s₀ s₁ t₀ t₁) :
    ∃ ε > 0, ε ≤ r ∧ (Runs f P (Ioo (x - ε) x) ∨ Runs g P (Ioo (x - ε) x)) ∧ (Runs f P (Ioo x (x + ε)) ∨ Runs g P (Ioo x (x + ε))) ∧
      (P x ≠ lineArc f s₀ → P x ≠ lineArc f s₁ → Runs f P (Ioo (x - ε) (x + ε)) ∨ Runs g P (Ioo (x - ε) (x + ε))) := by
  -- the ends are met by no other angle near `x`
  have hend : ∀ w : ℂ, ∃ ε > 0, ε ≤ r ∧ ∀ s ∈ Ioo (x - ε) (x + ε), s ≠ x → P s ≠ w := by
    intro w
    by_cases hw : ∃ a ∈ Ioo (x - r) (x + r), P a = w ∧ a ≠ x
    · obtain ⟨a, ha, rfl, hax⟩ := hw
      have h0 : 0 < |a - x| := abs_pos.2 (sub_ne_zero.2 hax)
      have h1 : |a - x| < r := abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
      refine ⟨|a - x|, h0, h1.le, fun s hs _ he => ?_⟩
      have h2 := hi ⟨by linarith [hs.1], by linarith [hs.2]⟩ ha he
      have h3 : |s - x| < |a - x| := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [h2] at h3; exact lt_irrefl _ h3
    · push Not at hw
      exact ⟨r, hr, le_rfl, fun s hs hsx he => hsx (hw s hs he)⟩
  obtain ⟨a, ha, har, ha'⟩ := hend (lineArc f s₀)
  obtain ⟨b, hb, hbr, hb'⟩ := hend (lineArc f s₁)
  have l1 := min_le_left a b
  have l2 := min_le_right a b
  have hsub : Ioo (x - min a b) (x + min a b) ⊆ Ioo (x - r) (x + r) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hne : ∀ s ∈ Ioo (x - min a b) (x + min a b), s ≠ x → P s ≠ lineArc f s₀ ∧ P s ≠ lineArc f s₁ := fun s hs hsx =>
    ⟨ha' s ⟨by linarith [hs.1], by linarith [hs.2]⟩ hsx, hb' s ⟨by linarith [hs.1], by linarith [hs.2]⟩ hsx⟩
  have h0 : 0 < min a b := lt_min ha hb
  have go : ∀ S ⊆ Ioo (x - min a b) (x + min a b), IsPreconnected S → (x ∈ S → P x ≠ lineArc f s₀ ∧ P x ≠ lineArc f s₁) →
      Runs f P S ∨ Runs g P S := fun S hS hc hxS =>
    one_wall h hf hg hc (hP.mono (hS.trans hsub)) (hi.mono (hS.trans hsub)) fun s hs => ⟨hJ s (hsub (hS hs)), by
      by_cases hsx : s = x
      · exact hsx ▸ hxS (hsx ▸ hs)
      · exact hne s (hS hs) hsx⟩
  exact ⟨min a b, h0, l1.trans har, go _ (Ioo_subset_Ioo le_rfl (by linarith)) isPreconnected_Ioo fun q => absurd q.2 (lt_irrefl _),
    go _ (Ioo_subset_Ioo (by linarith) le_rfl) isPreconnected_Ioo fun q => absurd q.1 (lt_irrefl _),
    fun q1 q2 => go _ Subset.rfl isPreconnected_Ioo fun _ => ⟨q1, q2⟩⟩

end IGBlueprint.Lib.N78_Btl
