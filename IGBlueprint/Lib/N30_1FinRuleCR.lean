import IGBlueprint.Lib.N30_1FinRuleRun
import IGBlueprint.Lib.N30_1FinRuleTurn
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N28_4FinLeast

/-!
# Node 30.1: two rays with the contact rule of 28.2 (`GoalCR`)

A common outgoing arc continues for ever, so the times of common germs form an interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

/-- After the start of a match the two paths have common germs. -/
theorem germ_of_mat {x y : ℝ → ℂ} {s t r : ℝ} (h : Mat x y s t) (hr : s < r) :
    ∃ q, t < q ∧ Germ x y r q := by
  obtain ⟨e, he⟩ := h
  have hmem : ∀ p : ℝ, max p s ∈ Ici s := fun p => le_max_right p s
  let R : ℝ → ℝ := fun p => e ⟨max p s, hmem p⟩
  have hRc : Continuous R := continuous_subtype_val.comp (e.continuous.comp
    ((continuous_id.max continuous_const).subtype_mk hmem))
  have hval : ∀ p ∈ Ici s, max p s = p := fun p hp => max_eq_left hp
  have hRm : StrictMonoOn R (Ici s) := fun p hp q hq hpq => by
    have h1 : (⟨max p s, hmem p⟩ : Ici s) < ⟨max q s, hmem q⟩ := by
      show max p s < max q s
      rwa [hval p hp, hval q hq]
    exact e.lt_iff_lt.2 h1
  have hRp : ∀ p ∈ Ici s, y (R p) = x p := fun p hp => by
    rw [show y (R p) = x (max p s) from he ⟨max p s, hmem p⟩, hval p hp]
  have hR0 : R s = t := by
    have : (⟨max s s, hmem s⟩ : Ici s) = ⟨s, self_mem_Ici⟩ := Subtype.ext (max_self s)
    show ((e ⟨max s s, hmem s⟩ : Ici t) : ℝ) = t
    rw [this, iso_base]
  have hG : Germ x y r (R r) := by
    have hI : Icc (r - (r - s)) (r + (r - s)) ⊆ Ici s := fun p hp => by
      have := hp.1
      show s ≤ p
      linarith
    exact ⟨r - s, by linarith, R, rfl, hRc.continuousOn, hRm.mono hI, fun p hp => hRp p (hI hp)⟩
  exact ⟨R r, hR0 ▸ hRm self_mem_Ici hr.le hr, hG⟩

theorem goalCR : GoalCR := by
  intro x y z w hx hy hcr hX
  refine ⟨fun J hJ => ⟨?_⟩, fun a b c d hab hcd hsub hi => ?_, goalTurn x y hy.arc hX⟩
  · rintro s₁ ⟨t₁, ht₁, h₁⟩ s₂ ⟨t₂, ht₂, h₂⟩ s ⟨hs₁, hs₂⟩
    rcases hs₁.eq_or_lt with rfl | hs₁
    · exact ⟨t₁, ht₁, h₁⟩
    rcases hs₂.eq_or_lt with rfl | hs₂
    · exact ⟨t₂, ht₂, h₂⟩
    obtain ⟨t, ht, hg⟩ := germ_of_mat (mat_of_rule hx hy hcr h₁.co) hs₁
    have h3 := mat_lt hy (mat_of_rule hx hy hcr hg.co) (mat_of_rule hx hy hcr h₂.co) hs₂
    exact ⟨t, hJ.out ht₁ ht₂ ⟨ht.le, h3.le⟩, hg⟩
  · obtain ⟨s, hs, t, ht, h | h⟩ := goalRun x y hx.cont hy.cont hx.arc a b c d hab hcd hsub hi
    · exact ⟨s, Ioo_subset_Icc_self hs, t, ht, h⟩
    · have h1 := h.pos
      rw [neg, neg_neg] at h1
      exact absurd h.co (hcr s t h1.symm).norev

end IGBlueprint.Lib.N30_1Fin
