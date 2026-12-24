import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N21_2FinCanon
import IGBlueprint.Lib.PrintedIVPlane

/-!
# Paths that are not capacity traces

Theorems 1.1 and 1.4 of Imaginary Geometry IV speak of "a random path". The uniqueness statements here
are among capacity traces (`PlaneRay.generated`). This file shows that the restriction is not only a
choice of parametrisation: a capacity trace run forward, back over a piece of itself, and forward again
has no representative among capacity traces, even up to monotone reparametrisation. The same holds for a
path stopped at a finite capacity time.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace IGBlueprint.PrintedIV

/-- A capacity trace has different hulls at different times. -/
theorem trace_time_inj {f : PlaneRay} (hf : f.generated) {s s' : ℝ} (h : f.trace s = f.trace s') :
    s = s' := by
  have h1 : reciprocalDisk (f.trace s) s (f.inv s) := ((hf s).2.2.2 s le_rfl).2.1.1
  have h2 : reciprocalDisk (f.trace s') s' (f.inv s') := ((hf s').2.2.2 s' le_rfl).2.1.1
  rw [← h] at h2
  exact Lib.N26_1.reciprocalDisk_time_unique (mem_insert _ _) h1 h2

/-- The time change: forward to time `1`, back to time `1/2`, forward again. -/
noncomputable def back (t : ℝ) : ℝ := if t ≤ 1 then t else if t ≤ 3/2 then 2 - t else t - 1

theorem continuous_back : Continuous back := by
  unfold back
  refine Continuous.if_le continuous_id ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (continuous_const.sub continuous_id) (continuous_id.sub continuous_const)
      continuous_id continuous_const ?_
    intro x hx
    rw [hx]
    norm_num
  · intro x hx
    subst hx
    norm_num

theorem back_image_one : back '' Iic 1 = Iic 1 := by
  have h : EqOn back id (Iic 1) := fun t ht => if_pos ht
  rw [h.image_eq, image_id]

theorem back_image_two : back '' Iic 2 = Iic 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t ≤ 2 := ht
    show back t ≤ 1
    unfold back
    split_ifs <;> linarith
  · rw [← back_image_one]
    exact image_mono (Iic_subset_Iic.2 one_le_two)

theorem image_Iic_of_surjective {ψ : ℝ → ℝ} (hm : Monotone ψ) (hs : Function.Surjective ψ) (a : ℝ) :
    ψ '' Iic a = Iic (ψ a) := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact hm ht
  · intro x hx
    obtain ⟨v, rfl⟩ := hs x
    rcases le_total v a with h | h
    · exact ⟨v, h, rfl⟩
    · exact ⟨a, le_refl a, le_antisymm (hm h) hx⟩

/-- **No representative.** If `e` is a capacity trace, then no capacity trace `f` agrees with `e.η ∘ back`
up to monotone reparametrisation of both. -/
theorem backtrack_no_representative {e f : PlaneRay} (he : e.generated) (hf : f.generated)
    {ψ₁ ψ₂ : ℝ → ℝ} (m₁ : Monotone ψ₁) (s₁ : Function.Surjective ψ₁)
    (m₂ : Monotone ψ₂) (s₂ : Function.Surjective ψ₂) :
    (fun t => f.η (ψ₁ t)) ≠ fun t => e.η (back (ψ₂ t)) := by
  intro h
  obtain ⟨v, hv⟩ := s₂ 1
  obtain ⟨v', hv'⟩ := s₂ 2
  have hvv : v ≤ v' := by
    by_contra hc
    have := m₂ (le_of_lt (not_le.1 hc))
    rw [hv, hv'] at this
    linarith
  have key : ∀ a, f.η '' Iic (ψ₁ a) = e.η '' (back '' Iic (ψ₂ a)) := fun a => by
    rw [← image_Iic_of_surjective m₁ s₁, ← image_Iic_of_surjective m₂ s₂, image_image, image_image,
      image_image]
    exact image_congr fun t _ => congrFun h t
  have hc : ψ₁ v = ψ₁ v' := by
    refine trace_time_inj hf ?_
    unfold PlaneRay.trace
    rw [key, key, hv, hv', back_image_one, back_image_two]
  have hconst : ∀ t ∈ Icc (1 : ℝ) (3/2), e.η (2 - t) = f.η (ψ₁ v) := by
    intro t ht
    have : ∃ w ∈ Icc v v', ψ₂ w = t := by
      rcases ht.1.eq_or_lt with h1 | h1
      · exact ⟨v, ⟨le_rfl, hvv⟩, hv.trans h1⟩
      · obtain ⟨w, hw⟩ := s₂ t
        refine ⟨w, ⟨?_, ?_⟩, hw⟩
        · by_contra hlt
          have := m₂ (le_of_lt (not_le.1 hlt))
          rw [hv, hw] at this
          linarith
        · by_contra hlt
          have := m₂ (le_of_lt (not_le.1 hlt))
          rw [hv', hw] at this
          linarith [ht.2]
    obtain ⟨w, hw, rfl⟩ := this
    have hw1 : ψ₁ w = ψ₁ v := le_antisymm ((m₁ hw.2).trans hc.symm.le) (m₁ hw.1)
    have hb : back (ψ₂ w) = 2 - ψ₂ w := by
      unfold back
      split_ifs with a
      · linarith [ht.1]
      · rfl
      · exact absurd ht.2 ‹_›
    have := congrFun h w
    simp only [hw1, hb] at this
    exact this.symm
  have hhalf : ∀ s ∈ Icc (1/2 : ℝ) 1, e.η s = e.η (1/2) := by
    intro s hs
    have h1 := hconst (2 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 := hconst (3/2) ⟨by norm_num, le_rfl⟩
    rw [sub_sub_cancel] at h1
    norm_num at h2
    rw [h1, h2]
  have : (1/2 : ℝ) = 1 := by
    refine trace_time_inj he ?_
    unfold PlaneRay.trace
    congr 1
    apply Subset.antisymm (image_mono (Iic_subset_Iic.2 (by norm_num)))
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s (1/2) with a | a
    · exact ⟨s, a, rfl⟩
    · exact ⟨1/2, self_mem_Iic, (hhalf s ⟨a, hs⟩).symm⟩
  norm_num at this

/-- **The stopped case.** A path stopped at a finite capacity time `T` agrees with no capacity trace `f`
up to monotone reparametrisation of both. Only `f` has to be a capacity trace. -/
theorem stopped_no_representative {e f : PlaneRay} (hf : f.generated) (T : ℝ)
    {ψ₁ ψ₂ : ℝ → ℝ} (m₁ : Monotone ψ₁) (s₁ : Function.Surjective ψ₁)
    (m₂ : Monotone ψ₂) (s₂ : Function.Surjective ψ₂) :
    (fun t => f.η (ψ₁ t)) ≠ fun t => e.η (min (ψ₂ t) T) := by
  intro h
  obtain ⟨v, hv⟩ := s₂ T
  obtain ⟨w, hw⟩ := s₁ (ψ₁ v + 1)
  have hvw : v ≤ w := by
    by_contra hc
    have := m₁ (le_of_lt (not_le.1 hc))
    rw [hw] at this
    linarith
  have key : ∀ a, T ≤ ψ₂ a → f.η '' Iic (ψ₁ a) = e.η '' Iic T := fun a ha => by
    have hstop : (fun s => min s T) '' Iic (ψ₂ a) = Iic T := by
      apply Subset.antisymm
      · rintro _ ⟨t, -, rfl⟩
        exact min_le_right t T
      · intro x hx
        have hx' : x ≤ T := hx
        exact ⟨x, le_trans hx' ha, min_eq_left hx'⟩
    rw [← hstop, ← image_Iic_of_surjective m₁ s₁, ← image_Iic_of_surjective m₂ s₂, image_image,
      image_image, image_image]
    exact image_congr fun t _ => congrFun h t
  have hc : ψ₁ v = ψ₁ w := by
    refine trace_time_inj hf ?_
    unfold PlaneRay.trace
    rw [key v hv.ge, key w (hv ▸ m₂ hvw)]
  linarith

/-- The premises are met: the flow line of Theorem 1.1 at `κ = 1` is almost surely such an `e`. -/
theorem backtrack_member :
    (∃ e : PlaneRay, e.generated) ∧ ∀ᵐ e ∂(Seed.flow 1 0 0).rayLaw, e.generated := by
  have ha : -chi 1 < 0 := by
    have : chi 1 = 3/2 := by norm_num [chi, QuantumZipper.chiC]
    rw [this]; norm_num
  obtain ⟨hg, -, J, -, -, -, hlaw, -⟩ := flowLine_plane 1 0 0 ⟨one_pos, by norm_num⟩ ha 0
  have : Fact (Seed.flow 1 0 0).good := ⟨hg⟩
  have : IsProbabilityMeasure (Seed.flow 1 0 0).rayLaw := hlaw.1
  have hae : ∀ᵐ e ∂(Seed.flow 1 0 0).rayLaw, e.generated := by
    filter_upwards [Lib.N21_2Fin.ae_canonical (p := Seed.flow 1 0 0)] with e he T
    exact (he.1.2 T).1
  exact ⟨hae.exists, hae⟩

end IGBlueprint.PrintedIV
