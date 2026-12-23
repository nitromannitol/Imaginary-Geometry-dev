import IGBlueprint.Lib.N77_4FinTipFil
import IGBlueprint.Lib.N77_4FinTipCrs

/-!
# Node 77.4: a tip visited once has one preimage in each period

`inner_tip_unique`, `outer_tip_unique`: the two tip lemmas which 77.4 uses, in the words agreed on the issue. Both are
`no_two` (N77_4FinTipCrs) for the filled stub, which stays connected without its tip (N77_4FinTipFil); the outer one after the
half turn `z ↦ m - z` of the strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N77_4FinTip

/-- One preimage on the left side in each period. -/
theorem one_left {K : Set Sph} {p : Sph} {m : ℝ} {φ : ℂ → Sph} (hm : 0 < m) (cont : ContinuousOn φ (closedStrip m))
    (per : ∀ z, φ (z + period) = φ z)
    (deck : ∀ z ∈ openStrip m, ∀ w ∈ openStrip m, φ z = φ w → ∃ k : ℤ, w = z + (k : ℂ) * period)
    (hR : IsOpen (φ '' openStrip m)) (hKR : Disjoint K (φ '' openStrip m)) (hK : IsPreconnected (K \ {p}))
    (left : ∀ z : ℂ, z.re = 0 → φ z ∈ K) (light : IsTotallyDisconnected (closedStrip m ∩ φ ⁻¹' {p}))
    {z w : ℂ} (hz : z.re = 0) (hw : w.re = 0) (ez : φ z = p) (ew : φ w = p) : ∃ k : ℤ, w = z + (k : ℂ) * period := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico turn_pos w.im z.im
  have hk' : w.im + k * fullTurn ∈ Ico z.im (z.im + fullTurn) := by simpa [zsmul_eq_mul] using hk
  rcases hk'.1.eq_or_lt with h | h
  · refine ⟨-k, Complex.ext ?_ ?_⟩
    · rw [shift_re, hz, hw]
    · rw [shift_im]; push_cast; linarith
  · exfalso
    refine no_two hm cont per deck hR hKR hK left light h hk'.2 ?_ ?_
    · rw [← ez]; exact congrArg φ (Complex.ext hz.symm rfl)
    · rw [← ew, ← (show Function.Periodic φ period from per).int_mul k w]
      exact congrArg φ (Complex.ext (by rw [shift_re, hw]) (by rw [shift_im]))

variable {A D : Curve} {m : ℝ} {φ : ℂ → Sph}

theorem image_open (h : StubChart A D m φ) : IsOpen (φ '' openStrip m) := by
  rw [h.onto]; exact ((isClosed_fill A pole).union (isClosed_fill D (pt 0))).isOpen_compl

/-- A tip visited only once has one preimage in each period. -/
theorem inner_tip_unique (A D : Curve) (m : ℝ) (φ : ℂ → Sph) (h : StubChart A D m φ)
    (ht : A.times A.finish = {1}) (z w : ℂ) (hz : z.re = 0) (hw : w.re = 0)
    (ez : φ z = A.finish) (ew : φ w = A.finish) : ∃ k : ℤ, w = z + (k : ℂ) * period := by
  refine one_left (K := innerFill A) h.pos h.cont h.periodic h.deck (image_open h) ?_ (inner_diff ht) (fun x hx => ?_)
    (h.light _) hz hw ez ew
  · rw [h.onto]; exact disjoint_compl_right.mono_left subset_union_left
  · exact (isClosed_fill A pole).frontier_subset (h.left ▸ mem_image_of_mem φ hx)

/-- The same at the start of the outer stub. -/
theorem outer_tip_unique (A D : Curve) (m : ℝ) (φ : ℂ → Sph) (h : StubChart A D m φ)
    (ht : D.times D.start = {0}) (z w : ℂ) (hz : z.re = m) (hw : w.re = m)
    (ez : φ z = D.start) (ew : φ w = D.start) : ∃ k : ℤ, w = z + (k : ℂ) * period := by
  have hc : Continuous fun x : ℂ => (m : ℂ) - x := by fun_prop
  have ho : ∀ x ∈ openStrip m, (m : ℂ) - x ∈ openStrip m := fun x hx => by
    show ((m : ℂ) - x).re ∈ Ioo 0 m
    rw [Complex.sub_re, Complex.ofReal_re]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcl : ∀ x ∈ closedStrip m, (m : ℂ) - x ∈ closedStrip m := fun x hx => by
    show ((m : ℂ) - x).re ∈ Icc 0 m
    rw [Complex.sub_re, Complex.ofReal_re]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hi : (fun x => φ ((m : ℂ) - x)) '' openStrip m = φ '' openStrip m := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ho x hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ho x hx, congrArg φ (sub_sub_cancel _ _)⟩
  have key := one_left (K := outerFill D) (p := D.start) (φ := fun x => φ ((m : ℂ) - x)) (z := m - z) (w := m - w) h.pos
    (h.cont.comp hc.continuousOn hcl)
    (fun x => by
      show φ (m - (x + period)) = φ (m - x)
      rw [← h.periodic]; congr 1; ring)
    (fun x hx y hy e => by
      obtain ⟨k, hk⟩ := h.deck _ (ho x hx) _ (ho y hy) e
      refine ⟨-k, ?_⟩
      push_cast; linear_combination -hk)
    (hi ▸ image_open h) (by rw [hi, h.onto]; exact disjoint_compl_right.mono_left subset_union_right) (outer_diff ht)
    (fun x hx => (isClosed_fill D (pt 0)).frontier_subset (h.right ▸ mem_image_of_mem φ
      (show ((m : ℂ) - x).re = m by rw [Complex.sub_re, Complex.ofReal_re, hx, sub_zero])))
    (fun S hS hSc => by
      have h1 := h.light D.start ((fun x : ℂ => (m : ℂ) - x) '' S)
        (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hcl x (hS hx).1, (hS hx).2⟩) (hSc.image _ hc.continuousOn)
      exact fun x hx y hy => sub_right_injective (h1 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩))
    (by rw [Complex.sub_re, Complex.ofReal_re, hz, sub_self]) (by rw [Complex.sub_re, Complex.ofReal_re, hw, sub_self])
    (by simpa using ez) (by simpa using ew)
  obtain ⟨k, hk⟩ := key
  exact ⟨-k, by push_cast; linear_combination -hk⟩

end IGBlueprint.Lib.N77_4FinTip
