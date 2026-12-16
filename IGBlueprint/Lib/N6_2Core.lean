import IGBlueprint.Lib.N6_2Parts

/-!
# Node 6.2: reduction of the hitting core (C)

The core (C) of node 6.2 (see `N6_2Parts.n6_2_of_ae`) is split into
* `NoReturn`: the trace does not come back to `0` at positive times;
* `EarlyOnRay`: the trace visits the real ray of side `s` at arbitrarily small times.

`EarlyOnRay` is further reduced to
* `EarlyContact`: the innermost force process of side `s` meets the driver at arbitrarily small
  positive times before the lifetime (the Bessel input, dimension `besselDim k (w.cum s 0) < 2`);
* `ContactOnRay`: at such a contact the trace lies on the real ray of side `s`.

The arithmetic facts about the word are proved here: the condition `w.cum s 0 < avoid k`
forces a mark at the site `0` of side `s`, the innermost mark (index `0`) sits at `0`, and the
Bessel dimension is below `2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_2Core

open IGBlueprint

/-! ## Arithmetic of the word -/

theorem avoid_nonpos {k : ℝ} (hk : ordinary k) : avoid k ≤ 0 := by
  unfold avoid
  linarith [hk.2]

theorem cum_neg {k : ℝ} {w : Word} {s : Side} (hk : ordinary k) (h : w.cum s 0 < avoid k) :
    w.cum s 0 < 0 :=
  lt_of_lt_of_le h (avoid_nonpos hk)

/-- A negative weight at distance `0` comes from a mark at the site `0`. -/
theorem exists_mark_zero {w : Word} {s : Side} (h : w.cum s 0 < 0) :
    ∃ i : Fin (w.atSide s).length,
      ((w.atSide s).get i).1 = 0 ∧ ((w.atSide s).get i).2 ≠ 0 := by
  have hne : w.cum s 0 ≠ 0 := h.ne
  simp only [Word.cum] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨i, ?_, ?_⟩
  · by_contra hx
    apply hi
    rw [if_neg (fun habs => hx (abs_nonpos_iff.mp habs))]
  · intro h0
    apply hi
    rw [h0, ite_self]

theorem left_first {w : Word} (hw : w.ordered) (i : Fin w.left.length)
    (hi : (w.left.get i).1 = 0) :
    (w.left.get ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩).1 = 0 := by
  have hle : (⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩ : Fin w.left.length) ≤ i :=
    Nat.zero_le _
  have a := hw.1 hle
  have b := hw.2.1 ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩
  unfold Word.xL at a b
  rw [hi] at a
  linarith

theorem right_first {w : Word} (hw : w.ordered) (i : Fin w.right.length)
    (hi : (w.right.get i).1 = 0) :
    (w.right.get ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩).1 = 0 := by
  have hle : (⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩ : Fin w.right.length) ≤ i :=
    Nat.zero_le _
  have a := hw.2.2.1 hle
  have b := hw.2.2.2 ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩
  unfold Word.xR at a b
  rw [hi] at a
  linarith

/-- The innermost mark of side `s` (index `0`) sits at the site `0`. -/
theorem first_mark_zero {w : Word} {s : Side} (hw : w.ordered) (h : w.cum s 0 < 0) :
    ∃ h0 : 0 < (w.atSide s).length, ((w.atSide s).get ⟨0, h0⟩).1 = 0 := by
  obtain ⟨i, hi, -⟩ := exists_mark_zero h
  cases s with
  | left => exact ⟨_, left_first hw i hi⟩
  | right => exact ⟨_, right_first hw i hi⟩

/-- The dimension of the Bessel process `s.sign * (V s 0 - W) / √k`. -/
def besselDim (k ρ : ℝ) : ℝ := 1 + 2 * (ρ + 2) / k

theorem besselDim_lt_two {k ρ : ℝ} (hk : ordinary k) (h : ρ < avoid k) :
    besselDim k ρ < 2 := by
  unfold avoid at h
  have hk0 := hk.1
  have : 2 * (ρ + 2) / k < 1 := by
    rw [div_lt_one hk0]
    linarith
  unfold besselDim
  linarith

/-! ## The physical ray in coordinates -/

theorem mem_physicalRay_iff (s : Side) (z : ℂ) :
    pt z ∈ s.physicalRay ↔ z.im = 0 ∧ 0 < s.sign * z.re := by
  constructor
  · rintro ⟨x, hx, hxz⟩
    have hz : (x : ℂ) = z := by simpa [realPt, pt] using hxz
    subst hz
    refine ⟨Complex.ofReal_im x, ?_⟩
    rw [Complex.ofReal_re]
    exact hx
  · rintro ⟨him, hre⟩
    refine ⟨z.re, hre, ?_⟩
    show pt ((z.re : ℝ) : ℂ) = pt z
    congr 1
    apply Complex.ext
    · simp
    · simp [him]

/-! ## The parts of (C) -/

/-- No return of the trace to `0` at positive times. -/
def NoReturn (k : ℝ) (w : Word) : Prop :=
  ∀ᵐ a ∂stageLaw k w, ∀ v : ℝ≥0, 0 < v → a.η v ≠ 0

/-- Visits of the real ray of side `s` at arbitrarily small times, in coordinates. -/
def EarlyOnRay (k : ℝ) (w : Word) (s : Side) : Prop :=
  ∀ᵐ a ∂stageLaw k w, ∀ δ : ℝ, 0 < δ → ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧
    (a.η v).im = 0 ∧ 0 < s.sign * (a.η v).re

/-- The innermost force process of side `s` meets the driver at arbitrarily small times. -/
def EarlyContact (k : ℝ) (w : Word) (s : Side) : Prop :=
  ∀ᵐ a ∂stageLaw k w, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
    (t : ℝ≥0∞) < a.life ∧ a.V s 0 t = a.W t

/-- A contact of the innermost force process of side `s` with the driver puts the trace on
the real ray of side `s`. -/
def ContactOnRay (k : ℝ) (w : Word) (s : Side) : Prop :=
  ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → a.V s 0 t = a.W t →
    (a.η t).im = 0 ∧ 0 < s.sign * (a.η t).re

theorem earlyOnRay_of_contact {k : ℝ} {w : Word} {s : Side}
    (h1 : EarlyContact k w s) (h2 : ContactOnRay k w s) : EarlyOnRay k w s := by
  filter_upwards [h1, h2] with a ha hb
  intro δ hδ
  obtain ⟨t, ht, htδ, hl, hc⟩ := ha δ hδ
  exact ⟨t, ht, htδ, hb t ht hl hc⟩

/-- The core (C) of node 6.2 from its two parts. -/
theorem core_of_parts {k : ℝ} {w : Word} {s : Side}
    (h1 : NoReturn k w) (h2 : EarlyOnRay k w s) :
    ∀ᵐ a ∂stageLaw k w, (∀ v : ℝ≥0, 0 < v → a.η v ≠ 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt (a.η v) ∈ s.physicalRay := by
  filter_upwards [h1, h2] with a ha hb
  refine ⟨ha, fun δ hδ => ?_⟩
  obtain ⟨v, hv, hvδ, him, hre⟩ := hb δ hδ
  exact ⟨v, hv, hvδ, (mem_physicalRay_iff s _).2 ⟨him, hre⟩⟩

/-- The conclusion of node 6.2 from the two parts of (C). -/
theorem n6_2_of_parts (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (h1 : NoReturn k w) (h2 : EarlyOnRay k w s) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay :=
  N6_2Parts.n6_2_of_ae k w s hk hw (core_of_parts h1 h2)

/-- The conclusion of node 6.2 from no return, early contacts and the contact geometry. -/
theorem n6_2_of_contact (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (h1 : NoReturn k w) (h2 : EarlyContact k w s) (h3 : ContactOnRay k w s) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay :=
  n6_2_of_parts k w s hk hw h1 (earlyOnRay_of_contact h2 h3)

end IGBlueprint.Lib.N6_2Core
