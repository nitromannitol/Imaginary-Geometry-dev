import IGBlueprint.Lib.N11_4DiscExit

/-!
# Node 11.4: harmonic measure of an arc seen through a chain of discs

The harmonic measure estimates of the departure geometry are all of one kind: from the base point a
chain of discs inside the region leads to a last disc, out of which a whole arc of its circle leaves
only through the part of the boundary wanted.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex

namespace IGBlueprint.Lib.N11_4DiscExit

open IGBlueprint InteractingSLE InteractingSLE.YuanCharacterisation

/-- **Harnack along a chain of discs.** The disc about `c (i+1)` has radius `R i`, and the centre
before it lies within half that radius. -/
theorem chain_step {g : SphereMap} {Ω : Set Sph} (hg : Extended g half Ω)
    (c : ℕ → ℂ) (R : ℕ → ℝ) {X : Set ℝ} (hX : MeasurableSet X) {w : ℂ} (hw : 0 < w.im)
    (hwc : g (pt w) = pt (c 0)) (n : ℕ) (hR : ∀ i < n, 0 < R i)
    (hball : ∀ i < n, pt '' ball (c (i + 1)) (R i) ⊆ Ω)
    (hstep : ∀ i < n, ‖c i - c (i + 1)‖ ≤ R i / 2) :
    ∃ w' : ℂ, 0 < w'.im ∧ g (pt w') = pt (c n) ∧
      (harmonicMeasureH w' X).toReal / 3 ^ n ≤ (harmonicMeasureH w X).toReal := by
  induction n with
  | zero => exact ⟨w, hw, hwc, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, hvc, hle⟩ := ih (fun i hi => hR i (hi.trans n.lt_succ_self))
      (fun i hi => hball i (hi.trans n.lt_succ_self))
      (fun i hi => hstep i (hi.trans n.lt_succ_self))
    have hRn := hR n n.lt_succ_self
    obtain ⟨p, ⟨z, hz, rfl⟩, hp⟩ := hg.1.2.2.1.surjOn
      (hball n n.lt_succ_self (mem_image_of_mem _ (mem_ball_self hRn)))
    refine ⟨z, hz, hp, ?_⟩
    have h := harnack_step hg hRn (hball n n.lt_succ_self) (hstep n n.lt_succ_self) hz hv hp hvc hX
    refine le_trans ?_ hle
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right h (by positivity)

/-- **The harmonic measure of a boundary set reached through a chain of discs.** -/
theorem arc_lower_of_chain {g : SphereMap} {Ω : Set Sph} (hg : Extended g half Ω) (hsub : Ω ⊆ half)
    (c : ℕ → ℂ) (R : ℕ → ℝ) {w : ℂ} (hw : 0 < w.im) (hwc : g (pt w) = pt (c 0)) (n : ℕ)
    (hR : ∀ i < n, 0 < R i) (hball : ∀ i < n, pt '' ball (c (i + 1)) (R i) ⊆ Ω)
    (hstep : ∀ i < n, ‖c i - c (i + 1)‖ ≤ R i / 2)
    {r α β : ℝ} (hr : 0 < r) (hαβ : α < β) (hβ : β - α ≤ 2 * Real.pi)
    (hE : ∀ θ ∈ Ioo α β, pt (c n + r * Complex.exp (θ * I)) ∉ closure (cell Ω (c n) r))
    {A : Set Sph} (hA : frontier (cell Ω (c n) r) ∩ frontier Ω ⊆ A)
    (hAm : MeasurableSet {x : ℝ | g (realPt x) ∈ A}) :
    (β - α) / (2 * Real.pi) / 3 ^ n ≤ (harmonicMeasureH w {x : ℝ | g (realPt x) ∈ A}).toReal := by
  obtain ⟨v, hv, hvc, hle⟩ := chain_step hg c R hAm hw hwc n hR hball hstep
  refine le_trans ?_ hle
  exact div_le_div_of_nonneg_right (exit_lower hg hsub hr hαβ hβ hv hvc hE hA hAm) (by positivity)

end IGBlueprint.Lib.N11_4DiscExit
