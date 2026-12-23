import IGBlueprint.Lib.Stm27_5
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N28_2FinJoint

/-!
# Node 28.4: the contact rule in positions

`CR x y s t`: at a common point of two paths a common incoming arc continues, the second path does
not change sides unless there is a common outgoing arc, and there is no reversed common arc.
`ae_fresh_rule`: the rule of node 27.5 at all fresh contacts of two whole-plane samples of the
same field, `cr_of_rule`: its content in positions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- The frozen statement of node 27.5. -/
def Frozen27_5 : Prop := IGBlueprint.Lib.Stm.n27_5

/-- The passage with given positions. -/
def pass (x : ℝ → ℂ) : Passage := ⟨univ, x, fun _ _ => 0, 0⟩

structure CR (x y : ℝ → ℂ) (s t : ℝ) : Prop where
  keep : Co (neg x) (neg y) (-s) (-t) → Co x y s t
  side : Co x y s t ∨ ∃ (e : Side) (f : Flattening), f.straight (pass x) s ∧
    ∀ᶠ u in 𝓝 t, 0 ≤ f.height e (pass y) u
  norev : ¬ Co x (neg y) s (-t)

theorem cr_of_rule {k : ℝ} {T : GatePair → Set HField} {O : Window} {H : Fld O} {a b : Passage}
    {s t : ℝ} (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I)
    (h0 : a.raises b k 0) (h : LocalRule k T H a b s t) : CR a.pos b.pos s t := by
  have hout : a.matchedOut b k s t → Co a.pos b.pos s t := fun ⟨u, hu, v, hv, h1, h2, h3⟩ =>
    (sameOut_iff ha hb hs ht).1 ⟨u, hu, v, hv, h1, h2, h3.1⟩
  refine ⟨fun h1 => ?_, ?_, fun h1 => ?_⟩
  · exact hout (h.1 ((sameIn_iff ha hb hs ht).2 h1)).2
  · rcases h.2.2.1 h0 with h1 | ⟨e, -, f, hf, hf'⟩
    · exact Or.inl (hout h1)
    · exact Or.inr ⟨e, f, hf, hf'⟩
  · exact h.2.2.2 ((against_iff ha hb hs ht).2 h1)

/-- The numerical restriction at small `κ`: a multiple of the period inside the allowed interval
vanishes. -/
theorem gap_zero {k : ℝ} (hk : flowing k) (hk' : k ≤ 8/3) {j : ℤ} {Δ : ℝ} (hj : Δ = j * period k)
    (h1 : -π * chi k < Δ) (h2 : Δ < 2 * lam k - π * chi k) : Δ = 0 := by
  have hs := (N28_3.sqrt_facts hk.1).1
  have hχ : 0 < chi k := by
    show 0 < 2 / Real.sqrt k - Real.sqrt k / 2
    rw [div_sub_div _ _ hs.ne' two_ne_zero, (N28_3.sqrt_facts hk.1).2]
    exact div_pos (by linarith [hk.2]) (by positivity)
  have hl : (4 - k) * lam k = fullTurn * chi k := N28_3.four_sub_mul_lam hk.1
  have hlam : 0 < lam k := div_pos Real.pi_pos hs
  have hP : 0 < period k := by unfold period; positivity
  have h3 : 2 * lam k - π * chi k ≤ period k := by
    have : 2 * lam k ≤ (3/2) * ((4 - k) * lam k) := by nlinarith
    rw [hl] at this
    unfold period; unfold fullTurn at this; nlinarith
  have h4 : -(π * chi k) > -period k := by unfold period; nlinarith [mul_pos Real.pi_pos hχ]
  have hj1 : (j : ℝ) < 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hP.le
    linarith
  have hj2 : (-1 : ℝ) < j := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hP.le
    linarith
  have hj1' : j < 1 := by exact_mod_cast hj1
  have hj2' : -1 < j := by exact_mod_cast hj2
  have : j = 0 := by omega
  rw [hj, this]; simp

/-- At small `κ` every contact is a merger. -/
theorem co_of_rule {k : ℝ} (hk : flowing k) (hk' : k ≤ 8/3) {T : GatePair → Set HField}
    {O : Window} {H : Fld O} {a b : Passage} {s t : ℝ} (ha : IsPath a) (hb : IsPath b)
    (hs : s ∈ a.I) (ht : t ∈ b.I) (h0 : a.offset = b.offset) (h : LocalRule k T H a b s t) :
    Co a.pos b.pos s t := by
  have hout : a.matchedOut b k s t → Co a.pos b.pos s t := fun ⟨u, hu, v, hv, h1, h2, h3⟩ =>
    (sameOut_iff ha hb hs ht).1 ⟨u, hu, v, hv, h1, h2, h3.1⟩
  by_cases hin : a.sameIn b s t
  · exact hout (h.1 hin).2
  · obtain ⟨-, ⟨e, d, hd⟩, h2, -⟩ := h.2.1 hin
    obtain ⟨h3, ⟨j, hj⟩, -, h4, -⟩ := h2 e d hd
    refine hout (h4.1 ?_)
    rw [h0, sub_self, zero_add] at hj
    rcases e with _ | _
    · refine gap_zero hk hk' (j := -j) ?_ h3.1 h3.2
      show (_ : ℝ) * d = _
      rw [hj]; simp [Side.sign]
    · refine gap_zero hk hk' (j := j) ?_ h3.1 h3.2
      show (_ : ℝ) * d = _
      rw [hj]; simp [Side.sign]

end IGBlueprint.Lib.N28_4Fin
