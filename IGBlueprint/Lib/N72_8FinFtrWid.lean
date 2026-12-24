import IGBlueprint.Lib.N65_3FinFot
import IGBlueprint.Lib.N72_8FinFrhChg

/-!
# Node 72.8, B2: for `k ≤ 8 / 3` two rays of one angle always merge

The signed gap of two rays of one angle is a multiple of `2 π χ`, and the contact rule puts it in `(-π χ, 2 λ - π χ)`. For `k ≤ 8 / 3` (that is `K ≥ 6`) the only multiple there is
zero. So two rays of one angle which meet, and do not come together, go on together (`free_good`, `free_dense`). No stage is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Ftr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath Co neg)

/-- **The only gap is zero.** -/
theorem gap_zero {k : ℝ} (hk : 0 < k) (h : k ≤ 8 / 3) {j : ℤ} {e : Side} (hj : e.sign * (j * period k) ∈ Ioo (-π * chi k) (2 * lam k - π * chi k)) : j = 0 := by
  have h1 : 0 < √k := Real.sqrt_pos.2 hk
  have h2 : √k * √k = k := Real.mul_self_sqrt hk.le
  have hχ : 0 < chi k := by
    show 0 < 2 / √k - √k / 2
    rw [sub_pos, div_lt_div_iff₀ two_pos h1]; nlinarith
  have hl : 2 * lam k ≤ 3 * (π * chi k) := by
    show 2 * (π / √k) ≤ 3 * (π * (2 / √k - √k / 2))
    have e1 : 3 * (π * (2 / √k - √k / 2)) - 2 * (π / √k) = π * (8 - 3 * k) / (2 * √k) := by field_simp; nlinarith
    have e2 : 0 ≤ π * (8 - 3 * k) / (2 * √k) := div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by positivity)
    linarith
  have hp : 0 < π * chi k := mul_pos Real.pi_pos hχ
  obtain ⟨h3, h4⟩ := hj
  unfold period at h3 h4
  by_contra h0
  rcases lt_or_gt_of_ne h0 with h5 | h5
  · have h6 : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
    cases e <;> simp only [Side.sign] at h3 h4 <;> nlinarith
  · have h6 : (1 : ℝ) ≤ j := by exact_mod_cast h5
    cases e <;> simp only [Side.sign] at h3 h4 <;> nlinarith

/-- **Two rays of one angle which meet and do not come together go on together**, for `k ≤ 8 / 3`. -/
theorem free_good {k : ℝ} (hk : flowing k) (h83 : k ≤ 8 / 3) {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray) (hf : SameField B k P z θ h γ) : ∀ᵐ x ∂P, ∀ i j, θ i = θ j →
      let a := Passage.ray B.U (z i) (γ x i) k (θ i)
      let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → ¬ Co (neg a.pos) (neg b.pos) (-s) (-t) → Co a.pos b.pos s t := by
  obtain ⟨S, hS, -, -⟩ := N62_8Fin.rigidStep hk
  filter_upwards [N62_8Fin.pairStepE hk B P z θ h γ hf (N62_8Fin.testOf S) (N62_8Fin.testStep hk S hS)] with x hP i j hij
  intro a b s hs t ht e hn
  obtain ⟨pa, pb, hP⟩ := hP i j
  obtain ⟨A, C, s', t', O, -, -, tA, tC, -, hrl, -⟩ := hP s hs t ht e fun h1 => hn ((N28_2Fin.sameIn_iff pa pb hs ht).1 h1)
  have hr := N28_2Fin.rule_tr tA.symm tC.symm hrl
  obtain ⟨c, D, h1⟩ := hr.1
  obtain ⟨h2, ⟨j', h3⟩, -, h4, -⟩ := hr.2.1 c D h1
  have h5 : D = j' * period k := by
    rw [h3, show a.offset = b.offset by show -(θ i) * chi k - _ = -(θ j) * chi k - _; rw [hij]]; ring
  have h6 : j' = 0 := gap_zero hk.1 h83 (e := c) (h5 ▸ h2)
  have h7 : D = 0 := by rw [h5, h6]; simp
  obtain ⟨u, hu, ς, h8, h9⟩ := (N28_2Fin.matchedOut_iff pa pb hs ht).1 (h4.1 (by rw [h7, mul_zero]))
  exact ⟨u, hu, ς, h8, h9.cont, h9.mono, h9.pos⟩

/-- The same for the listed rays of the half-plane, with a list of angles. -/
theorem free_dense {k : ℝ} (hk : flowing k) (h83 : k ≤ 8 / 3) {b : Steps} (hb : b.valid) {z : ℕ → ℂ} (hz : denseList hWin z) {ι : Type} [Countable ι] (θ : ι → ℝ) :
    ∀ᵐ h ∂b.law, ∀ (i j : ℕ) (m : ι),
      let a := Passage.ray hWin (z i) (halfRay k (θ m) b (z i) h) k (θ m)
      let c := Passage.ray hWin (z j) (halfRay k (θ m) b (z j) h) k (θ m)
      ∀ s ∈ a.I, ∀ t ∈ c.I, a.pos s = c.pos t → ¬ Co (neg a.pos) (neg c.pos) (-s) (-t) → Co a.pos c.pos s t := by
  filter_upwards [free_good hk h83 (.proper hWin b.mean) b.law (fun i : ℕ × ι => z i.1) (fun i => θ i.2) id (fun h i => halfRay k (θ i.2) b (z i.1) h)
    (Frh.same_back hk hb hz θ measurable_id Measure.map_id)] with h h4 i j m
  exact h4 (i, m) (j, m) rfl

end IGBlueprint.Lib.N72_8Fin.Ftr
