import IGBlueprint.Lib.N4_5ZF

/-!
# Node 4.5, the frozen value: the jump limits (d), abstract part

* `heights_eq`: the boundary heights of a word are the limit step sum of its original jumps
  `e₀ = (0, min 0 xL, max 0 xR)`.
* **`pocket_match`**: the last two conditions of (d) (`jset e ⊆ changes` and
  `jstepSum = pocketHeights` off the changes) follow from the order of the limit jumps. On the
  side ray each limit jump is below `x` exactly when the original jump is below the base point
  `atReal x`. On the opposite ray exactly the driver and the left jumps (pocket on the right),
  or the left jumps (pocket on the left), lie below `x`.
* `tendsto_of_eq`, `tendsto_top_of_ge`, `tendsto_bot_of_le`: the three ways a renormalized jump
  converges along maps `ψ_s → id` on the real line: it is `ψ_s` of a fixed point, or it lies above
  (below) `ψ_s(Y)` for every `Y`.
-/

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZG

open IGBlueprint IGBlueprint.Lib.N4_5W IGBlueprint.Lib.N4_5Y

/-- The jump index set of a word. -/
abbrev Jx (w : Word) := Unit ⊕ (Fin w.left.length ⊕ Fin w.right.length)

/-- The original jumps of a word. -/
def e₀ (w : Word) : Jx w → EReal :=
  Sum.elim (fun _ => ((0 : ℝ) : EReal))
    (Sum.elim (fun i => ((min 0 (w.xL i) : ℝ) : EReal)) (fun i => ((max 0 (w.xR i) : ℝ) : EReal)))

theorem jstep_coe (r x : ℝ) : jstep (r : EReal) x = if r ≤ x then 1 else 0 := by
  simp only [jstep, EReal.coe_le_coe_iff]

/-- **The heights of a word as a limit step sum of its original jumps.** -/
theorem heights_eq (k : ℝ) (w : Word) (X : ℝ) :
    w.heights k X = jstepSum (fconst k w) (fweights k w) (e₀ w) X := by
  simp only [Word.heights, InteractingSLE.forceBoundaryData, jstepSum, fconst, fweights, e₀,
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
    jstep_coe]
  by_cases hX : X < 0
  · have hX' : ¬ (0 : ℝ) ≤ X := by linarith
    have hL : ∀ i, (if min 0 (w.xL i) ≤ X then (1 : ℝ) else 0) = if X < w.xL i then 0 else 1 := by
      intro i
      by_cases h : X < w.xL i
      · have h' : ¬ min 0 (w.xL i) ≤ X := fun h' => by
          rcases min_le_iff.1 h' with h1 | h1 <;> linarith
        simp only [h, h', ↓reduceIte]
      · have h' : min 0 (w.xL i) ≤ X := min_le_of_right_le (not_lt.1 h)
        simp only [h, h', ↓reduceIte]
    have hR : ∀ i, (if max 0 (w.xR i) ≤ X then (1 : ℝ) else 0) = 0 := fun i => by
      have h' : ¬ max 0 (w.xR i) ≤ X := fun h => by linarith [le_max_left 0 (w.xR i)]
      simp only [h', ↓reduceIte]
    simp only [hX, hX', ↓reduceIte, hL, hR, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_filter]
    have e1 : ∀ i, (if X < w.xL i then w.ρL i else 0) =
        w.ρL i - w.ρL i * (if X < w.xL i then 0 else 1) := fun i => by split_ifs <;> ring
    simp only [e1, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub, mul_add]
    ring_nf
    simp only [Finset.sum_neg_distrib]
    ring
  · have hX' : (0 : ℝ) ≤ X := not_lt.1 hX
    have hL : ∀ i, (if min 0 (w.xL i) ≤ X then (1 : ℝ) else 0) = 1 := fun i => by
      have h' : min 0 (w.xL i) ≤ X := min_le_of_left_le hX'
      simp only [h', ↓reduceIte]
    have hR : ∀ i, (if max 0 (w.xR i) ≤ X then (1 : ℝ) else 0) = if w.xR i ≤ X then 1 else 0 :=
      fun i => by
        by_cases h : w.xR i ≤ X
        · have h' : max 0 (w.xR i) ≤ X := max_le hX' h
          simp only [h, h', ↓reduceIte]
        · have h' : ¬ max 0 (w.xR i) ≤ X := fun h' => h ((le_max_right _ _).trans h')
          simp only [h, h', ↓reduceIte]
    simp only [hX, hX', ↓reduceIte, hL, hR, Finset.sum_filter, mul_ite, mul_one, mul_zero,
      Finset.mul_sum, mul_add]
    ring_nf
    simp only [Finset.mul_sum]
    ring

/-- The steps of the limit jumps on the opposite ray. -/
def oppStep (w : Word) : Side → Jx w → ℝ
  | .right => Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 0))
  | .left => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))

/-- **The pocket heights from the order of the limit jumps.** -/
theorem pocket_match (k : ℝ) (w : Word) (p : Pocket) (e : Jx w → EReal)
    (hside : ∀ x ∉ p.changes w, x ∈ p.side.ray → ∀ j, jstep (e j) x = jstep (e₀ w j) (p.atReal x))
    (hopp : ∀ x ∉ p.changes w, x ∉ p.side.ray → ∀ j, jstep (e j) x = oppStep w p.side j) :
    ∀ x ∉ p.changes w, jstepSum (fconst k w) (fweights k w) e x = p.pocketHeights w k x := by
  intro x hx
  unfold Pocket.pocketHeights
  by_cases hr : x ∈ p.side.ray
  · simp only [hr, ↓reduceIte]
    rw [heights_eq]
    unfold jstepSum
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hside x hx hr j]
  · simp only [hr, ↓reduceIte]
    unfold jstepSum
    rw [Finset.sum_congr rfl fun j _ => by rw [hopp x hx hr j]]
    cases hs : p.side <;>
      simp [oppStep, fconst, fweights, Fintype.sum_sum_type, Side.sign, lam,
        InteractingSLE.sleLambda, ← Finset.mul_sum] <;> ring

/-! ### Limits of renormalized jumps -/

variable {ι : Type*} {l : Filter ι}

theorem tendsto_of_eq {j : ι → ℝ} {ψ : ι → ℝ} {y₀ : ℝ} (hψ : Tendsto ψ l (𝓝 y₀))
    (he : ∀ᶠ i in l, j i = ψ i) : Tendsto (fun i => ((j i : ℝ) : EReal)) l (𝓝 (y₀ : EReal)) :=
  (continuous_coe_real_ereal.tendsto y₀).comp (hψ.congr' (he.mono fun _ h => h.symm))

theorem tendsto_top_of_ge {j : ι → ℝ} {ψ : ι → ℝ → ℝ} (hψ : ∀ Y, Tendsto (fun i => ψ i Y) l (𝓝 Y))
    (hge : ∀ Y, ∀ᶠ i in l, ψ i Y ≤ j i) : Tendsto (fun i => ((j i : ℝ) : EReal)) l (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro b
  filter_upwards [hge (b + 1), (hψ (b + 1)).eventually (lt_mem_nhds (by linarith : b < b + 1))]
    with i h1 h2
  exact EReal.coe_lt_coe_iff.2 (lt_of_lt_of_le h2 h1)

theorem tendsto_bot_of_le {j : ι → ℝ} {ψ : ι → ℝ → ℝ} (hψ : ∀ Y, Tendsto (fun i => ψ i Y) l (𝓝 Y))
    (hle : ∀ Y, ∀ᶠ i in l, j i ≤ ψ i Y) : Tendsto (fun i => ((j i : ℝ) : EReal)) l (𝓝 ⊥) := by
  rw [EReal.tendsto_nhds_bot_iff_real]
  intro b
  filter_upwards [hle (b - 1), (hψ (b - 1)).eventually (gt_mem_nhds (by linarith : b - 1 < b))]
    with i h1 h2
  exact EReal.coe_lt_coe_iff.2 (lt_of_le_of_lt h1 h2)

/-! ### Condition (d) from the limits and their order -/

/-- **Condition (d) from the limit jumps and their order**: the jumps converge, each limit is
`⊥`, `⊤` or a change point of the pocket, and the limits are ordered as the original jumps on the
side ray and as `oppStep` on the opposite ray. -/
theorem flowData6_of_order (k : ℝ) (w : Word) (a : Stage) (p : Pocket) (e : Jx w → EReal)
    (hlim : ∀ j, Tendsto (fun s => ((lamF a p s * fjumps w (fun _ : Unit => a) () s j +
      muF a p s : ℝ) : EReal)) (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞))
        (𝓝[<] IGBlueprint.Lib.N4_5ZE.closeTime a p)) (𝓝 (e j)))
    (hval : ∀ j, e j = ⊥ ∨ e j = ⊤ ∨ ∃ y ∈ p.changes w, e j = (y : EReal))
    (hside : ∀ x ∉ p.changes w, x ∈ p.side.ray → ∀ j, jstep (e j) x = jstep (e₀ w j) (p.atReal x))
    (hopp : ∀ x ∉ p.changes w, x ∉ p.side.ray → ∀ j, jstep (e j) x = oppStep w p.side j) :
    IGBlueprint.Lib.N4_5ZF.FlowData6 k w a p := by
  refine ⟨e, hlim, fun y hy => ?_, pocket_match k w p e hside hopp⟩
  obtain ⟨j, hj⟩ := hy
  rcases hval j with h | h | ⟨y', hy', h⟩
  · rw [h] at hj; exact absurd hj (EReal.bot_ne_coe y)
  · rw [h] at hj; exact absurd hj.symm (EReal.coe_ne_top y)
  · rw [h] at hj; rw [← EReal.coe_injective hj]; exact hy'

end IGBlueprint.Lib.N4_5ZG
