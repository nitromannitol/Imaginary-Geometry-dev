import IGBlueprint.Lib.N30_1FinKoebeDecayResidue

/-!
# Node 30.1, Koebe's circle domain theorem: the levels

`lev m` is the set of pairs `(w, j)` with `|w| = m` and `w ++ [j]` reduced; it labels the rings of level
`m`. The sum of the ring integrals over a level changes only by a sign and a conjugation from one level to
the next (`levSum_succ`), and the rings of all levels are disjoint in `ball 0 R` (`sum_area_le`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint

section words
variable {n : ℕ}

/-- The labels of the rings of level `m`. -/
def lev (n : ℕ) : ℕ → Finset (List (Fin n) × Fin n)
  | 0 => Finset.univ.image fun j => ([], j)
  | m + 1 => ((lev n m).sigma fun p => Finset.univ.filter fun j => j ≠ p.2).image
      fun x => (x.1.1 ++ [x.1.2], x.2)

theorem lev_spec (m : ℕ) : ∀ p ∈ lev n m, p.1.length = m ∧ (p.1 ++ [p.2]).IsChain (· ≠ ·) := by
  induction m with
  | zero =>
    intro p hp
    simp only [lev, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    simp
  | succ m ih =>
    intro p hp
    simp only [lev, Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hp
    obtain ⟨h3, h4⟩ := ih _ h1
    refine ⟨by simp [h3], ?_⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.isChain_append_cons_cons]
    exact ⟨h4, h2.symm, List.isChain_singleton _⟩

theorem lev_zero_sum (f : List (Fin n) × Fin n → ℂ) :
    ∑ p ∈ lev n 0, f p = ∑ j, f ([], j) := by
  rw [lev, Finset.sum_image]
  intro a _ b _ hab
  simpa using hab

theorem lev_succ_sum (m : ℕ) (f : List (Fin n) × Fin n → ℂ) :
    ∑ p ∈ lev n (m + 1), f p =
      ∑ p ∈ lev n m, ∑ j ∈ Finset.univ.filter (fun j => j ≠ p.2), f (p.1 ++ [p.2], j) := by
  rw [lev, Finset.sum_image, Finset.sum_sigma]
  rintro ⟨⟨a, i⟩, j⟩ _ ⟨⟨a', i'⟩, j'⟩ _ hab
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := List.append_inj' hab.1 rfl
  obtain rfl := h1
  obtain rfl : i = i' := by simpa using h2
  obtain rfl := hab.2
  rfl

end words

variable {n : ℕ} [NeZero n] {c : ℕ → ℂ} {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ}
  {K : ℕ → Fin n → Set ℂ} {q R : ℝ} {ψ : Fin n → ℂ → ℂ}

/-- The copy `w`, made holomorphic. -/
def hc (c : ℕ → ℂ) (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ) (i : ℕ) (w : List (Fin n)) : ℂ → ℂ :=
  tw w.length ∘ cp c r h i w

/-- The integral over the ring `(w, j)`, comparing the steps `i` and `i'`. -/
def JW (c : ℕ → ℂ) (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ) (ψ : Fin n → ℂ → ℂ) (i i' : ℕ) (z : ℂ) (s : ℝ)
    (p : List (Fin n) × Fin n) : ℂ :=
  JJ (hc c r h i p.1 ∘ ψ p.2) (hc c r h i' p.1 ∘ ψ p.2) (tw p.1.length z) s

theorem JJ_congr {a b a' b' : ℂ → ℂ} {z : ℂ} {s : ℝ} (hs : 0 ≤ s) {U : Set ℂ} (hU : IsOpen U)
    (hsU : sphere 0 s ⊆ U) (ha : EqOn a a' U) (hb : EqOn b b' U) : JJ a b z s = JJ a' b' z s := by
  refine circleIntegral.integral_congr hs fun ζ hζ => ?_
  have h1 : deriv a ζ = deriv a' ζ :=
    (ha.eventuallyEq_of_mem (hU.mem_nhds (hsU hζ))).deriv_eq
  simp only [h1, ha (hsU hζ), hb (hsU hζ)]

/-- Neighbouring copies of one ring have conjugate integrals. -/
theorem JW_reflect (hRe : GoalReflect) (hs : Setup K q R ψ c r h) {i i' : ℕ} {w : List (Fin n)}
    {j : Fin n} (hw : Val i w) (hj : Val i (w ++ [j])) (hw' : Val i' w) (hj' : Val i' (w ++ [j]))
    {z : ℂ} (hz : R + 1 ≤ ‖z‖) {s : ℝ} (hs1 : 1 < s) (hs2 : s < q) :
    JW c r h ψ i i' z s (w ++ [j], j) = starRingEnd ℂ (JW c r h ψ i i' z s (w, j)) := by
  have hq : 1 < q := hs1.trans hs2
  have hq0 : 0 < q := by linarith
  have hq1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  obtain ⟨v, hv⟩ := cp_reflect hRe hs i w j hw hj
  obtain ⟨v', hv'⟩ := cp_reflect hRe hs i' w j hw' hj'
  have hsU : sphere (0 : ℂ) s ⊆ Ann 1 q := fun ζ hζ => mem_ann_of_sphere hs1 hs2 hζ
  have hlen : (w ++ [j]).length = w.length + 1 := by simp
  have hmem : ∀ ζ ∈ Ann 1 q, (starRingEnd ℂ ζ)⁻¹ ∈ Ann q⁻¹ q := by
    intro ζ hζ
    have h0 : 0 < ‖ζ‖ := one_pos.trans hζ.1
    refine ⟨?_, ?_⟩
    · rw [norm_conj_inv]; exact inv_strictAnti₀ h0 hζ.2
    · rw [norm_conj_inv]; exact (inv_lt_one_of_one_lt₀ hζ.1).trans hq
  have h1 := JJ_reflect (a := v) (b := v') (a' := hc c r h i (w ++ [j]) ∘ ψ j)
    (b' := hc c r h i' (w ++ [j]) ∘ ψ j) (z := tw w.length z) (by linarith) (ann_isOpen 1 q) hsU
    (fun ζ hζ => by rw [hv.inn ζ hζ]; simp only [hc, Function.comp_apply, hlen, tw_succ])
    (fun ζ hζ => by rw [hv'.inn ζ hζ]; simp only [hc, Function.comp_apply, hlen, tw_succ])
    (fun ζ hζ => hv.diff.differentiableAt ((ann_isOpen _ _).mem_nhds (hmem ζ hζ)))
  have hne : ∀ ζ ∈ Ann q⁻¹ q, v ζ ≠ tw w.length z := fun ζ hζ he => by
    have := hv.bound hs hw hj hζ
    rw [he, norm_tw] at this; linarith
  have h2 : JJ v v' (tw w.length z) s⁻¹ = JJ v v' (tw w.length z) s :=
    JJ_radius (inv_nonneg.2 hq0.le) hv.diff hv'.diff hne
      ⟨inv_strictAnti₀ (by linarith) hs2, (inv_lt_one_of_one_lt₀ hs1).trans hq⟩ ⟨hq1.trans hs1, hs2⟩
  have h3 : JJ v v' (tw w.length z) s
      = JJ (hc c r h i w ∘ ψ j) (hc c r h i' w ∘ ψ j) (tw w.length z) s :=
    JJ_congr (by linarith) (ann_isOpen 1 q) hsU (fun ζ hζ => hv.out ζ hζ) fun ζ hζ => hv'.out ζ hζ
  unfold JW
  simp only [hlen, tw_succ]
  rw [h1, h2, h3]

/-- The sum over one level. -/
def levSum (c : ℕ → ℂ) (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ) (ψ : Fin n → ℂ → ℂ) (i i' : ℕ) (z : ℂ) (s : ℝ)
    (m : ℕ) : ℂ := ∑ p ∈ lev n m, JW c r h ψ i i' z s p

theorem hc_bound (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} (hw : Val i w) (h0 : w ≠ []) :
    ∀ x ∈ dom (K 0), ‖hc c r h i w x‖ < R := by
  intro x hx
  have h1 := cp_maps hs hw hx
  cases w with
  | nil => exact absurd rfl h0
  | cons k w =>
    have := hs.far i k (Or.inl h1)
    rw [mem_ball_zero_iff] at this
    simpa only [hc, Function.comp_apply, norm_tw] using this

theorem hc_diff (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} (hw : Val i w) :
    DifferentiableOn ℂ (hc c r h i w) (dom (K 0)) := cp_diff hs hw

theorem JW_sum (hG : GoalResidue) (hs : Setup K q R ψ c r h) {i i' : ℕ} {w : List (Fin n)}
    (hw : Val i w) (hw' : Val i' w) (h0 : w ≠ []) {z : ℂ} (hz : R + 1 ≤ ‖z‖) {s : ℝ} (hs1 : 1 < s)
    (hs2 : s < q) : ∑ l, JW c r h ψ i i' z s (w, l) = 0 := by
  have h1 : R + 1 ≤ ‖tw w.length z‖ := by rw [norm_tw]; exact hz
  have h2 := sum_deep hG hs (hc_diff hs hw) (hc_diff hs hw') (hc_bound hs hw h0) (hc_bound hs hw' h0)
    h1 hs1 hs2
  exact h2

theorem levSum_succ (hG : GoalResidue) (hRe : GoalReflect) (hs : Setup K q R ψ c r h) {i i' m : ℕ}
    (hi : (m + 1) * n ≤ i) (hi' : (m + 1) * n ≤ i') {z : ℂ} (hz : R + 1 ≤ ‖z‖) {s : ℝ} (hs1 : 1 < s)
    (hs2 : s < q) :
    levSum c r h ψ i i' z s (m + 1) = -starRingEnd ℂ (levSum c r h ψ i i' z s m) := by
  unfold levSum
  rw [lev_succ_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨w, j⟩ := p
  obtain ⟨h1, h2⟩ := lev_spec m _ hp
  simp only at h1 h2 ⊢
  have hl : (w ++ [j]).length * n = (m + 1) * n := by simp [h1]
  have hl' : w.length * n ≤ (m + 1) * n := Nat.mul_le_mul_right _ (by omega)
  have hw : ∀ i, (m + 1) * n ≤ i → Val i w := fun i hi =>
    val_of_reduced w (List.isChain_append.1 h2).1 i (hl'.trans hi)
  have hj : ∀ i, (m + 1) * n ≤ i → Val i (w ++ [j]) := fun i hi =>
    val_of_reduced _ h2 i (hl.le.trans hi)
  have hne : w ++ [j] ≠ [] := by simp
  have h3 := JW_sum hG hs (hj i hi) (hj i' hi') hne hz hs1 hs2
  rw [← JW_reflect hRe hs (hw i hi) (hj i hi) (hw i' hi') (hj i' hi') hz hs1 hs2]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => l ≠ j)] at h3
  have h4 : Finset.univ.filter (fun l : Fin n => ¬ l ≠ j) = {j} := by
    ext l; simp
  rw [h4, Finset.sum_singleton] at h3
  exact eq_neg_of_add_eq_zero_left h3

theorem norm_levSum (hG : GoalResidue) (hRe : GoalReflect) (hs : Setup K q R ψ c r h) {i i' : ℕ}
    {z : ℂ} (hz : R + 1 ≤ ‖z‖) {s : ℝ} (hs1 : 1 < s) (hs2 : s < q) (m : ℕ) (hi : m * n ≤ i)
    (hi' : m * n ≤ i') :
    ‖levSum c r h ψ i i' z s m‖ = ‖levSum c r h ψ i i' z s 0‖ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : m * n ≤ (m + 1) * n := Nat.mul_le_mul_right _ (Nat.le_succ m)
    rw [levSum_succ hG hRe hs hi hi' hz hs1 hs2, norm_neg, RCLike.norm_conj,
      ih (hm.trans hi) (hm.trans hi')]

theorem levSum_zero (hG : GoalResidue) (hs : Setup K q R ψ c r h) (i i' : ℕ) {x : ℂ} (hx : R ≤ ‖x‖)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < q) :
    ‖levSum c r h ψ i i' (it h i x) s 0‖ = 2 * π * ‖it h i' x - it h i x‖ := by
  have h1 : levSum c r h ψ i i' (it h i x) s 0
      = ∑ j, JJ (it h i ∘ ψ j) (it h i' ∘ ψ j) (it h i x) s := by
    rw [levSum, lev_zero_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [JW, hc, cp_nil, List.length_nil, tw, Function.iterate_zero, Function.id_comp, id]
  rw [h1, sum_top hG hs (hs.tot i).diff (hs.tot i').diff (hs.onto i).injOn (hs.tot i).inf
    (hs.tot i').inf hx hs1 hs2, norm_neg, norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  simp

end IGBlueprint.Lib.N30_1FinKoebe
