import IGBlueprint.Lib.N78_MvaDef

/-!
# Node 78.1: every clause passes from a set to a larger one

`Moved.*`: runs, walls and values under the real map `m`. `glue`: an integer which is the same on all compact parts of an interval.
`Follows.side`, `.start`, `.land`, `.join`, `.seed`: the clauses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

theorem bot_real (x : ℝ) : NeBot (𝓝[H] (x : ℂ)) :=
  mem_closure_iff_nhdsWithin_neBot.1 (by show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}; rw [Complex.closure_setOfPred_lt_im]; simp)

variable {q : ℝ} {S T : Set ℂ} {g g' : ℂ → ℝ} {φ ψ : ℂ → ℂ} {a b : ℂ → ℝ} {m : ℝ → ℝ} {s t s₁ t₁ : ℝ}

/-- The inverse of the real map. -/
theorem Moved.inv (M : Moved q S g g' φ a s₁ t₁ ψ b m) {u v : ℝ} (hu : s₁ ≤ u) (huv : u < v) (hv : v ≤ t₁) :
    ∃ ζ : ℝ → ℝ, ContinuousOn ζ (Ioo (m u) (m v)) ∧ StrictMonoOn ζ (Ioo (m u) (m v)) ∧ ∀ y ∈ Ioo (m u) (m v), ζ y ∈ Ioo u v ∧ m (ζ y) = y := by
  have hs : Icc u v ⊆ Icc s₁ t₁ := Icc_subset_Icc hu hv
  have hex : ∀ y : ℝ, ∃ x, y ∈ Ioo (m u) (m v) → x ∈ Ioo u v ∧ m x = y := fun y => by
    by_cases hy : y ∈ Ioo (m u) (m v)
    · obtain ⟨x, hx, e⟩ := intermediate_value_Ioo huv.le (M.cont.mono hs) hy
      exact ⟨x, fun _ => ⟨hx, e⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose ζ hζ using hex
  have hmono : StrictMonoOn ζ (Ioo (m u) (m v)) := fun y hy y' hy' h => by
    refine (M.mono.lt_iff_lt (hs (Ioo_subset_Icc_self (hζ y hy).1)) (hs (Ioo_subset_Icc_self (hζ y' hy').1))).1 ?_
    rwa [(hζ y hy).2, (hζ y' hy').2]
  refine ⟨ζ, fun y hy => ?_, hmono, hζ⟩
  refine (continuousAt_of_monotoneOn_of_image_mem_nhds hmono.monotoneOn (Ioo_mem_nhds hy.1 hy.2) ?_).continuousWithinAt
  refine mem_of_superset (Ioo_mem_nhds (hζ y hy).1.1 (hζ y hy).1.2) fun x hx => ?_
  have hmx : m x ∈ Ioo (m u) (m v) := ⟨M.mono (hs (left_mem_Icc.2 huv.le)) (hs (Ioo_subset_Icc_self hx)) hx.1,
    M.mono (hs (Ioo_subset_Icc_self hx)) (hs (right_mem_Icc.2 huv.le)) hx.2⟩
  exact ⟨m x, hmx, M.mono.injOn (hs (Ioo_subset_Icc_self (hζ _ hmx).1)) (hs (Ioo_subset_Icc_self hx)) (hζ _ hmx).2⟩

theorem Moved.lt (M : Moved q S g g' φ a s₁ t₁ ψ b m) {u v : ℝ} (hu : s₁ ≤ u) (huv : u < v) (hv : v ≤ t₁) : m u < m v :=
  M.mono ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ huv

theorem Moved.mem (M : Moved q S g g' φ a s₁ t₁ ψ b m) {u v x : ℝ} (hu : s₁ ≤ u) (hv : v ≤ t₁) (hx : x ∈ Ioo u v) : m x ∈ Ioo (m u) (m v) :=
  ⟨M.lt hu hx.1 (hx.2.le.trans hv), M.lt (hu.trans hx.1.le) hx.2 hv⟩

/-- A run along a line, seen from the chart of the smaller set. -/
theorem Moved.line (M : Moved q S g g' φ a s₁ t₁ ψ b m) {u v : ℝ} (hu : s₁ ≤ u) (huv : u < v) (hv : v ≤ t₁) {c : Curve} {τ : ℝ → ℝ}
    (h : OnLine φ c τ u v) : ∃ τ', OnLine ψ c τ' (m u) (m v) ∧ (StrictMonoOn τ (Ioo u v) → StrictMonoOn τ' (Ioo (m u) (m v))) ∧
      (StrictAntiOn τ (Ioo u v) → StrictAntiOn τ' (Ioo (m u) (m v))) := by
  obtain ⟨ζ, z1, z2, z3⟩ := M.inv hu huv hv
  have hm : MapsTo ζ (Ioo (m u) (m v)) (Ioo u v) := fun y hy => (z3 y hy).1
  refine ⟨τ ∘ ζ, ⟨h.1.comp z1 hm, fun y hy => ?_⟩, fun h' => h'.comp z2 hm, fun h' => h'.comp_strictMonoOn z2 hm⟩
  have h1 := M.same (ζ y) ⟨hu.trans_lt (hm hy).1, (hm hy).2.trans_le hv⟩
  rw [(z3 y hy).2] at h1
  rw [h1]
  exact h.2 _ (hm hy)

theorem Moved.fwd (M : Moved q S g g' φ a s₁ t₁ ψ b m) {u v : ℝ} (hu : s₁ ≤ u) (huv : u < v) (hv : v ≤ t₁) {c : Curve}
    (h : RunsFwd φ c u v) : RunsFwd ψ c (m u) (m v) := by
  obtain ⟨τ, h1, h2⟩ := h
  obtain ⟨τ', h3, h4, -⟩ := M.line hu huv hv h1
  exact ⟨τ', h3, h4 h2⟩

theorem Moved.bwd (M : Moved q S g g' φ a s₁ t₁ ψ b m) {u v : ℝ} (hu : s₁ ≤ u) (huv : u < v) (hv : v ≤ t₁) {c : Curve}
    (h : RunsBwd φ c u v) : RunsBwd ψ c (m u) (m v) := by
  obtain ⟨τ, h1, h2⟩ := h
  obtain ⟨τ', h3, -, h4⟩ := M.line hu huv hv h1
  exact ⟨τ', h3, h4 h2⟩

theorem Moved.wall (M : Moved q S g g' φ a s₁ t₁ ψ b m) {u v : ℝ} (hu : s₁ ≤ u) (huv : u < v) (hv : v ≤ t₁) {n : ℤ}
    (h : OnWall φ a u v n) : OnWall ψ b (m u) (m v) n := fun y hy => by
  obtain ⟨ζ, -, -, z3⟩ := M.inv hu huv hv
  obtain ⟨h1, h2⟩ := z3 y hy
  have h3 : ζ y ∈ Ioo s₁ t₁ := ⟨hu.trans_lt h1.1, h1.2.trans_le hv⟩
  have h4 := M.arg _ h3 _ (h _ h1).2
  have h5 := M.same _ h3
  rw [h2] at h4 h5
  exact ⟨by rw [h5]; exact (h _ h1).1, h4⟩

theorem Moved.hasVal (M : Moved q S g g' φ a s₁ t₁ ψ b m) {u v w : ℝ} (hu : s₁ ≤ u) (hv : v ≤ t₁) (h : HasVal q g ψ b (m u) (m v) w) :
    HasVal q g' φ a u v w := fun x hx => M.val x ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩ w (h _ (M.mem hu hv hx))

/-- A run of a line of trace in `S`, or in the wall. -/
theorem on_line {c : Curve} (hc : c.finiteTrace ⊆ S) {τ : ℝ → ℝ} (h : OnLine φ c τ s t) {x : ℝ} (hx : x ∈ Ioo s t) : φ (x : ℂ) ∈ S :=
  hc ⟨τ x, (h.2 x hx).2.1, (h.2 x hx).2.2.symm⟩

/-- Both sides of a point `x0`. -/
def Two (S : Set ℂ) (φ : ℂ → ℂ) (s x0 t : ℝ) : Prop := (∀ x ∈ Ioo s x0, φ (x : ℂ) ∈ S ∨ (φ (x : ℂ)).im = 0) ∧
  (φ (x0 : ℂ) ∈ S ∨ (φ (x0 : ℂ)).im = 0) ∧ ∀ x ∈ Ioo x0 t, φ (x : ℂ) ∈ S ∨ (φ (x : ℂ)).im = 0

theorem Two.all {x0 : ℝ} (h : Two S φ s x0 t) : ∀ x ∈ Ioo s t, φ (x : ℂ) ∈ S ∨ (φ (x : ℂ)).im = 0 := fun x hx => by
  rcases lt_trichotomy x x0 with h1 | rfl | h1
  · exact h.1 x ⟨hx.1, h1⟩
  · exact h.2.1
  · exact h.2.2 x ⟨h1, hx.2⟩

/-- The integer is the same on all compact parts. -/
theorem glue {Q : ℤ → ℝ → Prop} {N : ℝ → Prop} {r x0 : ℝ} (hr : r ∈ Ioo s t) (h0 : x0 ∈ Ioo s t) (hN : N r)
    (hu : ∀ k k', Q k r → Q k' r → k = k')
    (h : ∀ s₁ t₁, s < s₁ → s₁ < x0 → x0 < t₁ → t₁ < t → ∃ k, ∀ x ∈ Ioo s₁ t₁, N x → Q k x) : ∃ k, ∀ x ∈ Ioo s t, N x → Q k x := by
  have key : ∀ x ∈ Ioo s t, ∃ k, Q k r ∧ (N x → Q k x) := fun x hx => by
    obtain ⟨s₁, h1, h2⟩ := exists_between (lt_min hx.1 (lt_min hr.1 h0.1))
    obtain ⟨t₁, h3, h4⟩ := exists_between (max_lt hx.2 (max_lt hr.2 h0.2))
    simp only [lt_min_iff] at h2
    simp only [max_lt_iff] at h3
    obtain ⟨k, hk⟩ := h s₁ t₁ h1 h2.2.2 h3.2.2 h4
    exact ⟨k, hk r ⟨h2.2.1, h3.2.1⟩ hN, hk x ⟨h2.1, h3.1⟩⟩
  obtain ⟨k, hk, -⟩ := key r hr
  refine ⟨k, fun x hx hx' => ?_⟩
  obtain ⟨k', h1, h2⟩ := key x hx
  rw [hu k k' hk h1]
  exact h2 hx'

/-- The value determines the integer. -/
theorem int_uniq {A : ℤ → ℝ} (hA : ∀ k k' : ℤ, A k = A k' → k = k') {f : ℂ → ℝ} {x : ℝ} (k k' : ℤ)
    (h : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (A k))) (h' : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (A k'))) : k = k' := by
  have := bot_real x
  exact hA _ _ (tendsto_nhds_unique h h')

/-- Two values with one integer, before and after `x0`. -/
theorem glue_two {A B : ℤ → ℝ} (hA : ∀ k k' : ℤ, A k = A k' → k = k') {x0 : ℝ} (h1 : s < x0) (h2 : x0 < t)
    (h : ∀ s₁ t₁, s < s₁ → s₁ < x0 → x0 < t₁ → t₁ < t → ∃ k : ℤ, HasVal q g φ a s₁ x0 (A k) ∧ HasVal q g φ a x0 t₁ (B k)) :
    ∃ k : ℤ, HasVal q g φ a s x0 (A k) ∧ HasVal q g φ a x0 t (B k) := by
  obtain ⟨r, r1, r2⟩ := exists_between h1
  obtain ⟨k, hk⟩ := glue (N := fun x => x ≠ x0) (r := r) (x0 := x0)
    (Q := fun k x => Tendsto (fun u => g (φ u) - chi q * a u) (𝓝[H] (x : ℂ)) (𝓝 (if x < x0 then A k else B k)))
    ⟨r1, r2.trans h2⟩ ⟨h1, h2⟩ r2.ne (fun k k' a1 a2 => by
      simp only [ite_eq_left r2] at a1 a2
      exact int_uniq hA k k' a1 a2) fun s₁ t₁ a1 a2 a3 a4 => by
      obtain ⟨k, b1, b2⟩ := h s₁ t₁ a1 a2 a3 a4
      refine ⟨k, fun x hx hne => ?_⟩
      by_cases h3 : x < x0
      · simp only [ite_eq_left h3]; exact b1 x ⟨hx.1, h3⟩
      · simp only [h3, ite_false]; exact b2 x ⟨lt_of_le_of_ne (not_lt.1 h3) hne.symm, hx.2⟩
  refine ⟨k, fun x hx => ?_, fun x hx => ?_⟩
  · have h3 := hk x ⟨hx.1, hx.2.trans h2⟩ hx.2.ne
    simpa only [ite_eq_left hx.2] using h3
  · have h3 := hk x ⟨h1.trans hx.1, hx.2⟩ hx.1.ne'
    simpa only [not_lt.2 hx.1.le, ite_false] using h3

theorem glue_one {A : ℤ → ℝ} (hA : ∀ k k' : ℤ, A k = A k' → k = k') (hst : s < t)
    (h : ∀ s₁ t₁, s < s₁ → s₁ < t₁ → t₁ < t → ∃ k : ℤ, HasVal q g φ a s₁ t₁ (A k)) : ∃ k : ℤ, HasVal q g φ a s t (A k) := by
  obtain ⟨r, r1, r2⟩ := exists_between hst
  obtain ⟨k, hk⟩ := glue (N := fun _ => True) (r := r) (x0 := r)
    (Q := fun k x => Tendsto (fun u => g (φ u) - chi q * a u) (𝓝[H] (x : ℂ)) (𝓝 (A k)))
    ⟨r1, r2⟩ ⟨r1, r2⟩ trivial (fun k k' => int_uniq hA k k') fun s₁ t₁ a1 a2 a3 a4 => by
      obtain ⟨k, b1⟩ := h s₁ t₁ a1 (a2.trans a3) a4
      exact ⟨k, fun x hx _ => b1 x hx⟩
  exact ⟨k, fun x hx => hk x hx trivial⟩

end IGBlueprint.Lib.N78_Mva
