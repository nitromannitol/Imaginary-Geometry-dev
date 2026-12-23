import IGBlueprint.Lib.N12_2FinRow
import IGBlueprint.Lib.N10_10Fin

/-!
# Node 12.2: the selection

* `reads`: almost surely the masks are safe, and each step which is good at a cut is seen and hidden there;
* `select`: deterministic, for one row: the first labels which fit form a compatible copy, and the row fits it;
* `selStep : SelStep S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem exists_first {n : ℕ} {P : Fin n → Prop} (h : ∃ i, P i) : ∃ i, IsFirst P i := by
  obtain ⟨i, h1, h2⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {i | P i} h
  exact ⟨i, h1, fun j hj hP => h2 j hP hj⟩

theorem fst_unique {n : ℕ} {P : Fin n → Prop} {i j : Fin n} (hi : IsFirst P i) (hj : IsFirst P j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.1 (hj.2 i h)
  · exact h
  · exact absurd hj.1 (hi.2 j h)

theorem unint_mono {w : Walks} {e : End} {R R' : ℝ} (h : R ≤ R') (hw : w.uninterrupted p e R) : w.uninterrupted p e R' :=
  fun s => Clauses.mono (near_anti h) (hw s)

/-- The update of row `j`. -/
def row (k : ℝ) (p : Profile) (X : Chain) (j : ℤ) : Update := (X.old j, (X j).walks p k, X.old (j + 1))

/-- What is known of a row at the levels of its two vertices. -/
structure RowOK (S : Sys k p) (D : ℝ) (a b : End → ℕ) (u : Update) : Prop where
  proper : u.draws.proper
  cu : central u.old (shields u.draws)
  cv : central u.new (shields u.draws)
  hid : ∀ e, u.draws.uninterrupted p e ((D + a e * S.L) / 2)
  ab : ∀ e, a e ≤ b e + 1 ∧ b e ≤ a e + 1
  ga : ∀ e, Labels.good (S.T e) e (D + a e * S.L) (u.old, shields u.draws, u.new)
  gb : ∀ e, Labels.good (S.T e) e (D + b e * S.L) (u.old, shields u.draws, u.new)

/-- **The selection in one row.** -/
theorem select (S : Sys k p) {D : ℝ} {a b : End → ℕ} {u : Update} (h : RowOK S D a b u) (hD : 82 * S.L ≤ D) :
    ∃ C : Copy S.A, S.Sel D a b u C ∧ C.compatible ∧ u ∈ S.fit D C ∧ u.old ∈ C.mTest S.L D false true := by
  have hL := S.hL
  have H : ∀ e, ∃ i j l, IsFirst (fun i => ((S.A e).mid i).fits e (D + a e * S.L) true u.old) i ∧
      IsFirst (fun j => ((S.A e).mid j).fits e (D + b e * S.L) true u.new) j ∧
      IsFirst (fun h => (S.A e).fits i h j (a e - min (a e) (b e)) (b e - min (a e) (b e)) ∧
        ∀ s, e.wallValue (p.wall s) ≠ 0 →
          ((S.A e).edge h s).fits e (max (D + a e * S.L) (D + b e * S.L)) false (walkArc u.draws s false)) l := by
    intro e
    have hab := h.ab e
    set m := min (a e) (b e) with hm
    have m1 : m ≤ a e := min_le_left _ _
    have m2 : m ≤ b e := min_le_right _ _
    have m3 : a e ≤ m + 1 := by omega
    have ha : D + m * S.L + ((a e - m : ℕ) : ℝ) * S.L = D + a e * S.L := by rw [Nat.cast_sub m1]; ring
    have hb : D + m * S.L + ((b e - m : ℕ) : ℝ) * S.L = D + b e * S.L := by rw [Nat.cast_sub m2]; ring
    have hc := S.ac e (D + m * S.L) (a e - m) (b e - m) (by omega) (by omega) (by omega)
    simp only [ha, hb] at hc
    have hu : u.draws.uninterrupted p e (D + m * S.L - 40 * S.L) := unint_mono (by
      have h1 : (a e : ℝ) ≤ m + 1 := by exact_mod_cast m3
      have h2 : (0 : ℝ) ≤ m := m.cast_nonneg
      nlinarith) (h.hid e)
    obtain ⟨h1, h2, h3⟩ := hc u.old u.draws u.new h.proper h.cu h.cv hu (h.ga e) (h.gb e)
    obtain ⟨i, hi⟩ := exists_first h1
    obtain ⟨j, hj⟩ := exists_first h2
    obtain ⟨l, hl, h4⟩ := h3 i j hi.1 hj.1
    obtain ⟨l', hl'⟩ := exists_first (P := fun h => (S.A e).fits i h j (a e - m) (b e - m) ∧
        ∀ s, e.wallValue (p.wall s) ≠ 0 →
          ((S.A e).edge h s).fits e (max (D + a e * S.L) (D + b e * S.L)) false (walkArc u.draws s false)) ⟨l, hl, h4.2⟩
    exact ⟨i, j, l', hi, hj, hl'⟩
  choose i j l h1 h2 h3 using H
  refine ⟨⟨i, l, j, a, b⟩, ⟨rfl, rfl, fun e => ⟨h1 e, h2 e, h3 e⟩⟩, fun e => ⟨(h.ab e).1, (h.ab e).2, (h3 e).1.1⟩,
    ⟨⟨h.cu.1, fun e => ?_⟩, ⟨h.proper, fun e => ⟨?_, (h3 e).1.2⟩⟩, ⟨h.cv.1, fun e => ?_⟩⟩, ⟨h.cu.1, fun e => (h1 e).1⟩⟩
  · exact (((S.av e).1 (i e)).2.2.2.2.2.2 rfl).2.2.2 _ (h1 e).1
  · refine unint_mono ?_ (h.hid e)
    have h4 : (D + a e * S.L) ≤ max (D + a e * S.L) (D + b e * S.L) := le_max_left _ _
    have h5 : 0 ≤ (a e : ℝ) * S.L := by positivity
    show (D + a e * S.L) / 2 ≤ max (D + a e * S.L) (D + b e * S.L) - 40 * S.L
    linarith
  · exact (((S.av e).1 (j e)).2.2.2.2.2.2 rfl).2.2.2 _ (h2 e).1

/-- The masks are safe almost surely. -/
theorem safe_ae (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) : ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ P, StripChain p k P →
    ∀ᵐ X ∂P, ∀ e, ((S.T e).mask p k e S.L D true X).safe := by
  obtain ⟨n, a, hv⟩ := S.tests
  have hs : 2 * Real.sqrt (1 / 4096) < 1 / 16 := by
    rw [show (1 / 4096 : ℝ) = (1 / 64) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have H : ∀ e, ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ P, StripChain p k P → ∀ᵐ X ∂P, ((S.T e).mask p k e S.L D true X).safe := by
    intro e
    obtain ⟨-, -, -, ⟨C, c, -, -, h⟩, -⟩ := N10_10Fin.n10_10_fix (S.T e) p k e S.L (1 / 4096) hp hw hk (hv e).2.2.2.2.2.2.1
      (hv e).2.2.2.2.2.2.2.1 (S.works e) (one_pos.trans_le S.hL) (by norm_num) hs
    obtain ⟨D₁, h1⟩ := eventually_atTop.1 h
    exact ⟨D₁, fun D hD P hP => (h1 D hD P hP true).2.1⟩
  choose D₁ h1 using H
  refine ⟨max (D₁ .bottom) (D₁ .top), fun D hD P hP => ?_⟩
  filter_upwards [h1 .bottom D ((le_max_left _ _).trans hD) P hP, h1 .top D ((le_max_right _ _).trans hD) P hP] with X a b
  intro e; cases e <;> assumption

/-- A step which meets the cut of one of its vertices is good there. -/
theorem good_at {S : Sys k p} {D : ℝ} {X : Chain} {e : End} (h : ((S.T e).mask p k e S.L D true X).safe) (j i : ℤ)
    (hi : i = j ∨ i = j - 1) : (S.T e).shown p k e S.L D (i, S.lev k p D true X j e) X ∧
      X.hidden p k i e ((D + S.lev k p D true X j e * S.L) / 2) := by
  have h1 : (S.T e).mask p k e S.L D true X (j, S.lev k p D true X j e) ≠ true := by
    rw [show (S.T e).mask p k e S.L D true X (j, S.lev k p D true X j e) = false from (h j).1]; decide
  rw [Ne, N10_10Fin.mask_true] at h1
  push Not at h1
  have h2 := h1 i (by rcases hi with rfl | rfl; exacts [Or.inr rfl, Or.inl rfl])
  unfold BandTests.bad BandTests.missing at h2
  push Not at h2
  exact h2

theorem row_ok (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) : ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ P, StripChain p k P →
    ∀ j : ℤ, ∀ᵐ X ∂P, RowOK S D (S.lev k p D true X j) (S.lev k p D true X (j + 1)) (row k p X j) := by
  obtain ⟨D₁, h1⟩ := safe_ae hk hp hw S
  refine ⟨D₁, fun D hD P hP j => ?_⟩
  filter_upwards [h1 D hD P hP, row_facts hk hp hw hP j] with X a ⟨b1, b2, b3, b4⟩
  exact ⟨b1, b2, b3, fun e => b4 e _ (good_at (a e) j j (Or.inl rfl)).2, fun e => ⟨(a e j).2.2, (a e j).2.1⟩,
    fun e => (good_at (a e) j j (Or.inl rfl)).1, fun e => (good_at (a e) (j + 1) j (Or.inr (by ring))).1⟩

/-- **The selection step.** -/
theorem selStep (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) : SelStep S := by
  intro A P hP
  obtain ⟨D₁, h1⟩ := row_ok hk hp hw S
  refine ⟨max D₁ (82 * S.L), fun D hD => ?_⟩
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  filter_upwards [h1 D hD1 P hP.1 0, h1 D hD1 P hP.1 (-1)] with X a b
  obtain ⟨C, c1, c2, c3, c4⟩ := select S a hD2
  obtain ⟨C', d1, d2, d3, -⟩ := select S b hD2
  refine ⟨C, c1, c2, c3, c4, C', d2, ?_, ?_, d3.2.1⟩
  · funext e
    exact fst_unique (d1.2.2 e).2.1 (c1.2.2 e).1
  · rw [d1.2.1, c1.1]; rfl

end IGBlueprint.Lib.N12_2Fin
