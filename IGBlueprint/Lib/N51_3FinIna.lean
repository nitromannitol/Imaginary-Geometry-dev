import IGBlueprint.Lib.N51_3FinClk
import IGBlueprint.Lib.N51_3FinSml
import IGBlueprint.Lib.N51_3FinTwb

/-!
# Node 51.3: the insertion of blocks into a curve

`Blk Z t C b`: at the dense places `t i` of the curve `Z` the loops `b i` are given, which fill the closures of the components `C i` of the
half-plane off `Z`. `fl` is the path with the loops inserted during the flat intervals of a clock; it is continuous since the components are small except for
finitely many (`fl_cont`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric

/-- The blocks at the places of a curve. -/
structure Blk (Z : Curve) (t : ℕ → ℝ) (C : ℕ → Region) (b : ℕ → Curve) : Prop where
  dns : closure (range t) = I
  same : ∀ i j, t i = t j ↔ C i = C j
  beq : ∀ i j, C i = C j → b i = b j
  tr : Z.trace ⊆ closure half
  fr : frontier half ⊆ Z.trace
  cell : ∀ i, ∃ x ∈ half \ Z.trace, C i = connectedComponentIn (half \ Z.trace) x
  beg : ∀ i, (b i).run 0 = Z.run (t i)
  fin : ∀ i, (b i).run 1 = Z.run (t i)
  btr : ∀ i, (b i).trace = closure (C i)
  once : ∀ i, ∀ s s' : ℝ, 0 ≤ s → s < s' → s' ≤ 1 → ∃ r ∈ Ioo s s', (b i).run r ∈ C i ∧ ∀ r' ∈ I, (b i).run r' = (b i).run r → r' = r

theorem run_gt (c : Curve) {t : ℝ} (ht : 1 < t) : c.run t = c.run 1 := by
  unfold Curve.run
  rw [dif_neg fun h => absurd h.2 (not_le.2 ht), if_neg (not_lt.2 (zero_le_one.trans ht.le)), dif_pos ⟨zero_le_one, le_rfl⟩]; rfl

theorem const_run (p : Sph) (t : ℝ) : (Curve.const p).run t = p := by
  have h : ∀ t ∈ I, (Curve.const p).run t = p := fun t ht => by
    have : (Curve.const p).run t ∈ (Curve.const p).trace := ⟨t, ht, rfl⟩
    rw [DefectA06.trace_const] at this; exact this
  rcases lt_or_ge t 0 with h1 | h1
  · rw [run_neg _ h1]; exact h 0 ⟨le_rfl, zero_le_one⟩
  · rcases le_or_gt t 1 with h2 | h2
    · exact h t ⟨h1, h2⟩
    · rw [run_gt _ h2]; exact h 1 ⟨zero_le_one, le_rfl⟩

/-- The loop at a place. -/
def bl (Z : Curve) (t : ℕ → ℝ) (b : ℕ → Curve) (x : ℝ) : Curve := if h : ∃ j, t j = x then b h.choose else Curve.const (Z.run x)

/-- The place in the flat interval. -/
def frq (L R : ℝ → ℝ) (x s : ℝ) : ℝ := (s - L x) / (R x - L x)

/-- The path with the loops. -/
def fl (Z : Curve) (t : ℕ → ℝ) (b : ℕ → Curve) (T L R : ℝ → ℝ) (s : ℝ) : Sph := (bl Z t b (T s)).run (frq L R (T s) s)

variable {Z : Curve} {t : ℕ → ℝ} {C : ℕ → Region} {b : ℕ → Curve} {T L R : ℝ → ℝ}

theorem Blk.mem (h : Blk Z t C b) (i : ℕ) : t i ∈ I := h.dns ▸ subset_closure (mem_range_self i)

theorem Blk.bl_eq (h : Blk Z t C b) (i : ℕ) : bl Z t b (t i) = b i := by
  have h1 : ∃ j, t j = t i := ⟨i, rfl⟩
  unfold bl
  rw [dif_pos h1]
  exact h.beq _ _ ((h.same _ _).1 h1.choose_spec)

theorem bl_no {x : ℝ} (hx : ¬ ∃ j, t j = x) : bl Z t b x = Curve.const (Z.run x) := dif_neg hx

theorem Blk.bl_ends (h : Blk Z t C b) (x : ℝ) : (bl Z t b x).run 0 = Z.run x ∧ (bl Z t b x).run 1 = Z.run x := by
  by_cases hx : ∃ j, t j = x
  · obtain ⟨j, rfl⟩ := hx
    rw [h.bl_eq]; exact ⟨h.beg j, h.fin j⟩
  · rw [bl_no hx]; exact ⟨const_run _ _, const_run _ _⟩

/-- Outside the flat interval the loop is at its root. -/
theorem Blk.out (h : Blk Z t C b) (hT : Clk t T L R) {x s : ℝ} (hx : x ∈ I) (hs : s ∉ Icc (L x) (R x)) : (bl Z t b x).run (frq L R x s) = Z.run x := by
  obtain ⟨h1, h2⟩ := h.bl_ends x
  unfold frq
  rcases (hT.rng x hx).2.1.eq_or_lt with h3 | h3
  · rw [h3, sub_self, div_zero]; exact h1
  · have h4 : 0 < R x - L x := by linarith
    by_cases h5 : s < L x
    · rw [run_neg _ (div_neg_of_neg_of_pos (by linarith) h4)]; exact h1
    · have h6 : R x < s := by by_contra! h6; exact hs ⟨not_lt.1 h5, h6⟩
      rw [run_gt _ ((one_lt_div h4).2 (by linarith))]; exact h2

theorem Blk.fl_near (h : Blk Z t C b) {s ε : ℝ} (hε : 0 ≤ ε) (hs : ∀ i, t i = T s → ∀ y ∈ closure (C i), ∀ y' ∈ closure (C i), dist y y' ≤ ε)
    (hfr : frq L R (T s) s ∈ I) : dist (fl Z t b T L R s) (Z.run (T s)) ≤ ε := by
  unfold fl
  by_cases hx : ∃ j, t j = T s
  · obtain ⟨j, hj⟩ := hx
    refine hs j hj _ ?_ _ ?_
    · rw [← hj, h.bl_eq, ← h.btr, hj]; exact ⟨_, hfr, rfl⟩
    · rw [← hj, ← h.beg, ← h.btr]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rw [bl_no hx, const_run, dist_self]; exact hε

theorem fr_mem (hT : Clk t T L R) {s : ℝ} (hs : s ∈ I) : frq L R (T s) s ∈ I := by
  obtain ⟨h1, h2⟩ := hT.mem s hs
  unfold frq
  rcases (h1.trans h2).eq_or_lt with h3 | h3
  · rw [h3, sub_self, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- The places of the large components are finite in number. -/
theorem Blk.fin_places (h : Blk Z t C b) {Φ : Set (Set Sph)} (hΦ : Φ.Finite) : {x | ∃ i, t i = x ∧ C i ∈ Φ}.Finite := by
  refine (hΦ.image fun V => if hV : ∃ i, C i = V then t hV.choose else 0).subset ?_
  rintro _ ⟨i, rfl, hi⟩
  have h1 : ∃ j, C j = C i := ⟨i, rfl⟩
  refine ⟨C i, hi, ?_⟩
  simp only [dif_pos h1]
  exact (h.same _ _).2 h1.choose_spec

/-- **The path with the loops is continuous.** -/
theorem Blk.fl_cont (h : Blk Z t C b) (hT : Clk t T L R) : ContinuousOn (fl Z t b T L R) I := by
  intro s0 hs0
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Φ, hΦ, hsm⟩ := cells_small h.tr h.fr (ε := ε / 4) (by linarith)
  set x0 := T s0 with hx0
  have hx0I := hT.maps s0 hs0
  have hB : ({x | ∃ i, t i = x ∧ C i ∈ Φ} \ {x0}).Finite := (h.fin_places hΦ).subset sdiff_subset
  have e1 : ∀ᶠ s in 𝓝[I] s0, T s ∉ {x | ∃ i, t i = x ∧ C i ∈ Φ} \ {x0} :=
    (hT.cont s0 hs0) (hB.isClosed.isOpen_compl.mem_nhds fun h' => h'.2 rfl)
  have e2 : ∀ᶠ s in 𝓝[I] s0, dist (Z.run (T s)) (Z.run x0) < ε / 4 :=
    (Metric.tendsto_nhds.1 ((N17_2Window.continuous_run Z).continuousAt.tendsto.comp (hT.cont s0 hs0)) _ (by linarith))
  have hG : Continuous fun s => (bl Z t b x0).run (frq L R x0 s) := (N17_2Window.continuous_run _).comp (by unfold frq; fun_prop)
  have e3 : ∀ᶠ s in 𝓝[I] s0, dist ((bl Z t b x0).run (frq L R x0 s)) ((bl Z t b x0).run (frq L R x0 s0)) < ε / 4 :=
    (Metric.tendsto_nhds.1 (hG.tendsto s0) _ (by linarith)).filter_mono nhdsWithin_le_nhds
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with s a1 a2 a3 hs
  by_cases hTs : T s = x0
  · have : fl Z t b T L R s = (bl Z t b x0).run (frq L R x0 s) := by unfold fl; rw [hTs]
    rw [this]; exact a3.trans (by linarith)
  · have b1 : dist (fl Z t b T L R s) (Z.run (T s)) ≤ ε / 4 := by
      refine h.fl_near (by linarith) (fun i hi => ?_) (fr_mem hT hs)
      obtain ⟨x, hx, hCx⟩ := h.cell i
      have h1 := hsm x hx (by rw [← hCx]; exact fun h' => a1 ⟨⟨i, hi, h'⟩, hTs⟩)
      rwa [← hCx] at h1
    have b2 : (bl Z t b x0).run (frq L R x0 s) = Z.run x0 := h.out hT hx0I fun h' => hTs ((hT.iff hs hx0I).2 h')
    rw [b2] at a3
    have b3 := dist_triangle (fl Z t b T L R s) (Z.run (T s)) (fl Z t b T L R s0)
    have b4 := dist_triangle (Z.run (T s)) (Z.run x0) (fl Z t b T L R s0)
    have b5 : dist (Z.run x0) (fl Z t b T L R s0) < ε / 4 := a3
    linarith

end IGBlueprint.Lib.N51_3Fin
