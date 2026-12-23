import IGBlueprint.Lib.N40_4FinFrc
import IGBlueprint.Lib.N29_8FinSamp

/-!
# Node 40.4, one fibre: the mean of the forces of a word from its boundary values

`mean_word`: let `n` be harmonic off the hull at the time `s`, with slow growth. If near the tip `n` has the values `-λ`, `λ`
(read with the argument of the chart, off a finite set), and at the free points the heights of the word, then `n` is the mean of the forces.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N26_2 (chartBound)
open InteractingSLE

variable {X : HalfPath} {s : ℝ≥0}

theorem edge_le_mark (ha : X.valid) {d : Side} {x : ℝ} : d.sign * X.edge d s ≤ d.sign * X.mark d x s ∨ d.sign * x < 0 := by
  by_cases h0 : d.sign * x < 0
  · exact Or.inr h0
  left
  rcases lt_or_ge (X.extent d s) (d.sign * x) with h | h
  · rw [mark_of_free ha h, (edge_sInf ha).2]
    refine csInf_le (edge_sInf ha).1 ⟨d.sign * x, h, ?_⟩
    show d.sign * Bv X s (d.sign * (d.sign * x)) = _
    rw [sgn_mul]
  · have h1 : |x| = d.sign * x := by rw [← abs_of_nonneg (not_lt.1 h0), abs_mul, abs_sign, one_mul]
    unfold HalfPath.mark
    rw [ite_eq_left (by rw [h1]; exact h)]

theorem Bv_lt (ha : X.valid) {d : Side} {x y : ℝ} (hx : X.extent d s < d.sign * x) (hxy : d.sign * x < d.sign * y) :
    d.sign * Bv X s x < d.sign * Bv X s y := by
  have hy := hx.trans hxy
  have hfr : ∀ x : ℝ, X.extent d s < d.sign * x → ∃ ρ > 0, Disjoint (ball (x : ℂ) ρ) (Kf X s) := fun x hx => free ha hx
  rcases sign_or d with hs | hs
  · have := N29_3R.strictMonoOn_bv (hull ha s) (mapOut ha s) (convex_Ioi (X.extent d s))
      (fun x hx => hfr x (by rw [hs, one_mul]; exact hx))
    rw [hs, one_mul] at hx hy; rw [hs, one_mul, one_mul] at hxy ⊢
    exact this hx hy hxy
  · have := N29_3R.strictMonoOn_bv (hull ha s) (mapOut ha s) (convex_Iio (-X.extent d s))
      (fun x hx => hfr x (by rw [hs, neg_one_mul]; have : x < -_ := hx; linarith))
    rw [hs, neg_one_mul] at hx hy; rw [hs, neg_one_mul, neg_one_mul, neg_lt_neg_iff] at hxy ⊢
    exact this (show y < _ by linarith) (show x < _ by linarith) hxy

/-- A mark lies before the image of a free point exactly when it lies before the point. -/
theorem mark_lt_Bv (ha : X.valid) {d : Side} {x u : ℝ} (hx : 0 ≤ d.sign * x) (hu : X.extent d s < d.sign * u)
    (hne : Bv X s u ≠ X.mark d x s) : d.sign * X.mark d x s < d.sign * Bv X s u ↔ d.sign * x < d.sign * u := by
  rcases lt_or_ge (X.extent d s) (d.sign * x) with h | h
  · rw [mark_of_free ha h] at hne ⊢
    constructor
    · intro h1
      rcases lt_trichotomy (d.sign * x) (d.sign * u) with h2 | h2 | h2
      · exact h2
      · have : x = u := by rw [← sgn_mul (s := d) (x := x), h2, sgn_mul]
        rw [this] at h1; exact absurd h1 (lt_irrefl _)
      · exact absurd (Bv_lt ha hu h2) h1.not_gt
    · exact Bv_lt ha h
  · refine ⟨fun _ => h.trans_lt hu, fun _ => ?_⟩
    have h1 : |x| = d.sign * x := by rw [← abs_of_nonneg hx, abs_mul, abs_sign, one_mul]
    have e : X.mark d x s = X.edge d s := by unfold HalfPath.mark; rw [ite_eq_left (by rw [h1]; exact h)]
    rw [e] at hne ⊢
    refine lt_of_le_of_ne ?_ fun h2 => hne ?_
    · rw [(edge_sInf ha).2]
      refine csInf_le (edge_sInf ha).1 ⟨d.sign * u, hu, ?_⟩
      show d.sign * Bv X s (d.sign * (d.sign * u)) = _
      rw [sgn_mul]
    · have := congrArg (d.sign * ·) h2
      simpa only [sgn_mul] using this.symm

variable {q : ℝ} {w : Word} {W : ℝ}

theorem bR_eq (q : ℝ) (w : Word) : bR q w = lam q * (1 + ∑ i, w.ρR i) := by
  show π * _ / Real.sqrt q = π / Real.sqrt q * _
  ring

/-- Between the edges the step part is `-λ` to the left of the driver and `λ` to the right. -/
theorem stv_mid (ha : X.valid) (hw : w.ordered) {x : ℝ} (h1 : X.edge .left s < x) (h2 : x < X.edge .right s) :
    stv X s q w (bR q w) W x = if x < W then -lam q else lam q := by
  have hl : ∀ i, ¬ x < X.mark .left (w.xL i) s := fun i h => by
    rcases edge_le_mark (s := s) ha (d := .left) (x := w.xL i) with h3 | h3
    · simp only [Side.sign] at h3; linarith
    · have := hw.2.1 i; simp only [Side.sign] at h3; linarith
  have hr : ∀ i, x < X.mark .right (w.xR i) s := fun i => by
    rcases edge_le_mark (s := s) ha (d := .right) (x := w.xR i) with h3 | h3
    · simp only [Side.sign] at h3; linarith
    · have := hw.2.2.2 i; simp only [Side.sign] at h3; linarith
  unfold stv
  simp only [ite_eq_right (hl _), ite_eq_left (hr _), bR_eq]
  split_ifs <;> simp <;> ring

/-- At the image of a free point the step part is the height of the word. -/
theorem stv_free (ha : X.valid) (hw : w.ordered) (hW : W ∈ Ioo (X.edge .left s) (X.edge .right s)) {d : Side} {u : ℝ}
    (hu : X.extent d s < d.sign * u) (hl : ∀ i, Bv X s u ≠ X.mark .left (w.xL i) s)
    (hr : ∀ i, Bv X s u ≠ X.mark .right (w.xR i) s) :
    stv X s q w (bR q w) W (Bv X s u) = w.heights q u := by
  have hu0 := (extent_nonneg ha d s).trans_lt hu
  have hL : ∀ i, X.mark .left (w.xL i) s ≤ X.edge .left s := fun i => by
    rcases edge_le_mark (s := s) ha (d := .left) (x := w.xL i) with h3 | h3
    · simp only [Side.sign] at h3; linarith
    · have := hw.2.1 i; simp only [Side.sign] at h3; linarith
  have hR : ∀ i, X.edge .right s ≤ X.mark .right (w.xR i) s := fun i => by
    rcases edge_le_mark (s := s) ha (d := .right) (x := w.xR i) with h3 | h3
    · simp only [Side.sign] at h3; linarith
    · have := hw.2.2.2 i; simp only [Side.sign] at h3; linarith
  have hed : d.sign * X.edge d s ≤ d.sign * Bv X s u := by
    rw [(edge_sInf ha).2]
    refine csInf_le (edge_sInf ha).1 ⟨d.sign * u, hu, ?_⟩
    show d.sign * Bv X s (d.sign * (d.sign * u)) = _
    rw [sgn_mul]
  have hpi : Real.pi / Real.sqrt q = lam q := rfl
  show _ = InteractingSLE.forceBoundaryData q w.ρL w.ρR w.xL w.xR u
  unfold stv InteractingSLE.forceBoundaryData
  simp only [Finset.sum_filter, hpi]
  cases d
  · simp only [Side.sign] at hed hu0 hu
    have h1 : u < 0 := by linarith
    have h2 : Bv X s u < W := by linarith [hW.1]
    have h3 : ∀ i, Bv X s u < X.mark .right (w.xR i) s := fun i => by linarith [hR i, hW.2]
    have h4 : ∀ i, (Bv X s u < X.mark .left (w.xL i) s) = (u < w.xL i) := fun i => by
      have := mark_lt_Bv ha (d := .left) (s := s) (x := w.xL i) (u := u) (by have := hw.2.1 i; simp only [Side.sign]; linarith)
        (by simp only [Side.sign]; exact hu) (hl i)
      simp only [Side.sign] at this
      exact propext ⟨fun h => by linarith [this.1 (by linarith)], fun h => by linarith [this.2 (by linarith)]⟩
    rw [ite_eq_left h1, ite_eq_left h2]
    simp only [ite_eq_left (h3 _), h4, bR_eq, mul_ite, mul_one, mul_zero]
    ring
  · simp only [Side.sign] at hed hu0 hu
    have h1 : ¬ u < 0 := by linarith
    have h2 : ¬ Bv X s u < W := by linarith [hW.2]
    have h3 : ∀ i, ¬ Bv X s u < X.mark .left (w.xL i) s := fun i => by linarith [hL i, hW.1, hW.2]
    have h4 : ∀ i, (Bv X s u < X.mark .right (w.xR i) s) = ¬ (w.xR i ≤ u) := fun i => by
      have h5 := mark_lt_Bv ha (d := .right) (s := s) (x := w.xR i) (u := u) (by have := hw.2.2.2 i; simp only [Side.sign]; linarith)
        (by simp only [Side.sign]; exact hu) (hr i)
      simp only [Side.sign, one_mul] at h5
      refine propext ⟨fun h h6 => ?_, fun h => ?_⟩
      · rcases h6.lt_or_eq with h7 | h7
        · exact absurd (h5.2 h7) h.not_gt
        · have := mark_of_free ha (s := .right) (t := s) (x := w.xR i) (by simp only [Side.sign]; rw [h7]; exact hu)
          rw [h7] at this
          exact hr i (by rw [h7]; exact this.symm)
      · exact lt_of_le_of_ne (not_lt.1 fun h6 => h (h5.1 h6).le) (hr i)
    rw [ite_eq_right h1, ite_eq_right h2]
    simp only [ite_eq_right (h3 _), h4, bR_eq, mul_ite, mul_one, mul_zero, Finset.sum_const_zero]
    have h5 : ∑ i, w.ρR i = (∑ i, if ¬ (w.xR i ≤ u) then w.ρR i else 0) + ∑ i, if w.xR i ≤ u then w.ρR i else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [h5]; ring

/-- **The mean from its boundary values.** -/
theorem mean_word (ha : X.valid) (hw : w.ordered) (hW : W ∈ Ioo (X.edge .left s) (X.edge .right s)) {n : ℂ → ℝ}
    {E : Set ℝ} (hE : E.Finite)
    (hn : InnerProductSpace.HarmonicOnNhd n (H \ Kf X s))
    (hg : ∀ g r, bankChart (H \ Kf X s) r g → chartBound (n ∘ g) r)
    (hm : ∀ x ∈ Ioo (X.edge .left s) (X.edge .right s), x ≠ W → x ∉ E →
      Tendsto (fun y => n (Fi X s y) + chi q * al X s y) (𝓝[H] (x : ℂ)) (𝓝 (if x < W then -lam q else lam q)))
    (hf : ∀ (d : Side) (u : ℝ), X.extent d s < d.sign * u → u ∉ w.marks →
      Tendsto n (𝓝[H] (u : ℂ)) (𝓝 (w.heights q u))) :
    ∀ v ∈ H \ Kf X s, n v = X.forceMean q w (bR q w) s W 0 v := by
  set S : Set ℝ := ({W, X.edge .left s, X.edge .right s} ∪ E) ∪ (range (fun i => X.mark .left (w.xL i) s) ∪
    range fun i => X.mark .right (w.xR i) s) with hS
  have hSf : S.Finite := ((by simp : ({W, X.edge .left s, X.edge .right s} : Set ℝ).Finite).union hE).union
    ((finite_range _).union (finite_range _))
  refine force_word ha q w (bR q w) W hSf hn hg fun x hx => ?_
  simp only [hS, mem_union, mem_insert_iff, mem_singleton_iff, mem_range, not_or, not_exists] at hx
  obtain ⟨⟨⟨a1, a2, a3⟩, aE⟩, a4, a5⟩ := hx
  have hst := stp_lim X s q w (bR q w) W a1 (fun i h => a4 i h.symm) (fun i h => a5 i h.symm)
  suffices h : Tendsto (fun y => n (Fi X s y) + chi q * al X s y) (𝓝[H] (x : ℂ)) (𝓝 (stv X s q w (bR q w) W x)) by
    have := h.sub hst; rwa [sub_self] at this
  have hout : ∀ d : Side, d.sign * X.edge d s < d.sign * x →
      Tendsto (fun y => n (Fi X s y) + chi q * al X s y) (𝓝[H] (x : ℂ)) (𝓝 (stv X s q w (bR q w) W x)) := fun d hx => by
    obtain ⟨u, hu, hue⟩ := exists_Bv ha hx
    have h1 : Fi X s x = u := by rw [← hue]; exact Fi_Bv ha hu
    have h2 := stv_free (q := q) (W := W) ha hw hW hu (fun i h => a4 i (by rw [← hue]; exact h.symm))
      (fun i h => a5 i (by rw [← hue]; exact h.symm))
    rw [hue] at h2
    have hu0 := (extent_nonneg ha d s).trans_lt hu
    have h3 : u ∉ w.marks := fun h => by
      have hu1 : u ≠ 0 := fun h => by rw [h, mul_zero] at hu0; exact lt_irrefl _ hu0
      simp only [Word.marks, InteractingSLE.forceJumpSet, mem_union, mem_insert_iff, mem_range] at h
      rcases h with h | ⟨i, h⟩ | ⟨i, h⟩
      · exact hu1 h
      · cases d
        · have := mark_of_free ha (s := .left) (t := s) (x := u) hu
          exact a4 i (by rw [h, this, hue])
        · have := hw.2.1 i; simp only [Side.sign] at hu0; linarith
      · cases d
        · have := hw.2.2.2 i; simp only [Side.sign] at hu0; linarith
        · have := mark_of_free ha (s := .right) (t := s) (x := u) hu
          exact a5 i (by rw [h, this, hue])
    have h5 : Tendsto (Fi X s) (𝓝[H] (x : ℂ)) (𝓝[H] (u : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨by
      rw [← h1]; exact Fi_lim ha s x, by
      filter_upwards [self_mem_nhdsWithin] with y hy using ((Fi_conf ha s).2.mapsTo hy).1⟩
    have h6 := ((hf d u hu h3).comp h5).add ((al_free ha hx).const_mul (chi q))
    rw [mul_zero, add_zero, ← h2] at h6
    exact h6
  rcases lt_or_gt_of_ne a2 with c | c
  · exact hout .left (by simp only [Side.sign]; linarith)
  rcases lt_or_gt_of_ne a3 with c' | c'
  · rw [stv_mid ha hw c c']; exact hm x ⟨c, c'⟩ a1 aE
  · exact hout .right (by simp only [Side.sign]; linarith)

end IGBlueprint.Lib.N40_4Fin
