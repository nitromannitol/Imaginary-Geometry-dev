import IGBlueprint.Lib.N78_FlfFinPath

/-!
# 78.1, the lift of the first path: one to one, and off the inner edge below the force

`Way`: a lift `β` of the piece of the path after the tip to the closed strip. `Way.inj`: it is one to one. `Way.base`: it does not come back to the
segment of the inner edge between two neighbouring translates of the force which holds its start. `Way.force`: it does not meet a translate of the
force. All three compare the logarithm of the reading with the line of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_FlfFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_1

variable {I : AnnularCut} {A : Curve} {f : ℝ → ℂ} {σ : ℝ → ℝ} {t₁ t₂ : ℝ} {m₁ m₂ : ℝ → ℝ} {β : ℝ → ℂ}

/-- A lift of the piece `[t₁, t₂]` of the path to the closed strip, from the inner edge. -/
structure Way (I : AnnularCut) (A : Curve) (t₁ t₂ : ℝ) (β : ℝ → ℂ) : Prop where
  lt : t₁ < t₂
  lt_one : t₂ < 1
  cont : ContinuousOn β (Icc 0 1)
  re : ∀ t ∈ Icc (0:ℝ) 1, (β t).re ∈ Icc 0 I.modulus
  start : (β 0).re = 0
  reads : ∀ t ∈ Icc (0:ℝ) 1, I.logPoint (β t) = A.run (t₁ + (t₂ - t₁) * t)
  free : ∀ u ∈ Icc (0:ℝ) 1, u ∈ closure {t | t ∈ Icc (0:ℝ) 1 ∧ β t ∈ I.openStrip}

theorem Way.time (W : Way I A t₁ t₂ β) (h : 0 < t₁) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : t₁ + (t₂ - t₁) * t ∈ Ioo (0:ℝ) 1 := by
  have h1 := sub_pos.2 W.lt
  have h2 : (t₂ - t₁) * t ≤ t₂ - t₁ := mul_le_of_le_one_right h1.le ht.2
  exact ⟨add_pos_of_pos_of_nonneg h (mul_nonneg h1.le ht.1), by linarith [W.lt_one]⟩

theorem Way.after (W : Way I A t₁ t₂ β) {t : ℝ} (ht : 0 < t) : t₁ < t₁ + (t₂ - t₁) * t :=
  lt_add_of_pos_right _ (mul_pos (sub_pos.2 W.lt) ht)

/-- The lift starts at a translate of the driver. -/
theorem Way.driver (W : Way I A t₁ t₂ β) (H : Setup I A f σ t₁) (K : Marks I m₁ m₂) :
    ∃ k : ℤ, β 0 = deck k (I.driver * Complex.I) := by
  have h0 : β 0 = ((β 0).im : ℂ) * Complex.I := Complex.ext (by simp [W.start]) (by simp)
  have h1 := W.reads 0 ⟨le_rfl, zero_le_one⟩
  rw [mul_zero, add_zero, h0] at h1
  obtain ⟨k, hk⟩ := H.tip_height K h1
  exact ⟨k, by rw [deck_axis, ← hk]; exact h0⟩

/-- All that is known of the logarithm on the banks and on the lift, with one number of turns `n` for the banks and `n + k` for the lift. -/
theorem Way.logs (W : Way I A t₁ t₂ β) (H : Setup I A f σ t₁) (K : Marks I m₁ m₂) {k : ℤ} (hk : β 0 = deck k (I.driver * Complex.I)) :
    ∃ (Λ : ℂ → ℂ) (n : ℤ), ContinuousOn Λ (Fine I) ∧ (∀ w ∈ Fine I, exp (Λ w) = value (I.logPoint w)) ∧
      (∀ w ∈ Fine I, ∀ j : ℤ, Λ (deck j w) = deck j (Λ w)) ∧
      (∀ y ∈ Icc I.driver I.force, I.logPoint (y * Complex.I) ≠ pt 0 →
        0 < m₁ y ∧ (y:ℂ) * Complex.I ∈ Fine I ∧ Λ (y * Complex.I) = deck n (f (σ (t₁ * m₁ y)))) ∧
      (∀ y ∈ Icc I.force (I.driver + fullTurn), I.logPoint (y * Complex.I) ≠ pt 0 →
        0 < m₂ y ∧ (y:ℂ) * Complex.I ∈ Fine I ∧ Λ (y * Complex.I) = deck (n + 1) (f (σ (t₁ * m₂ y)))) ∧
      ∀ t ∈ Icc (0:ℝ) 1, β t ∈ Fine I ∧ Λ (β t) = deck (n + k) (f (σ (t₁ + (t₂ - t₁) * t))) := by
  obtain ⟨Λ, hΛ, hΛe, hΛd⟩ := exists_log H.marked
  obtain ⟨n, hn, h1, h2⟩ := H.banks K hΛ hΛe hΛd
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hf, m, hm⟩ := along hΛ hΛe (S := Icc (0:ℝ) 1) isPreconnected_Icc (α := fun t => f (σ (t₁ + (t₂ - t₁) * t))) W.cont
    (H.cuts.line.cont.comp_continuousOn (H.cont.comp (by fun_prop) fun t ht => W.time H.mem.1 ht)) W.re fun t ht => by
      rw [W.reads t ht, H.run _ (W.time H.mem.1 ht)]
  have hdF : (I.driver : ℂ) * Complex.I ∈ Fine I := by
    have := fine_deck (hf 0 h0) (-k)
    rwa [hk, deck_deck, neg_add_cancel, deck_zero] at this
  have h3 := hm 0 h0
  rw [mul_zero, add_zero, hk, hΛd _ hdF, hn, deck_deck] at h3
  refine ⟨Λ, n, hΛ, hΛe, hΛd, h1, h2, fun t ht => ⟨hf t ht, ?_⟩⟩
  rw [add_comm n k, deck_inj_int h3]; exact hm t ht

/-- **The lift is one to one.** -/
theorem Way.inj (W : Way I A t₁ t₂ β) (H : Setup I A f σ t₁) (K : Marks I m₁ m₂) : InjOn β (Icc 0 1) := by
  obtain ⟨k, hk⟩ := W.driver H K
  obtain ⟨Λ, n, -, -, -, -, -, h⟩ := W.logs H K hk
  intro u hu v hv e
  have h1 := (h u hu).2
  rw [e, (h v hv).2] at h1
  have h2 := H.injTime (W.time H.mem.1 hv) (W.time H.mem.1 hu) (deck_inj _ h1)
  exact (mul_left_cancel₀ (sub_pos.2 W.lt).ne' (add_left_cancel h2)).symm

/-- **Off the segment** of the inner edge between the two translates of the force around the start. -/
theorem Way.base (W : Way I A t₁ t₂ β) (H : Setup I A f σ t₁) (K : Marks I m₁ m₂) {k : ℤ} (hk : β 0 = deck k (I.driver * Complex.I))
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) {y : ℝ} (hy : y ∈ Icc (I.force + fullTurn * k - fullTurn) (I.force + fullTurn * k)) :
    β u ≠ (y : ℂ) * Complex.I := by
  obtain ⟨Λ, n, -, -, hd, h1, h2, h⟩ := W.logs H K hk
  obtain ⟨hdf, hfd⟩ := H.lt
  have huI : u ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hu
  intro e
  -- the point of the inner edge which is read at the time `u`, on the first turn
  have key : ∀ j : ℤ, β u = deck j (((y - fullTurn * j : ℝ) : ℂ) * Complex.I) := fun j => by
    rw [deck_axis, e]; congr 2; ring
  have hne : ∀ j : ℤ, I.logPoint (((y - fullTurn * j : ℝ) : ℂ) * Complex.I) ≠ pt 0 := fun j => by
    rw [← logPoint_deck I j, ← key j]; exact (h u huI).1.2.1
  have hle : ∀ v ∈ Icc (0:ℝ) 1, 0 < v → t₁ * v = t₁ + (t₂ - t₁) * u → False := fun v hv _ e' => by
    have := W.after hu.1
    have := mul_le_of_le_one_right H.mem.1.le hv.2
    linarith
  rcases le_total I.driver (y - fullTurn * k) with hc | hc
  · have hyI : y - fullTurn * k ∈ Icc I.driver I.force := ⟨hc, by linarith [hy.2]⟩
    obtain ⟨hp, hF, hl⟩ := h1 _ hyI (hne k)
    have h3 := (h u huI).2
    rw [key k, hd _ hF, hl, deck_deck, add_comm k n] at h3
    exact hle _ (K.r1 _ hyI).1 hp (H.injTime (H.mul_mem ⟨hp, (K.r1 _ hyI).1.2⟩) (W.time H.mem.1 huI) (deck_inj _ h3))
  · have e1 : y - fullTurn * ((k - 1 : ℤ) : ℝ) = y - fullTurn * k + fullTurn := by push_cast; ring
    have hyI : y - fullTurn * ((k - 1 : ℤ) : ℝ) ∈ Icc I.force (I.driver + fullTurn) := by
      rw [e1]; exact ⟨by linarith [hy.1], by linarith⟩
    obtain ⟨hp, hF, hl⟩ := h2 _ hyI (hne (k - 1))
    have h3 := (h u huI).2
    rw [key (k - 1), hd _ hF, hl, deck_deck, show k - 1 + (n + 1) = n + k by ring] at h3
    exact hle _ (K.r2 _ hyI).1 hp (H.injTime (H.mul_mem ⟨hp, (K.r2 _ hyI).1.2⟩) (W.time H.mem.1 huI) (deck_inj _ h3))

end IGBlueprint.Lib.N78_FlfFin
