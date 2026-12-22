import IGBlueprint.Lib.N10_7FinBot

/-!
# Node 10.7: the first piece near its launching point

`cut_line`, `cut_path`: the part of the arc at the tested end between two levels, when the first piece is a
connector and when it is a path that does not come back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub)

variable {D : SphereMap} {T : ℝ ≃o ℝ} {p : Pass}

theorem val_before {u : Wall} {x : ℝ} (h : ∀ i ∈ u.steps, x < i.1) : u.val x = u.bottom := by
  rw [val_eq]
  have : (u.steps.map fun m => if m.1 ≤ x then m.2 else 0) = u.steps.map fun _ => (0 : ℝ) :=
    List.map_congr_left fun m hm => ite_eq_right (not_le.2 (h m hm))
  rw [this]
  simp

/-- The marks ahead of the first cursor are the steps of the wall. -/
theorem first_marks (hu : p.data.valid) {x : ℝ} (hx : x ∈ (p.cursor 0).w.sites p.side)
    (h : 0 < p.side.sign * x) : ∃ i ∈ p.data.steps, x = p.side.sign * i.1 := by
  obtain ⟨i, hi, -, e⟩ := (pos_zero hu).fwd x hx h
  exact ⟨i, hi, realPt_inj e⟩

theorem line_first (hu : p.data.valid) (hr : ¬ (p.cursor 0).w.ready) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i ∈ p.data.steps, x ≤ i.1) :
    realPt (p.side.sign * x) ∈ (pieceOf p.k p.side (p.cursor 0)).trace := by
  unfold pieceOf
  rw [ite_eq_right hr]
  split_ifs with hE
  · rw [rim_trace]; exact rim_real (by rwa [sgn])
  · have h1 := mem_ahead.1 (nextMark_spec hE).1
    obtain ⟨i, hi, e⟩ := first_marks hu h1.1 h1.2
    rw [(trav_translate h1.2).2.2]
    refine ⟨_, ⟨by rwa [sgn], ?_⟩, rfl⟩
    rw [sgn, e, sgn]
    exact h i hi

theorem isCompact_seg (σ : ℝ) (x : ℝ) : IsCompact ((fun z : ℝ => realPt (σ * z)) '' Icc 0 x) :=
  isCompact_Icc.image (ChartChoice.continuous_realPt.comp (continuous_const.mul continuous_id))

/-- **The first piece is a connector.** -/
theorem cut_line (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hD : Dsk p.side D T) {m : ℕ}
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true)
    (hr : ¬ (p.cursor 0).w.ready) (hm : ∀ i ∈ p.data.steps, T 1 ≤ i.1) {a b : ℝ} (ha : 0 < a)
    (ha1 : a < 1) (hab : b ≤ a) (hhigh : ∀ n ≤ m, 0 < n → PieceHigh p D b n) :
    CutAt p D a b p.data.bottom ((fun z : ℝ => realPt (p.side.sign * z)) '' Icc 0 (T a)) := by
  have hTa : 0 < T a := by rw [← hD.t0]; exact T.strictMono ha
  have hTm : ∀ i ∈ p.data.steps, T a < i.1 := fun i hi => (T.strictMono ha1).trans_le (hm i hi)
  refine ⟨(isCompact_seg _ _).isClosed, isPreconnected_Icc.image _
    (ChartChoice.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousOn, ?_, ?_, ?_, ?_,
    ?_, Or.inl ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine (arc_pieces hk hu hR h0 h1).2 ⟨0, Nat.zero_le _, _, line_first hu hr hx.1 fun i hi =>
      hx.2.trans (hTm i hi).le, rfl⟩
  · exact ⟨0, ⟨le_rfl, hTa.le⟩, by simp [realPt_zero]⟩
  · refine ⟨_, ⟨T a, ⟨hTa.le, le_rfl⟩, rfl⟩, fun e => ?_⟩
    rw [← realPt_zero] at e
    exact mul_ne_zero (sign_ne _) hTa.ne' (realPt_inj e)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h2, h3⟩ := hD.of hx.1
    rw [h3, real_low h2]
    exact T.symm_apply_le.2 hx.2
  · intro q hq hqS
    obtain ⟨n, hn, y, hy, rfl⟩ := (arc_pieces hk hu hR h0 h1).1 hq
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have hrim := (N9_3Fin.piece_facts (k := p.k) (s := p.side) (fun h => hR 0
        (nd_le h0 (Nat.zero_le _)) h)).2.2 hr hy
      change D y ∉ _
      change y ∉ _ at hqS
      rcases rim_cases hrim with rfl | ⟨x, hx, rfl⟩
      · rw [hD.inf]; exact pole_lowC _
      · obtain ⟨h2, h3⟩ := hD.of hx
        rw [sgn] at h3
        rw [h3, real_low h2, not_le]
        refine lt_of_le_of_lt hab (T.lt_symm_apply.2 ?_)
        by_contra hc
        exact hqS ⟨_, ⟨hx, not_lt.1 hc⟩, by simp only [sgn]⟩
    · exact hhigh n hn hn0 y hy
  · rintro _ ⟨x, hx, rfl⟩ hne
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun e => hne (by simp [← e, realPt_zero])
    exact ⟨x, hx0, rfl, val_before fun i hi => hx.2.trans_lt (hTm i hi)⟩

/-- The path of the first piece splits between two levels. -/
def SplitAt (D : SphereMap) (γ : Curve) (a b : ℝ) : Prop :=
  ∃ t ∈ unitInterval, (∀ u ∈ Icc 0 t, D (γ.run u) ∈ lowC a) ∧ ∀ u ∈ Icc t 1, D (γ.run u) ∉ lowC b

/-- **The first piece is a path.** -/
theorem cut_path (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hz : D (pt 0) = pt 0) {m : ℕ}
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true)
    (hr : (p.cursor 0).w.ready) {a b : ℝ} (hb : 0 ≤ b) (hs : SplitAt D (pth p 0) a b)
    (hhigh : ∀ n ≤ m, 0 < n → PieceHigh p D b n) :
    ∃ S, CutAt p D a b 0 S := by
  obtain ⟨t, ht, ht1, ht2⟩ := hs
  have hF := hR 0 (nd_le h0 (Nat.zero_le _)) hr
  have hpc : pieceOf p.k p.side (p.cursor 0) = pth p 0 := by
    unfold pieceOf pth; simp only [hr, ite_true]
  have hrun : Continuous (pth p 0).run := N17_2Window.continuous_run _
  have hsub : (pth p 0).run '' Icc 0 t ⊆ (pth p 0).trace := image_mono (Icc_subset_Icc_right ht.2)
  refine ⟨(pth p 0).run '' Icc 0 t, (isCompact_Icc.image hrun).isClosed,
    isPreconnected_Icc.image _ hrun.continuousOn, fun q hq => ?_, ?_, ?_, ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
  · exact (arc_pieces hk hu hR h0 h1).2 ⟨0, Nat.zero_le _, q, by rw [hpc]; exact hsub hq, rfl⟩
  · exact ⟨0, ⟨le_rfl, ht.1⟩, hF.walk.start⟩
  · refine ⟨_, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩, fun e => ht2 t ⟨le_rfl, ht.2⟩ ?_⟩
    rw [e, hz]
    exact mem_lowC.2 (by simpa using hb)
  · rintro _ ⟨u, hu, rfl⟩
    exact ht1 u hu
  · intro q hq hqS
    obtain ⟨n, hn, y, hy, rfl⟩ := (arc_pieces hk hu hR h0 h1).1 hq
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [hpc] at hy
      obtain ⟨u, hu', rfl⟩ := hy
      refine ht2 u ⟨?_, hu'.2⟩
      by_contra hc
      exact hqS ⟨u, ⟨hu'.1, (not_le.1 hc).le⟩, rfl⟩
    · exact hhigh n hn hn0 y hy
  · intro x y hxy
    obtain ⟨z, hz, hz'⟩ := hF.thin x y hxy
    exact ⟨z, hz, fun h => hz' (hsub h)⟩

end IGBlueprint.Lib.N10_7Fin
