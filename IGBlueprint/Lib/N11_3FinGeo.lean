import IGBlueprint.Lib.N11_3FinSeg
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.S11BoxData

/-! # Node 11.3: the pieces of a path in the box

The three pieces of a path at the first visit of `w` and at the last visit of `v` before it, and the same pieces of the
reversed path. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1FinFin

local notation "I" => unitInterval

theorem frame_compact : IsCompact EndBox.frame := by
  have h : EndBox.frame = Icc (-4 : ℝ) 5 ×ℂ Icc (-4) 4 := by
    ext z
    simp only [EndBox.frame, Complex.mem_reProdIm, mem_ofPred_eq, abs_le, mem_Icc]
  rw [h]
  exact isCompact_Icc.reProdIm isCompact_Icc

variable {E : EndBox}

theorem line_closed (h : E.valid) (x : ℝ) : IsClosed (E.line x) := by
  have h1 : IsCompact {z ∈ EndBox.frame | z.re = x} := frame_compact.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  exact (h1.image_of_continuousOn (h.1.mono fun _ hz => hz.1)).isClosed

theorem v_closed (h : E.valid) : IsClosed E.v := line_closed h 0
theorem w_closed (h : E.valid) : IsClosed E.w := line_closed h 2

theorem vw_disjoint (h : E.valid) : Disjoint E.v E.w := by
  rw [disjoint_left]
  rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩ ⟨z', ⟨hz', h2⟩, e⟩
  have := h.2.1 hz' hz e
  rw [this, h0] at h2; norm_num at h2

variable {z : Curve} {F : ℝ → Sph} {T σ : ℝ}

/-- The pieces of the path: `T` is the first time in `w`, `σ` is the last time in `v` before `T`. -/
structure Cut (E : EndBox) (z : Curve) (T σ : ℝ) : Prop where
  T_mem : T ∈ I
  σ_mem : σ ∈ Icc 0 T
  toW : E.toW z = seg z.run 0 T
  cross : E.crossing z = seg z.run σ T
  toV : E.toV z = seg z.run 0 σ
  fromW : E.fromW z = seg z.run T 1
  w_off : ∀ s ∈ I, s < T → z.run s ∉ E.w
  v_off : ∀ s ∈ I, σ < s → s ≤ T → z.run s ∉ E.v

theorem run_cont (z : Curve) : ContinuousOn z.run I := N1_2.continuousOn_run z

theorem I0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

/-- Data of a cut from the times. -/
theorem Cut.of (hE : E.valid) (hT : T ∈ I) (hσ : σ ∈ Icc 0 T) (h1 : E.toW z = seg z.run 0 T)
    (h2 : ((E.toW z).rev).through E.v = seg z.run T σ) (h3 : ∀ s ∈ I, s < T → z.run s ∉ E.w)
    (h4 : ∀ s ∈ I, σ < s → s ≤ T → z.run s ∉ E.v) : Cut E z T σ := by
  have hz := run_cont z
  have hσI : σ ∈ I := ⟨hσ.1, hσ.2.trans hT.2⟩
  have hc : E.crossing z = seg z.run σ T := by
    unfold EndBox.crossing; rw [h2, seg_rev hz hT hσI]
  refine ⟨hT, hσ, h1, hc, ?_, ?_, h3, h4⟩
  · unfold EndBox.toV
    rw [hc, seg_rev hz hσI hT, h1, seg_rev hz I0 hT]
    obtain ⟨x, hx, e⟩ : ∃ x ∈ I, σ = T + (0 - T) * x := by
      rcases hT.1.eq_or_lt with h0 | h0
      · refine ⟨0, I0, ?_⟩
        rw [mul_zero, add_zero]; exact le_antisymm hσ.2 (h0 ▸ hσ.1)
      · refine ⟨(T - σ) / T, ⟨div_nonneg (sub_nonneg.2 hσ.2) h0.le, (div_le_one h0).2 (by linarith [hσ.1])⟩, ?_⟩
        rw [zero_sub, neg_mul, mul_div_cancel₀ _ h0.ne']; ring
    rw [e, seg_after hz hT I0 hx, ← e, seg_rev hz hσI I0]
  · unfold EndBox.fromW
    rw [h1]
    have e : T = 0 + (1 - 0) * T := by ring
    calc z.after (seg z.run 0 T) = (seg z.run 0 1).after (seg z.run 0 (0 + (1 - 0) * T)) := by rw [← seg_run z, ← e]
      _ = seg z.run T 1 := by rw [seg_after hz I0 I1 hT, ← e]

theorem exists_cut (hE : E.valid) (z : Curve) : ∃ T σ, Cut E z T σ ∧ (T < 1 → z.run T ∈ E.w) ∧ (0 < σ → z.run σ ∈ E.v) := by
  have hz := run_cont z
  obtain ⟨T, hT, a1, a2, a3⟩ := seg_through hz I0 I1 (w_closed hE)
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3
  have h1 : E.toW z = seg z.run 0 T := by unfold EndBox.toW; conv_lhs => rw [seg_run z, a3]
  obtain ⟨x, hx, b1, b2, b3⟩ := seg_through hz hT I0 (v_closed hE)
  have hσ : T + (0 - T) * x ∈ Icc 0 T := ⟨by nlinarith [hT.1, hx.2], by nlinarith [hT.1, hx.1]⟩
  have key : ∀ s ∈ I, T + (0 - T) * x < s → s ≤ T → z.run s ∉ E.v := fun s hs h2 h3 => by
    have hT0 : 0 < T := by
      rcases hT.1.eq_or_lt with h | h
      · rw [← h] at h2 h3; linarith
      · exact h
    have e : s = T + (0 - T) * ((T - s) / T) := by field_simp; ring
    have := b1 ((T - s) / T) ⟨div_nonneg (sub_nonneg.2 h3) hT0.le, (div_le_one hT0).2 (by linarith [hs.1])⟩
      (by rw [div_lt_iff₀ hT0]; nlinarith)
    rwa [← e] at this
  refine ⟨T, _, Cut.of hE hT hσ h1 (by rw [h1, seg_rev hz I0 hT, b3]) a1 key, a2, fun h => b2 ?_⟩
  rcases hx.2.eq_or_lt with h' | h'
  · rw [h'] at h; linarith
  · exact h'

/-! ### The identities for every path -/

theorem through_idem {A : Set Sph} (hA : IsClosed A) (z : Curve) : (z.through A).through A = z.through A := by
  have hz := run_cont z
  obtain ⟨T, hT, a1, a2, a3⟩ := seg_through hz I0 I1 hA
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3
  have h1 : z.through A = seg z.run 0 T := by conv_lhs => rw [seg_run z, a3]
  rw [h1]
  obtain ⟨x, hx, b1, b2, b3⟩ := seg_through hz I0 hT hA
  rw [b3]
  rcases hx.2.eq_or_lt with h | h
  · rw [h]; congr 1; ring
  rcases hT.1.eq_or_lt with h0 | h0
  · rw [← h0]; congr 1; ring
  · have h2 := b2 h
    have h3 : 0 + (T - 0) * x < T := by nlinarith
    exact absurd h2 (a1 _ (mid_mem I0 hT hx) h3)

theorem toW_idem (hE : E.valid) (z : Curve) : E.toW (E.toW z) = E.toW z := through_idem (w_closed hE) z

theorem crossing_toW (hE : E.valid) (z : Curve) : E.crossing (E.toW z) = E.crossing z := by
  unfold EndBox.crossing; rw [toW_idem hE]

theorem toV_toW (hE : E.valid) (z : Curve) : E.toV (E.toW z) = E.toV z := by
  unfold EndBox.toV; rw [toW_idem hE, crossing_toW hE]

theorem toV_join (hE : E.valid) (z : Curve) : (E.toV z).join (E.crossing z) = E.toW z := by
  obtain ⟨T, σ, c, -, -⟩ := exists_cut hE z
  rw [c.toV, c.cross, c.toW]
  have hT := c.T_mem
  rcases hT.1.eq_or_lt with h0 | h0
  · have h1 := c.σ_mem
    rw [← h0] at h1 ⊢
    exact seg_join (run_cont z) I0 I0 I0 (by simpa using h1)
  · refine seg_join (run_cont z) I0 hT (x := σ / T) ⟨div_nonneg c.σ_mem.1 h0.le, (div_le_one h0).2 c.σ_mem.2⟩ ?_
    field_simp; ring

theorem toW_join (hE : E.valid) (z : Curve) : (E.toW z).join (E.fromW z) = z := by
  obtain ⟨T, σ, c, -, -⟩ := exists_cut hE z
  rw [c.fromW, c.toW, seg_join (run_cont z) I0 I1 c.T_mem (by ring)]
  exact (seg_run z).symm

theorem fromW_start (hE : E.valid) (z : Curve) : (E.fromW z).start = (E.crossing z).finish ∧
    (E.fromW z).finish = z.finish ∧ (E.toW z).start = z.start := by
  obtain ⟨T, σ, c, -, -⟩ := exists_cut hE z
  have hσ : σ ∈ I := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hz := run_cont z
  rw [c.fromW, c.cross, c.toW, (seg_ends hz c.T_mem I1).1, (seg_ends hz hσ c.T_mem).2, (seg_ends hz c.T_mem I1).2,
    (seg_ends hz I0 c.T_mem).1]
  exact ⟨rfl, rfl, rfl⟩

/-! ### The two directions -/

variable {D : BoxData} {N : ℕ} {H : ℝ}

/-- The paths whose three pieces are allowed. -/
def Fwd (D : BoxData) : Set Curve := {z | D.front (D.box.toW z) ∧ D.small.follows (D.box.fromW z)}

/-- The reversed paths whose pieces are allowed. -/
def Bwd (D : BoxData) : Set Curve :=
  {y | D.rear (y.through D.box.v) ∧ D.outer.follows (y.after (y.through D.box.v))}

theorem lin_mem {a b s : ℝ} (hs : s ∈ Icc a b) : ∃ x ∈ I, s = b + (a - b) * x ∧ ∀ y ∈ I, y < x → s < b + (a - b) * y := by
  rcases (hs.1.trans hs.2).eq_or_lt with h | h
  · refine ⟨0, I0, ?_, fun y hy h => absurd hy.1 (not_le.2 h)⟩
    have := hs.1; have := hs.2
    linarith
  · have h0 : 0 < b - a := sub_pos.2 h
    have e : s = b + (a - b) * ((b - s) / (b - a)) := by field_simp; ring
    refine ⟨(b - s) / (b - a), ⟨div_nonneg (sub_nonneg.2 hs.2) h0.le, (div_le_one h0).2 (by linarith [hs.1])⟩, e, fun y _ hy => ?_⟩
    nlinarith

theorem lin_mem' {a b s : ℝ} (hs : s ∈ Icc a b) : ∃ x ∈ I, s = a + (b - a) * x ∧ ∀ y ∈ I, y < x → a + (b - a) * y < s := by
  obtain ⟨x, hx, e, h⟩ := lin_mem (a := -b) (b := -a) (s := -s) ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
  exact ⟨x, hx, by linarith, fun y hy hyx => by linarith [h y hy hyx]⟩

/-- The first hit downwards. -/
theorem hit_down (hF : ContinuousOn F I) {a b s : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Icc a b) {A : Set Sph}
    (hA : IsClosed A) (h1 : ∀ t ∈ I, s < t → t ≤ b → F t ∉ A) (h2 : F s ∈ A) : (seg F b a).through A = seg F b s := by
  obtain ⟨x, hx, e, h⟩ := lin_mem hs
  rw [e]
  refine seg_through_eq hF hb ha hA hx (fun y hy hyx => h1 _ (mid_mem hb ha hy) (h y hy hyx) ?_) (by rw [← e]; exact h2)
  nlinarith [hy.1, hs.1.trans hs.2]

/-- The first hit upwards. -/
theorem hit_up (hF : ContinuousOn F I) {a b s : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Icc a b) {A : Set Sph}
    (hA : IsClosed A) (h1 : ∀ t ∈ I, a ≤ t → t < s → F t ∉ A) (h2 : F s ∈ A) : (seg F a b).through A = seg F a s := by
  obtain ⟨x, hx, e, h⟩ := lin_mem' hs
  rw [e]
  refine seg_through_eq hF ha hb hA hx (fun y hy hyx => h1 _ (mid_mem ha hb hy) ?_ (h y hy hyx)) (by rw [← e]; exact h2)
  nlinarith [hy.1, hs.1.trans hs.2]

theorem rest_down (hF : ContinuousOn F I) {a b s : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Icc a b) :
    (seg F b a).after (seg F b s) = seg F s a := by
  obtain ⟨x, hx, e, -⟩ := lin_mem hs
  rw [e]; exact seg_after hF hb ha hx

theorem rest_up (hF : ContinuousOn F I) {a b s : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Icc a b) :
    (seg F a b).after (seg F a s) = seg F s b := by
  obtain ⟨x, hx, e, -⟩ := lin_mem' hs
  rw [e]; exact seg_after hF ha hb hx

theorem mem_seg (hF : ContinuousOn F I) {a b s : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Icc a b) :
    F s ∈ (seg F a b).trace ∧ F s ∈ (seg F b a).trace := by
  rw [seg_trace hF ha hb, seg_trace hF hb ha, uIcc_of_ge (hs.1.trans hs.2), uIcc_of_le (hs.1.trans hs.2)]
  exact ⟨mem_image_of_mem _ hs, mem_image_of_mem _ hs⟩

theorem fwd_bwd (hD : D.valid N H) {z : Curve} (h : z ∈ Fwd D) :
    z.rev ∈ Bwd D ∧ D.segment (z.rev.through D.box.v) = D.box.crossing z := by
  obtain ⟨⟨f1, f2, f3, f4, f5⟩, f6⟩ := h
  have hE := hD.1
  have hz := run_cont z
  obtain ⟨T, σ, c, -, -⟩ := exists_cut hE z
  have hT := c.T_mem
  have hσ : σ ∈ I := ⟨c.σ_mem.1, c.σ_mem.2.trans hT.2⟩
  rw [crossing_toW hE] at f3
  rw [toV_toW hE] at f4 f5
  have hTw : z.run T ∈ D.box.w := by rwa [c.toW, (seg_ends hz I0 hT).2] at f2
  have hσv : z.run σ ∈ D.box.v := by have := f5.1; rwa [c.toV, (seg_ends hz I0 hσ).2] at this
  have hoff : ∀ t ∈ I, σ < t → t ≤ 1 → z.run t ∉ D.box.v := fun t ht h1 _ h2 => by
    rcases le_total t T with h3 | h3
    · exact c.v_off t ht h1 h3 h2
    · refine disjoint_left.1 (hD.2.2.2.2.2.2.2.2.2.2.2.2.2 _ f6) ?_ h2
      rw [c.fromW]; exact (mem_seg hz hT I1 ⟨h3, ht.2⟩).1
  have e0 : z.rev = seg z.run 1 0 := by conv_lhs => rw [seg_run z, seg_rev hz I0 I1]
  have e1 : z.rev.through D.box.v = seg z.run 1 σ := by
    rw [e0]; exact hit_down hz I0 I1 ⟨hσ.1, hσ.2⟩ (v_closed hE) hoff hσv
  have e2 : D.segment (z.rev.through D.box.v) = D.box.crossing z := by
    unfold BoxData.segment
    rw [e1, seg_rev hz I1 hσ, c.cross]
    exact hit_up hz hσ I1 ⟨c.σ_mem.2, hT.2⟩ (w_closed hE) (fun t ht h1 h2 => c.w_off t ht h2) hTw
  refine ⟨⟨⟨(through_idem (v_closed hE) _).symm, ?_, ?_, ?_⟩, ?_⟩, e2⟩
  · rw [e1, (seg_ends hz I1 hσ).2]; exact hσv
  · exact (show D.segment (z.rev.through D.box.v) ∈ D.K by rw [e2]; exact f3)
  · show D.small.follows ((z.rev.through D.box.v).rev.after (D.segment (z.rev.through D.box.v)))
    rw [e2, e1, seg_rev hz I1 hσ, c.cross, rest_up hz hσ I1 ⟨c.σ_mem.2, hT.2⟩, ← c.fromW]
    exact f6
  · rw [e1, e0, rest_down hz I0 I1 ⟨hσ.1, hσ.2⟩, ← seg_rev hz I0 hσ, ← c.toV]
    exact f4

theorem bwd_fwd (hD : D.valid N H) {z : Curve} (h : z.rev ∈ Bwd D) : z ∈ Fwd D := by
  obtain ⟨⟨-, r2, r3, r4⟩, r5⟩ := h
  have hE := hD.1
  have hz := run_cont z
  have e0 : z.rev = seg z.run 1 0 := by conv_lhs => rw [seg_run z, seg_rev hz I0 I1]
  obtain ⟨x, hx, a1, a2, a3⟩ := seg_through hz I1 I0 (v_closed hE)
  set σ := 1 + (0 - 1) * x with hσd
  have hσ : σ ∈ I := mid_mem I1 I0 hx
  have e1 : z.rev.through D.box.v = seg z.run 1 σ := by rw [e0, a3]
  rw [e1] at r2 r3 r4 r5
  rw [seg_rev hz I1 hσ] at r3 r4
  rw [e0, rest_down hz I0 I1 ⟨hσ.1, hσ.2⟩] at r5
  rw [(seg_ends hz I1 hσ).2] at r2
  obtain ⟨x', hx', b1, b2, b3⟩ := seg_through hz hσ I1 (w_closed hE)
  set T := σ + (1 - σ) * x' with hTd
  have hT : T ∈ I := mid_mem hσ I1 hx'
  have hσT : σ ≤ T := by nlinarith [hx'.1, hσ.2]
  rw [b3] at r3 r4
  rw [rest_up hz hσ I1 ⟨hσT, hT.2⟩] at r4
  have hac := hD.2.2.2.2.2.2.2.1 _ r3
  have hTw : z.run T ∈ D.box.w := by have := hac.2.2.1; rwa [(seg_ends hz hσ hT).2] at this
  have hwo : ∀ t ∈ I, 0 ≤ t → t < T → z.run t ∉ D.box.w := fun t ht _ h1 h2 => by
    rcases le_total t σ with h3 | h3
    · refine disjoint_left.1 (hD.2.2.2.2.2.2.2.2.2.2.2.1 _ r5) ?_ h2
      exact (mem_seg hz I0 hσ ⟨ht.1, h3⟩).2
    · obtain ⟨y, hy, e⟩ := lin_mem' (show t ∈ Icc σ 1 from ⟨h3, ht.2⟩)
      refine b1 y hy ?_ (by rw [← e.1]; exact h2)
      by_contra h4
      have : x' ≤ y := not_lt.1 h4
      have h5 := e.1
      nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hσ.2)]
  have hvo : ∀ t ∈ I, σ < t → t ≤ T → z.run t ∉ D.box.v := fun t ht h1 _ h2 => by
    obtain ⟨y, hy, e⟩ := lin_mem (show t ∈ Icc 0 1 from ht)
    refine a1 y hy ?_ (by rw [← e.1]; exact h2)
    have h5 := e.1
    by_contra h4
    have : x ≤ y := not_lt.1 h4
    linarith
  have c1 : D.box.toW z = seg z.run 0 T := by
    unfold EndBox.toW
    conv_lhs => rw [seg_run z]
    have := hit_up hz I0 I1 ⟨hT.1, hT.2⟩ (w_closed hE) hwo hTw
    rw [← seg_run z] at this ⊢; exact this
  have c2 : (D.box.toW z).rev.through D.box.v = seg z.run T σ := by
    rw [c1, seg_rev hz I0 hT]
    exact hit_down hz I0 hT ⟨hσ.1, hσT⟩ (v_closed hE) hvo r2
  have c := Cut.of hE hT ⟨hσ.1, hσT⟩ c1 c2 (fun t ht h => hwo t ht ht.1 h) hvo
  have e4 : (D.box.toV z).rev = seg z.run σ 0 := by rw [c.toV, seg_rev hz I0 hσ]
  refine ⟨⟨(toW_idem hE z).symm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [c1, (seg_ends hz I0 hT).2]; exact hTw
  · rw [crossing_toW hE, c.cross]; exact r3
  · rw [toV_toW hE, e4]; exact r5
  · rw [toV_toW hE]
    have := hD.2.2.2.2.2.2.2.2.2.2.2.2.1 _ r5 (by rw [(seg_ends hz hσ I0).1]; exact r2)
    rwa [seg_rev hz hσ I0, ← c.toV] at this
  · rw [c.fromW]; exact r4

end IGBlueprint.Lib.N11_3Fin
