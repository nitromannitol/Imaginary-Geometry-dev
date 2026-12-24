import IGBlueprint.Lib.N11_3FinGeo

/-!
# Node 11.4, `ReadingsDown`: the times of a path at a box, and a spliced path

`F`, `G` are paths on the unit interval. `cut_times` and `box_times` turn the box readings of a curve into times of a
path and back; `splice` is the path which runs along `F` up to the time `s` and then along `G` from the time `s'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rdn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin

local notation "I" => unitInterval

variable {E : EndBox} {F G : ℝ → Sph} {s s' T : ℝ}

/-- The pieces of the path at the first `w` and at the last `v` before it. -/
theorem cut_times (hE : E.valid) (hF : ContinuousOn F I) : ∃ s T, s ∈ Icc 0 T ∧ T ∈ I ∧
    (∀ u ∈ I, u < T → F u ∉ E.w) ∧ (∀ u ∈ I, s < u → u ≤ T → F u ∉ E.v) ∧
    E.toW (seg F 0 1) = seg F 0 T ∧ E.crossing (seg F 0 1) = seg F s T ∧
    E.toV (seg F 0 1) = seg F 0 s ∧ E.fromW (seg F 0 1) = seg F T 1 := by
  obtain ⟨T, hT, a1, -, a3⟩ := seg_through hF I0 I1 (w_closed hE)
  simp only [sub_zero, one_mul, zero_add] at a1 a3
  have h1 : E.toW (seg F 0 1) = seg F 0 T := a3
  obtain ⟨x, hx, b1, -, b3⟩ := seg_through hF hT I0 (v_closed hE)
  set s := T + (0 - T) * x with hs
  have hsT : s ∈ Icc 0 T := ⟨by nlinarith [hT.1, hx.2], by nlinarith [hT.1, hx.1]⟩
  have hsI : s ∈ I := ⟨hsT.1, hsT.2.trans hT.2⟩
  have hc : E.crossing (seg F 0 1) = seg F s T := by
    unfold EndBox.crossing; rw [h1, seg_rev hF I0 hT, b3, seg_rev hF hT hsI]
  refine ⟨s, T, hsT, hT, a1, fun u hu h2 h3 => ?_, h1, hc, ?_, ?_⟩
  · have hT0 : 0 < T := lt_of_le_of_lt hsT.1 (h2.trans_le h3)
    have e : u = T + (0 - T) * ((T - u) / T) := by field_simp; ring
    have := b1 ((T - u) / T) ⟨div_nonneg (sub_nonneg.2 h3) hT0.le, (div_le_one hT0).2 (by linarith [hu.1])⟩
      (by rw [div_lt_iff₀ hT0]; nlinarith)
    rwa [← e] at this
  · unfold EndBox.toV
    rw [hc, h1, seg_rev hF I0 hT, seg_rev hF hsI hT, rest_down hF I0 hT hsT, seg_rev hF hsI I0]
  · unfold EndBox.fromW
    rw [h1, rest_up hF I0 I1 hT]

/-- The times of a passing path. -/
theorem passes_times (hE : E.valid) (hF : ContinuousOn F I) (hp : E.passes (seg F 0 1)) :
    ∃ s T, s ∈ Icc 0 T ∧ T ∈ I ∧ F s ∈ E.v ∧ F T ∈ E.w ∧ (∀ u ∈ I, u < T → F u ∉ E.w) ∧
      (∀ u ∈ I, s < u → F u ∉ E.v) ∧ E.toV (seg F 0 1) = seg F 0 s := by
  obtain ⟨s, T, hs, hT, a, b, h1, h2, h3, h4⟩ := cut_times hE hF
  have hsI : s ∈ I := ⟨hs.1, hs.2.trans hT.2⟩
  obtain ⟨p1, p2, -, p4⟩ := hp
  refine ⟨s, T, hs, hT, ?_, ?_, a, fun u hu h => ?_, h3⟩
  · have := p1.1
    rwa [h3, (seg_ends hF I0 hsI).2] at this
  · have := p2.2.2.1
    rwa [h2, (seg_ends hF hsI hT).2] at this
  · rcases le_or_gt u T with h' | h'
    · exact b u hu h h'
    · rw [h4] at p4
      refine disjoint_left.1 p4 ?_
      rw [seg_trace hF hT I1]
      exact ⟨u, mem_uIcc_of_le h'.le hu.2, rfl⟩

/-- The box readings from the times. -/
theorem box_times (hE : E.valid) (hF : ContinuousOn F I) (hs : s ∈ Icc 0 T) (hT : T ∈ I) (hv : F s ∈ E.v)
    (hw : F T ∈ E.w) (a : ∀ u ∈ I, u < T → F u ∉ E.w) (b : ∀ u ∈ I, s < u → F u ∉ E.v) :
    E.crossing (seg F 0 1) = seg F s T ∧ E.toV (seg F 0 1) = seg F 0 s ∧
      E.fromW (seg F 0 1) = seg F T 1 ∧ E.fromV (seg F 0 1) = seg F s 1 := by
  have hsI : s ∈ I := ⟨hs.1, hs.2.trans hT.2⟩
  have h1 : E.toW (seg F 0 1) = seg F 0 T := by
    have e : (0 : ℝ) + (1 - 0) * T = T := by ring
    have := seg_through_eq hF I0 I1 (w_closed hE) hT
      (fun y hy h => by rw [show (0 : ℝ) + (1 - 0) * y = y by ring]; exact a y hy h) (by rw [e]; exact hw)
    rwa [e] at this
  have hc : E.crossing (seg F 0 1) = seg F s T := by
    unfold EndBox.crossing
    rw [h1, seg_rev hF I0 hT, hit_down hF I0 hT hs (v_closed hE) (fun t ht h _ => b t ht h) hv, seg_rev hF hT hsI]
  have hV : E.toV (seg F 0 1) = seg F 0 s := by
    unfold EndBox.toV
    rw [hc, h1, seg_rev hF I0 hT, seg_rev hF hsI hT, rest_down hF I0 hT hs, seg_rev hF hsI I0]
  refine ⟨hc, hV, ?_, ?_⟩
  · unfold EndBox.fromW
    rw [h1, rest_up hF I0 I1 hT]
  · unfold EndBox.fromV
    rw [hV, rest_up hF I0 I1 hsI]

/-! ### The spliced path -/

/-- Along `F` up to the time `s`, then along `G` from the time `s'`. -/
def splice (F G : ℝ → Sph) (s s' : ℝ) (t : ℝ) : Sph :=
  if t ≤ 1 / 2 then F (s * (2 * t)) else G (s' + (1 - s') * (2 * t - 1))

/-- The clock of the second half. -/
def late (s' u : ℝ) : ℝ := (1 + (u - s') / (1 - s')) / 2

theorem mul_le_one' {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb1

theorem splice_low {t : ℝ} (ht : t ≤ 1 / 2) : splice F G s s' t = F (s * (2 * t)) := ite_eq_left ht

theorem splice_high (h : F s = G s') {t : ℝ} (ht : 1 / 2 ≤ t) :
    splice F G s s' t = G (s' + (1 - s') * (2 * t - 1)) := by
  rcases ht.eq_or_lt with e | e
  · rw [splice_low e.ge, ← e]
    norm_num
    exact h
  · exact ite_eq_right (not_le.2 e)

theorem late_mem (h1 : s' < 1) {u : ℝ} (hu : u ∈ Icc s' 1) : late s' u ∈ Icc (1 / 2 : ℝ) 1 := by
  have h : 0 < 1 - s' := by linarith
  have a : 0 ≤ (u - s') / (1 - s') := div_nonneg (by linarith [hu.1]) h.le
  have b : (u - s') / (1 - s') ≤ 1 := (div_le_one h).2 (by linarith [hu.2])
  constructor <;> unfold late <;> linarith

theorem late_val (h1 : s' < 1) (u : ℝ) : s' + (1 - s') * (2 * late s' u - 1) = u := by
  have h : 1 - s' ≠ 0 := by linarith
  unfold late
  field_simp
  ring

theorem splice_late (h : F s = G s') (h1 : s' < 1) {u : ℝ} (hu : u ∈ Icc s' 1) :
    splice F G s s' (late s' u) = G u := by
  rw [splice_high h (late_mem h1 hu).1, late_val h1]

theorem late_start (s' : ℝ) : late s' s' = 1 / 2 := by simp [late]

theorem late_end (h1 : s' < 1) : late s' 1 = 1 := by
  unfold late
  rw [div_self (by linarith : (1 : ℝ) - s' ≠ 0)]; norm_num

theorem exists_late (h1 : s' < 1) {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) : ∃ u ∈ Icc s' 1, late s' u = t := by
  refine ⟨s' + (1 - s') * (2 * t - 1), ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ?_⟩
  have h : 1 - s' ≠ 0 := by linarith
  unfold late
  field_simp
  ring

theorem late_lt (h1 : s' < 1) {u v : ℝ} : late s' u < late s' v ↔ u < v := by
  have h : 0 < 1 - s' := by linarith
  unfold late
  rw [div_lt_div_iff_of_pos_right two_pos, add_lt_add_iff_left, div_lt_div_iff_of_pos_right h, sub_lt_sub_iff_right]

theorem splice_seg_low (F G : ℝ → Sph) (s s' : ℝ) : seg (splice F G s s') 0 (1 / 2) = seg F 0 s := by
  refine N5_2.ofFun_congr fun x hx => ?_
  show splice F G s s' (0 + (1 / 2 - 0) * x) = F (0 + (s - 0) * x)
  rw [splice_low (by nlinarith [hx.2])]
  congr 1; ring

theorem splice_seg_late (h : F s = G s') (h1 : s' < 1) {u v : ℝ} (hu : u ∈ Icc s' 1) (hv : v ∈ Icc s' 1) :
    seg (splice F G s s') (late s' u) (late s' v) = seg G u v := by
  refine N5_2.ofFun_congr fun x hx => ?_
  show splice F G s s' (late s' u + (late s' v - late s' u) * x) = G (u + (v - u) * x)
  have e : late s' u + (late s' v - late s' u) * x = late s' (u + (v - u) * x) := by
    unfold late
    have h2 : 1 - s' ≠ 0 := by linarith
    field_simp
    ring
  rw [e, splice_late h h1]
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hv.1) hx.1, mul_nonneg (sub_nonneg.2 hu.1) (sub_nonneg.2 hx.2)],
    by nlinarith [mul_nonneg (sub_nonneg.2 hv.2) hx.1, mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hx.2)]⟩

theorem splice_cont (hF : ContinuousOn F I) (hG : ContinuousOn G I) (hs : s ∈ I) (hs' : s' ∈ I) (h : F s = G s') :
    ContinuousOn (splice F G s s') I := by
  have hsplit : I = Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have a : ContinuousOn (fun t => F (s * (2 * t))) (Icc (0 : ℝ) (1 / 2)) :=
    hF.comp (by fun_prop) fun t ht =>
      ⟨mul_nonneg hs.1 (by linarith [ht.1]), mul_le_one' hs.2 (by linarith [ht.1]) (by linarith [ht.2])⟩
  have b : ContinuousOn (fun t => G (s' + (1 - s') * (2 * t - 1))) (Icc (1 / 2 : ℝ) 1) :=
    hG.comp (by fun_prop) fun t ht =>
      mid_mem hs' I1 (x := 2 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hsplit]
  exact (a.congr fun t ht => splice_low ht.2).union_of_isClosed (b.congr fun t ht => splice_high h ht.1)
    isClosed_Icc isClosed_Icc

theorem splice_inj (hiF : InjOn F I) (hiG : InjOn G I) (hs : s ∈ I) (hs' : s' ∈ I) (h : F s = G s') (h0 : 0 < s)
    (h1 : s' < 1) (hx : ∀ u ∈ Icc 0 s, ∀ v ∈ Icc s' 1, F u = G v → v = s') : InjOn (splice F G s s') I := by
  have key : ∀ t ∈ I, ∀ r ∈ I, t ≤ 1 / 2 → 1 / 2 < r → splice F G s s' t ≠ splice F G s s' r := by
    intro t ht r hr h2 h3 e
    rw [splice_low h2, splice_high h h3.le] at e
    have hu : s * (2 * t) ∈ Icc 0 s := ⟨mul_nonneg h0.le (by linarith [ht.1]), by nlinarith⟩
    have h4 : 0 < (1 - s') * (2 * r - 1) := mul_pos (by linarith) (by linarith)
    have := hx _ hu _ ⟨by linarith, by nlinarith [hr.2]⟩ e
    linarith
  intro t ht r hr e
  rcases le_or_gt t (1 / 2) with h2 | h2 <;> rcases le_or_gt r (1 / 2) with h3 | h3
  · rw [splice_low h2, splice_low h3] at e
    have := hiF ⟨mul_nonneg h0.le (by linarith [ht.1]), mul_le_one' hs.2 (by linarith [ht.1]) (by linarith)⟩
      ⟨mul_nonneg h0.le (by linarith [hr.1]), mul_le_one' hs.2 (by linarith [hr.1]) (by linarith)⟩ e
    have := mul_left_cancel₀ h0.ne' this
    linarith
  · exact absurd e (key t ht r hr h2 h3)
  · exact absurd e.symm (key r hr t ht h3 h2)
  · rw [splice_high h h2.le, splice_high h h3.le] at e
    have := hiG (mid_mem hs' I1 (x := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩)
      (mid_mem hs' I1 (x := 2 * r - 1) ⟨by linarith, by linarith [hr.2]⟩) e
    have := mul_left_cancel₀ (sub_ne_zero.2 h1.ne') (add_left_cancel this)
    linarith

/-- **The spliced path passes the box**: the part before `v` is that of `F`, the part after it that of `G`. -/
theorem splice_passes (hE : E.valid) (hF : ContinuousOn F I) (hG : ContinuousOn G I) (hs : s ∈ I)
    (h : F s = G s') (h1 : s' < 1) (hp : E.passes (seg G 0 1))
    (hs' : s' ∈ I) {T' : ℝ} (hT : T' ∈ Icc s' 1) (hv : G s' ∈ E.v) (hw : G T' ∈ E.w)
    (a : ∀ u ∈ I, u < T' → G u ∉ E.w) (b : ∀ u ∈ I, s' < u → G u ∉ E.v)
    (hoff : ∀ u ∈ Icc 0 s, F u ∉ E.w) (hext : E.exterior (seg F 0 s)) :
    E.passes (seg (splice F G s s') 0 1) ∧ E.toV (seg (splice F G s s') 0 1) = seg F 0 s ∧
      E.fromV (seg (splice F G s s') 0 1) = E.fromV (seg G 0 1) := by
  have hTI : T' ∈ I := ⟨hs'.1.trans hT.1, hT.2⟩
  have hss : s' ∈ Icc s' 1 := ⟨le_rfl, h1.le⟩
  have h11 : (1 : ℝ) ∈ Icc s' 1 := ⟨h1.le, le_rfl⟩
  have hc := splice_cont hF hG hs hs' h
  obtain ⟨g1, -, g3, g4⟩ := box_times hE hG ⟨hs'.1, hT.1⟩ hTI hv hw a b
  have hLT := late_mem h1 hT
  have half_v : splice F G s s' (1 / 2) ∈ E.v := by rw [← late_start s', splice_late h h1 hss]; exact hv
  obtain ⟨y1, y2, y3, y4⟩ := box_times hE hc (s := 1 / 2) (T := late s' T') ⟨by norm_num, hLT.1⟩
    ⟨by linarith [hLT.1], hLT.2⟩ half_v (by rw [splice_late h h1 hT]; exact hw)
    (fun u hu hlt => by
      rcases le_or_gt u (1 / 2) with h2 | h2
      · rw [splice_low h2]
        exact hoff _ ⟨mul_nonneg hs.1 (by linarith [hu.1]), by nlinarith [hs.1]⟩
      · obtain ⟨u', hu', rfl⟩ := exists_late h1 ⟨h2.le, hu.2⟩
        rw [splice_late h h1 hu']
        exact a _ ⟨hs'.1.trans hu'.1, hu'.2⟩ ((late_lt h1).1 hlt))
    (fun u hu hlt => by
      obtain ⟨u', hu', rfl⟩ := exists_late h1 ⟨hlt.le, hu.2⟩
      rw [splice_late h h1 hu']
      exact b _ ⟨hs'.1.trans hu'.1, hu'.2⟩ ((late_lt h1).1 (by rwa [late_start])))
  have e1 := splice_seg_late h h1 hss hT
  have e3 := splice_seg_late h h1 hT h11
  have e4 := splice_seg_late h h1 hss h11
  rw [late_start] at e1 e4
  rw [late_end h1] at e3 e4
  rw [splice_seg_low] at y2
  rw [e1, ← g1] at y1
  rw [e3, ← g3] at y3
  rw [e4, ← g4] at y4
  refine ⟨?_, y2, y4⟩
  unfold EndBox.passes
  rw [y1, y2, y3]
  exact ⟨hext, hp.2⟩

end IGBlueprint.Lib.N11_4Rdn
