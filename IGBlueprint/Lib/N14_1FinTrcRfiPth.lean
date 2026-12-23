import IGBlueprint.Lib.N14_1FinTrcRfiGlu

/-!
# Completions of a record, part 2: the path of the completed curve

`GluDat n G x S T E`: the curve `x` passes the boxes at the times `S`, `T`, and `E` are two new exterior pieces with the same tips.
`GluDat.path`: the path of the completed curve in the times of `x`.
* `GluDat.eq`: it is a path of `comp n E (reading n G x)`; `GluDat.inj`: it is injective; `GluDat.cross`: it passes the boxes at the old times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm oth)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- **Transport of a passage** to a curve with the same crossing. The proof does not name the clauses of `Pass` which speak only about the
crossing, so it also serves a definition with more such clauses. -/
theorem Pass.of_cross {B : EndBox} {U U' : Region} {X Y : Curve} (h : Pass B U X) (hc : B.crossing Y = B.crossing X)
    (he : B.exterior (B.toV Y)) (ho : (B.toV Y).trace ⊆ U') (hi : B.center (B.fromW Y)) (hv : Disjoint (B.fromW Y).trace B.v) :
    Pass B U' Y := by
  constructor
  all_goals first | assumption | (rw [hc]; cases h; assumption)

/-- The data of a completion. -/
structure GluDat (n : ℕ) (G : End → EndBox) (x : Curve) (S T : End → ℝ) (E : End → Curve) : Prop where
  valid : ∀ e, (G e).valid
  area : ∀ e, ∀ p ∈ (G e).area, ¬ high n p
  Spos : ∀ e, 0 < S e
  cr : ∀ e, Cross (G e) (pic n e x) (S e) (T e)
  ord : ∀ e, T e + S (oth e) ≤ 1
  xs : x.Simple
  Es : ∀ e, (E e).Simple
  Ef : ∀ e, (E e).finish = pic n e x (S e)
  El : ∀ e, ∀ p ∈ (E e).trace, low n p
  Ew : ∀ e, Disjoint (E e).trace (G e).w
  Em : ∀ e, ∀ s ∈ Ioc (S e) (1 - S (oth e)), pic n e x s ∉ (E e).trace

/-- The path of the completed curve. -/
def gpath (n : ℕ) (x : Curve) (S : End → ℝ) (E : End → Curve) (t : ℝ) : Sph :=
  if t ≤ S .bottom then ofP n .bottom ((E .bottom).run (t / S .bottom)) else
    if t ≤ 1 - S .top then x.run t else ofP n .top ((E .top).run ((1 - t) / S .top))

namespace GluDat
variable {n : ℕ} {G : End → EndBox} {x : Curve} {S T : End → ℝ} {E : End → Curve}
variable (h : GluDat n G x S T E)
include h

theorem ordS (e : End) : S e + S (oth e) ≤ 1 := by linarith [(h.cr e).ST, h.ord e]

theorem Sle (e : End) : S e ≤ 1 := by linarith [h.ordS e, h.Spos (oth e)]

theorem tip (e : End) : ofP n e ((E e).run 1) = x.run (tm e (S e)) := by
  have h1 : (E e).run 1 = pic n e x (S e) := h.Ef e
  rw [h1, pic_eq]; exact ofP_toP _ _ _

omit h in
theorem path_b {t : ℝ} (ht : t ≤ S .bottom) : gpath n x S E t = ofP n .bottom ((E .bottom).run (t / S .bottom)) := ite_eq_left ht

theorem path_m {t : ℝ} (h1 : S .bottom ≤ t) (h2 : t ≤ 1 - S .top) : gpath n x S E t = x.run t := by
  rcases h1.eq_or_lt with e | h3
  · rw [path_b e.ge, ← e, div_self (h.Spos _).ne', h.tip .bottom]; rfl
  · unfold gpath
    rw [ite_eq_right (not_le.2 h3), ite_eq_left h2]

theorem path_t {t : ℝ} (ht : 1 - S .top ≤ t) : gpath n x S E t = ofP n .top ((E .top).run ((1 - t) / S .top)) := by
  have h0 : S .bottom ≤ 1 - S .top := by have := h.ordS .bottom; simp only [oth] at this; linarith
  rcases ht.eq_or_lt with e | h3
  · rw [h.path_m (e ▸ h0) e.ge, ← e, sub_sub_cancel, div_self (h.Spos _).ne', h.tip .top]; rfl
  · unfold gpath
    rw [ite_eq_right (not_le.2 (h0.trans_lt h3)), ite_eq_right (not_le.2 h3)]

theorem cont : Continuous (gpath n x S E) := by
  have h0 : S .bottom ≤ 1 - S .top := by have := h.ordS .bottom; simp only [oth] at this; linarith
  have c1 := N17_2Window.continuous_run (E .bottom)
  have c2 := N17_2Window.continuous_run (E .top)
  refine Continuous.if_le ((ofP_cont n .bottom).comp (c1.comp (by fun_prop)))
    (Continuous.if_le (N17_2Window.continuous_run x) ((ofP_cont n .top).comp (c2.comp (by fun_prop))) continuous_id continuous_const
      fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
  · have ht : t = 1 - S .top := ht
    rw [ht]
    show _ = ofP n .top ((E .top).run ((1 - (1 - S .top)) / S .top))
    rw [sub_sub_cancel, div_self (h.Spos _).ne', h.tip .top]; rfl
  · have ht : t = S .bottom := ht
    rw [ht, ite_eq_left h0]
    show ofP n .bottom ((E .bottom).run (S .bottom / S .bottom)) = _
    rw [div_self (h.Spos _).ne', h.tip .bottom]; rfl

/-- The picture of the path before the tip. -/
theorem pic_ext (e : End) {s : ℝ} (hs : s ≤ S e) : picF n e (gpath n x S E) s = (E e).run (s / S e) := by
  unfold picF
  cases e
  · show toP n .bottom (gpath n x S E s) = _
    rw [path_b hs, toP_ofP]
  · show toP n .top (gpath n x S E (1 - s)) = _
    rw [h.path_t (by linarith), toP_ofP, sub_sub_cancel]

/-- The picture of the path between the tips. -/
theorem pic_mid (e : End) {s : ℝ} (h1 : S e ≤ s) (h2 : s ≤ 1 - S (oth e)) : picF n e (gpath n x S E) s = pic n e x s := by
  rw [pic_eq]
  unfold picF
  congr 1
  cases e
  · exact h.path_m h1 h2
  · exact h.path_m (t := 1 - s) (by simp only [oth] at h2; linarith) (by linarith)

/-- The picture of the path after the other tip is high. -/
theorem pic_far (e : End) {s : ℝ} (h1 : 1 - S (oth e) ≤ s) (h2 : s ≤ 1) : high n (picF n e (gpath n x S E) s) := by
  have e1 := picF_oth n (oth e) (gpath n x S E) (1 - s)
  rw [oth_oth, sub_sub_cancel, h.pic_ext (oth e) (by linarith)] at e1
  rw [e1]
  have := flip_high (n := n) (e := oth e) (h.El (oth e) _ ⟨(1 - s) / S (oth e), ⟨div_nonneg (by linarith) (h.Spos _).le,
    (div_le_one (h.Spos _)).2 (by linarith)⟩, rfl⟩)
  rw [oth_oth, show 2 * (n : ℝ) - n = n by ring] at this
  exact this

theorem div_mem (e : End) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ S e) : s / S e ∈ I :=
  ⟨div_nonneg h0 (h.Spos e).le, (div_le_one (h.Spos e)).2 h1⟩

theorem pic_inj (e : End) {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ S e) (ht : t ≤ 1) (hst : s < t) :
    picF n e (gpath n x S E) s ≠ picF n e (gpath n x S E) t := by
  intro he
  have m := h.div_mem e hs hs'
  rcases le_total t (S e) with h1 | h1
  · rw [h.pic_ext e hs', h.pic_ext e h1] at he
    have := h.Es e m (h.div_mem e (hs.trans hst.le) h1) he
    rw [div_left_inj' (h.Spos e).ne'] at this
    exact hst.ne this
  rcases le_total t (1 - S (oth e)) with h2 | h2
  · rcases h1.eq_or_lt with h3 | h3
    · rw [← h3, h.pic_ext e hs', h.pic_ext e le_rfl] at he
      have := h.Es e m (h.div_mem e (h.Spos e).le le_rfl) he
      rw [div_left_inj' (h.Spos e).ne'] at this
      linarith
    · rw [h.pic_ext e hs', h.pic_mid e h1 h2] at he
      exact h.Em e t ⟨h3, h2⟩ (he ▸ ⟨_, m, rfl⟩)
  · have h3 := h.pic_far e h2 ht
    rw [← he, h.pic_ext e hs'] at h3
    exact low_high le_rfl (h.El e _ ⟨_, m, rfl⟩) h3

theorem inj : InjOn (gpath n x S E) I := by
  have key : ∀ s ∈ I, ∀ t ∈ I, s < t → gpath n x S E s ≠ gpath n x S E t := by
    intro s hs t ht hst he
    rcases le_total s (S .bottom) with h1 | h1
    · refine h.pic_inj .bottom hs.1 h1 ht.2 hst ?_
      show toP n .bottom (gpath n x S E s) = toP n .bottom (gpath n x S E t)
      rw [he]
    rcases le_total (1 - S .top) t with h2 | h2
    · refine h.pic_inj .top (s := 1 - t) (t := 1 - s) (by linarith [ht.2]) (by linarith) (by linarith [hs.1]) (by linarith) ?_
      show toP n .top (gpath n x S E (1 - (1 - t))) = toP n .top (gpath n x S E (1 - (1 - s)))
      rw [sub_sub_cancel, sub_sub_cancel, he]
    · rw [h.path_m h1 (hst.le.trans h2), h.path_m (h1.trans hst.le) h2] at he
      exact hst.ne (h.xs hs ht he)
  intro s hs t ht he
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd he (key s hs t ht h1)
  · exact h1
  · exact absurd he.symm (key t ht s hs h1)

omit h in
theorem w_area (e : End) : (G e).w ⊆ (G e).area := image_mono fun _ hz => hz.1

theorem cross (e : End) : Cross (G e) (picF n e (gpath n x S E)) (S e) (T e) := by
  have c := h.cr e
  have o := h.ord e
  refine ⟨c.S0, c.ST, c.T1, ?_, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · rw [h.pic_mid e c.ST (by linarith)]; exact c.w
  · rcases le_total s (S e) with h1 | h1
    · rw [h.pic_ext e h1]
      exact disjoint_left.1 (h.Ew e) ⟨_, h.div_mem e hs.1 h1, rfl⟩
    · rw [h.pic_mid e h1 (by linarith [hs.2])]; exact c.w_off s hs
  · rw [h.pic_mid e le_rfl (by linarith [c.ST])]; exact c.v
  · rw [h.pic_mid e hs.1.le (by linarith [hs.2])]; exact c.v_off s hs

theorem mem_b : S .bottom ∈ I := ⟨(h.Spos _).le, h.Sle _⟩
theorem mem_t : 1 - S .top ∈ I := ⟨by linarith [h.Sle .top], by linarith [h.Spos .top]⟩

theorem order : S .bottom + T .top ≤ 1 := by have := h.ord .top; simp only [oth] at this; linarith

theorem read_x : reading n G x = seg x.run (S .bottom) (1 - S .top) := by
  conv_lhs => rw [seg_run x]
  exact reading_path h.valid (N17_2Window.continuous_run x) (fun e => pic_eq n e x ▸ h.cr e) h.order

theorem read_path : reading n G (seg (gpath n x S E) 0 1) = seg x.run (S .bottom) (1 - S .top) := by
  rw [reading_path h.valid h.cont h.cross h.order]
  have h0 : S .bottom ≤ 1 - S .top := by have := h.ordS .bottom; simp only [oth] at this; linarith
  refine N5_2.ofFun_congr fun u hu => ?_
  exact h.path_m (by nlinarith [hu.1]) (by nlinarith [hu.2])

/-- **The path is a path of the completed curve.** -/
theorem eq : comp n E (reading n G x) = seg (gpath n x S E) 0 1 := by
  have hb := h.mem_b
  have ht := h.mem_t
  have h0 : S .bottom ≤ 1 - S .top := by have := h.ordS .bottom; simp only [oth] at this; linarith
  have c := h.cont
  have e1 : unc n .bottom (E .bottom) = seg (gpath n x S E) 0 (S .bottom) := by
    conv_lhs => rw [seg_run (E .bottom)]
    rw [unc_seg_b (N17_2Window.continuous_run _) I0 I1]
    refine N5_2.ofFun_congr fun u hu => ?_
    rw [path_b (by nlinarith [hu.2, h.Spos .bottom])]
    show ofP n .bottom ((E .bottom).run _) = _
    congr 2; have := (h.Spos .bottom).ne'; field_simp; ring
  have e2 : unc n .top (E .top) = seg (gpath n x S E) (1 - S .top) 1 := by
    conv_lhs => rw [seg_run (E .top)]
    rw [unc_seg_t (N17_2Window.continuous_run _) I0 I1]
    refine N5_2.ofFun_congr fun u hu => ?_
    rw [h.path_t (by nlinarith [hu.1, h.Spos .top])]
    show ofP n .top ((E .top).run _) = _
    congr 2; have := (h.Spos .top).ne'; field_simp; ring
  have e3 : reading n G x = seg (gpath n x S E) (S .bottom) (1 - S .top) := by
    rw [h.read_x, ← h.read_path, reading_path h.valid h.cont h.cross h.order]
  unfold comp
  rw [e1, e2, e3]
  obtain ⟨u, hu, eu, -⟩ := lin_mem' (a := S .bottom) (b := 1) (s := 1 - S .top) ⟨h0, ht.2⟩
  rw [seg_join c.continuousOn hb I1 hu eu]
  exact seg_join c.continuousOn I0 I1 hb (by ring)

end GluDat
end IGBlueprint.Lib.N14_1FinTrc
