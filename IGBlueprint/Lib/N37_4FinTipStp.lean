import IGBlueprint.Lib.N37_4FinGrpRsp
import IGBlueprint.Lib.N37_4FinPsC
import IGBlueprint.Lib.N37_4FinLawInhC
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 37.4: a stopped part with a free tip, as a time of the ray

A stop `S` cuts the part of the ray `q` in the face `C`. `THit U C S q T`: the time `T` lies in an open visit of `C`, and the part from the
opening up to `T` is a curve of `tips S C`, so that `S` cuts each longer part there. `thit_unique`: there is at most one such time.
`hit_reach`: the part is stopped at a free tip exactly if there is such a time, and the stopped part is the part up to it.
`hit_rat`: the time is seen at each later rational time. `hit_same`: it depends on the ray up to this time only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)
open IGBlueprint.Lib.N11_1FinFin (upTo prefix_iff)

variable {U C : Window} {q q' : Ray} {S : PrefixStop}

/-! ### Parts between two cuts -/

/-- The scaling of the function of a part. -/
theorem mid_scale (s v r x : ℝ) : midF U q s v (r * x) = midF U q s (s + (v - s) * r) x := by
  unfold midF; congr 2; ring

theorem head_scale {v r : ℝ} (hr : 0 < r) (x : ℝ) : headF U q v (r * x) = headF U q (v + Real.log r) x := by
  unfold headF
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx, ite_eq_left (mul_nonpos_of_nonneg_of_nonpos hr.le hx)]
  · have hx' := not_le.1 hx
    rw [ite_eq_right hx, ite_eq_right (not_le.2 (mul_pos hr hx')), Real.log_mul hr.ne' hx'.ne', add_assoc]

/-- **Earlier cuts give prefixes.** -/
theorem cut_pre (h : Fine U q) {o : Option ℝ} {T v : ℝ} (hv : v ∈ Alive U q) (hT : T ≤ v) (ho : ∀ s, o = some s → s ≤ T) :
    (Ray.betweenCuts U q o T).Prefix (Ray.betweenCuts U q o v) := by
  have hTa := low_alive hv hT
  cases o with
  | none =>
    rw [cut_none h hv (head_cont h hv), cut_none h hTa (head_cont h hTa)]
    refine (prefix_iff (head_cont h hv)).2 ⟨Real.exp (T - v), exp_mem hT, ?_⟩
    refine N5_2.ofFun_congr fun x _ => ?_
    show _ = headF U q v (Real.exp (T - v) * x)
    rw [head_scale (Real.exp_pos _), Real.log_exp]
    congr 1; ring
  | some s =>
    have hs := ho s rfl
    rw [cut_some h hv (hs.trans hT), cut_some h hTa hs]
    rcases (hs.trans hT).eq_or_lt with h0 | h0
    · have : T = v := le_antisymm hT (h0 ▸ hs)
      subst this; exact prefix_same _
    · refine (prefix_iff (mid_cont h hv h0.le)).2 ⟨(T - s) / (v - s), ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      refine N5_2.ofFun_congr fun x _ => ?_
      show _ = midF U q s v ((T - s) / (v - s) * x)
      rw [mid_scale]
      congr 1
      field_simp [(sub_pos.2 h0).ne']; ring

theorem const_not_nontrivial (z : Sph) : ¬ (Curve.const z).Nontrivial := by
  rintro ⟨x, hx, y, hy, hxy⟩
  rw [DefectA06.trace_const] at hx hy
  exact hxy (hx.trans hy.symm)

/-- **A moving prefix of a part is an earlier part.** -/
theorem pre_cut (h : Fine U q) {o : Option ℝ} {v : ℝ} (hv : v ∈ Alive U q) (ho : ∀ s, o = some s → s ≤ v) {c : Curve}
    (hc : c.Prefix (Ray.betweenCuts U q o v)) (hn : c.Nontrivial) :
    ∃ T ≤ v, (∀ s, o = some s → s < T) ∧ c = Ray.betweenCuts U q o T := by
  cases o with
  | none =>
    rw [cut_none h hv (head_cont h hv)] at hc
    obtain ⟨r, hr, rfl⟩ := (prefix_iff (head_cont h hv)).1 hc
    rcases hr.1.eq_or_lt with h0 | h0
    · refine absurd hn ?_
      have : upTo (headF U q v) r = Curve.const (pt 0) := N5_2.ofFun_congr fun x _ => by
        show headF U q v (r * x) = _
        rw [← h0, zero_mul, head_start]
      rw [this]; exact const_not_nontrivial _
    · have hT : v + Real.log r ≤ v := by linarith [log_nonpos' hr.2 h0]
      refine ⟨_, hT, fun s hs => absurd hs (by simp), ?_⟩
      rw [cut_none h (low_alive hv hT) (head_cont h (low_alive hv hT))]
      exact N5_2.ofFun_congr fun x _ => head_scale h0 x
  | some s =>
    have hs := ho s rfl
    rw [cut_some h hv hs] at hc
    obtain ⟨r, hr, rfl⟩ := (prefix_iff (mid_cont h hv hs)).1 hc
    have hT : s + (v - s) * r ≤ v := by nlinarith [mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.2 hs)]
    have hsT : s ≤ s + (v - s) * r := by linarith [mul_nonneg (sub_nonneg.2 hs) hr.1]
    rcases hsT.eq_or_lt with h0 | h0
    · refine absurd hn ?_
      have : upTo (midF U q s v) r = Curve.const (pt (posAt U q s)) := N5_2.ofFun_congr fun x _ => by
        show midF U q s v (r * x) = _
        rw [mid_scale, ← h0]
        unfold midF; rw [sub_self, zero_mul, add_zero]
      rw [this]; exact const_not_nontrivial _
    · refine ⟨_, hT, fun s' hs' => by cases hs'; exact h0, ?_⟩
      rw [cut_some h (low_alive hv hT) hsT]
      exact N5_2.ofFun_congr fun x _ => mid_scale s v r x

/-- **A part which visits its end only once is not a shorter part of the ray.** -/
theorem cut_ne (h : Fine U q) {o : Option ℝ} {T v : ℝ} (hv : v ∈ Alive U q) (hT : T < v) (ho : ∀ s, o = some s → s < T)
    (hf : (Ray.betweenCuts U q o T).times (Ray.betweenCuts U q o T).finish = {1}) :
    Ray.betweenCuts U q o T ≠ Ray.betweenCuts U q o v := by
  intro he
  have hTa := low_alive hv hT.le
  have hfin := cut_finish h hTa fun s hs => (ho s hs).le
  rw [he] at hf
  rw [← he, hfin, he] at hf
  obtain ⟨F, x, hx, hx1, hF, hm, hF1, hFx⟩ : ∃ (F : ℝ → Sph) (x : ℝ), x ∈ Icc (0 : ℝ) 1 ∧ x < 1 ∧ ContinuousOn F (Icc 0 1) ∧ Moves F ∧
      Ray.betweenCuts U q o v = Curve.ofFun F ∧ F x = pt (posAt U q T) := by
    cases o with
    | none => exact ⟨headF U q v, Real.exp (T - v), exp_mem hT.le, by rw [Real.exp_lt_one_iff]; linarith, head_cont h hv, head_moves h hv,
        cut_none h hv (head_cont h hv), head_exp⟩
    | some s =>
      have hs := ho s rfl
      have h0 : 0 < v - s := by linarith
      refine ⟨midF U q s v, (T - s) / (v - s), ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩, (div_lt_one h0).2 (by linarith),
        mid_cont h hv (hs.trans hT).le, mid_moves h hv (hs.trans hT), cut_some h hv (hs.trans hT).le, ?_⟩
      unfold midF
      congr 2
      field_simp [h0.ne']; ring
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  have h1 : φ x ∈ (Ray.betweenCuts U q o v).times (pt (posAt U q T)) := ⟨hφ.maps hx, by rw [hF1, hφ.run x hx, hFx]⟩
  rw [hf, mem_singleton_iff] at h1
  have h2 := hφ.strict hm hx ⟨zero_le_one, le_rfl⟩ hx1
  rw [h1] at h2
  exact absurd (hφ.maps (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)).2 (not_le.2 h2)

/-! ### The hitting time -/

/-- The stopped curves with a free tip. -/
def tips (S : PrefixStop) (C : Window) : Set Curve := {c | c ∈ S.hits ∧ S.cut c = c ∧ atFreeTip C c}

/-- The part of the ray in `C` from the opening up to `T`. -/
abbrev Bt (U C : Window) (q : Ray) (T : ℝ) : Curve := Ray.betweenCuts U q (entry U q C) T

/-- `S` stops the part of `q` in `C` at the time `T`, at a free tip. -/
def THit (U C : Window) (S : PrefixStop) (q : Ray) (T : ℝ) : Prop := T ∈ Ray.inFace U q C ∧ Bt U C q T ∈ tips S C

theorem entry_lt (h : Fine U q) {T : ℝ} (hT : T ∈ Ray.inFace U q C) : ∀ s, entry U q C = some s → s < T := fun s hs => by
  obtain ⟨h1, rfl⟩ := of_entry hs
  exact inf_lt h hT h1

/-- The curves of `tips` are not prefixes of each other. -/
theorem tips_unique (hS : S.Valid) {c c' d : Curve} (hc : c ∈ tips S C) (hc' : c' ∈ tips S C) (h : c.Prefix d) (h' : c'.Prefix d) : c = c' := by
  have h1 := ((hS.2.2 c hc.1).2 d (by rw [hc.2.1]; exact h)).2
  have h2 := ((hS.2.2 c' hc'.1).2 d (by rw [hc'.2.1]; exact h')).2
  rw [hc.2.1] at h1; rw [hc'.2.1] at h2
  exact h1.symm.trans h2

/-- A longer curve is cut at the free tip. -/
theorem tips_cut (hS : S.Valid) {c d : Curve} (hc : c ∈ tips S C) (h : c.Prefix d) : d ∈ S.hits ∧ S.cut d = c := by
  have h1 := (hS.2.2 c hc.1).2 d (by rw [hc.2.1]; exact h)
  rw [hc.2.1] at h1; exact h1

theorem cut_mem_tips (hS : S.Valid) {d : Curve} (hd : d ∈ S.hits) (hf : atFreeTip C (S.cut d)) : S.cut d ∈ tips S C := by
  obtain ⟨h1, h2⟩ := (hS.2.2 d hd).2 (S.cut d) (prefix_same _)
  exact ⟨h1, h2, hf⟩

/-- **There is at most one such time.** -/
theorem thit_unique (h : Fine U q) (hS : S.Valid) {T T' : ℝ} (hT : THit U C S q T) (hT' : THit U C S q T') : T = T' := by
  have key : ∀ {T T' : ℝ}, THit U C S q T → THit U C S q T' → ¬ T < T' := fun {T T'} hT hT' hlt => by
    refine cut_ne h hT'.1.1 hlt (entry_lt h hT.1) hT.2.2.2.2.2.1 ?_
    exact tips_unique hS hT.2 hT'.2 (cut_pre h hT'.1.1 hlt.le fun s hs => (entry_lt h hT.1 s hs).le) (prefix_same _)
  exact le_antisymm (not_lt.1 (key hT' hT)) (not_lt.1 (key hT hT'))

/-- A free tip of a longer part is a hitting time. -/
theorem hit_of_cut (h : Fine U q) (hS : S.Valid) {v : ℝ} (hv : v ∈ Alive U q) (ho : ∀ s, entry U q C = some s → s ≤ v)
    (hd : Bt U C q v ∈ S.hits) (hf : atFreeTip C (S.cut (Bt U C q v))) : ∃ T ≤ v, THit U C S q T ∧ S.cut (Bt U C q v) = Bt U C q T := by
  obtain ⟨T, hT, h1, h2⟩ := pre_cut h hv ho (hS.2.2 _ hd).1 hf.1
  refine ⟨T, hT, ⟨?_, ?_⟩, h2⟩
  · have h3 := hf.2.1
    rw [h2, cut_finish h (low_alive hv hT) fun s hs => (h1 s hs).le] at h3
    obtain ⟨z, hz, h4⟩ := h3
    exact mem_inFace.2 ⟨low_alive hv hT, by rw [← OnePoint.coe_injective h4]; exact hz⟩
  · show Ray.betweenCuts U q (entry U q C) T ∈ tips S C
    rw [← h2]; exact cut_mem_tips hS hd hf

/-- The stop is seen in each longer part. -/
theorem hit_later (h : Fine U q) (hS : S.Valid) {T v : ℝ} (hT : THit U C S q T) (hv : v ∈ Alive U q) (hTv : T < v) :
    Bt U C q v ∈ S.live ∧ S.cut (Bt U C q v) = Bt U C q T := by
  obtain ⟨h1, h2⟩ := tips_cut hS hT.2 (cut_pre h hv hTv.le fun s hs => (entry_lt h hT.1 s hs).le)
  refine ⟨⟨h1, ?_⟩, h2⟩
  rw [h2]
  exact cut_ne h hv hTv (entry_lt h hT.1) hT.2.2.2.2.2.1

/-- The parts of the response come after each time of an open visit. -/
theorem exists_upto (h : Fine U q) {T : ℝ} (hT : T ∈ Ray.inFace U q C) : ∃ i, T < upto U q C i := by
  obtain ⟨T', hT', hlt⟩ := exists_above (inFace_open h) hT
  by_cases hl : Leaves U q C
  · exact ⟨0, hlt.trans_le ((upto_leaves h ⟨T, hT⟩ hl).2.1 T' hT')⟩
  · obtain ⟨n, hn⟩ := hT'.1
    exact ⟨n, (hlt.trans_le hn).trans_le (upto_stays h ⟨T, hT⟩ hl).2.1⟩

theorem upto_ok (h : Fine U q) (he : Enters U q C) (i : ℕ) : upto U q C i ∈ Alive U q ∧ ∀ s, entry U q C = some s → s ≤ upto U q C i := by
  by_cases hl : Leaves U q C
  · obtain ⟨h1, -, h2⟩ := upto_leaves (n := i) h he hl
    exact ⟨h1, fun s hs => (h2 s hs).le⟩
  · obtain ⟨h1, -, h2⟩ := upto_stays (n := i) h he hl
    exact ⟨h1, h2⟩

/-- **The part is stopped at a free tip exactly if there is a hitting time**, and it is stopped there. -/
theorem hit_reach (h : Fine U q) (hS : S.Valid) (he : Enters U q C) :
    (((resp U q C).reaches S ∧ atFreeTip C ((resp U q C).cut S)) ↔ ∃ T, THit U C S q T) ∧
      ∀ T, THit U C S q T → (resp U q C).cut S = Bt U C q T := by
  have key : ∀ T, THit U C S q T → (resp U q C).reaches S ∧ (resp U q C).cut S = Bt U C q T := fun T hT => by
    obtain ⟨i, hi⟩ := exists_upto h hT.1
    have h1 : (resp U q C).reaches S := ⟨i, (hit_later h hS hT (upto_ok h he i).1 hi).1⟩
    refine ⟨h1, ?_⟩
    set j := sInf {i | (resp U q C).pieces i ∈ S.live} with hj
    have h2 : (resp U q C).pieces j ∈ S.live := Nat.sInf_mem h1
    show S.cut ((resp U q C).pieces j) = _
    have h2' : Bt U C q (upto U q C j) ∈ S.live := h2
    obtain ⟨o1, o2⟩ := upto_ok h he j
    rcases lt_or_ge T (upto U q C j) with h3 | h3
    · exact (hit_later h hS hT o1 h3).2
    · -- a longer part extends both curves
      have h4 : (Bt U C q (upto U q C j)).Prefix (Bt U C q T) := cut_pre h hT.1.1 h3 o2
      have h5 : (S.cut (Bt U C q (upto U q C j))).Prefix (Bt U C q T) := StrongMarkov.prefix_trans ((hS.2.2 _ h2'.1).1) h4
      have h6 := ((hS.2.2 _ h2'.1).2 _ h5).2
      rw [hT.2.2.1] at h6
      exact h6.symm
  refine ⟨⟨fun ⟨h1, h2⟩ => ?_, fun ⟨T, hT⟩ => ?_⟩, fun T hT => (key T hT).2⟩
  · have h3 : (resp U q C).pieces (sInf {i | (resp U q C).pieces i ∈ S.live}) ∈ S.live := Nat.sInf_mem h1
    obtain ⟨o1, o2⟩ := upto_ok (C := C) h he (sInf {i | (resp U q C).pieces i ∈ S.live})
    obtain ⟨T, -, hT, -⟩ := hit_of_cut h hS o1 o2 h3.1 h2
    exact ⟨T, hT⟩
  · obtain ⟨h1, h2⟩ := key T hT
    exact ⟨h1, by rw [h2]; exact hT.2.2.2⟩

/-- The stop is seen in the part up to `u`. -/
def Seen (U C : Window) (S : PrefixStop) (q : Ray) (u : ℝ) : Prop :=
  u ∈ Alive U q ∧ (∃ w ∈ Ray.inFace U q C, w < u) ∧ Bt U C q u ∈ S.hits ∧ S.cut (Bt U C q u) ≠ Bt U C q u ∧ atFreeTip C (S.cut (Bt U C q u))

/-- **The hitting time comes before `t` exactly if the stop is seen at a rational time before `t`.** -/
theorem hit_rat (h : Fine U q) (hS : S.Valid) (t : ℝ) : (∃ T, THit U C S q T ∧ T < t) ↔ ∃ u : ℚ, (u : ℝ) < t ∧ Seen U C S q u := by
  constructor
  · rintro ⟨T, hT, hTt⟩
    obtain ⟨T', hT', hlt⟩ := exists_above (inFace_open h) hT.1
    obtain ⟨u, h1, h2⟩ := exists_rat_btwn (lt_min hlt hTt)
    have hu : (u : ℝ) ∈ Alive U q := low_alive hT'.1 (h2.le.trans (min_le_left _ _))
    obtain ⟨h3, h4⟩ := hit_later h hS hT hu h1
    exact ⟨u, h2.trans_le (min_le_right _ _), hu, ⟨T, hT.1, h1⟩, h3.1, h3.2, by rw [h4]; exact hT.2.2.2⟩
  · rintro ⟨u, hut, hu, ⟨w, hw, hwu⟩, h1, h2, h3⟩
    obtain ⟨T, hT, h4, h5⟩ := hit_of_cut h hS hu (fun s hs => ((entry_lt h hw s hs).trans hwu).le) h1 h3
    refine ⟨T, h4, (hT.lt_of_ne fun he => h2 ?_).trans hut⟩
    rw [h5, he]

end IGBlueprint.Lib.N37_4Fin
