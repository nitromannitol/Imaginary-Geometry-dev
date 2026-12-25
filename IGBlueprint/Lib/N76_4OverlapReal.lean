import Mathlib

/-! Real analysis for the overlap of the two shore intervals of a bead (node 76.4): two families
of positive jumps at distinct times, their running totals `cum`, and the difference `gap`.
If no jump of the two totals overlaps and the difference is nowhere zero away from the jump
times, the difference keeps one sign; and the closure of the values of the difference on an
interval, up to countably many points, is the range of a pure jump function, which is null. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N76_4Overlap

/-- The total of the jumps strictly before `u`. -/
def cum (t a : ℕ → ℝ) (u : ℝ) : ℝ := ∑' n, if t n < u then a n else 0

/-- The difference of the two totals. -/
def gap (t a b : ℕ → ℝ) (u : ℝ) : ℝ := cum t a u - cum t b u

/-- Positive jumps at distinct times, summable on every bounded window. -/
structure Jumps (t a : ℕ → ℝ) : Prop where
  inj : Function.Injective t
  pos : ∀ n, 0 < a n
  sum : ∀ M, Summable fun n => if t n < M then a n else 0

variable {t a b : ℕ → ℝ}

theorem Jumps.term_nonneg (h : Jumps t a) (n : ℕ) (P : Prop) [Decidable P] :
    0 ≤ if P then a n else 0 := by
  split_ifs
  exacts [(h.pos n).le, le_rfl]

theorem Jumps.add (ha : Jumps t a) (hb : Jumps t b) : Jumps t (fun n => a n + b n) := by
  refine ⟨ha.inj, fun n => add_pos (ha.pos n) (hb.pos n), fun M => ?_⟩
  refine ((ha.sum M).add (hb.sum M)).congr fun n => ?_
  split_ifs <;> simp

theorem Jumps.cum_add (ha : Jumps t a) (hb : Jumps t b) (u : ℝ) :
    cum t (fun n => a n + b n) u = cum t a u + cum t b u := by
  unfold cum
  rw [← (ha.sum u).tsum_add (hb.sum u)]
  exact tsum_congr fun n => by split_ifs <;> simp

theorem Jumps.cum_mono (h : Jumps t a) : Monotone (cum t a) := fun u v huv => by
  refine (h.sum u).tsum_le_tsum (fun n => ?_) (h.sum v)
  by_cases h1 : t n < u
  · simp [h1, h1.trans_le huv]
  · rw [if_neg h1]
    exact h.term_nonneg n _

theorem Jumps.tendsto_left (h : Jumps t a) (u : ℝ) :
    Tendsto (cum t a) (𝓝[<] u) (𝓝 (cum t a u)) := by
  refine tendsto_tsum_of_dominated_convergence (h.sum u) (fun n => ?_) ?_
  · by_cases h1 : t n < u
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT h1] with v hv
      rw [if_pos h1, if_pos hv.1]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v (hv : v < u)
      rw [if_neg h1, if_neg fun h2 : t n < v => h1 (h2.trans hv)]
  · filter_upwards [self_mem_nhdsWithin] with v (hv : v < u) n
    rw [Real.norm_of_nonneg (h.term_nonneg n _)]
    by_cases h1 : t n < v
    · rw [if_pos h1, if_pos (h1.trans hv)]
    · rw [if_neg h1]
      exact h.term_nonneg n _

/-- The jump at the time `u`. -/
def jump (t a : ℕ → ℝ) (u : ℝ) : ℝ := ∑' n, if t n = u then a n else 0

theorem Jumps.jump_time (h : Jumps t a) (m : ℕ) : jump t a (t m) = a m := by
  unfold jump
  rw [tsum_eq_single m fun n hn => if_neg fun e => hn (h.inj e), if_pos rfl]

theorem jump_of_ne {u : ℝ} (hu : ∀ n, t n ≠ u) : jump t a u = 0 := by
  unfold jump
  simp [hu]

theorem Jumps.tendsto_right (h : Jumps t a) (u : ℝ) :
    Tendsto (cum t a) (𝓝[>] u) (𝓝 (cum t a u + jump t a u)) := by
  have hle : Summable fun n => if t n ≤ u then a n else 0 := by
    refine Summable.of_nonneg_of_le (fun n => h.term_nonneg n _) (fun n => ?_) (h.sum (u + 1))
    by_cases h1 : t n ≤ u
    · rw [if_pos h1, if_pos (h1.trans_lt (lt_add_one u))]
    · rw [if_neg h1]
      exact h.term_nonneg n _
  have hj : Summable fun n => if t n = u then a n else 0 := by
    refine Summable.of_nonneg_of_le (fun n => h.term_nonneg n _) (fun n => ?_) hle
    by_cases h1 : t n = u
    · rw [if_pos h1, if_pos h1.le]
    · rw [if_neg h1]
      exact h.term_nonneg n _
  have e : cum t a u + jump t a u = ∑' n, if t n ≤ u then a n else 0 := by
    unfold cum jump
    rw [← (h.sum u).tsum_add hj]
    refine tsum_congr fun n => ?_
    rcases lt_trichotomy (t n) u with h1 | h1 | h1
    · simp [h1, h1.ne, h1.le]
    · simp [h1]
    · simp [h1.not_gt, h1.ne', h1.not_ge]
  rw [e]
  refine tendsto_tsum_of_dominated_convergence (h.sum (u + 1)) (fun n => ?_) ?_
  · by_cases h1 : t n ≤ u
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v (hv : u < v)
      rw [if_pos h1, if_pos (h1.trans_lt hv)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (not_le.1 h1)] with v hv
      rw [if_neg h1, if_neg fun h2 : t n < v => lt_asymm h2 hv.2]
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_one u)] with v hv n
    rw [Real.norm_of_nonneg (h.term_nonneg n _)]
    by_cases h1 : t n < v
    · rw [if_pos h1, if_pos (h1.trans hv.2)]
    · rw [if_neg h1]
      exact h.term_nonneg n _

theorem tendsto_gap_left (ha : Jumps t a) (hb : Jumps t b) (u : ℝ) :
    Tendsto (gap t a b) (𝓝[<] u) (𝓝 (gap t a b u)) :=
  (ha.tendsto_left u).sub (hb.tendsto_left u)

theorem tendsto_gap_right (ha : Jumps t a) (hb : Jumps t b) (u : ℝ) :
    Tendsto (gap t a b) (𝓝[>] u) (𝓝 (gap t a b u + (jump t a u - jump t b u))) := by
  have e : gap t a b u + (jump t a u - jump t b u) =
      (cum t a u + jump t a u) - (cum t b u + jump t b u) := by
    unfold gap
    ring
  rw [e]
  exact (ha.tendsto_right u).sub (hb.tendsto_right u)

/-- The two shore intervals of the jump `n` overlap. -/
def Overlap (t a b : ℕ → ℝ) (n : ℕ) : Prop :=
  max (cum t a (t n)) (cum t b (t n)) < min (cum t a (t n) + a n) (cum t b (t n) + b n)

theorem overlap_swap (n : ℕ) : Overlap t b a n ↔ Overlap t a b n := by
  unfold Overlap
  rw [max_comm, min_comm]

theorem gap_ne_zero (ha : Jumps t a) (hb : Jumps t b) {T : ℝ} (hov : ∀ n, t n < T → ¬Overlap t a b n)
    (hz : ∀ u ∈ Ioo 0 T, (∀ n, t n ≠ u) → gap t a b u ≠ 0) {u : ℝ} (hu : u ∈ Ioo 0 T) :
    gap t a b u ≠ 0 := by
  by_cases h : ∀ n, t n ≠ u
  · exact hz u hu h
  push Not at h
  obtain ⟨n, rfl⟩ := h
  intro h0
  have e : cum t a (t n) = cum t b (t n) := sub_eq_zero.1 h0
  refine hov n hu.2 ?_
  unfold Overlap
  rw [e, max_self]
  exact lt_min (lt_add_of_pos_right _ (ha.pos n)) (lt_add_of_pos_right _ (hb.pos n))

theorem no_descent (ha : Jumps t a) (hb : Jumps t b) {T : ℝ} (hov : ∀ n, t n < T → ¬Overlap t a b n)
    (hz : ∀ u ∈ Ioo 0 T, (∀ n, t n ≠ u) → gap t a b u ≠ 0) {u v : ℝ} (hu : u ∈ Ioo 0 T)
    (hv : v ∈ Ioo 0 T) (huv : u < v) (h1 : 0 < gap t a b u) (h2 : gap t a b v < 0) : False := by
  set d := gap t a b with hd
  set S : Set ℝ := {w | w ∈ Icc u v ∧ 0 < d w} with hS
  have huS : u ∈ S := ⟨left_mem_Icc.2 huv.le, h1⟩
  have hbdd : BddAbove S := ⟨v, fun w hw => hw.1.2⟩
  set c := sSup S with hc
  have huc : u ≤ c := le_csSup hbdd huS
  have hcv : c ≤ v := csSup_le ⟨u, huS⟩ fun w hw => hw.1.2
  have hcT : c ∈ Ioo 0 T := ⟨hu.1.trans_le huc, hcv.trans_lt hv.2⟩
  have hc0 : d c ≠ 0 := gap_ne_zero ha hb hov hz hcT
  have hcpos : 0 < d c := by
    refine lt_of_le_of_ne ?_ hc0.symm
    by_contra hneg
    push Not at hneg
    have hL : ∀ᶠ w in 𝓝[<] c, d w < 0 := (tendsto_gap_left ha hb c).eventually_lt_const hneg
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (sub_one_lt c)).1 hL
    obtain ⟨w, hwS, hlw⟩ := exists_lt_of_lt_csSup ⟨u, huS⟩ (show l < sSup S from hl)
    have hwc : w ≤ c := le_csSup hbdd hwS
    rcases eq_or_lt_of_le hwc with e | hlt
    · exact absurd (e ▸ hwS.2) (not_lt.2 hneg.le)
    · exact lt_asymm (hsub ⟨hlw, hlt⟩) hwS.2
  have hcv' : c < v := lt_of_le_of_ne hcv fun e => lt_asymm h2 (e ▸ hcpos)
  have hR : d c + (jump t a c - jump t b c) ≤ 0 := by
    refine le_of_tendsto (tendsto_gap_right ha hb c) ?_
    filter_upwards [Ioo_mem_nhdsGT hcv'] with w hw
    by_contra h
    push Not at h
    exact not_lt.2 (le_csSup hbdd (show w ∈ S from ⟨⟨huc.trans hw.1.le, hw.2.le⟩, h⟩)) hw.1
  by_cases hj : ∀ n, t n ≠ c
  · rw [jump_of_ne hj, jump_of_ne hj, sub_self, add_zero] at hR
    exact not_lt.2 hR hcpos
  push Not at hj
  obtain ⟨n, hn⟩ := hj
  rw [← hn] at hR hcpos
  rw [ha.jump_time, hb.jump_time] at hR
  refine hov n (hn ▸ hcT.2) ?_
  have hlt : cum t b (t n) < cum t a (t n) := sub_pos.1 hcpos
  have hbn : cum t a (t n) < cum t b (t n) + b n := by
    by_contra h
    push Not at h
    have e : d (t n) = cum t a (t n) - cum t b (t n) := rfl
    have := ha.pos n
    linarith
  unfold Overlap
  rw [max_eq_left hlt.le]
  exact lt_min (lt_add_of_pos_right _ (ha.pos n)) hbn

/-- Without an overlap, and without a zero away from the jump times, the difference keeps one
sign. -/
theorem constant_sign (ha : Jumps t a) (hb : Jumps t b) {T : ℝ}
    (hov : ∀ n, t n < T → ¬Overlap t a b n)
    (hz : ∀ u ∈ Ioo 0 T, (∀ n, t n ≠ u) → gap t a b u ≠ 0) :
    (∀ u ∈ Ioo 0 T, 0 < gap t a b u) ∨ (∀ u ∈ Ioo 0 T, gap t a b u < 0) := by
  have hne := fun u (hu : u ∈ Ioo 0 T) => gap_ne_zero ha hb hov hz hu
  have hswap : ∀ u, gap t b a u = -gap t a b u := fun u => (neg_sub _ _).symm
  by_contra h
  rw [not_or] at h
  push Not at h
  obtain ⟨⟨v, hv, hv0⟩, u, hu, hu0⟩ := h
  have hv' : gap t a b v < 0 := lt_of_le_of_ne hv0 (hne v hv)
  have hu' : 0 < gap t a b u := lt_of_le_of_ne hu0 (hne u hu).symm
  rcases lt_trichotomy u v with huv | huv | huv
  · exact no_descent ha hb hov hz hu hv huv hu' hv'
  · exact lt_asymm hu' (huv ▸ hv')
  · refine no_descent hb ha (fun n hn h => hov n hn ((overlap_swap n).1 h))
      (fun w hw hj h0 => hz w hw hj (neg_eq_zero.1 (hswap w ▸ h0))) hv hu huv ?_ ?_
    · rw [hswap]
      exact neg_pos.2 hv'
    · rw [hswap]
      exact neg_neg_of_pos hu'

/-- The values of the difference away from the jump times are a null set. -/
theorem null_values (ha : Jumps t a) (hb : Jumps t b) {s M : ℝ} (hsM : s ≤ M) :
    volume (gap t a b '' {u | u ∈ Icc s M ∧ ∀ n, t n ≠ u}) = 0 := by
  have hc := ha.add hb
  set c : ℕ → ℝ := fun n => a n + b n with hcdef
  set C : Set ℝ := {u | u ∈ Icc s M ∧ ∀ n, t n ≠ u} with hC
  set V : ℝ → ℝ := fun u => cum t c u - cum t c s with hV
  set M' := M + 1 with hM'
  have hsM' : s ≤ M' := hsM.trans (le_add_of_nonneg_right zero_le_one)
  have hstep : ∀ n u, t n < u → cum t c (t n) + c n ≤ cum t c u := by
    intro n u hn
    have h := le_of_tendsto (hc.tendsto_right (t n))
      (show ∀ᶠ w in 𝓝[>] (t n), cum t c w ≤ cum t c u by
        filter_upwards [Ioo_mem_nhdsGT hn] with w hw
        exact hc.cum_mono hw.2.le)
    rwa [hc.jump_time] at h
  set G : ℕ → Set ℝ := fun n =>
    if t n ∈ Ico s M' then Ioo (V (t n)) (V (t n) + c n) else ∅ with hG
  have hGm : ∀ n, MeasurableSet (G n) := fun n => by
    simp only [hG]
    split_ifs
    exacts [measurableSet_Ioo, MeasurableSet.empty]
  have hGsub : ∀ n, G n ⊆ Icc 0 (V M') := by
    intro n x hx
    simp only [hG] at hx
    split_ifs at hx with h
    · have h1 : cum t c s ≤ cum t c (t n) := hc.cum_mono h.1
      have h2 := hstep n M' h.2
      simp only [hV, mem_Ioo] at hx ⊢
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact hx.elim
  have hGd : Pairwise (Function.onFun Disjoint G) := by
    have key : ∀ n m, t n < t m → Disjoint (G n) (G m) := by
      intro n m h
      simp only [hG]
      split_ifs with h1 h2
      · refine Set.disjoint_left.2 fun x hx hx' => ?_
        have h3 := hstep n (t m) h
        simp only [hV, mem_Ioo] at hx hx'
        linarith [hx.2, hx'.1]
      all_goals first | exact Set.disjoint_empty _ | exact Set.empty_disjoint _
    intro n m hnm
    rcases lt_or_gt_of_ne (fun e => hnm (ha.inj e)) with h | h
    exacts [key n m h, (key m n h).symm]
  have hterm : ∀ n, volume (G n) = ENNReal.ofReal (if t n ∈ Ico s M' then c n else 0) := by
    intro n
    simp only [hG]
    split_ifs <;> simp
  have hsum : HasSum (fun n => if t n ∈ Ico s M' then c n else 0) (V M') := by
    refine ((hc.sum M').hasSum.sub (hc.sum s).hasSum).congr_fun fun n => ?_
    by_cases h1 : t n < s
    · rw [if_neg fun h : t n ∈ Ico s M' => not_lt.2 h.1 h1, if_pos (h1.trans_le hsM'), if_pos h1,
        sub_self]
    · rw [if_neg h1, sub_zero]
      by_cases h2 : t n < M'
      · rw [if_pos ⟨not_lt.1 h1, h2⟩, if_pos h2]
      · rw [if_neg fun h : t n ∈ Ico s M' => h2 h.2, if_neg h2]
  have hUG : volume (⋃ n, G n) = ENNReal.ofReal (V M') := by
    rw [measure_iUnion hGd hGm, tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n => hc.term_nonneg n _) hsum.summable, hsum.tsum_eq]
  have hnull : volume (V '' C) = 0 := by
    have hsub : V '' C ⊆ Icc 0 (V M') \ ⋃ n, G n := by
      rintro x ⟨u, hu, rfl⟩
      have h1 : cum t c s ≤ cum t c u := hc.cum_mono hu.1.1
      have h2 : cum t c u ≤ cum t c M' :=
        hc.cum_mono (hu.1.2.trans (le_add_of_nonneg_right zero_le_one))
      refine ⟨⟨by simp only [hV]; linarith, by simp only [hV]; linarith⟩, ?_⟩
      rw [mem_iUnion, not_exists]
      intro n hx
      simp only [hG] at hx
      split_ifs at hx
      · rcases lt_or_gt_of_ne (hu.2 n) with h | h
        · have h3 := hstep n u h
          simp only [hV] at hx
          linarith [hx.2]
        · have h3 : cum t c u ≤ cum t c (t n) := hc.cum_mono h.le
          simp only [hV] at hx
          linarith [hx.1]
      · exact hx
    refine measure_mono_null hsub ?_
    rw [measure_diff (iUnion_subset hGsub) (MeasurableSet.iUnion hGm).nullMeasurableSet
      (hUG ▸ ENNReal.ofReal_ne_top), hUG, Real.volume_Icc, sub_zero, tsub_self]
  have hlip : ∀ u v, |gap t a b u - gap t a b v| ≤ |V u - V v| := by
    have key : ∀ u v, v ≤ u → |gap t a b u - gap t a b v| ≤ |V u - V v| := by
      intro u v h
      have h1 := ha.cum_mono h
      have h2 := hb.cum_mono h
      have e : V u - V v = (cum t a u - cum t a v) + (cum t b u - cum t b v) := by
        simp only [hV, hcdef, ha.cum_add hb]
        ring
      have e' : gap t a b u - gap t a b v =
          (cum t a u - cum t a v) - (cum t b u - cum t b v) := by
        unfold gap
        ring
      rw [e, e', abs_of_nonneg (add_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)), abs_le]
      exact ⟨by linarith, by linarith⟩
    intro u v
    rcases le_total v u with h | h
    · exact key u v h
    · rw [abs_sub_comm, abs_sub_comm (V u)]
      exact key v u h
  set φ : ℝ → ℝ := fun x => gap t a b (Function.invFunOn V C x) with hφ
  have hinv : ∀ x ∈ V '' C, V (Function.invFunOn V C x) = x := fun x hx =>
    Function.invFunOn_eq (s := C) (f := V) hx
  have hφl : LipschitzOnWith 1 φ (V '' C) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    refine (hlip _ _).trans_eq ?_
    rw [hinv x hx, hinv y hy]
  have himg : gap t a b '' C ⊆ φ '' (V '' C) := by
    rintro y ⟨u, hu, rfl⟩
    refine ⟨V u, mem_image_of_mem V hu, ?_⟩
    have h := hlip (Function.invFunOn V C (V u)) u
    rw [hinv _ (mem_image_of_mem V hu), sub_self, abs_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  refine measure_mono_null himg ?_
  have h := hφl.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, hnull, mul_zero] at h
  exact nonpos_iff_eq_zero.1 h

/-- The closure of the values of the difference on a window is still null. -/
theorem null_closure (ha : Jumps t a) (hb : Jumps t b) {s M : ℝ} (hsM : s ≤ M) :
    volume (closure (gap t a b '' Icc s M)) = 0 := by
  set d := gap t a b with hd
  have hsub : closure (d '' Icc s M) ⊆ d '' {u | u ∈ Icc s M ∧ ∀ n, t n ≠ u} ∪
      (range (fun n => d (t n)) ∪ range fun n => d (t n) + (jump t a (t n) - jump t b (t n))) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_closure_iff_seq_limit.1 hy
    choose u hu hux using hx
    obtain ⟨w, hw, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hu
    have hy' : Tendsto (fun k => d (u (φ k))) atTop (𝓝 y) := by
      simp only [hux]
      exact hxy.comp hφ.tendsto_atTop
    have hfr : (∃ᶠ k in atTop, u (φ k) < w) ∨ (∃ᶠ k in atTop, u (φ k) = w) ∨
        ∃ᶠ k in atTop, w < u (φ k) := by
      rw [← frequently_or_distrib, ← frequently_or_distrib]
      exact Frequently.of_forall fun k => lt_trichotomy _ _
    have hcase : y = d w ∨ y = d w + (jump t a w - jump t b w) := by
      rcases hfr with h | h | h
      · obtain ⟨ψ, hψ, hlt⟩ := extraction_of_frequently_atTop h
        have h1 : Tendsto (fun k => u (φ (ψ k))) atTop (𝓝[<] w) :=
          tendsto_nhdsWithin_iff.2 ⟨hlim.comp hψ.tendsto_atTop, Eventually.of_forall hlt⟩
        exact Or.inl (tendsto_nhds_unique (hy'.comp hψ.tendsto_atTop)
          ((tendsto_gap_left ha hb w).comp h1))
      · obtain ⟨ψ, hψ, heq⟩ := extraction_of_frequently_atTop h
        have h1 : Tendsto (fun k => d (u (φ (ψ k)))) atTop (𝓝 (d w)) := by
          simp only [heq]
          exact tendsto_const_nhds
        exact Or.inl (tendsto_nhds_unique (hy'.comp hψ.tendsto_atTop) h1)
      · obtain ⟨ψ, hψ, hlt⟩ := extraction_of_frequently_atTop h
        have h1 : Tendsto (fun k => u (φ (ψ k))) atTop (𝓝[>] w) :=
          tendsto_nhdsWithin_iff.2 ⟨hlim.comp hψ.tendsto_atTop, Eventually.of_forall hlt⟩
        exact Or.inr (tendsto_nhds_unique (hy'.comp hψ.tendsto_atTop)
          ((tendsto_gap_right ha hb w).comp h1))
    by_cases hj : ∀ n, t n ≠ w
    · rw [jump_of_ne hj, jump_of_ne hj, sub_self, add_zero, or_self] at hcase
      exact Or.inl ⟨w, ⟨hw, hj⟩, hcase.symm⟩
    push Not at hj
    obtain ⟨n, hn⟩ := hj
    rcases hcase with h | h
    · exact Or.inr (Or.inl ⟨n, by rw [h, ← hn]⟩)
    · exact Or.inr (Or.inr ⟨n, by rw [h, ← hn]⟩)
  refine measure_mono_null hsub (measure_union_null (null_values ha hb hsM) ?_)
  exact ((countable_range _).union (countable_range _)).measure_zero _

end IGBlueprint.Lib.N76_4Overlap
