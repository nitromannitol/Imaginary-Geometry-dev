import IGBlueprint.Lib.N15_8FinStrip
import IGBlueprint.Lib.N15_8FinMarkov

/-!
# Node 15.8: the two walls of the future and of the reflected past

`Shape a E`: the first arm of `a` is landed, the second one is the image of the good path `E` in its left
domain. `turnMap a`: the reflected chart of this domain, moved by `1`. It carries the left wall of the
future gaps of `a` onto the left wall of the past gaps of the reflected pair, and the positive ray onto
itself, both reversed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

theorem pt_zero' : pt 0 = realPt 0 := by simp [realPt]

/-! ### Joins and pieces -/

theorem join_facts {a b : Curve} (ha : a.Simple) (hb : b.Simple) (hab : a.finish = b.start)
    (hm : ∀ z ∈ a.trace, z ∈ b.trace → z = b.start) : (a.join b).Simple ∧
      (a.join b).trace = a.trace ∪ b.trace ∧ (a.join b).start = a.start ∧
      (a.join b).finish = b.finish := by
  have hc : ContinuousOn (N1_1J.joinF a b) I := (N1_1J.continuous_joinF hab).continuousOn
  have hsp := fun u : I => N1_2.ofFun_spec hc u
  have lo : ∀ {t : ℝ}, t ≤ 1/2 → N1_1J.joinF a b t = a.run (2 * t) := N15_6P.joinF_lo
  have hi : ∀ {t : ℝ}, ¬ t ≤ 1/2 → N1_1J.joinF a b t = b.run (2 * t - 1) := N15_6P.joinF_hi
  have key : ∀ t ∈ I, ∀ s ∈ I, t ≤ 1/2 → ¬ s ≤ 1/2 → a.run (2 * t) ≠ b.run (2 * s - 1) := by
    intro t ht s hs h1 h2 he
    have hr : 2 * s - 1 ∈ I := ⟨by linarith, by linarith [hs.2]⟩
    have h3 := hm _ (N9_8.run_mem_trace a (2 * t)) (he ▸ N9_8.run_mem_trace b _)
    rw [he] at h3
    have := hb hr ⟨le_rfl, zero_le_one⟩ h3
    linarith
  have hinj : InjOn (N1_1J.joinF a b) I := by
    intro t ht s hs he
    by_cases h1 : t ≤ 1/2 <;> by_cases h2 : s ≤ 1/2
    · rw [lo h1, lo h2] at he
      have := ha ⟨by linarith [ht.1], by linarith⟩ ⟨by linarith [hs.1], by linarith⟩ he
      linarith
    · rw [lo h1, hi h2] at he
      exact absurd he (key t ht s hs h1 h2)
    · rw [hi h1, lo h2] at he
      exact absurd he.symm (key s hs t ht h2 h1)
    · rw [hi h1, hi h2] at he
      have := hb ⟨by linarith, by linarith [ht.2]⟩ ⟨by linarith, by linarith [hs.2]⟩ he
      linarith
  rw [N1_1J.join_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Curve.ofFun
    refine N4_5B.simple_ofRaw fun u v he => ?_
    rw [hsp, hsp] at he
    exact Subtype.ext (hinj u.2 v.2 he)
  · rw [N5_2.trace_ofFun hc]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases h1 : t ≤ 1/2
      · rw [lo h1]; exact Or.inl (N9_8.run_mem_trace _ _)
      · rw [hi h1]; exact Or.inr (N9_8.run_mem_trace _ _)
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨t/2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [lo (by linarith [ht.2])]; congr 1; ring
      · rcases ht.1.lt_or_eq with h0 | h0
        · refine ⟨(t+1)/2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
          rw [hi (by linarith)]; congr 1; ring
        · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
          rw [lo le_rfl, ← h0, show (2 : ℝ) * (1/2) = 1 by norm_num]
          exact hab
  · unfold Curve.ofFun
    rw [N4_3Rep.start_ofRaw, hsp]
    show N1_1J.joinF a b 0 = _
    rw [lo (by norm_num), mul_zero]; rfl
  · unfold Curve.ofFun
    rw [N4_3Rep.finish_ofRaw, hsp]
    show N1_1J.joinF a b 1 = _
    rw [hi (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]; rfl

theorem piece_facts : (linePiece 1 0).Simple ∧ (linePiece 1 0).trace = realPt '' Icc 0 1 ∧
    (linePiece 1 0).start = realPt 1 ∧ (linePiece 1 0).finish = realPt 0 := by
  have hc : ContinuousOn (fun t : ℝ => realPt (1 + t * (0 - 1))) I :=
    (contReal.comp (by fun_prop)).continuousOn
  have hsp := fun u : I => N1_2.ofFun_spec hc u
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold linePiece Curve.ofFun
    refine N4_5B.simple_ofRaw fun u v he => ?_
    rw [hsp, hsp] at he
    have := N9_8.realPt_injective he
    exact Subtype.ext (by linarith)
  · unfold linePiece
    rw [N5_2.trace_ofFun hc]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp only; congr 1; ring⟩
  · unfold linePiece Curve.ofFun
    rw [N4_3Rep.start_ofRaw, hsp]
    simp
  · unfold linePiece Curve.ofFun
    rw [N4_3Rep.finish_ofRaw, hsp]
    simp

theorem esc_trace {c : Curve} {y : ℝ} (hL : N15_6P.Land c y) :
    (escaping c).trace = c.trace ∪ insert pole (realPt '' Iic y) := by
  refine Subset.antisymm (fun z hz => ?_) (union_subset hL.trace_sub_esc ?_)
  · rcases hL.mem_esc hz with h | h | ⟨x, hx, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x, le_of_lt hx, h.symm⟩)
  · rintro z hz
    obtain ⟨t, ht, rfl⟩ : z ∈ (N15_6P.ray y).trace := by
      rw [N15_6P.ray_trace]
      rcases hz with h | ⟨x, hx, rfl⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h]; simp [N15_6P.rayF]⟩
      · have hx' : 0 ≤ y - x := sub_nonneg.2 hx
        have h1 : 0 < 1 + (y - x) := by linarith
        have h2 : (y - x) / (1 + (y - x)) < 1 := (div_lt_one h1).2 (by linarith)
        refine ⟨(y - x) / (1 + (y - x)), ⟨div_nonneg hx' h1.le, h2.le⟩, ?_⟩
        rw [N15_6P.rayF, ite_eq_left h2]
        congr 1
        field_simp
        ring
    rw [hL.trace_esc]
    rcases ht.1.lt_or_eq with h0 | h0
    · refine ⟨(t+1)/2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [N15_6P.joinF_hi (by linarith)]; congr 1; ring
    · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [N15_6P.joinF_lo le_rfl, ← h0, show (2 : ℝ) * (1/2) = 1 by norm_num]
      exact hL.match

/-! ### Real intervals -/

theorem real_conn {M : Set Sph} (hM : IsPreconnected M) (hs : M ⊆ range realPt) {u v : ℝ}
    (hu : realPt u ∈ M) (hv : realPt v ∈ M) {w : ℝ} (hw : w ∈ Icc u v) : realPt w ∈ M := by
  have h1 : realPt '' (realPt ⁻¹' M) = M := image_preimage_eq_of_subset hs
  have h2 : IsPreconnected (realPt ⁻¹' M) := by
    rw [← N6_6.isEmbedding_realPt.isInducing.isPreconnected_image, h1]
    exact hM
  exact h2.Icc_subset hu hv hw

theorem sm_real {x : ℝ} (hx : x ≠ -1) : stripMirror (realPt x) = realPt ((x + 1)⁻¹ - 1) := by
  rw [sm_eq]
  show down (antiExchange (up (realPt x))) = _
  rw [up_real, anti_real (fun h => hx (by linarith)), down_real]

theorem sm_pole : stripMirror pole = realPt (-1) := by
  rw [sm_eq]
  show down (antiExchange (up pole)) = _
  rw [up_pole, show antiExchange pole = pt 0 from by
    show mirror (exchange pole) = _
    rw [N6_3.exchange_pole, N5_4.mirror_pt_zero], pt_zero', down_real]
  norm_num

theorem sm_mark : stripMirror (realPt (-1)) = pole := by rw [← sm_pole, sm_invol]

namespace Inc

variable {r : Curve} {q : Pocket} (h : Inc r q)
include h

/-- The chart on the positive ray, as an increasing function. -/
theorem climb : ∃ T : ℝ → ℝ, (∀ s, 0 < s → incomingChart r (realPt s) = realPt (T s) ∧ T s < 0) ∧
    StrictMonoOn T (Ioi 0) ∧ T 1 = -1 := by
  refine ⟨fun s => q.atReal (-s⁻¹), fun s hs => ?_, fun s hs t ht hst => ?_, ?_⟩
  · have hn : -s⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hs)
    have hb := N5_3Fin.coord_base h.spec.1 (h.ray hn)
    constructor
    · rw [h.eq]
      show q.chart (exchange (realPt s)) = _
      rw [DefectA03.exchange_realPt hs.ne', hb.1]
    · have h6 : 0 < q.side.sign * q.atReal (-s⁻¹) := hb.2.2
      rw [h.side] at h6
      have h7 : 0 < (-1 : ℝ) * q.atReal (-s⁻¹) := h6
      show q.atReal (-s⁻¹) < 0
      linarith
  · exact N5_3Fin.atReal_mono h.spec.1 (h.ray (neg_lt_zero.2 (inv_pos.2 hs)))
      (h.ray (neg_lt_zero.2 (inv_pos.2 ht)))
      (neg_lt_neg ((inv_lt_inv₀ (show 0 < t from ht) (show 0 < s from hs)).2 hst))
  · show q.atReal (-(1 : ℝ)⁻¹) = -1
    rw [inv_one, h.at_mark]

theorem conn_image {M : Set Sph} (hM : IsPreconnected M) (hs : M ⊆ closure half) :
    IsPreconnected (incomingChart r '' M) := hM.image _ (h.cont.mono hs)

/-- The chart on `[0,1]`. -/
theorem low {x : ℝ} (hx : r.finish = realPt x) :
    incomingChart r '' (realPt '' Icc 0 1) = realPt '' Icc x (-1) := by
  obtain ⟨T, hT, hmono, h1⟩ := h.climb
  have hz : incomingChart r (realPt 0) = realPt x := by rw [← pt_zero', h.zero, hx]
  have hrng : ∀ b : ℝ, 0 ≤ b → incomingChart r '' (realPt '' Icc 0 b) ⊆ range realPt := by
    rintro b hb _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rcases hs.1.lt_or_eq with h0 | h0
    · exact ⟨_, (hT s h0).1.symm⟩
    · rw [← h0, hz]; exact ⟨x, rfl⟩
  have hcon : ∀ b : ℝ, IsPreconnected (incomingChart r '' (realPt '' Icc 0 b)) := fun b =>
    h.conn_image (isPreconnected_Icc.image _ contReal.continuousOn) (by
      rintro _ ⟨s, -, rfl⟩; exact N9_8.realPt_mem_closure_half s)
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rcases hs.1.lt_or_eq with h0 | h0
    · rw [(hT s h0).1]
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · by_contra hlt
        have hlt' : T s < x := not_le.1 hlt
        obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := real_conn (hcon s) (hrng s h0.le) (u := T s) (v := x)
          (w := (T s + x)/2) ⟨_, ⟨s, ⟨h0.le, le_rfl⟩, rfl⟩, (hT s h0).1⟩
          ⟨_, ⟨0, ⟨le_rfl, h0.le⟩, rfl⟩, hz⟩ ⟨by linarith, by linarith⟩
        rcases hu.1.lt_or_eq with hu0 | hu0
        · rw [(hT u hu0).1] at he
          have e := N9_8.realPt_injective he
          have := hmono.monotoneOn hu0 h0 hu.2
          linarith
        · rw [← hu0, hz] at he
          have e := N9_8.realPt_injective he
          linarith
      · rw [← h1]; exact hmono.monotoneOn h0 (mem_Ioi.2 one_pos) hs.2
    · obtain ⟨y, hy, hf⟩ := h.land.finish
      rw [← h0, hz]
      have := N9_8.realPt_injective (hf.trans hx)
      exact ⟨x, ⟨le_rfl, by rw [← this]; exact le_of_lt hy⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact real_conn (hcon 1) (hrng 1 zero_le_one) ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hz⟩
      ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by rw [(hT 1 one_pos).1, h1]⟩ hw

/-- The chart beyond `1`. -/
theorem high : (incomingChart r ∘ up) '' (alongRay .right).trace = realPt '' Icc (-1) 0 := by
  obtain ⟨T, hT, hmono, h1⟩ := h.climb
  have hp : incomingChart r pole = realPt 0 := by rw [h.pole', pt_zero']
  have hval : ∀ {s : ℝ}, 0 ≤ s → (incomingChart r ∘ up) (realPt s) = realPt (T (s+1)) := fun {s} hs => by
    show incomingChart r (up (realPt s)) = _
    rw [up_real, (hT _ (by linarith)).1]
  have hA := N7_3Fin.alongRay_trace .right
  have hsub : (incomingChart r ∘ up) '' (alongRay .right).trace ⊆ realPt '' Icc (-1) 0 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hA] at hz
    rcases hz with rfl | ⟨s, hs, rfl⟩
    · exact ⟨0, ⟨by norm_num, le_rfl⟩, by show _ = incomingChart r (up pole); rw [up_pole, hp]⟩
    · have hs' : 0 ≤ s := by simpa [Side.sign] using hs
      rw [hval hs']
      refine ⟨_, ⟨?_, (hT _ (by linarith)).2.le⟩, rfl⟩
      rw [← h1]
      exact hmono.monotoneOn (mem_Ioi.2 one_pos) (show 0 < s + 1 by linarith) (by linarith)
  refine Subset.antisymm hsub ?_
  rintro _ ⟨w, hw, rfl⟩
  have hcon : IsPreconnected ((incomingChart r ∘ up) '' (alongRay .right).trace) := by
    rw [image_comp]
    refine h.conn_image ((isPreconnected_Icc.image _ (N5_2Fin.continuousOn_run _)).image _
      cont_up.continuousOn) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact up_closure (N8_1Fin.along_sub .right hz)
  refine real_conn hcon (hsub.trans (image_subset_range _ _)) (u := -1) (v := 0) ?_ ?_ hw
  · exact ⟨realPt 0, ray_mem.2 le_rfl, by rw [hval le_rfl, zero_add, h1]⟩
  · exact ⟨pole, by rw [hA]; exact Or.inl rfl, hp⟩

end Inc

end IGBlueprint.Lib.N15_8Fin
