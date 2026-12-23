import IGBlueprint.Lib.N61_3FinRn
import IGBlueprint.Lib.N61_3FinCap

/-!
# Node 61.3: the path in the cap, one path

`Ends b m M i j`: `i`, `j` are the first and the last mark of `b`, with the gaps `m`, `M`. `Inn g p ρ b r`: up to the first full fusion the tips of
`r` are in the region of the cap. `Inn.free`: the arc of the marks is free before the fusion. `Inn.cell`: at the fusion the domain lies in the
region. `Inn.time`: a second word whose marks start in the arc has the same fusion time and the same side, if the two drivers agree up to it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Free Flow)
open IGBlueprint.Lib.N58_1Fin (start_lt)

variable {K g m M ρ : ℝ} {p : Prm} {b b' : CircleWord} {r r' : Radial}

/-- The first and the last mark. -/
structure Ends (b : CircleWord) (m M : ℝ) : Prop where
  fst : ∃ i, b.gap i = m
  lst : ∃ i, b.gap i = M
  mem : ∀ i, b.gap i ∈ Icc m M

/-- The path stays in the region up to the first full fusion. -/
def Inn (g : ℝ) (p : Prm) (ρ : ℝ) (b : CircleWord) (r : Radial) : Prop :=
  ∀ s ≤ r.firstFull b, r.tip s ∈ chO g (b.w + g) '' Reg p ρ

/-- Marks of two drivers which agree. -/
theorem Mk.mono2 {W W' N N' : Angle} (h : Mk W N) (h' : Mk W' N') (hW : Continuous W) (hW' : Continuous W') {t : ℝ≥0}
    (he : ∀ s ≤ t, W s = W' s) (h0 : N 0 ≤ N' 0) : N t ≤ N' t := by
  have hs : ∀ s ∈ Icc (0 : ℝ) t, W' s.toNNReal = W s.toNNReal := fun s hs => (he _ (Real.toNNReal_le_iff_le_coe.2 hs.2)).symm
  have F := h'.flow hW' t
  have F' : Flow (fun r => W r.toNNReal) (fun r => N' r.toNNReal) t := by
    refine ⟨F.cont, F.int.congr ?_, fun s hs' => (F.eq s hs').trans ?_, F.off.mono fun s h1 h2 => ?_⟩
    · intro s hs'
      have hs' : s ∈ Icc (0 : ℝ) t := Ioc_subset_Icc_self (by rwa [uIoc_of_le t.coe_nonneg] at hs')
      show Real.cot ((N' s.toNNReal - W' s.toNNReal) / 2) = Real.cot ((N' s.toNNReal - W s.toNNReal) / 2)
      rw [hs s hs']
    · congr 1
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hs'.1] at hx
      show Real.cot ((N' x.toNNReal - W' x.toNNReal) / 2) = Real.cot ((N' x.toNNReal - W x.toNNReal) / 2)
      rw [hs x ⟨hx.1, hx.2.trans hs'.2⟩]
    · have := h1 h2
      rwa [hs s h2] at this
  by_contra hn
  have h1 := start_lt t.coe_nonneg F' (h.flow hW t) (by simpa using not_le.1 hn)
  simp only [Real.toNNReal_zero] at h1
  linarith

theorem w_eq (b : CircleWord) (hoff : ∀ i, b.offset i = 0) (i : b.Idx) : b.v i = b.w + b.gap i := by
  unfold CircleWord.gap; rw [hoff i]; ring

section

variable (hb : Wd K b) (he : Ends b m M) (hr : Rn b r) (hg : g ∈ Ioo m M) (hm : 0 < m) (hM : M < 2 * π) (hp : Ok g m M p) (hρ : ρ ≤ p.2.2.1)
  (hin : Inn g p ρ b r)

include hb he hr hg hm hM hp hρ hin

omit hb he hr in
/-- The tips miss the arc of the marks. -/
theorem Inn.miss : ∀ s ≤ r.firstFull b, ∀ x ∈ Icc (b.w + m) (b.w + M), radialTip r.W s ≠ cis x := fun s hs x hx h => by
  obtain ⟨w, hw, h1⟩ := hin s hs
  exact arc_avoid (β := b.w + g) hg hm hM hp hρ hw (θ := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (h1.trans h)

theorem gaps_before {t : ℝ≥0} (ht : t < r.firstFull b) (i : b.Idx) : r.V i.val t - r.W t ∈ Ioo 0 (2 * π) := by
  obtain ⟨i₀, h0⟩ := he.fst
  obtain ⟨j₀, h1⟩ := he.lst
  have hW := hr.gen.cont
  have v0 : ∀ i, r.V i.val 0 = b.w + b.gap i := fun i => (hr.V0 i).trans (w_eq b hb.off i)
  have hbd : ∀ (i : b.Idx) (s), r.V i₀.val s ≤ r.V i.val s ∧ r.V i.val s ≤ r.V j₀.val s := fun i s =>
    ⟨(hr.mrk i₀).mono (hr.mrk i) hW (by rw [v0, v0, h0]; linarith [(he.mem i).1]) s,
      (hr.mrk i).mono (hr.mrk j₀) hW (by rw [v0, v0, h1]; linarith [(he.mem i).2]) s⟩
  have h2 := far_gap hr.gen (hr.mrk i₀) (hr.mrk j₀) (by rw [v0, hr.W0, add_sub_cancel_left]; exact hb.gap i₀)
    (by rw [v0, hr.W0, add_sub_cancel_left]; exact hb.gap j₀) (hbd i₀ 0).2 (t := t)
    (fun s hs x hx => Inn.miss hg hm hM hp hρ hin s (hs.trans ht.le) x (by rw [v0, v0, h0, h1] at hx; exact hx))
    (fun s hs => by
      have h3 := hr.before (hs.trans_lt ht)
      refine ⟨fun h => h3 (Or.inl fun i => ?_), fun h => h3 (Or.inr fun i => ?_)⟩
      · rw [hr.gap]; have := hbd i s; linarith [h.1, h.2]
      · rw [hr.gap]; have := hbd i s; show _ = 2 * π; linarith [h.1, h.2])
  have h3 := hbd i t
  exact ⟨by linarith [h2.1.1], by linarith [h2.2.2]⟩

/-- **Before the fusion the arc is free.** -/
theorem Inn.free {t : ℝ≥0} (ht : t < r.firstFull b) {x : ℝ} (hx : x ∈ Icc (b.w + m) (b.w + M)) : Free r.W t x := by
  obtain ⟨i₀, h0⟩ := he.fst
  have v0 : r.V i₀.val 0 = b.w + m := by rw [hr.V0, w_eq b hb.off, h0]
  have h1 := (hr.mrk i₀).free hr.gen (t := t) fun s hs => gaps_before hb he hr hg hm hM hp hρ hin (hs.trans_lt ht) i₀
  rw [v0] at h1
  exact free_conn hr.gen (fun s hs => Inn.miss hg hm hM hp hρ hin s (hs.trans ht.le)) ⟨le_rfl, by linarith [hg.1, hg.2]⟩ hx h1

/-- At the fusion it is not free. -/
theorem Inn.lost {x : ℝ} (hx : x ∈ Icc (b.w + m) (b.w + M)) : ¬ Free r.W (r.firstFull b) x := by
  obtain ⟨i₀, h0⟩ := he.fst
  obtain ⟨j₀, h1⟩ := he.lst
  have v0 : r.V i₀.val 0 = b.w + m := by rw [hr.V0, w_eq b hb.off, h0]
  have v1 : r.V j₀.val 0 = b.w + M := by rw [hr.V0, w_eq b hb.off, h1]
  refine fused_not_free hr.gen (hr.mrk i₀) (Q := r.V j₀.val) (by rw [v0, hr.W0, add_sub_cancel_left]; exact ⟨hm, by linarith [hg.1, hg.2]⟩)
    (by rw [v0, v1]; linarith [hg.1, hg.2]) (fun s hs y hy => Inn.miss hg hm hM hp hρ hin s hs y (by rwa [v0, v1] at hy)) ?_
    (by rw [v0, v1]; exact hx)
  rw [← hr.gap]
  exact hr.full.imp (fun h => h i₀) fun h => h i₀

/-- **At the fusion the domain lies in the region.** -/
theorem Inn.cell (hρ0 : 0 ≤ ρ) {z : ℂ} (hz : z ∈ radialDomain r.W (r.firstFull b)) : z ∈ chO g (b.w + g) '' (Reg p ρ ∩ H) :=
  cell_in hr.gen ⟨hm.trans hg.1, hg.2.trans hM⟩ hp hρ0 hin (Inn.lost hb he hr hg hm hM hp hρ hin ⟨by linarith [hg.1], by linarith [hg.2]⟩) hz

/-- **The second word has the same fusion.** -/
theorem Inn.time (hb' : Wd K b') (hr' : Rn b' r') (hne : b'.data ≠ []) (hw : b'.w = b.w) (hmem : ∀ i, b'.gap i ∈ Icc m M)
    (hW : ∀ s ≤ r.firstFull b, r.W s = r'.W s) : r'.firstFull b' = r.firstFull b ∧ r'.fusionSide b' = r.fusionSide b := by
  obtain ⟨i₀, h0⟩ := he.fst
  obtain ⟨j₀, h1⟩ := he.lst
  set T := r.firstFull b with hT
  have v0 : r.V i₀.val 0 = b.w + m := by rw [hr.V0, w_eq b hb.off, h0]
  have v1 : r.V j₀.val 0 = b.w + M := by rw [hr.V0, w_eq b hb.off, h1]
  have vk : ∀ k : b'.Idx, r'.V k.val 0 = b.w + b'.gap k := fun k => by rw [hr'.V0, w_eq b' hb'.off, hw]
  have hbd : ∀ k : b'.Idx, r.V i₀.val T ≤ r'.V k.val T ∧ r'.V k.val T ≤ r.V j₀.val T := fun k =>
    ⟨(hr.mrk i₀).mono2 (hr'.mrk k) hr.gen.cont hr'.gen.cont hW (by rw [v0, vk]; linarith [(hmem k).1]),
      (hr'.mrk k).mono2 (hr.mrk j₀) hr'.gen.cont hr.gen.cont (fun s hs => (hW s hs).symm) (by rw [v1, vk]; linarith [(hmem k).2])⟩
  have hgk : ∀ k : b'.Idx, r'.gap b' k T = r'.V k.val T - r.W T := fun k => by rw [hr'.gap, hW T le_rfl]
  have hside : (r.fullFusion b T → r'.fullFusion b' T) ∧ ((∀ i, r.gap b i T = fullTurn) → ∀ k, r'.gap b' k T = fullTurn) := by
    refine ⟨fun h k => ?_, fun h k => ?_⟩ <;>
    · have a1 := h i₀; have a2 := h j₀
      rw [hr.gap] at a1 a2; rw [hgk]
      have := hbd k; linarith
  have hfull : r'.allFused b' T := hr.full.imp hside.1 hside.2
  have hbef : ∀ t < T, ∀ k : b'.Idx, r'.V k.val t - r'.W t ∈ Ioo 0 (2 * π) := fun t ht k => by
    have hf := Inn.free hb he hr hg hm hM hp hρ hin ht (x := r'.V k.val 0) (by rw [vk]; exact ⟨by linarith [(hmem k).1], by linarith [(hmem k).2]⟩)
    have hf' : Free r'.W t (r'.V k.val 0) := by
      have e : EqOn r.W r'.W (Iic t) := fun s hs => hW s (le_trans hs ht.le)
      refine ⟨fun s hs h => hf.1 s hs ?_, ?_⟩
      · rw [N61_2Fin.tip_congr fun v hv => hW v (hv.trans (hs.trans ht.le))]; exact h
      · rw [← N23_1.radialDomain_eq_of_prefix e]; exact hf.2
    exact (hr'.mrk k).gap_of_free hr'.gen (by rw [vk, hr'.W0, hw, add_sub_cancel_left]; exact hb'.gap k) hf' t le_rfl
  let k₀ : b'.Idx := ⟨0, List.length_pos_of_ne_nil hne⟩
  have hTT : r'.firstFull b' = T := by
    refine le_antisymm (csInf_le (OrderBot.bddBelow _) hfull) (not_lt.1 fun h => ?_)
    have h2 := hbef _ h k₀
    rw [← hr'.gap] at h2
    rcases hr'.full with h3 | h3
    · rw [h3 k₀] at h2; exact lt_irrefl _ h2.1
    · rw [h3 k₀] at h2; exact lt_irrefl _ h2.2
  refine ⟨hTT, ?_⟩
  unfold Radial.fusionSide
  rw [hTT, ← hT]
  by_cases h2 : r.fullFusion b T
  · rw [ite_eq_left h2, ite_eq_left (hside.1 h2)]
  · have h3 := hside.2 (hr.full.resolve_left h2) k₀
    rw [ite_eq_right h2, ite_eq_right fun h4 => by
      rw [h4 k₀] at h3; exact absurd h3 (by unfold fullTurn; positivity)]

end

end IGBlueprint.Lib.N61_3Fin
