import IGBlueprint.Lib.N29_8PropWalls
import IGBlueprint.Lib.LiftedFuture

/-!
# Node 29.8, proper domains: the crossing of a lens by a stopped line

`cross_data`: a line which crosses a lens is in its closure exactly during one time interval.
`cross_stopped`: the same line, translated and known only up to the end of this interval, crosses the translated
lens with the same traversal.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Lens

local notation "𝕀" => unitInterval

variable {l : Lens}

theorem continuousOn_inverse (hv : l.valid) :
    ContinuousOn (InverseOn l.chart (closure half)) (closure l.room) := by
  have h1 := LiftedFuture.continuousOn_invFunOn (K := closure half) isClosed_closure.isCompact hv.2.2.1
    hv.2.2.2.1.injOn
  rw [hv.2.2.2.1.image_eq] at h1
  refine h1.congr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := hv.2.2.2.1.surjOn hy
  have h2 := Function.invFunOn_mem (f := l.chart) (s := closure half) ⟨x, hx, rfl⟩
  have h3 := Function.invFunOn_eq (f := l.chart) (s := closure half) ⟨x, hx, rfl⟩
  have h4 : InverseOn l.chart (closure half) (l.chart x) ∈ closure half ∧
      l.chart (InverseOn l.chart (closure half) (l.chart x)) = l.chart x :=
    Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ l.chart z = l.chart x) ⟨x, hx, rfl⟩
  exact hv.2.2.2.1.injOn h4.1 h2 (h4.2.trans h3.symm)

theorem mem_room (hK : IsCompact (closure (points l.dom))) {w : ℂ} :
    pt (pk w) ∈ closure l.room ↔ w ∈ closure (points l.dom) := by
  rw [closure_room hK]
  exact ⟨by rintro ⟨v, hv, he⟩; rwa [← pk_injective (OnePoint.coe_injective he)], fun h => ⟨w, h, rfl⟩⟩

/-- The part of the arc of a line between two times, on the chart of the lens. -/
def arcIn (l : Lens) (q : ℝ → ℂ) (S S' x : ℝ) : Sph :=
  InverseOn l.chart (closure half) (pt (lineArc q (S + (S' - S) * x)))

/-- The line `q` crosses the lens between the times `s` and `t`. -/
structure Cross (l : Lens) (q : ℝ → ℂ) (S S' : ℝ) : Prop where
  hS : S ∈ Ioo (0 : ℝ) 1
  hS' : S' ∈ Ioo (0 : ℝ) 1
  lt : S < S'
  entry : l.entry = pt (pk (q (N29_5Fin.lt S)))
  exit : l.exit = pt (pk (q (N29_5Fin.lt S')))
  mem : ∀ u ≤ N29_5Fin.lt S', q u ∈ closure (points l.dom) ↔ N29_5Fin.lt S ≤ u
  inner : ∃ u ∈ Ioo (N29_5Fin.lt S) (N29_5Fin.lt S'), q u ∈ points l.dom

theorem finite_time {q : ℝ → ℂ} {x : Sph} {S : ℝ} (hS : S ∈ Icc (0 : ℝ) 1) (h : x = pt (lineArc q S))
    (hx : x = pt (pk (unpack x))) : S ∈ Ioo (0 : ℝ) 1 := by
  refine mem_Ioo_of_Diam hS (f := q) ?_
  rw [← OnePoint.coe_injective (hx.symm.trans h)]; exact pk_mem _

theorem ends_eq (hv : l.valid) (hK : IsCompact (closure (points l.dom))) :
    l.entry = pt (pk (unpack l.entry)) ∧ l.exit = pt (pk (unpack l.exit)) :=
  ⟨(chart_eq hv hK (N4_5.pt_mem_closure_half (z := 0) (by simp))).2,
    (chart_eq hv hK N4_5.pole_mem_closure_half).2⟩

/-- **A crossing of the whole line.** -/
theorem cross_data (hv : l.valid) (hK : IsCompact (closure (points l.dom))) {b : Passage}
    (hb : ProperLine b.pos) (h : l.crosses b.packedLine) :
    ∃ S S', Cross l b.pos S S' ∧
      l.traversal b.packedLine = Curve.ofFun (arcIn l b.pos S S') := by
  obtain ⟨hp, htr, hin⟩ := h
  obtain ⟨e1, e2⟩ := ends_eq hv hK
  obtain ⟨S, hS, hSe⟩ := packed_point hb hp.1
  obtain ⟨S', hS', hSe'⟩ := packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe, hSe'] at hp; exact (precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => entry_ne_exit hv (by rw [hSe, hSe', h])
  have hSo := finite_time hS hSe e1
  have hSo' := finite_time hS' hSe' e2
  obtain ⟨φ, hφ⟩ := packed_par hb
  have hbt := between_eq hb hS hS' hlt
  have htr' : ∀ u : ℝ, b.pos u ∈ closure (points l.dom) ↔ N29_5Fin.lt S ≤ u ∧ u ≤ N29_5Fin.lt S' := by
    intro u
    obtain ⟨U, hU, rfl⟩ := N29_5Fin.exists_lt u
    rw [← mem_room hK]
    have h1 : pt (pk (b.pos (N29_5Fin.lt U))) = pt (lineArc b.pos U) := by rw [lineArc_mid hU]
    have h2 : pt (lineArc b.pos U) ∈ b.packedLine.trace := by
      rw [packed_trace hb]; exact ⟨_, ⟨U, Ioo_subset_Icc_self hU, rfl⟩, rfl⟩
    rw [h1]
    have h3 : pt (lineArc b.pos U) ∈ closure l.room ↔
        pt (lineArc b.pos U) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [htr]; exact ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩
    rw [h3, hSe, hSe', hbt.1, lt_strictMono.le_iff_le hSo hU, lt_strictMono.le_iff_le hU hSo']
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
      have := lineArc_injOn hb ⟨hS.1.trans hx.1, hx.2.trans hS'.2⟩ (Ioo_subset_Icc_self hU)
        (OnePoint.coe_injective he)
      rw [← this]; exact hx
    · exact fun h => ⟨_, ⟨U, h, rfl⟩, rfl⟩
  refine ⟨S, S', ⟨hSo, hSo', hlt, by rw [hSe, lineArc_mid hSo], by rw [hSe', lineArc_mid hSo'],
    fun u hu => (htr' u).trans ⟨fun h => h.1, fun h => ⟨h, hu⟩⟩, ?_⟩, ?_⟩
  · obtain ⟨x, hx, w, hw, he⟩ := hin
    rw [hSe, hSe', hbt.2] at hx
    obtain ⟨_, ⟨U, hU, rfl⟩, rfl⟩ := hx
    have hUo : U ∈ Ioo (0 : ℝ) 1 := ⟨hSo.1.trans hU.1, hU.2.trans hSo'.2⟩
    refine ⟨N29_5Fin.lt U, ⟨lt_strictMono hSo hUo hU.1, lt_strictMono hUo hSo' hU.2⟩, ?_⟩
    have h1 : pk w = pk (b.pos (N29_5Fin.lt U)) := by
      rw [← lineArc_mid (f := b.pos) hUo]; exact OnePoint.coe_injective he
    rw [← pk_injective h1]; exact hw
  · unfold Lens.traversal
    rw [hSe, hSe', par_between_map hφ hS hS' hlt]
    · rfl
    · refine (continuousOn_inverse hv).mono ?_
      have h1 := (hbt.1.symm.trans (by rw [← hSe, ← hSe', htr])).subset.trans inter_subset_right
      rw [image_image] at h1; exact h1

theorem clk_one (T : ℝ) : N29_5Fin.lt (clk T 1) = T := by rw [lt_clk one_pos, Real.log_one, add_zero]

/-- **The crossing of the stopped line.** -/
theorem cross_stopped (hv : l.valid) (hK : IsCompact (closure (points l.dom))) {b : Passage} {S S' : ℝ}
    (hb : ProperLine b.pos) (h : Cross l b.pos S S') :
    l.crosses (b.packedTo (N29_5Fin.lt S')) ∧
      l.traversal (b.packedTo (N29_5Fin.lt S')) = Curve.ofFun (arcIn l b.pos S S') := by
  set t := N29_5Fin.lt S' with ht
  obtain ⟨φ, hφ⟩ := stopped_par hb t
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have hc1 : clk t 1 = S' := lt_strictMono.injOn ⟨clk_pos one_pos, (clk_mem zero_le_one).2⟩ h.hS' (clk_one t)
  obtain ⟨s, hs, hsS⟩ : ∃ s ∈ Ioo (0 : ℝ) 1, clk t s = S := by
    have := (clk_image (T := t) le_rfl one_pos).symm.subset
      (show S ∈ Ioo (clk t 0) (clk t 1) by rw [clk_zero, hc1]; exact ⟨h.hS.1, h.lt⟩)
    exact this
  have hsI : s ∈ 𝕀 := Ioo_subset_Icc_self hs
  have hen : l.entry = pt (lineArc b.pos (clk t s)) := by rw [hsS, lineArc_mid h.hS]; exact h.entry
  have hex : l.exit = pt (lineArc b.pos (clk t 1)) := by rw [hc1, lineArc_mid h.hS']; exact h.exit
  -- the points of the stopped line in the closed lens
  have hmem : ∀ x ∈ 𝕀, pt (lineArc b.pos (clk t x)) ∈ closure l.room ↔ s ≤ x := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · refine ⟨fun h1 => ?_, fun h1 => absurd h1 (by rw [← h0]; exact not_le.2 hs.1)⟩
      rw [← h0, clk_zero, lineArc_zero, closure_room hK] at h1
      obtain ⟨w, -, hw⟩ := h1
      exact absurd (OnePoint.coe_injective hw ▸ pk_mem w) neg_one_notMem_Diam
    · have hxo : clk t x ∈ Ioo (0 : ℝ) 1 := ⟨clk_pos h0, (clk_mem h0.le).2⟩
      rw [lineArc_mid hxo, mem_room hK, h.mem _ (by rw [lt_clk h0]; linarith [Real.log_nonpos h0.le hx.2]),
        lt_strictMono.le_iff_le h.hS hxo, ← hsS]
      constructor
      · intro h1; by_contra h2
        exact absurd h1 (not_le.2 (clk_mono h0.le (not_le.1 h2)))
      · intro h1
        rcases h1.eq_or_lt with h2 | h2
        · rw [h2]
        · exact (clk_mono hs.1.le h2).le
  have htr := par_trace hφ hsI h1I hs.2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hen, hex]; exact par_precedes hφ hsI h1I hs.2.le
  · rw [hen, hex, htr, par_whole hφ]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxI : x ∈ 𝕀 := ⟨hs.1.le.trans hx.1, hx.2⟩
      exact ⟨⟨x, hxI, rfl⟩, (hmem x hxI).2 hx.1⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨(hmem x hx).1 hy, hx.2⟩, rfl⟩
  · obtain ⟨u, hu, hud⟩ := h.inner
    obtain ⟨U, hU, rfl⟩ := N29_5Fin.exists_lt u
    have h2 : S < U := (lt_strictMono.lt_iff_lt h.hS hU).1 hu.1
    have h3 : U < S' := (lt_strictMono.lt_iff_lt hU h.hS').1 hu.2
    obtain ⟨x, hx, rfl⟩ := (clk_image (T := t) hs.1.le hs.2).symm.subset
      (show U ∈ Ioo (clk t s) (clk t 1) by rw [hsS, hc1]; exact ⟨h2, h3⟩)
    refine ⟨pt (lineArc b.pos (clk t x)), ?_, _, hud, ?_⟩
    · rw [hen, hex, par_open hφ hsI h1I hs.2]; exact ⟨x, hx, rfl⟩
    · rw [lineArc_mid hU]; rfl
  · unfold Lens.traversal
    rw [hen, hex, par_between_map hφ hsI h1I hs.2]
    · have hd := sub_pos.2 h.lt
      have hd1 := sub_pos.2 hs.2
      let m : ℝ → ℝ := fun x => (clk t (s + (1 - s) * x) - S) / (S' - S)
      have hmv : ∀ x, S + (S' - S) * m x = clk t (s + (1 - s) * x) := fun x => by
        show S + (S' - S) * (_ / _) = _
        rw [mul_div_cancel₀ _ hd.ne']; ring
      have hsx : ∀ x ∈ 𝕀, s + (1 - s) * x ∈ Icc s 1 := fun x hx =>
        ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      have hcm : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → clk t x ≤ clk t y := fun {x y} hx hxy => by
        rcases hxy.eq_or_lt with h2 | h2
        · rw [h2]
        · exact (clk_mono hx h2).le
      have hmI : ∀ x ∈ 𝕀, m x ∈ 𝕀 := fun x hx => by
        have h2 := hsx x hx
        have h3 := hcm hs.1.le h2.1
        have h4 := hcm (hs.1.le.trans h2.1) h2.2
        rw [hsS] at h3; rw [hc1] at h4
        exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
      have hGc : ContinuousOn (arcIn l b.pos S S') 𝕀 := by
        have hI : ∀ x ∈ 𝕀, S + (S' - S) * x ∈ Icc S S' := fun x hx =>
          ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
        refine (continuousOn_inverse hv).comp (OnePoint.continuous_coe.comp_continuousOn
          ((lineArc_continuousOn hb).comp (by fun_prop) fun x hx => ?_)) fun x hx => ?_
        · exact ⟨h.hS.1.le.trans (hI x hx).1, (hI x hx).2.trans h.hS'.2.le⟩
        · have h2 := hI x hx
          have h3 : S + (S' - S) * x ∈ Ioo (0 : ℝ) 1 := ⟨h.hS.1.trans_le h2.1, h2.2.trans_lt h.hS'.2⟩
          show pt (lineArc b.pos (S + (S' - S) * x)) ∈ _
          rw [lineArc_mid h3, mem_room hK, h.mem _ (lt_strictMono.monotoneOn h3 h.hS' h2.2)]
          exact lt_strictMono.monotoneOn h.hS h3 h2.1
      have e : (fun x => InverseOn l.chart (closure half) (pt (lineArc b.pos (clk t (s + (1 - s) * x))))) =
          arcIn l b.pos S S' ∘ m := by
        funext x
        show _ = InverseOn l.chart (closure half) (pt (lineArc b.pos (S + (S' - S) * m x)))
        rw [hmv]
      rw [e]
      refine N5_2.ofFun_comp hGc hmI ?_ ?_ ?_ ?_
      · refine ContinuousOn.div_const (ContinuousOn.sub ((clk_cont t).comp (by fun_prop) fun x hx => ?_)
          continuousOn_const) _
        exact hs.1.le.trans (hsx x hx).1
      · intro x hx y hy hxy
        refine div_le_div_of_nonneg_right (sub_le_sub_right (hcm (hs.1.le.trans (hsx x hx).1) ?_) _) hd.le
        nlinarith
      · show (clk t (s + (1 - s) * 0) - S) / (S' - S) = 0
        rw [mul_zero, add_zero, hsS, sub_self, zero_div]
      · show (clk t (s + (1 - s) * 1) - S) / (S' - S) = 1
        rw [mul_one, add_sub_cancel, hc1, div_self hd.ne']
    · refine (continuousOn_inverse hv).mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hmem x ⟨hs.1.le.trans hx.1, hx.2⟩).2 hx.1

end IGBlueprint.Lib.N29_8Prop
