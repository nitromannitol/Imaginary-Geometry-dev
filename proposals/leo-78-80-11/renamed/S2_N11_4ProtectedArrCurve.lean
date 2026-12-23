import IGBlueprint.Lib.N11_3FinSeg
import IGBlueprint.Lib.S2_N11_4Models
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N33_1FinBase

/-!
The curve facts for the arrival chord of the protected stroke: the path drawn so far is the departure
followed by the middle; read backwards in the coordinates of the box it is `seg H 1 0`, the middle is
`seg H 1 (1/2)`, and the departure `H '' [0, 1/2]` stays far below the box.
-/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Arr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_1FinFin IGBlueprint.Lib.N11_4

variable {F H : ℝ → Sph} {a b : ℝ}

/-- `startIn` of a piece, read on the parameter of the path. -/
theorem seg_startIn (hF : ContinuousOn F unitInterval) (ha : a ∈ unitInterval) (hb : b ∈ unitInterval)
    (K : Set Curve) (e : End) (n m : ℝ) :
    startIn K e n m (seg F a b) ↔ ∃ r ∈ unitInterval, seg F a (a + (b - a) * r) ∈ K ∧
      F (a + (b - a) * r) ∉ e.near (-n) ∧ ∀ s ∈ Icc r 1, F (a + (b - a) * s) ∉ e.near (-m) := by
  obtain ⟨φ, h1, h2, h3, h4, h4', -, h6⟩ := clock_exists (seg_cont hF ha hb)
  have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hpart : ∀ r ∈ unitInterval, (seg F a b).part 0 (φ r) = seg F a (a + (b - a) * r) := by
    intro r hr
    have h := part_seg h1 h2 h3 h6 i0 hr
    rw [h4, seg_seg, mul_zero, add_zero] at h
    exact h
  have hrun : ∀ s ∈ unitInterval, (seg F a b).run (φ s) = F (a + (b - a) * s) := h6
  have honto : ∀ r ∈ unitInterval, Icc (φ r) 1 ⊆ φ '' Icc r 1 := by
    intro r hr
    have h := intermediate_value_Icc hr.2 (h2.mono (Icc_subset_Icc_left hr.1))
    rwa [h4'] at h
  constructor
  · rintro ⟨t, ht, hK, hn, hm⟩
    have ht' : t ∈ Icc (φ 0) 1 := by rw [h4]; exact ht
    obtain ⟨r, hr, rfl⟩ := honto 0 i0 ht'
    refine ⟨r, hr, hpart r hr ▸ hK, hrun r hr ▸ hn, fun s hs => ?_⟩
    have hsI : s ∈ unitInterval := ⟨hr.1.trans hs.1, hs.2⟩
    rw [← hrun s hsI]
    exact hm _ ⟨h1 hr hsI hs.1, (h3 hsI).2⟩
  · rintro ⟨r, hr, hK, hn, hm⟩
    refine ⟨φ r, h3 hr, (hpart r hr).symm ▸ hK, (hrun r hr).symm ▸ hn, fun u hu => ?_⟩
    obtain ⟨s, hs, rfl⟩ := honto r hr hu
    have hsI : s ∈ unitInterval := ⟨hr.1.trans hs.1, hs.2⟩
    rw [hrun s hsI]
    exact hm s hs

/-- A piece of an injective path is a simple curve. -/
theorem simple_seg (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval) :
    (seg F 0 1).Simple := by
  have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨φ, -, h2, -, h4, h4', -, h6⟩ := clock_exists (seg_cont hF i0 i1)
  have hrun : ∀ s ∈ unitInterval, (seg F 0 1).run (φ s) = F s := by
    intro s hs
    exact (h6 s hs).trans (by rw [sub_zero, one_mul, zero_add])
  have honto : unitInterval ⊆ φ '' unitInterval := by
    have h := intermediate_value_Icc (zero_le_one' ℝ) h2
    rwa [h4, h4'] at h
  intro u hu v hv e
  obtain ⟨s, hs, rfl⟩ := honto hu
  obtain ⟨t, ht, rfl⟩ := honto hv
  rw [hrun s hs, hrun t ht] at e
  rw [hi hs ht e]

/-! ### The middle, and the path back to the base -/

private theorem half_mem : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
private theorem i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
private theorem i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩

/-- The first hit of a set which the middle meets is made on the middle. -/
theorem through_back (hH : ContinuousOn H unitInterval) {W : Set Sph} (hW : IsClosed W)
    (hm : ∃ s ∈ Icc (1 / 2 : ℝ) 1, H s ∈ W) :
    ∃ x ∈ unitInterval, H (1 - x / 2) ∈ W ∧
      (seg H 1 (1 / 2)).through W = seg H 1 (1 - x / 2) ∧ (seg H 1 0).through W = seg H 1 (1 - x / 2) := by
  obtain ⟨x, hx, h1, h2, h3⟩ := seg_through hH i1 half_mem hW
  have e : (1 : ℝ) + (1 / 2 - 1) * x = 1 - x / 2 := by ring
  have hit : H (1 - x / 2) ∈ W := by
    rcases hx.2.lt_or_eq with h | h
    · exact e ▸ h2 h
    obtain ⟨s, hs, hsW⟩ := hm
    set y := (1 - s) * 2 with hy
    have hyI : y ∈ unitInterval := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ey : (1 : ℝ) + (1 / 2 - 1) * y = s := by rw [hy]; ring
    rcases hyI.2.lt_or_eq with hy1 | hy1
    · exact absurd (ey ▸ hsW) (h1 y hyI (h ▸ hy1))
    · have : s = 1 - x / 2 := by rw [h]; linarith
      exact this ▸ hsW
  refine ⟨x, hx, hit, by rw [h3, e], ?_⟩
  have hx2 : x / 2 ∈ unitInterval := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have e0 : (1 : ℝ) + (0 - 1) * (x / 2) = 1 - x / 2 := by ring
  have h := seg_through_eq hH i1 i0 hW hx2 (fun y hy hlt => ?_) (e0 ▸ hit)
  · rwa [e0] at h
  have hy2 : y * 2 ∈ unitInterval := ⟨by linarith [hy.1], by linarith [hx.2]⟩
  have ey : (1 : ℝ) + (1 / 2 - 1) * (y * 2) = 1 + (0 - 1) * y := by ring
  exact ey ▸ h1 _ hy2 (by linarith)

/-- What comes after the first hit: what comes after it on the middle, and the departure. -/
theorem after_back (hH : ContinuousOn H unitInterval) {x : ℝ} (hx : x ∈ unitInterval) :
    ((seg H 1 0).after (seg H 1 (1 - x / 2))).trace =
      H '' Icc 0 (1 / 2) ∪ ((seg H 1 (1 / 2)).after (seg H 1 (1 - x / 2))).trace := by
  have hx2 : x / 2 ∈ unitInterval := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : (1 - x / 2) ∈ unitInterval := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have e0 : (1 : ℝ) + (0 - 1) * (x / 2) = 1 - x / 2 := by ring
  have e1 : (1 : ℝ) + (1 / 2 - 1) * x = 1 - x / 2 := by ring
  have h0 := seg_after (F := H) hH i1 i0 hx2
  have h1 := seg_after (F := H) hH i1 half_mem hx
  rw [e0] at h0
  rw [e1] at h1
  have l1 : (1 / 2 : ℝ) ≤ 1 - x / 2 := by linarith [hx.2]
  rw [h0, h1, seg_trace hH hc i0, seg_trace hH hc half_mem, uIcc_of_ge hc.1, uIcc_of_ge l1,
    ← image_union, Icc_union_Icc_eq_Icc (by norm_num) l1]

/-- The initial part which lies in `K` may be read on the whole path back to the base. -/
theorem startIn_back (hH : ContinuousOn H unitInterval) {K : Set Curve} {e : End} {n m : ℝ}
    (h : startIn K e n m (seg H 1 (1 / 2))) (hfar : ∀ s ∈ Icc (0 : ℝ) (1 / 2), H s ∉ e.near (-m)) :
    startIn K e n m (seg H 1 0) := by
  obtain ⟨r, hr, hK, hn, hm⟩ := (seg_startIn hH i1 half_mem K e n m).1 h
  have hr2 : r / 2 ∈ unitInterval := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have e0 : (1 : ℝ) + (0 - 1) * (r / 2) = 1 + (1 / 2 - 1) * r := by ring
  refine (seg_startIn hH i1 i0 K e n m).2 ⟨r / 2, hr2, e0.symm ▸ hK, e0.symm ▸ hn, fun s hs => ?_⟩
  have es : (1 : ℝ) + (0 - 1) * s = 1 - s := by ring
  rw [es]
  rcases le_or_gt s (1 / 2) with h2 | h2
  · have hs2 : s * 2 ∈ Icc r 1 := ⟨by linarith [hs.1], by linarith⟩
    have e2 : (1 : ℝ) + (1 / 2 - 1) * (s * 2) = 1 - s := by ring
    exact e2 ▸ hm _ hs2
  · exact hfar _ ⟨by linarith [hs.2], by linarith⟩

/-! ### Far below the box -/

/-- Far below, seen from the top end. -/
theorem far_near {q : Sph} {L M : ℝ} (h : low (-(20 * L)) q) (hM : M ≤ 20 * L) :
    q ∉ End.top.near (-M) := by
  intro hn
  have hn' : low (- -M) (exchange q) := hn
  rw [neg_neg] at hn'
  induction q using OnePoint.rec with
  | infty =>
    rcases h with h | ⟨h, -⟩
    · exact OnePoint.infty_ne_coe _ h
    · exact h rfl
  | coe z =>
    by_cases hz : z = 0
    · have e : (pt z : Sph) = pt 0 := by rw [hz]
      change low M (exchange (pt z)) at hn'
      rw [e, N17_2Ends.exchange_pt_zero] at hn'
      rcases hn' with h1 | ⟨h1, -⟩
      · exact absurd h1 (OnePoint.infty_ne_coe _)
      · exact h1 rfl
    · change low M (exchange (pt z)) at hn'
      rw [N33_1Fin.exchange_pt hz] at hn'
      have hl : level (pt z) < -(20 * L) := by
        rcases h with h | ⟨-, h⟩
        · exact absurd (OnePoint.coe_injective h) hz
        · exact h
      have hv : level (pt (-z⁻¹)) = -level (pt z) := by
        show Real.log ‖-z⁻¹‖ = -Real.log ‖z‖
        rw [norm_neg, norm_inv, Real.log_inv]
      rcases hn' with h1 | ⟨-, h1⟩
      · exact neg_ne_zero.2 (inv_ne_zero hz) (OnePoint.coe_injective h1)
      · rw [hv] at h1
        linarith

/-- A path which starts far below and ends not below passes the level. -/
theorem meets_level (hH : ContinuousOn H unitInterval) {h : ℝ} (h0 : low h (H (1 / 2))) (h1 : ¬ low h (H 1)) :
    ∃ s ∈ Icc (1 / 2 : ℝ) 1, H s ∈ atLevel h := by
  by_contra hn
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ unitInterval := Icc_subset_Icc_left (by norm_num)
  have hcov : H '' Icc (1 / 2) 1 ⊆ {q | low h q} ∪ {q | high h q} := by
    rintro _ ⟨s, hs, rfl⟩
    by_contra hc
    rw [mem_union, not_or] at hc
    exact hn ⟨s, hs, hc.2, hc.1⟩
  have hcon : IsPreconnected (H '' Icc (1 / 2) 1) := isPreconnected_Icc.image _ (hH.mono hsub)
  have hdis : Disjoint {q | low h q} {q | high h q} := by
    rw [Set.disjoint_left]
    rintro q (h2 | ⟨h2, h3⟩) (h4 | ⟨h4, h5⟩)
    · exact OnePoint.coe_ne_infty _ (h2.symm.trans h4)
    · exact h4 h2
    · exact h2 h4
    · exact lt_irrefl _ (h3.trans h5)
  have := hcon.subset_left_of_subset_union (N14_1.isOpen_low h) (N14_1.isOpen_high h) hdis hcov
    ⟨H (1 / 2), mem_image_of_mem _ ⟨le_rfl, by norm_num⟩, h0⟩
  exact h1 (this (mem_image_of_mem _ ⟨by norm_num, le_rfl⟩))

end IGBlueprint.Lib.N11_4Arr
