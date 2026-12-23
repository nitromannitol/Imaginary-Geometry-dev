import IGBlueprint.Lib.N28_2P3Goal
import IGBlueprint.Lib.N28_2P2bInlay
import IGBlueprint.Lib.N28_2P5Mob
import IGBlueprint.Lib.N28_2P5Nest
import IGBlueprint.Lib.N27_1FinCapC

/-!
# Node 28.2, piece P3c: nests under an inlay

`Flt G l r`: a conformal map `G` of the half-plane into itself which extends to the open base `(l, r)`, is real there
and fixes `0`. `exists_caps`: a compact set in the half-plane with the open base is inside the first of three caps, one
within the other, whose closures are inside the image of the half-plane with the open base. The caps are the images of
circle caps under `G ∘ m`, where the real Möbius map `m` fixes `0` and sends `(-1, 1)` to `(l, r)`. `shrink_goal` (with
`G = id`) and `nest_goal` are the two statements of step 2 of piece P3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint IGBlueprint.Lib.N28_2P2
open IGBlueprint.Lib.N27_1Fin (CapChart FlatAt hat hat_up kcap karc capW capW_valid icap kcap_region closure_kcap
  points_win isOpen_kcap)
open IGBlueprint.Lib.N28_2P5 (mv mv_im mv_den exists_height)

/-- The half-plane with an open base. -/
def Hl (l r : ℝ) : Set ℂ := H ∪ Complex.ofReal '' Ioo l r

/-- A conformal map of the half-plane into itself with an open base on which it is real. -/
structure Flt (G : ℂ → ℂ) (l r : ℝ) : Prop where
  l0 : l < 0
  r0 : 0 < r
  diff : DifferentiableOn ℂ G H
  maps : MapsTo G H H
  inj : InjOn G (Hl l r)
  cont : ∀ x ∈ Ioo l r, ContinuousWithinAt G {z : ℂ | 0 ≤ z.im} (x : ℂ)
  real : ∀ x ∈ Ioo l r, (G (x : ℂ)).im = 0
  zero : G 0 = 0

/-! ### The Möbius map -/

section Moeb

variable {c d : ℝ}

/-- The inverse of `mv 0 c d`. -/
def nv (c d : ℝ) (w : ℂ) : ℂ := d * w / (1 - c * w)

theorem nv_im (w : ℂ) : (nv c d w).im = d * w.im / Complex.normSq (1 - c * w) := by
  rw [nv, Complex.div_im, ← sub_div]
  congr 1
  simp
  ring

theorem nv_real (s : ℝ) : nv c d (s : ℂ) = ((d * s / (1 - c * s) : ℝ) : ℂ) := by
  unfold nv; push_cast; ring

theorem mv_zero_real (s : ℝ) : mv 0 c d (s : ℂ) = ((s / (d + c * s) : ℝ) : ℂ) := by
  unfold mv; push_cast; ring

theorem mv_nv (hd : 0 < d) {w : ℂ} (h : 1 - (c : ℂ) * w ≠ 0) : mv 0 c d (nv c d w) = w := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : (d : ℂ) + c * (nv c d w - (0 : ℝ)) = d / (1 - c * w) := by
    unfold nv; push_cast; field_simp; ring
  rw [mv, h1, Complex.ofReal_zero, sub_zero]
  show ↑d * w / (1 - ↑c * w) / (↑d / (1 - ↑c * w)) = w
  rw [div_div_div_cancel_right₀ h, mul_div_cancel_left₀ _ hd']

theorem nv_mv (hd : 0 < d) {z : ℂ} (h : (d : ℂ) + c * (z - (0 : ℝ)) ≠ 0) : nv c d (mv 0 c d z) = z := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : 1 - (c : ℂ) * mv 0 c d z = d / (d + c * (z - (0 : ℝ))) := by
    unfold mv; field_simp; ring
  rw [nv, h1]
  show ↑d * ((z - (0 : ℝ)) / (d + c * (z - (0 : ℝ)))) / (d / (d + c * (z - (0 : ℝ)))) = z
  rw [← mul_div_assoc, div_div_div_cancel_right₀ h, mul_div_cancel_left₀ _ hd', Complex.ofReal_zero, sub_zero]

end Moeb

/-- **The three caps.** -/
theorem exists_caps {G : ℂ → ℂ} {l r : ℝ} (hG : Flt G l r) {Q : Set ℂ} (hQ : IsCompact Q) (hQl : Q ⊆ Hl l r) :
    ∃ A₁ A₂ A₃ : Cap, A₁.valid ∧ A₂.valid ∧ A₃.valid ∧ A₁.within A₂ ∧ A₂.within A₃ ∧
      closure (points A₃.inside) ⊆ G '' Hl l r ∧
      MapsTo G Q (points A₁.inside ∪ Complex.ofReal '' Ioo A₁.l A₁.r) := by
  have hl := hG.l0
  have hr := hG.r0
  have hl' := hl.ne
  -- the Möbius map
  obtain ⟨c, d, hdc, hdc'⟩ : ∃ c d : ℝ, (d + c) * r = 1 ∧ (d - c) * l = -1 :=
    ⟨(1 / r + 1 / l) / 2, (1 / r - 1 / l) / 2, by field_simp; ring, by field_simp; ring⟩
  have h1 : 0 < d + c := by by_contra! h; nlinarith
  have h2 : 0 < d - c := by by_contra! h; nlinarith
  have hd : 0 < d := by linarith
  have hden : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < d + c * s := fun s hs => by nlinarith [hs.1, hs.2]
  have hmr : ∀ s ∈ Ioo (-1 : ℝ) 1, s / (d + c * s) ∈ Ioo l r := fun s hs => by
    have h3 := hden s hs
    constructor
    · rw [lt_div_iff₀ h3]
      have : 0 < (d - c) * (s - l * (d + c * s)) := by
        have : (d - c) * (s - l * (d + c * s)) = d * (1 + s) := by linear_combination (-(d + c * s)) * hdc'
        rw [this]; exact mul_pos hd (by linarith [hs.1])
      linarith [(mul_pos_iff_of_pos_left h2).1 this]
    · rw [div_lt_iff₀ h3]
      have : 0 < (d + c) * (r * (d + c * s) - s) := by
        have : (d + c) * (r * (d + c * s) - s) = d * (1 - s) := by linear_combination (d + c * s) * hdc
        rw [this]; exact mul_pos hd (by linarith [hs.2])
      linarith [(mul_pos_iff_of_pos_left h1).1 this]
  have hnr : ∀ x ∈ Ioo l r, 0 < 1 - c * x ∧ d * x / (1 - c * x) ∈ Ioo (-1 : ℝ) 1 := fun x hx => by
    have h4 : (d + c) * x < 1 := by rw [← hdc]; exact mul_lt_mul_of_pos_left hx.2 h1
    have h5 : -1 < (d - c) * x := by rw [← hdc']; exact mul_lt_mul_of_pos_left hx.1 h2
    have h3 : 0 < 1 - c * x := by nlinarith
    refine ⟨h3, ?_, ?_⟩
    · rw [lt_div_iff₀ h3]; linarith
    · rw [div_lt_iff₀ h3]; linarith
  set m : ℂ → ℂ := mv 0 c d with hm
  have hmden : ∀ z : ℂ, 0 < z.im ∨ (z.im = 0 ∧ z.re ∈ Ioo (-1 : ℝ) 1) → (d : ℂ) + c * (z - (0 : ℝ)) ≠ 0 := by
    rintro z (hz | ⟨hz, hz'⟩)
    · exact mv_den hd hz
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hz)
      rw [e]
      have := (hden _ hz').ne'
      norm_cast
      simpa using this
  have hmH : MapsTo m H H := fun z (hz : 0 < z.im) => by
    show 0 < (m z).im
    rw [hm, mv_im]
    exact div_pos (mul_pos hd hz) (Complex.normSq_pos.2 (mv_den hd hz))
  have hmd : ∀ z : ℂ, (d : ℂ) + c * (z - (0 : ℝ)) ≠ 0 → DifferentiableAt ℂ m z := fun z hz => by
    have : m = fun ζ : ℂ => (ζ - (0 : ℝ)) / (d + c * (ζ - (0 : ℝ))) := rfl
    rw [this]
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hz
  have hre : ∀ z ∈ ball (0 : ℂ) 1, z.re ∈ Ioo (-1 : ℝ) 1 := fun z hz =>
    abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
  have hdom : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → 0 < z.im ∨ (z.im = 0 ∧ z.re ∈ Ioo (-1 : ℝ) 1) := fun z hz h0 =>
    h0.lt_or_eq.imp id fun h => ⟨h.symm, hre z hz⟩
  -- the map on the closed half disc
  have hml : ∀ z : ℂ, 0 < z.im ∨ (z.im = 0 ∧ z.re ∈ Ioo (-1 : ℝ) 1) → m z ∈ Hl l r := by
    rintro z (hz | ⟨hz, hz'⟩)
    · exact Or.inl (hmH hz)
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hz)
      refine Or.inr ⟨_, hmr _ hz', ?_⟩
      rw [e, hm, mv_zero_real, Complex.ofReal_re]
  set g : ℂ → ℂ := G ∘ m with hg
  have hgd : DifferentiableOn ℂ g H := hG.diff.comp
    (fun z hz => (hmd z (mv_den hd hz)).differentiableWithinAt) hmH
  have hgi : ∀ z z' : ℂ, (0 < z.im ∨ (z.im = 0 ∧ z.re ∈ Ioo (-1 : ℝ) 1)) →
      (0 < z'.im ∨ (z'.im = 0 ∧ z'.re ∈ Ioo (-1 : ℝ) 1)) → g z = g z' → z = z' := fun z z' hz hz' he => by
    have h3 : m z = m z' := hG.inj (hml z hz) (hml z' hz') he
    rw [← nv_mv hd (hmden z hz), ← nv_mv hd (hmden z' hz')]
    show nv c d (m z) = nv c d (m z')
    rw [h3]
  have hgreal : ∀ z ∈ ball ((0 : ℝ) : ℂ) 1, z.im = 0 → (g z).im = 0 := fun z hz h0 => by
    rw [Complex.ofReal_zero] at hz
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h0)
    show (G (m z)).im = 0
    rw [e, hm, mv_zero_real]
    exact hG.real _ (hmr _ (hre z hz))
  have hgc : ContinuousOn g (ball ((0 : ℝ) : ℂ) 1 ∩ {z | 0 ≤ z.im}) := by
    rintro z ⟨hz, h0⟩
    rw [Complex.ofReal_zero] at hz
    have h3 := hdom z hz h0
    have h4 := (hmd z (hmden z h3)).continuousAt
    rcases h3 with h3 | ⟨h3, h3'⟩
    · exact ((hG.diff.differentiableAt (N28_2FinPer.isOpen_H.mem_nhds (hmH h3))).continuousAt.comp h4).continuousWithinAt
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h3)
      have h5 : m z = ((z.re / (d + c * z.re) : ℝ) : ℂ) := by
        conv_lhs => rw [e, hm, mv_zero_real]
      have h6 := hG.cont _ (hmr _ h3')
      rw [← h5] at h6
      refine h6.comp h4.continuousWithinAt fun w hw => ?_
      have hw' : 0 ≤ w.im := hw.2
      show 0 ≤ (m w).im
      rw [hm, mv_im]
      exact div_nonneg (mul_nonneg hd.le hw') (Complex.normSq_nonneg _)
  have hgup : ∀ z ∈ ball ((0 : ℝ) : ℂ) 1, 0 < z.im → 0 < (g z).im := fun z _ hz => hG.maps (hmH hz)
  have hginj : InjOn g (ball ((0 : ℝ) : ℂ) 1 ∩ {z | 0 ≤ z.im}) := fun z hz z' hz' he => by
    rw [Complex.ofReal_zero] at hz hz'
    exact hgi z z' (hdom z hz.1 hz.2) (hdom z' hz'.1 hz'.2) he
  obtain ⟨k, hk, hkf, hkc⟩ := N4_1.reflection_conj g 0 1 one_pos hgc (hgd.mono fun w hw => hw.2) hgreal
  have hki := N4_1.injOn_reflection hgup hgreal hginj hkf hkc
  have hkr : ∀ w ∈ ball ((0 : ℝ) : ℂ) 1, w.im = 0 → (k w).im = 0 := fun w hw h0 => by
    rw [hkf w hw h0.ge]; exact hgreal w hw h0
  have hku : ∀ w ∈ ball ((0 : ℝ) : ℂ) 1, 0 < w.im → 0 < (k w).im := fun w hw h0 => by
    rw [hkf w hw h0.le]; exact hgup w hw h0
  have hC : CapChart g 1 k := by
    refine ⟨one_pos, hgd, fun z hz z' hz' => hgi z z' (Or.inl hz) (Or.inl hz'), fun z hz => hG.maps (hmH hz),
      ⟨hk, hki, hku, hkr, fun w hw h0 => ?_, fun t ht => N28_2P2b.real_deriv_pos hk hki hkr hku ht⟩, ?_, ?_⟩
    · have hw' : (starRingEnd ℂ) w ∈ ball ((0 : ℝ) : ℂ) 1 := by
        rw [Complex.ofReal_zero, mem_ball_zero_iff] at hw ⊢
        rwa [RCLike.norm_conj]
      have h3 := hgup _ hw' (by rw [Complex.conj_im]; linarith)
      rw [hkc w hw h0, Complex.conj_im]
      linarith
    · rw [hkf 0 (by simp) (by simp)]
      show G (m 0) = 0
      rw [hm, show mv 0 c d 0 = 0 by simp [mv], hG.zero]
    · rintro z ⟨hz, hz'⟩
      exact (hkf z (by rwa [Complex.ofReal_zero]) (le_of_lt hz)).symm
  -- the compact set in the coordinate
  have hnden : ∀ w ∈ Hl l r, 1 - (c : ℂ) * w ≠ 0 := by
    rintro w (hw | ⟨x, hx, rfl⟩)
    · intro h0
      have hw' : 0 < w.im := hw
      have h3 := congrArg Complex.im h0
      have h4 := congrArg Complex.re h0
      simp at h3 h4
      rcases h3 with h3 | h3
      · rw [h3] at h4; simp at h4
      · exact hw'.ne' h3
    · have := (hnr x hx).1.ne'
      exact_mod_cast this
  have hnl : ∀ w ∈ Hl l r, 0 < (nv c d w).im ∨ ((nv c d w).im = 0 ∧ (nv c d w).re ∈ Ioo (-1 : ℝ) 1) := by
    rintro w (hw | ⟨x, hx, rfl⟩)
    · refine Or.inl ?_
      rw [nv_im]
      exact div_pos (mul_pos hd hw) (Complex.normSq_pos.2 (hnden w (Or.inl hw)))
    · refine Or.inr ?_
      rw [nv_real]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact (hnr x hx).2⟩
  have hP : IsCompact (nv c d '' Q) := hQ.image_of_continuousOn fun w hw => by
    have h3 : ContinuousAt (fun w : ℂ => d * w / (1 - c * w)) w :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (hnden w (hQl hw))
    exact h3.continuousWithinAt
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ z ∈ nv c d '' Q, z.im = 0 → |z.re| < a := by
    have hP' : IsCompact ((fun z : ℂ => |z.re|) '' (nv c d '' Q ∩ {z | z.im = 0})) :=
      (hP.inter_right (isClosed_eq Complex.continuous_im continuous_const)).image (by fun_prop)
    rcases ((fun z : ℂ => |z.re|) '' (nv c d '' Q ∩ {z | z.im = 0})).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1 / 2, by norm_num, by norm_num, fun z hz hz0 => ?_⟩
      have : |z.re| ∈ (fun z : ℂ => |z.re|) '' (nv c d '' Q ∩ {z | z.im = 0}) := ⟨z, ⟨hz, hz0⟩, rfl⟩
      rw [h0] at this; exact absurd this (notMem_empty _)
    · obtain ⟨M, ⟨z₀, ⟨⟨w, hw, rfl⟩, hz₁⟩, rfl⟩, hM⟩ := hP'.exists_isGreatest h0
      have h3 : |(nv c d w).re| < 1 := by
        rcases hnl w (hQl hw) with h4 | h4
        · exact absurd hz₁ h4.ne'
        · exact abs_lt.2 h4.2
      obtain ⟨a, h4, h5⟩ := exists_between h3
      exact ⟨a, (abs_nonneg _).trans_lt h4, h5, fun z hz hz0 => (hM ⟨z, ⟨hz, hz0⟩, rfl⟩).trans_lt h4⟩
  obtain ⟨h, hh, hcov⟩ := exists_height hP (by
    rintro _ ⟨w, hw, rfl⟩
    rcases hnl w (hQl hw) with h4 | h4
    · exact h4.le
    · exact h4.1.ge) ha0 ha
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨a₂, h12, h23⟩ := exists_between ha1
  obtain ⟨a₃, h34, h45⟩ := exists_between h23
  have p2 := ha0.trans h12
  have p3 := p2.trans h34
  refine ⟨icap g k h a, icap g k h a₂, icap g k h a₃, capW_valid (hC.icap_region hh' ha0 ha1),
    capW_valid (hC.icap_region hh' p2 h23), capW_valid (hC.icap_region hh' p3 h45),
    hC.icap_within hh' le_rfl ha0 h12 h23, hC.icap_within hh' le_rfl p2 h34 h45, ?_, ?_⟩
  · have hR := kcap_region hh' p3
    rw [show points (icap g k h a₃).inside = g '' kcap h a₃ from points_win (hC.icap_region hh' p3 h45).op,
      hC.closure_image hR (by linarith) h45]
    rintro _ ⟨z, hz, rfl⟩
    rcases hC.dom hR (by linarith) h45 hz with h3 | ⟨h3, h4⟩
    · exact ⟨m z, Or.inl (hmH h3), (hat_up (g := g) (k := k) h3).symm⟩
    · refine ⟨m z, hml z (Or.inr ⟨h3, hre z h4⟩), ?_⟩
      rw [hC.hat_ball h4, hkf z (by rwa [Complex.ofReal_zero]) h3.ge]
      rfl
  · intro w hw
    have hw' := hQl hw
    have hgw : g (nv c d w) = G w := by
      show G (m (nv c d w)) = G w
      rw [hm, mv_nv hd (hnden w hw')]
    obtain ⟨h3, h4⟩ := hcov _ ⟨w, hw, rfl⟩
    rw [show points (icap g k h a).inside = g '' kcap h a from points_win (hC.icap_region hh' ha0 ha1).op]
    rw [closure_kcap hh' ha0] at h3
    rcases h3.1.lt_or_eq with h5 | h5
    · refine Or.inl ⟨_, ⟨h5, lt_of_le_of_ne h3.2 fun h6 => ?_⟩, hgw⟩
      obtain ⟨t, ht, he⟩ := N27_1Fin.exists_karc hh' ha0 h5 h6
      exact h4 ⟨t, ht, he⟩
    · have h6 := abs_lt.1 (ha _ ⟨w, hw, rfl⟩ h5.symm)
      set x := (nv c d w).re with hx
      have e : nv c d w = (x : ℂ) := Complex.ext rfl (by simpa using h5.symm)
      have i1 : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [h6.1], by linarith [h6.2]⟩
      refine Or.inr ⟨(hat g k (x : ℂ)).re, ⟨hC.hat_mono ⟨by linarith, by linarith⟩ i1 h6.1,
        hC.hat_mono i1 ⟨by linarith, ha1⟩ h6.2⟩, ?_⟩
      have h7 := hC.real_mem i1
      rw [← hC.hat_real i1, hC.hat_ball h7, hkf _ (by rwa [Complex.ofReal_zero]) (by simp), ← hgw, e]

/-! ### Closed caps -/

/-- The closed cap is in the half-plane with the closed base. -/
theorem closed_cap {A : Cap} (hA : A.valid) {z : ℂ} (hz : z ∈ closure (points A.inside)) :
    0 < z.im ∨ ∃ x ∈ Icc A.l A.r, (x : ℂ) = z := by
  have hup : points A.inside ⊆ H := N4_1.inside_le_hWin hA
  have h0 : 0 ≤ z.im := by
    have h1 := closure_mono hup hz
    rwa [N28_2P2b.clH] at h1
  refine h0.lt_or_eq.imp id fun h1 => ⟨z.re, ?_, Complex.ext rfl (by simpa using h1)⟩
  have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h1.symm)
  have h2 : realPt z.re ∈ closure (onSphere A.inside) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image] at hz
    have : pt z ∈ closure (onSphere A.inside) := hz
    rwa [e] at this
  have h3 : realPt z.re ∈ frontier (onSphere A.inside) := by
    refine ⟨h2, fun h4 => ?_⟩
    obtain ⟨w, hw, he⟩ := interior_subset h4
    have h5 : 0 < w.im := hup hw
    rw [OnePoint.coe_injective he] at h5
    simp at h5
  rw [hA.2.2.2.2.2.2.1] at h3
  have hlr : A.l ≤ A.r := (hA.1.trans hA.2.1).le
  rcases h3 with h3 | ⟨x, hx, he⟩
  · rcases N4_1Chain.real_edge hA h3 with h4 | h4
    · rw [h4]; exact ⟨le_rfl, hlr⟩
    · rw [h4]; exact ⟨hlr, le_rfl⟩
  · have h4 : (x : ℂ) = ((z.re : ℝ) : ℂ) := OnePoint.coe_injective he
    rw [← Complex.ofReal_injective h4]; exact hx

theorem compact_cap {A : Cap} (hA : A.valid) : IsCompact (closure (points A.inside)) := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
  exact N4_1Chain.isCompact_clos hA

/-- A cap within another cap is in the half-plane with the open base of the other cap. -/
theorem within_sub {A B : Cap} (hA : A.valid) (h : A.within B) : closure (points A.inside) ⊆ Hl B.l B.r := fun z hz => by
  rcases closed_cap hA hz with h1 | ⟨x, hx, rfl⟩
  · exact Or.inl h1
  · exact Or.inr ⟨x, ⟨h.1.trans_le hx.1, hx.2.trans_lt h.2.1⟩, rfl⟩

theorem within_points {A B : Cap} (h : A.within B) : points A.inside ⊆ points B.inside := fun _ hz =>
  N4_1Chain.mem_onSphere.1 (h.2.2.1 (N4_1Chain.mem_onSphere.2 hz))

/-- **Step 2a. A smaller outer cap.** -/
theorem shrink_goal : ShrinkGoal := by
  rintro N ⟨h1, h2, h3, h12, h23⟩
  have hG : Flt id N.outer.l N.outer.r := ⟨h3.1, h3.2.1, differentiableOn_id, fun _ h => h, injOn_id _,
    fun x _ => continuousWithinAt_id, fun x _ => Complex.ofReal_im x, rfl⟩
  obtain ⟨A₁, A₂, A₃, v1, v2, v3, w12, w23, h4, h5⟩ := exists_caps hG (compact_cap h2) (within_sub h2 h23)
  have hbase : ∀ x ∈ N.middle.flat, x ∈ Ioo A₁.l A₁.r := fun x hx => by
    rcases h5 (N37_3.mem_closure_points h2 hx) with h6 | ⟨y, hy, he⟩
    · have h7 : 0 < ((x : ℝ) : ℂ).im := N4_1.inside_le_hWin v1 h6
      simp at h7
    · have he' : (y : ℂ) = (x : ℂ) := he
      rw [← Complex.ofReal_injective he']; exact hy
  have hlr := (h2.1.trans h2.2.1).le
  have hsub : closure (points N.middle.inside) ⊆ closure (points A₁.inside) := fun z hz => by
    rcases h5 hz with h6 | ⟨x, hx, rfl⟩
    · exact subset_closure h6
    · exact N37_3.mem_closure_points v1 (Ioo_subset_Icc_self hx)
  have hins : points N.middle.inside ⊆ points A₁.inside := fun z hz => by
    rcases h5 (subset_closure hz) with h6 | ⟨x, hx, he⟩
    · exact h6
    · have h7 : 0 < z.im := N4_1.inside_le_hWin h2 hz
      have he' : (x : ℂ) = z := he
      rw [← he'] at h7; simp at h7
  refine ⟨A₂, ⟨h1, h2, v2, h12, w12.1.trans (hbase _ ⟨le_rfl, hlr⟩).1, (hbase _ ⟨hlr, le_rfl⟩).2.trans w12.2.1, ?_, ?_⟩, ?_⟩
  · exact (image_mono hins).trans w12.2.2.1
  · refine w12.2.2.2.mono_left (closure_minimal ?_ isClosed_closure)
    exact (image_mono hins).trans subset_closure
  · refine (closure_mono (within_points w23)).trans (h4.trans ?_)
    rw [image_id]
    exact subset_rfl

/-- **Step 2b. The image of a nest is inside a nest.** -/
theorem nest_goal : NestGoal := by
  rintro N V c G β hN hV hI
  obtain ⟨h1, h2, h3, h12, h23⟩ := id hN
  have hO : points N.outer.inside ⊆ H := N4_1.inside_le_hWin h3
  have hm : MapsTo G H H := fun w hw => hV (connectedComponentIn_subset _ _ (hI.bij.mapsTo hw))
  have hK : ∀ x ∈ Ioo N.outer.l N.outer.r, (x : ℂ) ∈ closure (points N.outer.inside) := fun x hx =>
    N37_3.mem_closure_points h3 (Ioo_subset_Icc_self hx)
  have hr : ∀ x ∈ Ioo N.outer.l N.outer.r, (G (x : ℂ)).im = 0 := fun x hx => hI.real x (Ioo_subset_Icc_self hx)
  have hG : Flt G N.outer.l N.outer.r := by
    refine ⟨h3.1, h3.2.1, hI.holo, hm, ?_, fun x hx => ?_, hr, hI.zero⟩
    · rintro z (hz | ⟨x, hx, rfl⟩) z' (hz' | ⟨x', hx', rfl⟩) he
      · exact hI.bij.injOn hz hz' he
      · have h4 : 0 < (G z).im := hm hz
        rw [he, hr x' hx'] at h4; exact absurd h4 (lt_irrefl _)
      · have h4 : 0 < (G z').im := hm hz'
        rw [← he, hr x hx] at h4; exact absurd h4 (lt_irrefl _)
      · exact hI.inj (hK x hx) (hK x' hx') he
    · obtain ⟨ε, hε, -, h4⟩ := N28_2P2b.base_ball h3 hx
      refine (hI.cont _ (hK x hx)).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (x : ℂ) hε)] with w hw hw'
      exact h4 w hw' hw
  obtain ⟨A₁, A₂, A₃, v1, v2, v3, w12, w23, h4, h5⟩ := exists_caps hG (compact_cap h2) (within_sub h2 h23)
  refine ⟨⟨A₁, A₂, A₃⟩, ⟨v1, v2, v3, w12, w23⟩, h4, fun z hz => h5 (closure_mono (within_points h12) hz), fun z hz => ?_⟩
  refine within_points w12 ?_
  rcases h5 (subset_closure hz) with h6 | ⟨x, hx, he⟩
  · exact h6
  · have h7 : 0 < (G z).im := hm (N4_1.inside_le_hWin h2 hz)
    have he' : (x : ℂ) = G z := he
    rw [← he'] at h7; simp at h7

end IGBlueprint.Lib.N28_2P3
