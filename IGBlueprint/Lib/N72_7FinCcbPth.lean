import IGBlueprint.Lib.N72_7FinCcbCov
import IGBlueprint.Lib.N72_7FinCcbLin
import IGBlueprint.Lib.N72_7FinCcbChr
import IGBlueprint.Lib.N28_1Fin

/-!
# Node 72.7, `CcpBank`: the path from `v` in the cover

`Late`: the data at a late time `v`; `K` is the trace of the path from `v` in the coordinate of the chord. `gt y τ = F ∘ lam y τ` is the lifted map in this coordinate. Near `0`:
`on_path`: `gt` takes `K` to the lifted path. `off_path`: a point of the open half-plane or of the negative line which goes to the lifted path is in `K`. `gt_neg`: the negative
line goes between `0` and `c`. `gt_inj`: `gt` is one to one off the positive line, and an inner point is alone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real Pointwise

namespace IGBlueprint.Lib.N72_7Fin.Ccb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good lg)
open IGBlueprint.Lib.N72_3Fin.Lap (gm gm_loop Loop)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.RadSew (shiftW)

/-- The data at a late time. -/
structure Late (p : ConeProfile) (r : Radial) (v : ℝ≥0) (c y τ : ℝ) (K : Set ℂ) : Prop where
  good : Good p r
  lt : v < T p r
  unt : r.untouched (markedWord p) v
  c_pos : 0 < c
  last : gm p r 1 = c
  mark : y = r.V (lst p) v
  high : y < r.W v + 2 * π
  tip : radialCoverTip (shiftW r.W v) (T p r - v) = y
  bad : ∀ t ∈ Icc ((v : ℝ) / T p r) 1, gm p r t ≠ (c : ℂ) - 2 * π
  tr : ∀ w ∈ K, mb τ w ≠ 0 → ∃ u ≤ T p r - v, cis y * mb τ w = radialTip (shiftW r.W v) u
  rt : ∀ u ≤ T p r - v, ∀ w : ℂ, 0 ≤ w.im → cis y * mb τ w = radialTip (shiftW r.W v) u → w ∈ K

/-- The lifted map in the coordinate of the chord. -/
def gt (r : Radial) (v : ℝ≥0) (y τ : ℝ) (w : ℂ) : ℂ := radialCoverInv r.W v (lam y τ w)

theorem gm_eq (p : ConeProfile) (r : Radial) (t : ℝ) : gm p r t = radialCoverTip r.W ((T p r : ℝ) * t).toNNReal := by
  unfold gm lg; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

variable {p : ConeProfile} {r : Radial} {v : ℝ≥0} {c y τ : ℝ} {K : Set ℂ} (h : Late p r v c y τ K)
include h

theorem Late.pos : (0 : ℝ) < T p r := h.good.sound.pos

/-- The lifted path after `v`. -/
theorem Late.gm_late {u : ℝ≥0} (hu : u ≤ T p r - v) : ((v + u : ℝ≥0) : ℝ) / T p r ∈ Icc ((v : ℝ) / T p r) 1 ∧
    gm p r (((v + u : ℝ≥0) : ℝ) / T p r) = radialCoverInv r.W v (radialCoverTip (shiftW r.W v) u) := by
  have hA := h.good.sound.gen
  have hT := h.pos
  have h1 : v + u ≤ T p r := by
    have := add_le_add_right hu v
    rwa [add_tsub_cancel_of_le h.lt.le] at this
  refine ⟨⟨by gcongr; exact le_self_add, (div_le_one hT).2 (by exact_mod_cast h1)⟩, ?_⟩
  rw [gm_eq, mul_div_cancel₀ _ hT.ne', Real.toNNReal_coe]
  have h2 := N23_1.radialCoverInv_add hA.cont (s := v) (t := u) (hA.gen0 v) ((N28_1Fin.allGen_shift hA v).gen0 _) (hA.gen0 _) (z := (r.W (v + u) : ℂ)) (by simp)
  unfold N23_1.radialCoverTip
  rw [h2]; rfl

theorem Late.late_ex {t : ℝ} (ht : t ∈ Icc ((v : ℝ) / T p r) 1) : ∃ u ≤ T p r - v, gm p r t = radialCoverInv r.W v (radialCoverTip (shiftW r.W v) u) := by
  have hT := h.pos
  have h1 : (v : ℝ) ≤ T p r * t := by have := (div_le_iff₀ hT).1 ht.1; linarith
  have hu : ((T p r : ℝ) * t).toNNReal - v ≤ T p r - v := tsub_le_tsub_right (Real.toNNReal_le_iff_le_coe.2 (by nlinarith [ht.2])) v
  obtain ⟨-, h2⟩ := h.gm_late hu
  refine ⟨_, hu, ?_⟩
  have h3 : v ≤ ((T p r : ℝ) * t).toNNReal := by rw [← Real.toNNReal_coe (r := v)]; exact Real.toNNReal_le_toNNReal h1
  rw [← h2, add_tsub_cancel_of_le h3, Real.coe_toNNReal _ ((NNReal.coe_nonneg v).trans h1), mul_div_cancel_left₀ _ hT.ne']

theorem Late.at_y : radialCoverInv r.W v (y : ℂ) = c := by
  obtain ⟨-, h1⟩ := h.gm_late le_rfl
  rw [h.tip, add_tsub_cancel_of_le h.lt.le, div_self h.pos.ne', h.last] at h1
  exact h1.symm

theorem Late.gt_zero : gt r v y τ 0 = c := by unfold gt; rw [lam_zero]; exact h.at_y

theorem Late.tip_exp (u : ℝ≥0) : Complex.exp (Complex.I * radialCoverTip (shiftW r.W v) u) = radialTip (shiftW r.W v) u := by
  have hA := N28_1Fin.allGen_shift h.good.sound.gen v
  exact N23_1.radialCoverTip_exp hA.cont (hA.gen0 u)

theorem Late.tip_im (u : ℝ≥0) : 0 ≤ (radialCoverTip (shiftW r.W v) u).im := by
  have hA := N28_1Fin.allGen_shift h.good.sound.gen v
  exact (radialCoverInv_spec hA.cont (hA.gen0 u)).2.2.1 (show (0 : ℝ) ≤ _ by simp)

/-- The other sheets stay away from the end. -/
theorem Late.sheets : ∃ η > 0, ∀ t ∈ Icc ((v : ℝ) / T p r) 1, ∀ n : ℤ, n ≠ 0 → η ≤ ‖gm p r t + 2 * π * n - c‖ := by
  obtain ⟨q, L⟩ := gm_loop h.good
  set P : Set ℂ := (fun n : ℤ => ((2 * π * (n : ℝ) : ℝ) : ℂ)) '' {0}ᶜ with hP
  have hPc : IsClosed P := by
    have h1 : IsClosedEmbedding fun n : ℤ => ((2 * π * (n : ℝ) : ℝ) : ℂ) :=
      Complex.isometry_ofReal.isClosedEmbedding.comp ((Homeomorph.mulLeft₀ (2 * π) Real.two_pi_pos.ne').isClosedEmbedding.comp Int.isClosedEmbedding_coe_real)
    exact h1.isClosedMap _ (isClosed_discrete _)
  have hE : IsClosed (gm p r '' Icc ((v : ℝ) / T p r) 1 + P) := hPc.add_left_of_isCompact (isCompact_Icc.image L.cont)
  have hc : (c : ℂ) ∉ gm p r '' Icc ((v : ℝ) / T p r) 1 + P := by
    rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨n, hn, rfl⟩, e⟩
    have e' : gm p r t + 2 * π * n = c := by rw [← e]; push_cast; rfl
    have h0 : (0 : ℝ) ≤ t := (div_nonneg v.coe_nonneg h.pos.le).trans ht.1
    rcases ht.2.lt_or_eq with h1 | h1
    · have h2 := L.same t ⟨h0, h1⟩ q L.mem (1 - n) (by have := L.fin; rw [h.last] at this; push_cast; linear_combination e' + this)
      have h3 : n = 1 := by omega
      subst h3
      exact h.bad t ht (by push_cast at e'; linear_combination e')
    · rw [h1, h.last] at e'
      have h2 : (2 * π * n : ℂ) = 0 := by linear_combination e'
      have h3 : (n : ℂ) = 0 := (mul_eq_zero.1 h2).resolve_left N72_3Fin.Lap.two_pi_ne
      exact hn (by exact_mod_cast h3)
  obtain ⟨η, hη, h1⟩ := Metric.isOpen_iff.1 hE.isOpen_compl _ hc
  refine ⟨η, hη, fun t ht n hn => ?_⟩
  by_contra! h2
  exact h1 (show gm p r t + 2 * π * n ∈ Metric.ball (c : ℂ) η by rwa [Metric.mem_ball, dist_eq_norm]) ⟨_, ⟨t, ht, rfl⟩, _, ⟨n, hn, rfl⟩, by push_cast; rfl⟩

/-- The early path stays away from the end. -/
theorem Late.early : ∃ η > 0, ∀ t ∈ Icc 0 ((v : ℝ) / T p r), η ≤ ‖gm p r t - c‖ := by
  obtain ⟨q, L⟩ := gm_loop h.good
  have hlt : (v : ℝ) / T p r < 1 := (div_lt_one h.pos).2 (by exact_mod_cast h.lt)
  have hE : IsClosed (gm p r '' Icc 0 ((v : ℝ) / T p r)) := (isCompact_Icc.image L.cont).isClosed
  have hc : (c : ℂ) ∉ gm p r '' Icc 0 ((v : ℝ) / T p r) := by
    rintro ⟨t, ht, e⟩
    exact L.new ⟨ht.1, ht.2.trans_lt hlt⟩ (e.trans h.last.symm)
  obtain ⟨η, hη, h1⟩ := Metric.isOpen_iff.1 hE.isOpen_compl _ hc
  refine ⟨η, hη, fun t ht => ?_⟩
  by_contra! h2
  exact h1 (show gm p r t ∈ Metric.ball (c : ℂ) η by rwa [Metric.mem_ball, dist_eq_norm]) ⟨t, ht, rfl⟩

/-- **The facts near `0`.** -/
theorem Late.near : ∃ δ > 0, ContinuousOn (gt r v y τ) (Metric.ball 0 δ ∩ {z | 0 ≤ z.im}) ∧
    (∀ x ∈ Ioo (-δ) 0, ∃ b ∈ Ioo 0 c, gt r v y τ (x : ℂ) = ((b : ℝ) : ℂ)) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) δ, 0 ≤ w.im → w ∈ K → ∃ t ∈ Icc (0 : ℝ) 1, gt r v y τ w = gm p r t) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) δ, (0 < w.im ∨ (w.im = 0 ∧ w.re < 0)) → ∀ t ∈ Icc (0 : ℝ) 1, gt r v y τ w = gm p r t → w ∈ K) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) δ, 0 < w.im → ∀ w' ∈ Metric.ball (0 : ℂ) δ, 0 ≤ w'.im → gt r v y τ w = gt r v y τ w' → w' = w) ∧
    (∀ x ∈ Ioo (-δ) 0, ∀ x' ∈ Ioo (-δ) 0, gt r v y τ (x : ℂ) = gt r v y τ (x' : ℂ) → x = x') ∧
    ∀ w ∈ Metric.ball (0 : ℂ) δ, 0 ≤ w.im → 0 ≤ (gt r v y τ w).im := by
  have hA := h.good.sound.gen
  obtain ⟨f1, -, f3, -, -, -, f7⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  obtain ⟨η₁, hη₁, s1⟩ := h.sheets
  obtain ⟨η₂, hη₂, s2⟩ := h.early
  have hap : 0 < y - r.V 0 v := by rw [h.mark]; exact sub_pos.2 (good_apart h.good h.lt)
  obtain ⟨δ₁, hδ₁, l1⟩ := lam_near y τ hap
  have hcont : ContinuousOn (gt r v y τ) (Metric.ball 0 δ₁ ∩ {z | 0 ≤ z.im}) := fun w hw =>
    (f1 (lam y τ w) (lam_up hw.2)).comp (l1 w (mem_ball_zero_iff.1 hw.1) hw.2).2.1.continuousWithinAt fun u hu => lam_up hu.2
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ₁ ∩ {z | 0 ≤ z.im} := ⟨Metric.mem_ball_self hδ₁, show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl⟩
  obtain ⟨δ₂, hδ₂, l2⟩ := Metric.continuousWithinAt_iff.1 (hcont 0 h0) (min η₁ η₂) (lt_min hη₁ hη₂)
  rw [h.gt_zero] at l2
  set δ := min δ₁ δ₂ with hδ
  have hb1 : Metric.ball (0 : ℂ) δ ⊆ Metric.ball 0 δ₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hcl : ∀ w ∈ Metric.ball (0 : ℂ) δ, 0 ≤ w.im → ‖gt r v y τ w - c‖ < min η₁ η₂ := fun w hw hw0 => by
    rw [← dist_eq_norm]; exact l2 ⟨hb1 hw, hw0⟩ (Metric.ball_subset_ball (min_le_right _ _) hw)
  have hfac : ∀ w ∈ Metric.ball (0 : ℂ) δ, 0 ≤ w.im → mb τ w ≠ 0 ∧ ‖lam y τ w - y‖ < y - r.V 0 v ∧ 0 < 1 + τ * w.re := fun w hw hw0 => by
    obtain ⟨a, -, b, c⟩ := l1 w (mem_ball_zero_iff.1 (hb1 hw)) hw0; exact ⟨a, b, c⟩
  have hxb : ∀ x ∈ Ioo (-δ) 0, (x : ℂ) ∈ Metric.ball (0 : ℂ) δ ∧ (0 : ℝ) ≤ (x : ℂ).im := fun x hx =>
    ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx.2]; linarith [hx.1], by simp⟩
  -- the negative line
  have hneg : ∀ x ∈ Ioo (-δ) 0, ∃ ξ : ℝ, lam y τ (x : ℂ) = ((ξ : ℝ) : ℂ) ∧ ξ ∈ Ioo (r.W v) (r.W v + 2 * π) ∧
      ∃ b ∈ Ioo 0 c, radialCoverInv r.W v ξ = ((b : ℝ) : ℂ) ∧ ∀ u ≤ v, radialTip r.W u ≠ cis b := fun x hx => by
    obtain ⟨m1, m2⟩ := hxb x hx
    obtain ⟨-, a2, a3⟩ := hfac _ m1 m2
    obtain ⟨ξ, hξ, e⟩ := lam_neg (y := y) (τ := τ) hx.2 (by simpa using a3)
    rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at a2
    obtain ⟨b1, b, b2, b3, b4⟩ := arc_below h.good h.unt (c := c) (by rw [← h.mark]; exact h.high.le) (by rw [← h.mark]; exact h.at_y) (ξ := ξ) ⟨by linarith, by rw [← h.mark]; exact hξ⟩
    exact ⟨ξ, e, b1, b, b2, b3, b4⟩
  have hlam : ∀ w ∈ Metric.ball (0 : ℂ) δ, 0 ≤ w.im → ∀ w' ∈ Metric.ball (0 : ℂ) δ, 0 ≤ w'.im → lam y τ w' = lam y τ w → w' = w := fun w hw hw0 w' hw' hw0' e => by
    refine mb_inj (τ := τ) hw0' hw0 (mul_left_cancel₀ (Complex.exp_ne_zero (y * Complex.I)) ?_)
    have e1 := lam_exp (y := y) (hfac w hw hw0).1
    have e2 := lam_exp (y := y) (hfac w' hw' hw0').1
    rw [e, e1] at e2; exact e2.symm
  refine ⟨δ, lt_min hδ₁ hδ₂, hcont.mono (inter_subset_inter_left _ hb1), fun x hx => ?_, fun w hw hw0 hwK => ?_, fun w hw hwo t ht e => ?_, fun w hw hw0 w' hw' hw0' e => ?_,
    fun x hx x' hx' e => ?_, fun w hw hw0 => f3 (lam_up hw0)⟩
  · obtain ⟨ξ, e, -, b, hb, e1, -⟩ := hneg x hx
    exact ⟨b, hb, by unfold gt; rw [e, e1]⟩
  · obtain ⟨a1, -, -⟩ := hfac w hw hw0
    obtain ⟨u, hu, e⟩ := h.tr w hwK a1
    rw [← lam_exp a1, ← h.tip_exp] at e
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq e
    obtain ⟨m1, m2⟩ := h.gm_late hu
    have e1 : gt r v y τ w = gm p r (((v + u : ℝ≥0) : ℝ) / T p r) + 2 * π * n := by
      unfold gt; rw [m2, ← f7]; congr 1
    refine ⟨_, ⟨(div_nonneg v.coe_nonneg h.pos.le).trans m1.1, m1.2⟩, ?_⟩
    by_cases h2 : n = 0
    · rw [e1, h2]; simp
    · have h3 := s1 _ m1 n h2
      have h4 := hcl w hw hw0
      rw [e1] at h4
      exact absurd (h4.trans_le (min_le_left _ _)) (not_lt.2 h3)
  · have hw0 : 0 ≤ w.im := hwo.elim le_of_lt fun h => h.1.ge
    obtain ⟨a1, -, -⟩ := hfac w hw hw0
    have h4 := hcl w hw hw0
    have htv : t ∈ Icc ((v : ℝ) / T p r) 1 := ⟨by
      by_contra! h5
      have := s2 t ⟨ht.1, h5.le⟩
      rw [← e] at this
      exact absurd (h4.trans_le (min_le_right _ _)) (not_lt.2 this), ht.2⟩
    obtain ⟨u, hu, e1⟩ := h.late_ex htv
    have e2 : radialCoverInv r.W v (lam y τ w) = radialCoverInv r.W v (radialCoverTip (shiftW r.W v) u) := e.trans e1
    have e3 : radialCoverTip (shiftW r.W v) u = lam y τ w := by
      rcases hwo with h5 | ⟨h5, h6⟩
      · exact inner_unique hA (lam_pos a1 h5) (h.tip_im u) e2
      · have hwx : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h5])
        have hx : w.re ∈ Ioo (-δ) 0 := ⟨by
          have := mem_ball_zero_iff.1 hw
          rw [hwx, Complex.norm_real, Real.norm_eq_abs] at this; exact (abs_lt.1 this).1, h6⟩
        obtain ⟨ξ, k1, k2, b, -, k3, k4⟩ := hneg _ hx
        rw [← hwx] at k1
        rw [k1] at e2 ⊢
        rcases (h.tip_im u).lt_or_eq with h7 | h7
        · have := inner_unique hA h7 (by simp) e2.symm
          rw [← this] at h7; simp at h7
        · set ζ := radialCoverTip (shiftW r.W v) u with hζ
          have h8 : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h7])
          rw [h8] at e2 ⊢
          rw [real_unique hA k2 k4 k3 (e2.symm.trans k3)]
    refine h.rt u hu w hw0 ?_
    rw [← lam_exp a1, ← h.tip_exp, e3]
  · obtain ⟨a1, -, -⟩ := hfac w hw hw0.le
    exact hlam w hw hw0.le w' hw' hw0' (inner_unique hA (lam_pos a1 hw0) (lam_up hw0') e)
  · obtain ⟨m1, m2⟩ := hxb x hx
    obtain ⟨m1', m2'⟩ := hxb x' hx'
    obtain ⟨ξ, k1, k2, b, -, k3, k4⟩ := hneg _ hx
    obtain ⟨ξ', k1', -⟩ := hneg _ hx'
    unfold gt at e
    rw [k1, k1'] at e
    have := real_unique hA k2 k4 k3 (e.symm.trans k3)
    exact Complex.ofReal_injective (hlam _ m1' m2' _ m1 m2 (by rw [k1, k1', this]))

end IGBlueprint.Lib.N72_7Fin.Ccb
