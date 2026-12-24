import IGBlueprint.Lib.N11_1FinCloseB
import IGBlueprint.Lib.N11_1WidCloseX
import IGBlueprint.Lib.N11_1WidBandX

/-! # Node 11.1 for wider gates: the means of two charts which agree in a long band -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform slope_int volume_box_ccells wt wt_int wt_le wt_meas
  wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
open IGBlueprint.Lib.N11_1FinDec hiding Van Van.casesOn Van.flip Van.grad Van.harm Van.le Van.mk
  Van.neg Van.nonneg Van.one_side Van.rail Van.rec Van.recOn Van.small hb_mb mb turn_mb
open IGBlueprint.Lib.Wid.N11_1FinDec
open QuantumZipper (H)

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {D D' : Set ℂ} {N N' F P P' : ℂ → ℂ} {a a' : ℂ → ℝ}

variable {b b' : ℂ → ℝ} {B c : ℝ} {Bad Bad' : Finset ℝ} {h h' : ℝ → ℝ}

theorem edge_one {u : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hu : HarmonicOnNhd u (box J 0 Hh))
    (hbd : ∀ z ∈ box J 0 Hh, |u z| ≤ C)
    (h0 : ∀ x : ℝ, |x| < 7 / 2 → Tendsto u (𝓝[box J 0 Hh] (x : ℂ)) (𝓝 0)) {z : ℂ}
    (hx : |z.re| < 17 / 5) (hy0 : 0 < z.im) (hy : z.im < 1 / 20) : |u z| ≤ 80 * C * z.im := by
  have hsub : hb z.re (1 / 20) ⊆ box J 0 Hh := fun w hw => by
    have h1 : ‖w - z.re‖ < 1 / 20 := by simpa [dist_eq_norm] using hw.1
    have h2 := (Complex.abs_re_le_norm _).trans_lt h1
    have h3 := (Complex.abs_im_le_norm _).trans_lt h1
    have h4 : 0 < w.im := hw.2
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h2
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_lt] at h3
    rw [abs_lt] at hx
    exact ⟨⟨by linarith, by linarith⟩, h4, by linarith [one_le_Hh]⟩
  have key : ∀ {v : ℂ → ℝ}, HarmonicOnNhd v (box J 0 Hh) → (∀ z ∈ box J 0 Hh, v z ≤ C) →
      (∀ x : ℝ, |x| < 7 / 2 → Tendsto v (𝓝[box J 0 Hh] (x : ℂ)) (𝓝 0)) → v z ≤ 80 * C * z.im := by
    intro v hv hvb hv0
    have h1 := decay (x := z.re) (r := 1 / 20) (by norm_num) hC (fun w hw => hv w (hsub hw))
      (fun w hw => hvb w (hsub hw)) (fun t ht => (hv0 t (by
        rw [abs_le] at ht
        rw [abs_lt] at hx ⊢
        constructor <;> linarith [ht.1, ht.2, hx.1, hx.2])).mono_left (nhdsWithin_mono _ hsub)) hy0 hy
    rw [Complex.re_add_im] at h1
    refine h1.trans_eq ?_
    ring
  have e1 := key hu (fun z hz => (le_abs_self _).trans (hbd z hz)) h0
  have e2 := key (v := fun z => -u z) (fun z hz => (hu z hz).neg)
    (fun z hz => (neg_le_abs _).trans (hbd z hz)) fun x hx => by simpa using (h0 x hx).neg
  rw [abs_le]
  constructor <;> linarith

/-- Linear decay at the two rails, up to a fixed width. -/
theorem edge {u : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hu : HarmonicOnNhd u (box J 0 Hh))
    (hb : ∀ z ∈ box J 0 Hh, |u z| ≤ C) (h0 : ∀ p : ℂ, |p.re| < 7 / 2 → (p.im = 0 ∨ p.im = Hh) →
      Tendsto u (𝓝[box J 0 Hh] p) (𝓝 0)) {z : ℂ} (hz : z ∈ box J 0 Hh) (hx : |z.re| < 17 / 5) :
    (z.im < 1 / 20 → |u z| ≤ 80 * C * z.im) ∧ (Hh - z.im < 1 / 20 → |u z| ≤ 80 * C * (Hh - z.im)) := by
  refine ⟨fun hy => edge_one hC hu hb (fun x hx => h0 x (by simpa using hx) (Or.inl (by simp))) hx
    hz.2.1 hy, fun hy => ?_⟩
  have h1 := edge_one (u := fun z => u (turn z)) (z := turn z) hC (fun w hw =>
    IGBlueprint.Lib.N4_1.harmonicAt_comp (f := turn) (hu _ (turn_box hw))
      (analyticAt_const.sub analyticAt_id)) (fun w hw => hb _ (turn_box hw)) (fun x hx => by
        refine (h0 (turn x) (by rw [turn_re, abs_neg]; simpa using hx) (Or.inr (by
          rw [turn_im]; simp))).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · exact (turn_diff.continuous.tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw using turn_box hw)
    (by rw [turn_re, abs_neg]; exact hx) (by rw [turn_im]; linarith [hz.2.2]) (by rw [turn_im]; exact hy)
  rwa [turn_turn, turn_im] at h1

/-- **Two charts which agree in a long band have close means in the gate.** -/
theorem mn_close (c : ℝ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) : ∃ η, 0 < η ∧ η ≤ 1 / 5 ∧
    ∃ τ > 0, ∃ R₀ > 0, ∀ (D D' : Set ℂ) (N N' F P P' : ℂ → ℂ) (a a' b b' : ℂ → ℝ)
      (Bad Bad' : Finset ℝ) (h h' : ℝ → ℝ) (O : Set ℂ) (R : ℝ) (W : ℂ → ℝ),
      Gt D N F P → Gt D' N' F P' → Lft P a → Lft P' a' → Dat b B Bad h → Dat b' B Bad' h' →
      D ⊆ H → Rails P P' Bad Bad' h h' c → IsOpen O → O ⊆ D ∩ D' → R₀ ≤ R →
      (∀ z ∈ O, |Real.log ‖z‖ - Real.log ‖F ct‖| < R) → F '' inn η ⊆ O →
      HarmonicOnNhd W O → (∀ z ∈ O, 0 ≤ W z) → (∀ z ∈ inn η, W (F z) ≤ τ) →
      (∀ p ∈ frontier O, |Real.log ‖p‖ - Real.log ‖F ct‖| < R → (∀ᶠ z in 𝓝[O] p, 1 ≤ W z) ∨
        (p ∉ D ∧ p ∉ D' ∧ Match O N N' P P' c Bad Bad' h h' p)) →
      Van ε fun z => mn c P b a z - mn c P' b' a' z := by
  have hk := ka_pos
  have hCT := CT_pos
  have hpi := Real.pi_pos
  set B₁ := (B + 2 * |c| * Real.pi) + (B + 2 * |c| * Real.pi) with hB₁
  have hB₁0 : 0 ≤ B₁ := by positivity
  set ε₁ := min (ka / 160) (ε * ka / (480 * (|c| + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set η := min (1 / 20) (min (ε₁ / (2 * CT * 3)) (ε / (320 * (B₁ + 1)))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 20 := min_le_left _ _
  have hη2 : 2 * CT * 3 * η ≤ ε₁ := by
    have h1 : η ≤ ε₁ / (2 * CT * 3) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hη3 : 80 * B₁ * η ≤ ε / 4 := by
    have h1 : η ≤ ε / (320 * (B₁ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨M, hM, hlev⟩ := exists_levels hη0 (hη1.trans (by norm_num))
  obtain ⟨τ₁, hτ₁, R₁, hR₁, hch₁⟩ := band_choice (C := 5 * CT) (by positivity) hM hε₁0
  obtain ⟨τ₂, hτ₂, R₂, hR₂, hch₂⟩ := band_choice hB₁0 hM (ε := ε / 4) (by positivity)
  refine ⟨η, hη0, hη1.trans (by norm_num), min τ₁ τ₂, by positivity, max R₁ R₂, by positivity, ?_⟩
  intro D D' N N' F P P' a a' b b' Bad Bad' h h' O R W hG hG' ha ha' hb hb' hDH hR hO hOD hRR hband hFO
    hW hW0 hWτ hfr
  have hP := hG.rail
  have hP' := hG'.rail
  have hOH : O ⊆ H := fun z hz => hDH (hOD hz).1
  have hNa : ∀ z ∈ O, AnalyticAt ℂ N z := fun z hz =>
    hG.ch.diff.analyticAt (hG.ch.op.mem_nhds (hOD hz).1)
  have hNa' : ∀ z ∈ O, AnalyticAt ℂ N' z := fun z hz =>
    hG'.ch.diff.analyticAt (hG'.ch.op.mem_nhds (hOD hz).2)
  -- the moved coordinates
  have hT : ∀ z ∈ inn η, |(mv P (P z) - mv P' (P' z)).im| ≤ ε₁ := fun z hz => by
    have hzb := inn_box hη0 (hη1.trans (by norm_num)) hz
    have hzO := hFO (mem_image_of_mem F hz)
    have hmvA : ∀ {Q M : ℂ → ℂ}, Rail Q → ∀ w ∈ O, AnalyticAt ℂ M w → 0 < (M w).im →
        AnalyticAt ℂ (fun z => mv Q (M z)) w := fun {Q M} hQ w hw hM hMu => by
      refine analyticAt_const.div (hM.sub analyticAt_const) fun h0 => ?_
      have h2 := congrArg Complex.im h0
      rw [Pq_real hQ, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at h2
      exact hMu.ne' h2
    have h1 := band_abs (v := fun z => (mv P (N z) - mv P' (N' z)).im) (W₀ := fun _ => 0) hO hOH
      (by positivity : 0 ≤ 5 * CT) (fun w hw => ((hmvA hP w hw (hNa w hw) (hG.ch.up w (hOD hw).1)).sub
        (hmvA hP' w hw (hNa' w hw) (hG'.ch.up w (hOD hw).2))).harmonicAt_im) hband
      (fun w hw => (Complex.abs_im_le_norm _).trans (hG.diff_le hG' (hOD hw).1 (hOD hw).2))
      (fun w _ => harmonicAt_const _) (fun _ _ => le_rfl) hW hW0
      (fun p hp hpb => (hfr p hp hpb).imp_right fun h3 η' hη' ε' _ => by
        filter_upwards [hG.diff_bd hG' hOD h3.1 h3.2.1 hη'] with w hw
        rw [mul_zero, zero_add]
        exact hw) (F z) hzO
    rw [hG.eq z hzb, hG'.eq z hzb]
    exact h1.trans (hch₁ R ((le_max_left _ _).trans hRR) _ _ (hlev F D hG.gated hDH z hz) (hW0 _ hzO)
      ((hWτ z hz).trans (min_le_left _ _)))
  have hT2 : ∀ z ∈ box J 0 Hh, |z.re| < 18 / 5 → |(mv P (P z) - mv P' (P' z)).im| ≤ ε₁ :=
    fun z hz hx => th_small hP hP' (hη1.trans (by norm_num)) hη2
      (fun w hw hwi => hT w ⟨hw.trans (by norm_num), hwi⟩) hz hx.le
  have hlift : ∀ z ∈ mb, |(a z - 2 * (P z - P q).arg) - (a' z - 2 * (P' z - P' q).arg)| ≤
      120 * ε₁ / ka := fun z hz => by
    refine lift_close hP hP' ha ha' hε₁0 ?_ hT2 (mb_J hz) ((abs_lt.2 hz.1).trans (by norm_num))
    have h1 : ε₁ ≤ ka / 160 := min_le_left _ _
    linarith
  -- the corrected data
  have hv2 : ∀ z ∈ inn η, |be c P b (P z) - be c P' b' (P' z)| ≤ ε / 4 := fun z hz => by
    have hzb := inn_box hη0 (hη1.trans (by norm_num)) hz
    have hzO := hFO (mem_image_of_mem F hz)
    have h1 := band_abs (v := fun z => be c P b (N z) - be c P' b' (N' z))
      (W₀ := fun z => bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) hO hOH
      hB₁0 (fun w hw => (IGBlueprint.Lib.N4_1.harmonicAt_comp
          (be_harm hP hb (N w) (hG.ch.up w (hOD hw).1)) (hNa w hw)).sub
        (IGBlueprint.Lib.N4_1.harmonicAt_comp
          (be_harm hP' hb' (N' w) (hG'.ch.up w (hOD hw).2)) (hNa' w hw))) hband
      (fun w hw => (abs_sub _ _).trans (add_le_add (be_le hP hb (hG.ch.up w (hOD hw).1))
        (be_le hP' hb' (hG'.ch.up w (hOD hw).2))))
      (fun w hw => (IGBlueprint.Lib.N4_1.harmonicAt_comp
          (bars_harm _ (hG.ch.up w (hOD hw).1)) (hNa w hw)).add
        (IGBlueprint.Lib.N4_1.harmonicAt_comp
          (bars_harm _ (hG'.ch.up w (hOD hw).2)) (hNa' w hw)))
      (fun w hw => add_nonneg (bars_nonneg _ (hG.ch.up w (hOD hw).1))
        (bars_nonneg _ (hG'.ch.up w (hOD hw).2))) hW hW0
      (fun p hp hpb => (hfr p hp hpb).imp_right fun h3 η' hη' ε' hε' =>
        v2_bd hG hG' hb hb' hOD h3.1 h3.2.1 h3.2.2 hη' hε') (F z) hzO
    rw [hG.eq z hzb, hG'.eq z hzb]
    exact h1.trans (hch₂ R ((le_max_right _ _).trans hRR) _ _ (hlev F D hG.gated hDH z hz) (hW0 _ hzO)
      ((hWτ z hz).trans (min_le_right _ _)))
  have hv2' : ∀ z ∈ mb, |be c P b (P z) - be c P' b' (P' z)| ≤ ε / 4 := fun z hz => by
    have hzb := mb_J hz
    have h1 := edge (u := fun z => be c P b (P z) - be c P' b' (P' z)) hB₁0
      (fun w hw => (IGBlueprint.Lib.N4_1.harmonicAt_comp (be_harm hP hb (P w) (hP.up w hw))
          (hP.diff.analyticAt ((isOpen_box isOpen_J 0 Hh).mem_nhds hw))).sub
        (IGBlueprint.Lib.N4_1.harmonicAt_comp (be_harm hP' hb' (P' w) (hP'.up w hw))
          (hP'.diff.analyticAt ((isOpen_box isOpen_J 0 Hh).mem_nhds hw))))
      (fun w hw => (abs_sub _ _).trans (add_le_add (be_le hP hb (hP.up w hw))
        (be_le hP' hb' (hP'.up w hw)))) (fun p hp hr => v2_rail hP hP' hb hb' hR
          (mem_J.2 (hp.trans (by norm_num))) hr fun e => by
            rw [e, q, Complex.ofReal_re, abs_of_pos (by norm_num)] at hp
            exact lt_irrefl _ hp) hzb (abs_lt.2 hz.1)
    rcases lt_or_ge z.im η with h2 | h2
    · refine (h1.1 (h2.trans_le hη1)).trans (le_trans ?_ hη3)
      gcongr
    · rcases lt_or_ge (Hh - z.im) η with h3 | h3
      · refine (h1.2 (h3.trans_le hη1)).trans (le_trans ?_ hη3)
        gcongr
      · exact hv2 z ⟨(abs_lt.2 hz.1).le.trans (by norm_num), h2, by linarith⟩
  have hvan := mn_bounded hP hP' ha ha' hb hb' hR
  refine ⟨hvan.harm, fun z hz => ?_, hvan.rail⟩
  have e1 := hv2' z hz
  have e2 := hlift z hz
  have e3 : |c| * (120 * ε₁ / ka) ≤ ε / 4 := by
    have h1 : ε₁ ≤ ε * ka / (480 * (|c| + 1)) := min_le_right _ _
    have h2 : 120 * ε₁ / ka ≤ ε / (4 * (|c| + 1)) := by
      rw [div_le_iff₀ hk]
      calc 120 * ε₁ ≤ 120 * (ε * ka / (480 * (|c| + 1))) := by gcongr
        _ = _ := by field_simp; ring
    calc |c| * (120 * ε₁ / ka) ≤ (|c| + 1) * (ε / (4 * (|c| + 1))) := by gcongr; linarith
      _ = _ := by field_simp
  have e4 := (mul_le_mul_of_nonneg_left e2 (abs_nonneg c)).trans e3
  rw [← abs_mul] at e4
  rw [mn_eq, mn_eq]
  calc _ = |(be c P b (P z) - be c P' b' (P' z)) -
        c * ((a z - 2 * (P z - P q).arg) - (a' z - 2 * (P' z - P' q).arg))| := by
        congr 1
        ring
    _ ≤ ε / 4 + ε / 4 := (abs_sub _ _).trans (add_le_add e1 e4)
    _ ≤ ε := by linarith

end IGBlueprint.Lib.Wid.N11_1FinRail
