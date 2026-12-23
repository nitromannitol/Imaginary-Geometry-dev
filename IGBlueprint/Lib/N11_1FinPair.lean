import IGBlueprint.Lib.N11_1FinBand
import IGBlueprint.Lib.N11_1FinKoe
import IGBlueprint.Lib.N11_1FinVan

/-! # Node 11.1: boundary data in two charts of a gate -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinMax (band_max)
open QuantumZipper (H)

namespace IGBlueprint.Lib.N11_1FinRail

variable {D D' : Set ℂ} {N N' F P P' : ℂ → ℂ}

theorem cell_zero : cell 0 = J := by
  unfold cell J
  norm_num

/-- A gate read in a chart is a gated map. -/
theorem Gt.gated (h : Gt D N F P) : Gated (cell 0) 1 F D := by
  rw [cell_zero]
  refine ⟨isOpen_J, one_pos, h.Fd, fun z hz w hw e => ?_, h.maps, fun p hp hr K hK hKc => ?_⟩
  · refine h.rail.inj (box_tall hz) (box_tall hw) ?_
    rw [h.eq z hz, h.eq w hw, e]
  · have h1 : IsCompact (N '' K) := hKc.image_of_continuousOn (h.ch.diff.continuousOn.mono hK)
    have hpt : p ∈ tall := by
      refine ⟨hp, ?_⟩
      rcases hr with h | h <;> rw [h] <;> norm_num
    have h2 : P p ∉ N '' K := fun ⟨w, hw, he⟩ => by
      have h3 := h.ch.up w (hK hw)
      rw [he, h.rail.real p hp hr] at h3
      exact lt_irrefl _ h3
    have h3 := ((h.rail.cont p hpt).mono box_tall).tendsto.eventually
      (h1.isClosed.isOpen_compl.mem_nhds h2)
    filter_upwards [h3, self_mem_nhdsWithin] with z hz hzb hzK
    exact hz ⟨F z, hzK, (h.eq z hzb).symm⟩

/-- The center of the gate. -/
def ct : ℂ := N11_1FinCov.cpt 0

theorem ct_mem : ct ∈ box J 0 1 := by
  rw [← cell_zero]
  exact N11_1FinCov.cpt_mem 0

theorem ball_cell' {η x y : ℝ} (hη : η ≤ 1 / 5) (hx : |x| ≤ 19 / 5) (hy : y ∈ Icc η (1 - η)) :
    ball (⟨x, y⟩ : ℂ) η ⊆ box J 0 1 := fun w hw => by
  rw [mem_ball, dist_eq_norm] at hw
  have h1 := (Complex.abs_re_le_norm (w - ⟨x, y⟩)).trans_lt hw
  have h2 := (Complex.abs_im_le_norm (w - ⟨x, y⟩)).trans_lt hw
  simp only [Complex.sub_re, Complex.sub_im, abs_lt] at h1 h2
  rw [abs_le] at hx
  exact ⟨⟨by linarith [h1.1, hx.1], by linarith [h1.2, hx.2]⟩, by linarith [h2.1, hy.1],
    by linarith [h2.2, hy.2]⟩

/-- The interior part of the gate. -/
def inn (η : ℝ) : Set ℂ := {w | |w.re| ≤ 19 / 5 ∧ w.im ∈ Icc η (1 - η)}

theorem inn_convex (η : ℝ) : Convex ℝ (inn η) := by
  have h1 : inn η = (Icc (-(19 / 5)) (19 / 5)) ×ℂ (Icc η (1 - η)) := by
    ext w
    rw [Complex.mem_reProdIm]
    simp only [inn, mem_ofPred_eq, abs_le, mem_Icc]
  rw [h1]
  exact ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)

theorem inn_box {η : ℝ} (h0 : 0 < η) (hη : η ≤ 1 / 5) : inn η ⊆ box J 0 1 := fun _ hw =>
  ball_cell' hη hw.1 hw.2 (mem_ball_self h0)

theorem ct_inn {η : ℝ} (hη : η ≤ 1 / 5) : ct ∈ inn η := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ct, N11_1FinCov.cpt] <;> linarith

/-- **The levels in the interior of the gate are bounded.** -/
theorem exists_levels {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 5) : ∃ M : ℝ, 0 < M ∧
    ∀ (F : ℂ → ℂ) (D : Set ℂ), Gated (cell 0) 1 F D → D ⊆ H → ∀ z ∈ inn η,
      |Real.log ‖F z‖ - Real.log ‖F ct‖| < M := by
  have hK := koebeDistExp_pos
  have hk := koebeCovConst_pos
  set C := koebeDistExp * 5 / η with hC
  have hC0 : 0 < C := by positivity
  set B := 2 * Real.pi / koebeCovConst * Real.exp C with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B * 5 + 1, by positivity, fun F D H hDH z hz => ?_⟩
  set L : ℂ → ℂ := fun z => Complex.log (F z) with hL
  have hbx : box (cell 0) 0 1 = box J 0 1 := by rw [cell_zero]
  have hLd : DifferentiableOn ℂ L (box J 0 1) := hbx ▸ H.log_diff hDH
  have hLi : InjOn L (box J 0 1) := hbx ▸ H.log_inj hDH
  have hn5 : ∀ w ∈ inn η, ‖w - ct‖ ≤ 5 := fun w hw => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h3 : |(w - ct).im| ≤ 1 / 2 := by
      simp only [Complex.sub_im, ct, N11_1FinCov.cpt, abs_le]
      constructor <;> linarith [hw.2.1, hw.2.2]
    have h4 : |(w - ct).re| ≤ 19 / 5 := by simpa [ct, N11_1FinCov.cpt] using hw.1
    linarith
  have hbd : ∀ w ∈ inn η, ‖deriv L w‖ ≤ B := fun w hw => by
    obtain ⟨g, -, -, hg⟩ := seg_log (c := ct) (v := w - ct) (isOpen_box isOpen_J 0 1) hLd hLi hη0
      fun t ht => by
        have := (inn_convex η).add_smul_sub_mem (ct_inn hη) hw ht
        rw [Complex.real_smul] at this
        exact ball_cell' hη this.1 this.2
    obtain ⟨h1, h2⟩ := hg 1 (by simp)
    rw [Complex.ofReal_one, one_mul, add_sub_cancel] at h1
    rw [h1, norm_mul, Complex.norm_exp]
    refine mul_le_mul (H.log_center hDH) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    refine (Complex.re_le_norm _).trans (h2.trans ?_)
    rw [mul_one, hC]
    have := hn5 w hw
    gcongr
  have h1 := (inn_convex η).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := L)
    (fun w hw => hLd.differentiableAt ((isOpen_box isOpen_J 0 1).mem_nhds (inn_box hη0 hη hw))) hbd
    (ct_inn hη) hz
  have h2 := (Complex.abs_re_le_norm (L z - L ct)).trans h1
  rw [Complex.sub_re, hL, Complex.log_re, Complex.log_re] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (hn5 z hz) hB0.le)
  linarith

/-! ### Barriers at finitely many boundary points -/

/-- The barrier at a boundary point of the chart. -/
def bar (x : ℝ) (ζ : ℂ) : ℝ := Real.log ‖ζ - x + Complex.I‖ - Real.log ‖ζ - x‖

theorem bar_ne {x : ℝ} {ζ : ℂ} (hζ : 0 < ζ.im) : ζ - x ≠ 0 ∧ ζ - x + Complex.I ≠ 0 := by
  constructor <;> intro h <;> have := congrArg Complex.im h <;> simp at this <;> linarith

theorem bar_nonneg {x : ℝ} {ζ : ℂ} (hζ : 0 < ζ.im) : 0 ≤ bar x ζ := by
  rw [bar, sub_nonneg]
  refine Real.log_le_log (norm_pos_iff.2 (bar_ne hζ).1) ?_
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

theorem bar_harm {x : ℝ} {ζ : ℂ} (hζ : 0 < ζ.im) : HarmonicAt (bar x) ζ := by
  have h1 := bar_ne (x := x) hζ
  have e1 : AnalyticAt ℂ (fun ζ : ℂ => ζ - x + Complex.I) ζ :=
    (analyticAt_id.sub analyticAt_const).add analyticAt_const
  have e2 : AnalyticAt ℂ (fun ζ : ℂ => ζ - x) ζ := analyticAt_id.sub analyticAt_const
  exact (e1.harmonicAt_log_norm h1.2).sub (e2.harmonicAt_log_norm h1.1)

theorem bar_blow {x : ℝ} {𝒰 : Filter ℂ} {N : ℂ → ℂ} (h : Tendsto N 𝒰 (𝓝 x))
    (hup : ∀ᶠ z in 𝒰, 0 < (N z).im) : Tendsto (fun z => bar x (N z)) 𝒰 atTop := by
  have h1 : Tendsto (fun z => ‖N z - x‖) 𝒰 (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (h.sub_const (x : ℂ)).norm
    · filter_upwards [hup] with z hz using norm_pos_iff.2 (bar_ne hz).1
  have h2 : Tendsto (fun z => ‖N z - x + Complex.I‖) 𝒰 (𝓝 1) := by
    simpa using ((h.sub_const (x : ℂ)).add_const Complex.I).norm
  have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
  have h4 := Real.tendsto_log_nhdsGT_zero.comp h1
  exact h3.add_atTop (tendsto_neg_atBot_atTop.comp h4)

/-- The barrier at infinity. -/
def bari (ζ : ℂ) : ℝ := Real.log ‖ζ + Complex.I‖

theorem bari_ge {ζ : ℂ} (hζ : 0 < ζ.im) : 1 ≤ ‖ζ + Complex.I‖ := by
  refine le_trans ?_ (Complex.im_le_norm _)
  simp
  linarith

theorem bari_nonneg {ζ : ℂ} (hζ : 0 < ζ.im) : 0 ≤ bari ζ := Real.log_nonneg (bari_ge hζ)

theorem bari_harm {ζ : ℂ} (hζ : 0 < ζ.im) : HarmonicAt bari ζ := by
  have e1 : AnalyticAt ℂ (fun ζ : ℂ => ζ + Complex.I) ζ := analyticAt_id.add analyticAt_const
  exact e1.harmonicAt_log_norm (norm_pos_iff.1 (zero_lt_one.trans_le (bari_ge hζ)))

theorem bari_blow {𝒰 : Filter ℂ} {N : ℂ → ℂ} (h : Tendsto (fun z => ‖N z‖) 𝒰 atTop) :
    Tendsto (fun z => bari (N z)) 𝒰 atTop := by
  refine Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun z => ?_)
    (tendsto_atTop_add_const_right 𝒰 (-1 : ℝ) h))
  have := norm_sub_le (N z + Complex.I) Complex.I
  rw [add_sub_cancel_right, Complex.norm_I] at this
  linarith

/-- The barrier of a finite set and infinity. -/
def bars (B : Finset ℝ) (ζ : ℂ) : ℝ := ∑ x ∈ B, bar x ζ + bari ζ

theorem bars_nonneg (B : Finset ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) : 0 ≤ bars B ζ :=
  add_nonneg (Finset.sum_nonneg fun _ _ => bar_nonneg hζ) (bari_nonneg hζ)

theorem bars_harm (B : Finset ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) : HarmonicAt (bars B) ζ := by
  refine HarmonicAt.add ?_ (bari_harm hζ)
  induction B using Finset.induction_on with
  | empty =>
    have : (fun ζ : ℂ => ∑ x ∈ (∅ : Finset ℝ), bar x ζ) = fun _ => 0 := by
      funext ζ
      simp
    rw [this]
    exact harmonicAt_const _
  | insert a s ha ih =>
    have : (fun ζ : ℂ => ∑ x ∈ insert a s, bar x ζ) = bar a + fun ζ => ∑ x ∈ s, bar x ζ := by
      funext ζ
      rw [Finset.sum_insert ha]
      rfl
    rw [this]
    exact (bar_harm hζ).add ih

theorem bars_blow {B : Finset ℝ} {𝒰 : Filter ℂ} {N : ℂ → ℂ} (hup : ∀ᶠ z in 𝒰, 0 < (N z).im)
    (h : (∃ x ∈ B, Tendsto N 𝒰 (𝓝 (x : ℂ))) ∨ Tendsto (fun z => ‖N z‖) 𝒰 atTop) :
    Tendsto (fun z => bars B (N z)) 𝒰 atTop := by
  rcases h with ⟨x, hx, h⟩ | h
  · refine tendsto_atTop_mono' 𝒰 ?_ (bar_blow h hup)
    filter_upwards [hup] with z hz
    have := Finset.single_le_sum (f := fun x => bar x (N z)) (fun _ _ => bar_nonneg hz) hx
    have h2 := bari_nonneg hz
    rw [bars]
    linarith
  · refine tendsto_atTop_mono' 𝒰 ?_ (bari_blow h)
    filter_upwards [hup] with z hz
    have := Finset.sum_nonneg (s := B) fun x _ => bar_nonneg (x := x) hz
    rw [bars]
    linarith

end IGBlueprint.Lib.N11_1FinRail
