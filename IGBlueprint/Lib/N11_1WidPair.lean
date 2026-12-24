import IGBlueprint.Lib.N11_1FinPair
import IGBlueprint.Lib.N11_1WidBand
import IGBlueprint.Lib.N11_1WidKoe
import IGBlueprint.Lib.N11_1WidVan

/-! # Node 11.1 for wider gates: boundary data in two charts of a gate -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform slope_int volume_box_ccells wt wt_int wt_le wt_meas
  wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
open IGBlueprint.Lib.N11_1FinMax (band_max)
open QuantumZipper (H)

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {D D' : Set ℂ} {N N' F P P' : ℂ → ℂ}

/-- A gate read in a chart is a gated map. -/
theorem Gt.gated (h : Gt D N F P) : Gated (cell 0) Hh F D := by
  rw [cell_zero]
  refine ⟨isOpen_J, Hh_pos, h.Fd, fun z hz w hw e => ?_, h.maps, fun p hp hr K hK hKc => ?_⟩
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

theorem ball_cell' {η x y : ℝ} (hη : η ≤ 1 / 5) (hx : |x| ≤ 19 / 5) (hy : y ∈ Icc η (Hh - η)) :
    ball (⟨x, y⟩ : ℂ) η ⊆ box J 0 Hh := fun w hw => by
  rw [mem_ball, dist_eq_norm] at hw
  have h1 := (Complex.abs_re_le_norm (w - ⟨x, y⟩)).trans_lt hw
  have h2 := (Complex.abs_im_le_norm (w - ⟨x, y⟩)).trans_lt hw
  simp only [Complex.sub_re, Complex.sub_im, abs_lt] at h1 h2
  rw [abs_le] at hx
  exact ⟨⟨by linarith [h1.1, hx.1], by linarith [h1.2, hx.2]⟩, by linarith [h2.1, hy.1],
    by linarith [h2.2, hy.2]⟩

/-- The interior part of the gate. -/
def inn (η : ℝ) : Set ℂ := {w | |w.re| ≤ 19 / 5 ∧ w.im ∈ Icc η (Hh - η)}

theorem inn_convex (η : ℝ) : Convex ℝ (inn η) := by
  have h1 : inn η = (Icc (-(19 / 5)) (19 / 5)) ×ℂ (Icc η (Hh - η)) := by
    ext w
    rw [Complex.mem_reProdIm]
    simp only [inn, mem_ofPred_eq, abs_le, mem_Icc]
  rw [h1]
  exact ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)

theorem inn_box {η : ℝ} (h0 : 0 < η) (hη : η ≤ 1 / 5) : inn η ⊆ box J 0 Hh := fun _ hw =>
  ball_cell' hη hw.1 hw.2 (mem_ball_self h0)

theorem ct_inn {η : ℝ} (hη : η ≤ 1 / 5) : ct ∈ inn η := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ct, N11_1FinCov.cpt] <;> linarith [one_le_Hh]

/-- **The levels in the interior of the gate are bounded.** -/
theorem exists_levels {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 5) : ∃ M : ℝ, 0 < M ∧
    ∀ (F : ℂ → ℂ) (D : Set ℂ), Gated (cell 0) Hh F D → D ⊆ H → ∀ z ∈ inn η,
      |Real.log ‖F z‖ - Real.log ‖F ct‖| < M := by
  have hK := koebeDistExp_pos
  have hk := koebeCovConst_pos
  have hHp := Hh_pos
  have hH := one_le_Hh
  set C := koebeDistExp * (5 * Hh) / η with hC
  have hC0 : 0 < C := by positivity
  set B := 2 * Real.pi / koebeCovConst * Real.exp C with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B * (5 * Hh) + 1, by positivity, fun F D H hDH z hz => ?_⟩
  set L : ℂ → ℂ := fun z => Complex.log (F z) with hL
  have hbx : box (cell 0) 0 Hh = box J 0 Hh := by rw [cell_zero]
  have hLd : DifferentiableOn ℂ L (box J 0 Hh) := hbx ▸ H.log_diffW hDH
  have hLi : InjOn L (box J 0 Hh) := hbx ▸ H.log_injW hDH
  have hn5 : ∀ w ∈ inn η, ‖w - ct‖ ≤ 5 * Hh := fun w hw => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h3 : |(w - ct).im| ≤ Hh / 2 := by
      simp only [Complex.sub_im, ct, N11_1FinCov.cpt, abs_le]
      constructor <;> linarith [hw.2.1, hw.2.2]
    have h4 : |(w - ct).re| ≤ 19 / 5 := by simpa [ct, N11_1FinCov.cpt] using hw.1
    linarith
  have hbd : ∀ w ∈ inn η, ‖deriv L w‖ ≤ B := fun w hw => by
    obtain ⟨g, -, -, hg⟩ := seg_log (c := ct) (v := w - ct) (isOpen_box isOpen_J 0 Hh) hLd hLi hη0
      fun t ht => by
        have := (inn_convex η).add_smul_sub_mem (ct_inn hη) hw ht
        rw [Complex.real_smul] at this
        exact ball_cell' hη this.1 this.2
    obtain ⟨h1, h2⟩ := hg 1 (by simp)
    rw [Complex.ofReal_one, one_mul, add_sub_cancel] at h1
    rw [h1, norm_mul, Complex.norm_exp]
    refine mul_le_mul (H.log_centerW hDH) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    refine (Complex.re_le_norm _).trans (h2.trans ?_)
    rw [mul_one, hC]
    have := hn5 w hw
    gcongr
  have h1 := (inn_convex η).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := L)
    (fun w hw => hLd.differentiableAt ((isOpen_box isOpen_J 0 Hh).mem_nhds (inn_box hη0 hη hw))) hbd
    (ct_inn hη) hz
  have h2 := (Complex.abs_re_le_norm (L z - L ct)).trans h1
  rw [Complex.sub_re, hL, Complex.log_re, Complex.log_re] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (hn5 z hz) hB0.le)
  linarith

end IGBlueprint.Lib.Wid.N11_1FinRail
