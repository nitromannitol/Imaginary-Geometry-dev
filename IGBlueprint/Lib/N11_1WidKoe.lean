import IGBlueprint.Lib.N11_1FinKoe
import IGBlueprint.Lib.N11_1WidUni

/-! # Node 11.1 for wider gates: distortion along segments, and the logarithm of a gate -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open Function
open QuantumZipper
open QuantumZipper.K3
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos koebeCovConst koebeCovConst_pos)
open scoped ENNReal

namespace IGBlueprint.Lib.Wid.N11_1FinCov

open IGBlueprint.Lib.N11_1FinCov

variable [Tall]

def cpt (i : ℝ) : ℂ := ⟨10 * i, Hh / 2⟩

theorem ball_cell {i η x y : ℝ} (hη : η ≤ 1 / 2) (hx : |x - 10 * i| ≤ 7 / 2)
    (hy : y ∈ Icc η (Hh - η)) : Metric.ball (⟨x, y⟩ : ℂ) η ⊆ box (cell i) 0 Hh := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have h1 := (Complex.abs_re_le_norm (w - ⟨x, y⟩)).trans_lt hw
  have h2 := (Complex.abs_im_le_norm (w - ⟨x, y⟩)).trans_lt hw
  simp only [Complex.sub_re, Complex.sub_im, abs_lt] at h1 h2
  rw [abs_le] at hx
  exact ⟨⟨by linarith [h1.1, hx.1], by linarith [h1.2, hx.2]⟩, by linarith [h2.1, hy.1],
    by linarith [h2.2, hy.2]⟩

/-- Distortion in the interior of a rectangle. -/
theorem cell_log {f : ℂ → ℂ} {i η : ℝ} (hd : DifferentiableOn ℂ f (box (cell i) 0 Hh))
    (hinj : InjOn f (box (cell i) 0 Hh)) (hη0 : 0 < η) (hη : η ≤ 1 / 2) {z : ℂ}
    (hx : |z.re - 10 * i| ≤ 7 / 2) (hy : z.im ∈ Icc η (Hh - η)) :
    ∃ l : ℂ, deriv f z = deriv f (cpt i) * Complex.exp l ∧ ‖l‖ ≤ koebeDistExp * (4 * Hh) / η := by
  have hH1 := one_le_Hh
  obtain ⟨g, -, -, hg⟩ := seg_log (c := cpt i) (v := z - cpt i) (isOpen_box isOpen_Ioo 0 Hh) hd hinj hη0
    fun t ht => by
      have h1 : cpt i + t * (z - cpt i) =
          ⟨10 * i + t * (z.re - 10 * i), Hh / 2 + t * (z.im - Hh / 2)⟩ := by
        apply Complex.ext <;> simp [cpt]
      rw [h1]
      refine ball_cell hη ?_ ?_
      · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
        nlinarith [ht.1, ht.2, abs_nonneg (z.re - 10 * i)]
      · constructor <;> nlinarith [ht.1, ht.2, hy.1, hy.2]
  obtain ⟨h1, h2⟩ := hg 1 (by simp)
  refine ⟨g 1, by simpa using h1, h2.trans ?_⟩
  rw [mul_one]
  have hH := one_le_Hh
  have hz : ‖z - cpt i‖ ≤ 4 * Hh := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h3 : |(z - cpt i).im| ≤ Hh / 2 := by
      simp only [Complex.sub_im, cpt, abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have h4 : |(z - cpt i).re| ≤ 7 / 2 := by simpa [cpt] using hx
    linarith
  have := koebeDistExp_pos
  gcongr

variable {F : ℂ → ℂ} {D : Set ℂ} {i : ℝ}

/-- The logarithm of a gate. -/
theorem _root_.IGBlueprint.Lib.N11_1FinCov.Gated.log_mapsW (H : Gated (cell i) Hh F D) (hDH : D ⊆ QuantumZipper.H) :
    MapsTo (fun z => Complex.log (F z)) (box (cell i) 0 Hh) (box univ 0 Real.pi) := fun z hz => by
  obtain ⟨w, hw, he⟩ := mem_exp_image.2 ⟨hDH (H.maps hz), mem_univ (Real.log ‖F z‖)⟩
  simp only
  rw [← he, Complex.log_exp (by linarith [hw.2.1, Real.pi_pos]) hw.2.2.le]
  exact hw

theorem _root_.IGBlueprint.Lib.N11_1FinCov.Gated.log_diffW (H : Gated (cell i) Hh F D) (hDH : D ⊆ QuantumZipper.H) :
    DifferentiableOn ℂ (fun z => Complex.log (F z)) (box (cell i) 0 Hh) := fun z hz => by
  have h1 : F z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    have : 0 < (F z).im := hDH (H.maps hz)
    exact this.ne'
  exact (H.diff z hz).clog h1

theorem _root_.IGBlueprint.Lib.N11_1FinCov.Gated.log_injW (H : Gated (cell i) Hh F D) (hDH : D ⊆ QuantumZipper.H) :
    InjOn (fun z => Complex.log (F z)) (box (cell i) 0 Hh) := fun z hz w hw h => by
  refine H.inj hz hw ?_
  have hne : ∀ v ∈ box (cell i) 0 Hh, F v ≠ 0 := fun v hv h0 => by
    have : 0 < (F v).im := hDH (H.maps hv)
    rw [h0] at this
    simp at this
  rw [← Complex.exp_log (hne z hz), ← Complex.exp_log (hne w hw)]
  exact congrArg Complex.exp h

theorem _root_.IGBlueprint.Lib.N11_1FinCov.Gated.log_derivW (H : Gated (cell i) Hh F D) (hDH : D ⊆ QuantumZipper.H) {z : ℂ}
    (hz : z ∈ box (cell i) 0 Hh) : deriv (fun z => Complex.log (F z)) z = deriv F z / F z := by
  have h1 : F z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    have : 0 < (F z).im := hDH (H.maps hz)
    exact this.ne'
  exact ((H.diff.differentiableAt (H.isOpen.mem_nhds hz)).hasDerivAt.clog h1).deriv

theorem cpt_mem (i : ℝ) : cpt i ∈ box (cell i) 0 Hh := by
  have := Hh_pos
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [cpt] <;> linarith

theorem _root_.IGBlueprint.Lib.N11_1FinCov.Gated.log_centerW (H : Gated (cell i) Hh F D) (hDH : D ⊆ QuantumZipper.H) :
    ‖deriv (fun z => Complex.log (F z)) (cpt i)‖ ≤ 2 * Real.pi / koebeCovConst := by
  have hB : Metric.ball (cpt i) (1 / 2) ⊆ box (cell i) 0 Hh :=
    ball_cell le_rfl (by simp; norm_num) ⟨half_le_Hh, by linarith [one_le_Hh]⟩
  have h1 := CA.Koebe.koebeCovConst_mul_le_infDist_of_mem ((H.log_diffW hDH).mono hB)
    ((H.log_injW hDH).mono hB) (Metric.mem_ball_self (by norm_num))
  rw [dist_self, sub_zero] at h1
  set w := Complex.log (F (cpt i)) with hw
  have hw' : w ∈ box univ 0 Real.pi := H.log_mapsW hDH (cpt_mem i)
  have h2 : Metric.infDist w ((fun z => Complex.log (F z)) '' Metric.ball (cpt i) (1 / 2))ᶜ ≤
      Real.pi := by
    have h3 : (⟨w.re, 0⟩ : ℂ) ∈
        ((fun z => Complex.log (F z)) '' Metric.ball (cpt i) (1 / 2))ᶜ := by
      rintro ⟨v, hv, he⟩
      have h4 := (H.log_mapsW hDH (hB hv)).2.1
      rw [he] at h4
      exact lt_irrefl _ h4
    refine (Metric.infDist_le_dist_of_mem h3).trans ?_
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, sub_zero, zero_add]
    rw [abs_of_pos hw'.2.1]
    exact hw'.2.2.le
  have h5 := koebeCovConst_pos
  rw [le_div_iff₀ h5]
  have h6 := h1.trans h2
  linarith

/-- **The logarithm of a gate in the interior**: displacement and derivative. -/
theorem exists_log_bound {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) : ∃ M : ℕ, ∃ κ : ℝ, 0 < κ ∧
    ∀ (i δ : ℝ) (F : ℂ → ℂ) (D : Set ℂ), Gated (cell i) Hh F D → D ⊆ QuantumZipper.H →
      δ ≤ ‖deriv F (cpt i)‖ / ‖F (cpt i)‖ → ∀ z : ℂ, |z.re - 10 * i| ≤ 7 / 2 →
      z.im ∈ Icc η (Hh - η) →
      |Real.log ‖F z‖ - Real.log ‖F (cpt i)‖| < M ∧ κ * δ ≤ ‖deriv F z / F z‖ := by
  have hHp := Hh_pos
  have hH := one_le_Hh
  set C := koebeDistExp * (4 * Hh) / η with hC
  have hC0 : 0 < C := by have := koebeDistExp_pos; positivity
  set B := 2 * Real.pi / koebeCovConst * Real.exp C with hB
  have hB0 : 0 < B := by have := koebeCovConst_pos; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (B * (4 * Hh))
  refine ⟨M, Real.exp (-C), Real.exp_pos _, fun i δ F D H hDH hδ z hx hy => ⟨?_, ?_⟩⟩
  · set L : ℂ → ℂ := fun z => Complex.log (F z) with hL
    -- the convex interior
    set S : Set ℂ := {w | |w.re - 10 * i| ≤ 7 / 2 ∧ w.im ∈ Icc η (Hh - η)} with hS
    have hSc : Convex ℝ S := by
      have h1 : S = (Icc (10 * i - 7 / 2) (10 * i + 7 / 2)) ×ℂ (Icc η (Hh - η)) := by
        ext w
        rw [Complex.mem_reProdIm]
        simp only [hS, mem_ofPred_eq, abs_le, mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
      rw [h1]
      exact ((convex_Icc _ _).linear_preimage Complex.reLm).inter
        ((convex_Icc _ _).linear_preimage Complex.imLm)
    have hSB : S ⊆ box (cell i) 0 Hh := fun w hw =>
      ball_cell hη hw.1 hw.2 (Metric.mem_ball_self hη0)
    have hbd : ∀ w ∈ S, ‖deriv L w‖ ≤ B := fun w hw => by
      obtain ⟨l, h1, h2⟩ := cell_log (H.log_diffW hDH) (H.log_injW hDH) hη0 hη hw.1 hw.2
      rw [h1, norm_mul, Complex.norm_exp]
      refine mul_le_mul (H.log_centerW hDH) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by have := koebeCovConst_pos; positivity)
      exact (Complex.re_le_norm l).trans h2
    have hc : cpt i ∈ S := ⟨by simp [cpt]; norm_num, by simp only [cpt]; constructor <;> linarith⟩
    have h1 := hSc.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := L)
      (fun w hw => (H.log_diffW hDH).differentiableAt (H.isOpen.mem_nhds (hSB hw))) hbd hc
      (⟨hx, hy⟩ : z ∈ S)
    have hz : ‖z - cpt i‖ ≤ 4 * Hh := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h3 : |(z - cpt i).im| ≤ Hh / 2 := by
        simp only [Complex.sub_im, cpt, abs_le]
        constructor <;> linarith [hy.1, hy.2]
      have h4 : |(z - cpt i).re| ≤ 7 / 2 := by simpa [cpt] using hx
      linarith
    have h2 := (Complex.abs_re_le_norm (L z - L (cpt i))).trans h1
    rw [Complex.sub_re, hL, Complex.log_re, Complex.log_re] at h2
    exact (h2.trans (mul_le_mul_of_nonneg_left hz hB0.le)).trans_lt hM
  · have hzb : z ∈ box (cell i) 0 Hh := ball_cell hη hx hy (Metric.mem_ball_self hη0)
    obtain ⟨l, h1, h2⟩ := cell_log (H.log_diffW hDH) (H.log_injW hDH) hη0 hη hx hy
    rw [← H.log_derivW hDH hzb, h1, norm_mul, Complex.norm_exp, H.log_derivW hDH (cpt_mem i),
      norm_div, mul_comm]
    refine mul_le_mul hδ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have := (abs_le.1 ((Complex.abs_re_le_norm l).trans h2)).1
    exact this

end IGBlueprint.Lib.Wid.N11_1FinCov
