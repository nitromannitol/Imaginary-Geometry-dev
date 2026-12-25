import MoT.S03A1BR
import MoT.S03A1BS
import MoT.S10Ca

/-!
# A1b, part T: the length

The densities `edgeDens`, `edgeMolDens` are the densities `nd` of part K with `lam = γ/2`, `σ = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

/-! ## The constants -/

theorem es_zero (φ : ℂ → ℝ) : logEnergy φ = -Es 0 φ := by
  unfold logEnergy Es Lam lp
  rw [zero_mul, add_zero, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [zero_add]
  rw [← integral_const_mul, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

theorem lp_star (φ : ℂ → ℝ) (z : ℂ) : lp (fun w => φ (star w)) z = lp φ (star z) := by
  unfold lp
  rw [← integral_star]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [star_star]
  rw [← norm_star_sub, star_star]

theorem es_even {φ : ℂ → ℝ} (hφ : Dns φ) : logEnergy (evenPart φ) = -(1 / 2) * Es 1 φ := by
  have hs := hφ.star
  have h1 : ∀ x, lp (evenPart φ) x = (lp φ x + lp φ (star x)) / 2 := fun x => by
    rw [← lp_star]
    unfold lp
    rw [← integral_add (hφ.int_log x) (hs.int_log x), ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun w => by unfold evenPart; ring)
  have i1 := hφ.int_lam hφ 0
  have i2 := hφ.int_lam hs 0
  simp only [zero_add, lp_star] at i1 i2
  have i3 : Integrable fun z => φ z * lp (evenPart φ) z := ((i1.add i2).div_const 2).congr (ae_of_all _ fun z => by
    simp only [Pi.add_apply, h1]; ring)
  have i4 : Integrable fun z => φ (star z) * lp (evenPart φ) (star z) :=
    (Complex.conjLIE.measurePreserving.integrable_comp_emb Complex.conjLIE.toHomeomorph.measurableEmbedding).2 i3
  have h2 : ∀ x, lp (evenPart φ) (star x) = lp (evenPart φ) x := fun x => by rw [h1, h1, star_star, add_comm]
  have e : Es 1 φ = 2 * ∫ z, φ z * lp (evenPart φ) z := by
    unfold Es Lam
    simp only [zero_add, lp_star, one_mul]
    rw [← integral_add i1 i2, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [h1]; ring)
  rw [es_zero, e]
  unfold Es Lam
  rw [zero_mul, add_zero]
  simp only [zero_add]
  have e2 : ∫ z, evenPart φ z * lp (evenPart φ) z = ∫ z, φ z * lp (evenPart φ) z := by
    have k : ∀ z, evenPart φ z * lp (evenPart φ) z = (φ z * lp (evenPart φ) z + φ (star z) * lp (evenPart φ) (star z)) / 2 := fun z => by
      rw [h2]; unfold evenPart; ring
    simp only [k]
    rw [integral_div, integral_add i3 i4, integral_star fun z => φ z * lp (evenPart φ) z]; ring
  rw [e2]; ring

/-! ## The densities -/

abbrev rl : ℝ → ℂ := fun x => (x : ℂ)

theorem edgeMol_nd {γ : ℝ} {φ : ℂ → ℝ} (hφ : Dns φ) {U : Window} (h : Fld U) {K : Set ℝ} (s : ℝ) {x : ℝ} (hx : x ∈ K) :
    edgeMolDens γ φ h s x = nd (γ / 2) 1 rl K φ h s x := by
  unfold edgeMolDens nd tst
  rw [ite_eq_left hx, es_even hφ]
  congr 2; ring

theorem edgeBump_ne {z : ℂ} (hz : edgeBump z ≠ 0) : 1 / 4 ≤ z.im ∧ ‖z‖ < 1 := by
  have h : ‖z - Complex.I / 2‖ < 1 / 4 := not_le.1 fun h => hz (S10.edgeBump_zero h)
  have h1 := (Complex.abs_im_le_norm (z - Complex.I / 2)).trans h.le
  have h2 : (z - Complex.I / 2).im = z.im - 1 / 2 := by simp
  have h3 : ‖Complex.I / 2‖ = 1 / 2 := by simp
  have h4 := norm_add_le (z - Complex.I / 2) (Complex.I / 2)
  rw [sub_add_cancel, h3] at h4
  rw [h2] at h1
  exact ⟨by linarith [(abs_le.1 h1).1], by linarith⟩

theorem isEdgeMoll_edgeBump : IsEdgeMoll edgeBump :=
  ⟨S10.edgeBump_smooth, S10.edgeBump_nonneg, S10.edgeBump_integral, 1 / 4, by norm_num, fun _ hz => edgeBump_ne hz⟩

theorem IsEdgeMoll.dns {φ : ℂ → ℝ} (h : IsEdgeMoll φ) : Dns φ := by
  obtain ⟨δ, -, hs⟩ := h.supp
  exact ⟨h.smooth.continuous, h.nonneg, h.mass, fun z hz => (hs z hz).2.le.trans (by norm_num)⟩

theorem edgeDens_nd {γ : ℝ} {U : Window} {J K : Set ℝ} (hJ : FlatEdge U J) (hK : IsCompact K) (hKJ : K ⊆ J) :
    ∃ s₁, ∀ (h : Fld U) (s x : ℝ), x ∈ K → s₁ ≤ s → edgeDens γ h s x = nd (γ / 2) 1 rl K edgeBump h s x := by
  obtain ⟨ρ, hρ, -, -, -, -, -, h5, -⟩ := edge_near hJ hK hKJ
  obtain ⟨s₁, -, hs⟩ := exists_scale hρ
  refine ⟨s₁, fun h s x hx hs' => ?_⟩
  rw [← edgeMol_nd isEdgeMoll_edgeBump.dns h s hx]
  unfold edgeDens edgeMolDens
  refine ite_eq_left fun z hz => ?_
  have hε : 0 < Real.exp (-s) := Real.exp_pos _
  have hle : Real.exp (-s) ≤ Real.exp (-s₁) := Real.exp_le_exp.2 (by linarith)
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 := (Complex.abs_im_le_norm _).trans hz
  have h2 : (z - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)).im = z.im - Real.exp (-s) / 2 := by
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.I_re, Complex.ofReal_re]
    ring
  rw [h2] at h1
  refine h5 x hx z ?_ (by linarith [(abs_le.1 h1).1])
  have h3 : ‖((Real.exp (-s) / 2 : ℝ) : ℂ) * Complex.I‖ = Real.exp (-s) / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h4 := norm_add_le (z - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)) (((Real.exp (-s) / 2 : ℝ) : ℂ) * Complex.I)
  have h6 : z - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) + ((Real.exp (-s) / 2 : ℝ) : ℂ) * Complex.I = z - x := by ring
  rw [h6, h3] at h4
  linarith

theorem edge_avg (γ : ℝ) {Ω : Type} {U : Window} (J : Set ℝ) (h : Ω → Fld U) :
    Avg (volume : Measure ℝ) J (fun ω => edgeDens γ (h ω)) fun ω => edgeSeq γ (h ω) := fun ω j K _ hKm => by
  unfold edgeSeq edgeApp
  exact restrict_withDensity hKm _

theorem edgeLen_eq {γ : ℝ} {U : Window} {J : Set ℝ} {h : Fld U} {ν : Measure ℝ} (H : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) ν) :
    QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h) := by
  have he : ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) ν := ⟨ν, H⟩
  unfold edgeLen
  rw [dite_eq_left he]
  exact he.choose_spec

end MoT.S03A1B
