import MoT.S03A2B
import MoT.S10Ca
import MoT.Anc3Def

/-!
# A2, part D: area and length are schemes

`areaS γ`, `edgeS γ`, with `areaS_D`, `edgeS_D`: their densities are `areaDens`, `edgeDens`. `areaS_fits`, `edgeS_fits`: small tests
stay in the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A2

open MoT.Anc MoT.S03A1A

/-- The round density on the disk of radius `1/b`. -/
def bmp (b : ℝ) (z : ℂ) : ℝ := radialMollifier (b * z) / ∫ w : ℂ, radialMollifier (b * w)

theorem smul_mul (b : ℝ) (z : ℂ) : b • z = b * z := Complex.real_smul

theorem int_rm {b : ℝ} (hb : 0 < b) : ∫ w : ℂ, radialMollifier (b * w) = (b ^ 2)⁻¹ * ∫ w : ℂ, radialMollifier w := by
  have := Measure.integral_comp_smul (volume : Measure ℂ) radialMollifier b
  simp only [smul_mul, Complex.finrank_real_complex, smul_eq_mul] at this
  rw [this, abs_of_pos (by positivity)]

theorem int_rm_pos : 0 < ∫ w : ℂ, radialMollifier w := Lib.N76_1ReadBasics.radial_mollifier_normalizer

theorem isMoll_bmp {b : ℝ} (hb : 1 < b) : IsMoll (bmp b) := by
  have hb0 : 0 < b := by linarith
  have hp : 0 < ∫ w : ℂ, radialMollifier (b * w) := by
    rw [int_rm hb0]; exact mul_pos (by positivity) int_rm_pos
  constructor
  · unfold bmp
    exact (S10.rm_smooth.comp (contDiff_const.mul contDiff_id)).div_const _
  · exact fun z => div_nonneg (S10.rm_nonneg _) hp.le
  · unfold bmp
    rw [integral_div, div_self hp.ne']
  · intro z hz
    unfold bmp radialMollifier
    rw [ite_eq_right, zero_div]
    rw [norm_mul, not_lt, Complex.norm_real, Real.norm_of_nonneg hb0.le]
    nlinarith
  · intro a z
    unfold bmp radialMollifier
    rw [mul_left_comm, norm_mul (a : ℂ), Circle.norm_coe, one_mul]

/-! ## Area -/

def areaS (γ : ℝ) : Sch ℂ where
  φ := bmp 2
  moll := isMoll_bmp one_lt_two
  a := 0
  e := id
  y := fun _ z => z
  cont_e := continuous_id
  cont_y := continuous_snd
  near := fun s t => by simp [two_mul, (Real.exp_pos (-s)).le]
  c := fun s => Real.exp (-(γ ^ 2 / 2) * (s + logEnergy bulkBump))
  cont_c := by fun_prop
  c_pos := fun s => Real.exp_pos _
  lam := γ

theorem bmp_two : bmp 2 = bulkBump := by
  funext z; simp [bmp, bulkBump]

theorem areaS_D (γ : ℝ) {U : Window} (h : Fld U) (s : ℝ) (z : ℂ) : (areaS γ).D h s z = areaDens γ h s z := by
  classical
  have e1 : ((s, z) ∈ (areaS γ).ok U) ↔ Metric.closedBall z (Real.exp (-s)) ⊆ points U := by
    show Metric.closedBall z (Real.exp (-(s + 0))) ⊆ points U ↔ _
    rw [add_zero]
  have e2 : (areaS γ).test U s z = asTest U (atScale bulkBump z s) := by
    show asTest U (atScale (bmp 2) z (s + 0)) = _
    rw [add_zero, bmp_two]
  unfold Sch.D areaDens
  rw [e2]
  by_cases hp : (s, z) ∈ (areaS γ).ok U
  · rw [ite_eq_left hp, ite_eq_left (e1.1 hp)]; rfl
  · rw [ite_eq_right hp, ite_eq_right fun h => hp (e1.2 h)]

theorem areaS_fits (γ : ℝ) (U : Window) : (areaS γ).Fits U (points U) := by
  refine ⟨U.isOpen, fun K hK hKU => ?_⟩
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  filter_upwards [exp_neg_lt hδ] with s hs t ht
  show Metric.closedBall t (Real.exp (-(s + 0))) ⊆ points U
  rw [add_zero]
  refine Subset.trans (fun w hw => ?_) hδU
  exact Metric.mem_cthickening_of_dist_le w t δ K ht ((Metric.mem_closedBall.1 hw).trans (by linarith [Real.exp_pos (-s)]))

/-! ## Length -/

theorem exp_log3 (s : ℝ) : Real.exp (-(s + Real.log 3)) = Real.exp (-s) / 3 := by
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 3), Real.exp_log (by norm_num)]; ring

/-- The base point of the test at `x`. -/
def up (s x : ℝ) : ℂ := (x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I

theorem up_sub (s x : ℝ) : ‖up s x - x‖ = Real.exp (-s) / 2 := by
  have : 0 < Real.exp (-s) / 2 := by positivity
  rw [up, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg this.le]

def edgeS (γ : ℝ) : Sch ℝ where
  φ := bmp (4 / 3)
  moll := isMoll_bmp (by norm_num)
  a := Real.log 3
  e := Complex.ofReal
  y := up
  cont_e := Complex.continuous_ofReal
  cont_y := by unfold up; fun_prop
  near := fun s t => by rw [up_sub, exp_log3]; linarith [Real.exp_pos (-s)]
  c := fun s => Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart edgeBump)))
  cont_c := by fun_prop
  c_pos := fun s => Real.exp_pos _
  lam := γ / 2

theorem edge_scale (s x : ℝ) : atScale (bmp (4 / 3)) (up s x) (s + Real.log 3) = atScale edgeBump x s := by
  funext w
  have hI := int_rm_pos
  have h1 : Real.exp (s + Real.log 3) = 3 * Real.exp s := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  have h2 : ∫ w : ℂ, radialMollifier (4 * (w - Complex.I / 2)) = 16⁻¹ * ∫ w : ℂ, radialMollifier w := by
    rw [integral_sub_right_eq_self (fun w : ℂ => radialMollifier (4 * w)) (Complex.I / 2)]
    have := int_rm (b := 4) (by norm_num)
    push_cast at this; rw [this]; norm_num
  have h3 := int_rm (b := 4 / 3) (by norm_num)
  have hc : ((Real.exp s : ℝ) : ℂ) * ((Real.exp (-s) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have h4 : ((4 / 3 : ℝ) : ℂ) * (((3 * Real.exp s : ℝ) : ℂ) * (w - up s x)) = 4 * (((Real.exp s : ℝ) : ℂ) * (w - x) - Complex.I / 2) := by
    unfold up
    push_cast at hc ⊢
    linear_combination (-2 * Complex.I) * hc
  unfold atScale bmp edgeBump
  rw [h1, h3, h2, h4]
  field_simp
  norm_num

theorem edgeS_D (γ : ℝ) {U : Window} (h : Fld U) (s x : ℝ) : (edgeS γ).D h s x = edgeDens γ h s x := by
  classical
  have e1 : ((s, x) ∈ (edgeS γ).ok U) ↔ Metric.closedBall ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3) ⊆ points U := by
    show Metric.closedBall (up s x) (Real.exp (-(s + Real.log 3))) ⊆ points U ↔ _
    rw [exp_log3]; rfl
  have e2 : (edgeS γ).test U s x = asTest U (atScale edgeBump x s) := by
    show asTest U (atScale (bmp (4 / 3)) (up s x) (s + Real.log 3)) = _
    rw [edge_scale]
  unfold Sch.D edgeDens
  rw [e2]
  by_cases hp : (s, x) ∈ (edgeS γ).ok U
  · rw [ite_eq_left hp, ite_eq_left (e1.1 hp)]; rfl
  · rw [ite_eq_right hp, ite_eq_right fun h => hp (e1.2 h)]

theorem edgeS_fits (γ : ℝ) {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) : (edgeS γ).Fits U J := by
  refine ⟨hJ.1, fun K hK hKJ => ?_⟩
  refine hK.induction_on (p := fun K => ∀ᶠ s : ℝ in atTop, ∀ t ∈ K, (s, t) ∈ (edgeS γ).ok U) (by simp)
    (fun K L hKL h => h.mono fun s hs t ht => hs t (hKL ht))
    (fun K L h h' => by filter_upwards [h, h'] with s h1 h2 t ht using ht.elim (h1 t) (h2 t)) fun x hx => ?_
  obtain ⟨r, hr, he⟩ := hJ.2 x (hKJ hx)
  refine ⟨Metric.ball x (r / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity)), ?_⟩
  filter_upwards [exp_neg_lt (half_pos hr)] with s hs t ht
  show Metric.closedBall (up s t) (Real.exp (-(s + Real.log 3))) ⊆ points U
  rw [exp_log3]
  intro w hw
  have hε := Real.exp_pos (-s)
  have hw' := mem_closedBall_iff_norm.1 hw
  have h1 : |(w - up s t).im| ≤ Real.exp (-s) / 3 := (Complex.abs_im_le_norm _).trans hw'
  have h2 : (w - up s t).im = w.im - Real.exp (-s) / 2 := by
    simp only [up, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re]
    ring
  rw [h2] at h1
  have h3 : ‖(t : ℂ) - x‖ < r / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact mem_ball_iff_norm.1 ht
  have h4 : ‖w - x‖ < r := by
    have e : w - x = (w - up s t) + (up s t - t) + ((t : ℂ) - x) := by ring
    rw [e]
    have := norm_add₃_le (a := w - up s t) (b := up s t - t) (c := (t : ℂ) - x)
    rw [up_sub] at this
    linarith
  have h5 : w ∈ points U ∩ Metric.ball (x : ℂ) r := by
    rw [he]
    refine ⟨mem_ball_iff_norm.2 h4, ?_⟩
    show 0 < w.im
    linarith [(abs_le.1 h1).1]
  exact h5.1

end MoT.S03A2
