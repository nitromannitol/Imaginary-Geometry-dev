import IGBlueprint.Lib.N80_3FinCfdEdg
import IGBlueprint.Lib.N80_3FinCfdMea
import IGBlueprint.Lib.N80_3FinCfdHrm
import IGBlueprint.Lib.N79_2LocalZero
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N21_3CenterChart

/-!
# Node 80.3, the field in the collar: the difference of the two means

`diskMean`: the mean of the cut in the disk of the ray. `diff_bound`: its distance to the reference mean is at most `diffC` near the circle.
`diff_zero`: the difference vanishes at the circle, also at the two marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open N77_4Cht (openStrip Equiv')
open Edg Clk Col

local notation "per" => N77_4Cht.period

variable {I : AnnularCut} {e : PlaneRay} {A L : ℂ → ℂ} {p : PairParameters} {x : ℝ}

/-- Width of the strip over the collar with half the hole. -/
def wide : ℝ := -Real.log (hole / 2)

theorem hole_pos : 0 < hole := by unfold hole; positivity

theorem one_le_wide : 1 ≤ wide := by
  have h : hole / 2 ≤ Real.exp (-1) := by unfold hole; linarith [Real.exp_pos (-1)]
  have := (Real.log_le_iff_le_exp (half_pos hole_pos)).2 h
  unfold wide; linarith

/-- The radius of the ring in which the difference is bounded. -/
def rad : ℝ := Real.exp (-(wide - 1 / 2))

theorem half_eq : Real.exp (-wide) = hole / 2 := by
  unfold wide; rw [neg_neg, Real.exp_log (half_pos hole_pos)]

theorem rad_bounds : 0 < rad ∧ hole / 2 < rad ∧ rad < hole := by
  have h1 : rad = hole / 2 * Real.exp (1 / 2) := by
    unfold rad; rw [← half_eq, ← Real.exp_add]; congr 1; ring
  have h2 : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.2 (by norm_num)
  have h3 : Real.exp (1 / 2) < 2 := by
    have h4 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  have h0 := hole_pos
  exact ⟨Real.exp_pos _, by rw [h1]; nlinarith, by rw [h1]; nlinarith⟩

/-- The mean of the cut in the disk of the ray. -/
def diskMean (p : PairParameters) (I : AnnularCut) (e : PlaneRay) (z : ℂ) : ℝ := stripMean p I e (stripPoint I e z)

/-- The reference mean. -/
def refMean (p : PairParameters) (I : AnnularCut) (e : PlaneRay) (x : ℝ) : ℂ → ℝ :=
  (refWord p.ρ (e.w I.time) x).harmonic p.q (refC p.q p.ρ)

theorem ring_sub (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hw : Wide I e) :
    ring rad ⊆ armDisk I e '' openStrip I.modulus := fun z hz => by
  obtain ⟨w, h1, h2⟩ := gq_inv hI he hst hz.2 (hw z (rad_bounds.2.1.trans hz.1).le hz.2)
  exact ⟨w, h1, h2⟩

theorem disk_read (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hm : 1 ≤ I.modulus) (a : Arm I e A L)
    {w : ℂ} (hw : w ∈ openStrip I.modulus) : diskMean p I e (armDisk I e w) = stripMean p I e w := by
  obtain ⟨h1, h2, -⟩ := strip_spec hI he hst hw
  obtain ⟨k, hk⟩ := sep_Pl hI hw h1 h2.symm
  unfold diskMean
  rw [hk, stripMean_int hI hm a hw]

theorem disk_harm (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hm : 1 ≤ I.modulus) (a : Arm I e A L) :
    InnerProductSpace.HarmonicOnNhd (diskMean p I e) (armDisk I e '' openStrip I.modulus) :=
  (arm_cover hI he hst).harmonicOnNhd_comp (stripMean_harm hI a) fun w hw => by
    rw [show w + ((2 * π : ℝ) : ℂ) * Complex.I = w + per by rw [per_eq]]
    exact stripMean_per hI hm a hw

/-- The map `A` covers the strip over the wide collar. -/
theorem arm_covers (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hw : Wide I e) (a : Arm I e A L) :
    ∀ ζ ∈ openStrip wide, ∃ w ∈ openStrip I.modulus, A w = ζ := by
  intro ζ hζ
  have h1 : hole / 2 ≤ ‖exp (-ζ)‖ := by
    rw [norm_exp, neg_re, ← half_eq]; exact Real.exp_le_exp.2 (by linarith [hζ.2])
  have h2 : ‖exp (-ζ)‖ < 1 := by
    rw [norm_exp, neg_re, Real.exp_lt_one_iff]; linarith [hζ.1]
  obtain ⟨w, h3, h4⟩ := gq_inv hI he hst h2 (hw _ h1 h2)
  rw [armDisk, ← a.gq w h3] at h4
  obtain ⟨k, hk⟩ := exp_eq_one (z := A w - ζ) (by
    rw [show A w - ζ = -ζ - -A w by ring, exp_sub, h4]; exact div_self (exp_ne_zero _))
  have h5 : ∀ n : ℤ, A (w + n * per) = A w + n * per := fun n => by
    classical
    set g : ℂ → ℂ := fun w => if w ∈ openStrip I.modulus then A w - w else 0 with hg
    have hp : Periodic g per := fun w => by
      by_cases h : w ∈ openStrip I.modulus
      · have h' : w + per ∈ openStrip I.modulus := by simpa using strip_add 1 h
        simp only [hg, ite_eq_left h, ite_eq_left h', a.uni.equi w h]; ring
      · have h' : w + per ∉ openStrip I.modulus := fun h' => h (by simpa using strip_add (-1) h')
        simp only [hg, ite_eq_right h, ite_eq_right h']
    have h6 := hp.int_mul n w
    simp only [hg, ite_eq_left h3, ite_eq_left (strip_add n h3)] at h6
    linear_combination h6
  refine ⟨w + (-k : ℤ) * per, strip_add _ h3, ?_⟩
  rw [h5]; push_cast; linear_combination hk

/-- The bound of the difference. -/
def diffC (p : PairParameters) (M : OuterObservation) (K : ℝ) : ℝ :=
  meanC p M K + |chi p.q| * (π + 4 / (1 / 2) * wide) + AnnularCut.γ p * (mapC wide (1 / 2) * wide + 2 * π + K + 2 * π) + refB p.q p.ρ

theorem w_le (e : PlaneRay) (t : ℝ) : |e.w t| ≤ 2 * π := by
  have h : |e.w t| ≤ π := by unfold PlaneRay.w fracTurn; rw [abs_neg]; exact abs_arg_le_pi _
  linarith [Real.pi_pos]

theorem diff_bound (hp : p.good) (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hm : 1 ≤ I.modulus) (hw : Wide I e)
    (a : Arm I e A L) (hx : x ∈ Ioo 0 fullTurn) {K : ℝ} (hK : |I.driver| ≤ K) :
    ∀ z ∈ ring rad, |diskMean p I e z - refMean p I e x z| ≤ diffC p I.outer K := by
  obtain ⟨F, hU, h1, -, h3, h4⟩ := exists_inverse a.uni hm one_le_wide (arm_covers hI he hst hw a)
  intro z hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 (rad_bounds.1.trans hz.1)
  set ζ := -log z with hζ
  have hre : ζ.re = -Real.log ‖z‖ := by rw [hζ, neg_re, log_re]
  have h5 : 0 < ζ.re := by rw [hre]; linarith [Real.log_neg (norm_pos_iff.2 hz0) hz.2]
  have h6 : ζ.re ≤ wide - 1 / 2 := by
    have := Real.log_lt_log rad_bounds.1 hz.1
    rw [rad, Real.log_exp] at this
    rw [hre]; linarith
  obtain ⟨h7, h8⟩ := inverse_bounds a.uni hm one_le_wide hU h1 h3 h4 a.dif a.log a.lim (by norm_num) le_rfl h5 h6
  obtain ⟨h9, h10⟩ := h1 ζ ⟨h5, by linarith⟩
  have e1 : armDisk I e (F ζ) = z := by
    rw [armDisk, ← a.gq _ h9, h10, hζ, neg_neg, exp_log hz0]
  have e2 : diskMean p I e z = stripMean p I e (F ζ) := by rw [← e1]; exact disk_read hI he hst hm a h9
  have hg : 0 < AnnularCut.γ p := div_pos (r_pos hp) turn_pos
  have e3 : stripMean p I e (F ζ) = I.regularMean p (F ζ) + chi p.q * (π + (L (F ζ)).im) +
      AnnularCut.γ p * (ζ.im - (F ζ).im - (e.w I.time + bdry I.modulus A I.driver)) := by
    unfold stripMean
    rw [a.lift _ h9, a.turn _ h9, h10]
    simp only [add_im, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero]
    ring
  have b1 := abs_le.1 (mean_bound hp hI hK _ h9)
  have b2 : |chi p.q * (π + (L (F ζ)).im)| ≤ |chi p.q| * (π + 4 / (1 / 2) * wide) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_of_pos Real.pi_pos]; linarith
  have b3 : |AnnularCut.γ p * (ζ.im - (F ζ).im - (e.w I.time + bdry I.modulus A I.driver))| ≤
      AnnularCut.γ p * (mapC wide (1 / 2) * wide + 2 * π + K + 2 * π) := by
    rw [abs_mul, abs_of_pos hg]
    refine mul_le_mul_of_nonneg_left ?_ hg.le
    have c1 := abs_le.1 (h8 I.driver)
    have c2 := abs_le.1 hK
    have c3 := abs_le.1 (w_le e I.time)
    rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
  have b4 := abs_le.1 (ref_bound (q := p.q) (ρ := p.ρ) (w_le e I.time) hx z)
  have b2' := abs_le.1 b2
  have b3' := abs_le.1 b3
  rw [e2, e3]
  unfold refMean diffC
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2'.1, b2'.2, b3'.1, b3'.2, b4.1, b4.2]

theorem diff_harm (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hm : 1 ≤ I.modulus) (hw : Wide I e)
    (a : Arm I e A L) : InnerProductSpace.HarmonicOnNhd (fun z => diskMean p I e z - refMean p I e x z) (ring rad) := fun z hz =>
  (disk_harm hI he hst hm a z (ring_sub hI he hst hw hz)).sub (N21_3.harmonicOnNhd_harmonic _ _ _ z (ring_ball _ hz))

end IGBlueprint.Lib.N80_3Fin.Cfd
