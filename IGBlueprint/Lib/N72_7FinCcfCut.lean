import IGBlueprint.Lib.N72_7FinCcfFld
import IGBlueprint.Lib.N72_7FinAbtZer
import IGBlueprint.Lib.N72_7FinAbfLaw

/-!
# Node 72.7, `CcpField`: the mark at the corner

`tm v ζ`: the argument of `1 - ζ cis (-v)`. `off`: a word with its marks over `A` moved to the tip. `off_harm`: the harmonic function changes by a multiple of `tm A - tm w` and a
constant. `corner_arg`: near the corner `tm A` in the chart is `arg z - π / 2`, up to a small number.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (argDiv)
open IGBlueprint.Lib.N72_6Fin (up_sub)
open IGBlueprint.Lib.N72_7Fin.Abf
open IGBlueprint.Lib.N72_7Fin.Abt (rt me me_mu)

/-- The argument at a mark. -/
def tm (v : ℝ) (ζ : ℂ) : ℝ := (1 - ζ * cis (-v)).arg

theorem cis_opp {v v' : ℝ} (h : cis v = cis v') : cis (-v) = cis (-v') := by
  have e : ∀ v : ℝ, cis (-v) = (cis v)⁻¹ := fun v => by unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [e, e, h]

theorem tm_congr {v v' : ℝ} (h : cis v = cis v') : tm v = tm v' := funext fun ζ => by unfold tm; rw [cis_opp h]

/-! ### The word without the marks at the corner -/

variable {c : CircleWord} {q C A ρ : ℝ}

/-- The marks over `A` are moved to the tip. -/
def mv (w A : ℝ) (d : ℝ × ℝ × ℤ) : ℝ × ℝ × ℤ := if cis d.1 = cis A then (w, d.2.1, 0) else d

def off (c : CircleWord) (A : ℝ) : CircleWord := ⟨c.w, c.data.map (mv c.w A)⟩

theorem mv_weight (w A : ℝ) (d : ℝ × ℝ × ℤ) : (mv w A d).2.1 = d.2.1 := by unfold mv; split_ifs <;> rfl

theorem total_list (c : CircleWord) : c.total = (c.data.map fun d => d.2.1).sum := Fin.sum_univ_fun_getElem c.data fun d => d.2.1

theorem off_total : (off c A).total = c.total := by
  rw [total_list, total_list]
  unfold off
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun d _ => mv_weight _ _ _

theorem off_strength : (off c A).strength q = c.strength q := by unfold CircleWord.strength; rw [off_total]

theorem off_free (h : ∀ θ ∈ Ioo (A - ρ) (A + ρ), cis θ ≠ cis c.w ∧ ∀ i, cis (c.v i) = cis A ∨ cis θ ≠ cis (c.v i)) : Free (off c A) A ρ := fun θ hθ => by
  refine ⟨(h θ hθ).1, fun i => ?_⟩
  have hm : (off c A).data.get i ∈ c.data.map (mv c.w A) := List.get_mem _ _
  obtain ⟨d, hd, e⟩ := List.mem_map.1 hm
  show cis θ ≠ cis ((off c A).data.get i).1
  rw [← e]
  unfold mv
  split_ifs with h1
  · exact (h θ hθ).1
  · obtain ⟨j, hj⟩ := List.get_of_mem hd
    rcases (h θ hθ).2 j with h2 | h2
    · exact absurd (by rw [← hj]; exact h2) h1
    · rw [← hj]; exact h2

/-- The harmonic function with sums over the list. -/
theorem harm_list (c : CircleWord) (q C : ℝ) (ζ : ℂ) : c.harmonic q C ζ =
    C - (c.w + (c.data.map fun d => d.2.1 * d.1).sum / 2) / Real.sqrt q - 2 / Real.sqrt q * tm c.w ζ - (c.data.map fun d => d.2.1 / Real.sqrt q * tm d.1 ζ).sum := by
  have h1 : ∑ i, c.ρ i * c.v i = (c.data.map fun d => d.2.1 * d.1).sum := Fin.sum_univ_fun_getElem c.data fun d => d.2.1 * d.1
  have h2 : ∑ i, c.ρ i / Real.sqrt q * (1 - ζ * cis (-c.v i)).arg = (c.data.map fun d => d.2.1 / Real.sqrt q * tm d.1 ζ).sum :=
    Fin.sum_univ_fun_getElem c.data fun d => d.2.1 / Real.sqrt q * tm d.1 ζ
  unfold CircleWord.harmonic
  rw [h1, h2]; rfl

/-- **The part of the marks at the corner.** -/
theorem off_harm (c : CircleWord) (q C A : ℝ) : ∃ C' κ : ℝ, ∀ ζ, c.harmonic q C ζ = (off c A).harmonic q C' ζ + κ * (tm A ζ - tm c.w ζ) := by
  refine ⟨C - (c.w + (c.data.map fun d => d.2.1 * d.1).sum / 2) / Real.sqrt q + (c.w + ((off c A).data.map fun d => d.2.1 * d.1).sum / 2) / Real.sqrt q,
    -(c.data.map fun d => if cis d.1 = cis A then d.2.1 / Real.sqrt q else 0).sum, fun ζ => ?_⟩
  rw [harm_list, harm_list]
  have h1 : (c.data.map fun d => d.2.1 / Real.sqrt q * tm d.1 ζ).sum = ((off c A).data.map fun d => d.2.1 / Real.sqrt q * tm d.1 ζ).sum +
      (c.data.map fun d => if cis d.1 = cis A then d.2.1 / Real.sqrt q else 0).sum * (tm A ζ - tm c.w ζ) := by
    unfold off
    rw [List.map_map, ← List.sum_map_mul_right, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    simp only [Function.comp, mv]
    split_ifs with h
    · rw [tm_congr h]; ring
    · ring
  rw [h1]
  show _ = _ - 2 / Real.sqrt q * tm c.w ζ - _ + _
  have : (off c A).w = c.w := rfl
  rw [this]; ring

/-! ### The argument at the corner -/

theorem me_zero : HasDerivAt me 1 0 := by
  have h0 : ‖(0 : ℂ)‖ < 1 / 2 := by simp
  have hr : rt 0 = 1 := by unfold rt; simp
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - 4 * z ^ 2) 0 := by fun_prop
  have h2 : DifferentiableAt ℂ rt 0 := ((h1.clog (Abt.me_slit h0)).div_const 2).cexp
  have h3 : DifferentiableAt ℂ (fun z => 2 / (1 + rt z)) 0 := (differentiableAt_const _).div ((differentiableAt_const _).add h2) (Abt.den_ne h0)
  have h4 := (hasDerivAt_id (0 : ℂ)).mul h3.hasDerivAt
  have e : me = (id : ℂ → ℂ) * fun z => 2 / (1 + rt z) := funext fun z => by simp only [Pi.mul_apply, id]; unfold me; ring
  rw [e]
  refine h4.congr_deriv ?_
  simp only [id, hr]; norm_num

/-- **The argument at the corner.** -/
theorem corner_arg (hρ : 0 < ρ) : Tendsto (fun z => tm A (phc A ρ z) - z.arg) (𝓝[H] 0) (𝓝 (-(π / 2))) := by
  have hpi := Real.pi_gt_three
  set g : ℂ → ℂ := fun z => 1 - Complex.exp (Complex.I * (ρ * me (mo z))) with hg
  have m0 : mo 0 = 0 := by unfold mo; simp
  have d1 : HasDerivAt mo (1 / 16) 0 := (mo_deriv (z := 0) (by norm_num)).congr_deriv (by push_cast; norm_num)
  have d2 : HasDerivAt (fun z => me (mo z)) (1 * (1 / 16)) 0 := by
    have h : HasDerivAt me 1 (mo 0) := by rw [m0]; exact me_zero
    exact HasDerivAt.comp (0 : ℂ) h d1
  have me0 : me 0 = 0 := by unfold me; simp
  have d3 : HasDerivAt g (-(((ρ / 16 : ℝ) : ℂ) * Complex.I)) 0 := by
    refine ((((d2.const_mul (ρ : ℂ)).const_mul Complex.I).cexp).const_sub 1).congr_deriv ?_
    rw [m0, me0]; push_cast; simp <;> ring
  have g0 : g 0 = 0 := by simp only [hg]; rw [m0, me0]; simp
  have d4 : Tendsto (fun z => g z / z) (𝓝[≠] 0) (𝓝 (-(((ρ / 16 : ℝ) : ℂ) * Complex.I))) := by
    refine (hasDerivAt_iff_tendsto_slope.1 d3).congr fun z => ?_
    rw [slope_def_field, g0, sub_zero, sub_zero]
  have hs : -(((ρ / 16 : ℝ) : ℂ) * Complex.I) = ((ρ / 16 : ℝ) : ℂ) * -Complex.I := by ring
  have hc : (-(((ρ / 16 : ℝ) : ℂ) * Complex.I)).arg = -(π / 2) := by
    rw [hs, Complex.arg_real_mul _ (by positivity), Complex.arg_neg_I]
  have d5 : Tendsto (fun z => (g z / z).arg) (𝓝[H] 0) (𝓝 (-(π / 2))) := by
    have h1 : ContinuousAt Complex.arg (-(((ρ / 16 : ℝ) : ℂ) * Complex.I)) := Complex.continuousAt_arg (Or.inr (by
      rw [Complex.neg_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact neg_ne_zero.2 (by positivity)))
    have h2 := h1.tendsto.comp d4
    rw [hc] at h2
    exact h2.mono_left (nhdsWithin_mono _ fun z hz e => by
      rw [mem_singleton_iff.1 e] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz))
  refine d5.congr' ?_
  filter_upwards [self_mem_nhdsWithin, d5.eventually (Ioo_mem_nhds (show -(π / 2) - 1 < -(π / 2) by linarith) (show -(π / 2) < -(π / 2) + 1 by linarith)),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz h1 h2
  have hz0 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  have hm : ‖mo z‖ < 1 / 2 := (mo_small (mem_ball_zero_iff.1 h2) (by norm_num)).trans (by norm_num)
  have e1 : 1 - phc A ρ z * cis (-A) = g z := by
    simp only [hg]
    unfold phc ph cis
    rw [← Complex.exp_add, me_mu (mo_up (up_sub hz)) hm]
    congr 2; push_cast; ring
  have hD : ‖phc A ρ z * cis (-A)‖ < 1 := by
    rw [norm_mul, cis_unit, mul_one]; exact mem_ball_zero_iff.1 (phc_D hρ hz)
  have hre : 0 < (g z).re := by
    rw [← e1, Complex.sub_re, Complex.one_re]; linarith [(Complex.re_le_norm (phc A ρ z * cis (-A)))]
  have hgz : g z ≠ 0 := fun e => by rw [e] at hre; exact lt_irrefl _ hre
  have h3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have h4 := arg_open hz
  have h5 := N27_1Fin.argOf_div' (N27_3Fin.argOf_arg hgz) (N27_3Fin.argOf_arg hz0)
  have h6 := N62_8Fin.argOf_pi (N27_3Fin.argOf_arg h5.1) h5 (by
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2])
  unfold tm
  rw [e1]; exact h6

end IGBlueprint.Lib.N72_7Fin.Ccf
