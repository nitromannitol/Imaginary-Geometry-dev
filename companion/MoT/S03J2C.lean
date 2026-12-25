import IGBlueprint.S76QuantumData
import Mathlib
import MoT.S03S1A

/-!
# 3.J3, part C: the automorphisms of `ℍ`, `𝔻` and the strip as one measurable group

`Γ = SL(2, ℝ)` with Haar measure acts on `U` through a fixed conformal map `Φ : U → ℍ`. Every conformal map of `U` onto `U` is one of
these (`onto_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical MatrixGroups

namespace MoT.S03J2

open MoT.S03S1

/-- The group of the charts. -/
abbrev Grp : Type := SL(2, ℝ)

instance : MeasurableSpace Grp := borel _
instance : BorelSpace Grp := ⟨rfl⟩
instance : SecondCountableTopology Grp := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).isEmbedding.secondCountableTopology
instance : LocallyCompactSpace Grp := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).locallyCompactSpace

/-- Haar measure on `SL(2, ℝ)`. -/
def haarG : Measure Grp := Measure.haar

instance : SigmaFinite haarG := inferInstanceAs (SigmaFinite (Measure.haar : Measure Grp))
instance : Measure.IsHaarMeasure haarG := inferInstanceAs (Measure.IsHaarMeasure (Measure.haar : Measure Grp))

/-- `z ↦ (a z + b)/(c z + d)`. -/
def mob (g : Grp) (z : ℂ) : ℂ := QuantumZipper.CA.realMobius (g 0 0) (g 0 1) (g 1 0) (g 1 1) z

theorem det_pos (g : Grp) : 0 < g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
  have := g.det_coe
  rw [Matrix.det_fin_two] at this
  rw [this]; exact one_pos

theorem mob_smul (g : Grp) (z : UpperHalfPlane) : mob g z = ((g • z : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  rfl

theorem pts_half : points hWin = QuantumZipper.H := rfl

theorem mob_onto (g : Grp) : ConfOnto (mob g) hWin hWin := by
  refine ⟨fun z hz => ?_, QuantumZipper.CA.bijOn_realMobius_H (det_pos g)⟩
  have h := QuantumZipper.CA.realMobius_denom_ne_zero (det_pos g) hz
  have h1 : DifferentiableAt ℂ (mob g) z := by
    unfold mob QuantumZipper.CA.realMobius
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) h
  exact h1.differentiableWithinAt

theorem mob_mul (g k : Grp) {z : ℂ} (hz : z ∈ points hWin) : mob (g * k) z = mob g (mob k z) := by
  let w : UpperHalfPlane := ⟨z, hz⟩
  have h1 := mob_smul (g * k) w
  rw [mul_smul, ← mob_smul g, ← mob_smul k] at h1
  exact h1

theorem mob_one {z : ℂ} : mob 1 z = z := by
  simp [mob, QuantumZipper.CA.realMobius]

/-- Every automorphism of `ℍ` is one of them. -/
theorem half_eq {f : ℂ → ℂ} (hf : ConfOnto f hWin hWin) : ∃ g : Grp, EqOn f (mob g) (points hWin) := by
  obtain ⟨a, b, c, d, h, he⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hf.1 hf.2
  set s := √(a * d - b * c) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h
  have hs2 : s * s = a * d - b * c := Real.mul_self_sqrt h.le
  refine ⟨⟨!![a / s, b / s; c / s, d / s], ?_⟩, fun z hz => ?_⟩
  · rw [Matrix.det_fin_two_of, div_mul_div_comm, div_mul_div_comm, hs2, ← sub_div, div_self h.ne']
  · rw [he hz]
    show (_ : ℂ) = (((a / s : ℝ) : ℂ) * z + ((b / s : ℝ) : ℂ)) / (((c / s : ℝ) : ℂ) * z + ((d / s : ℝ) : ℂ))
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    have h1 := QuantumZipper.CA.realMobius_denom_ne_zero h hz
    have e1 : ((a / s : ℝ) : ℂ) * z + ((b / s : ℝ) : ℂ) = (a * z + b) / s := by push_cast; field_simp
    have e2 : ((c / s : ℝ) : ℂ) * z + ((d / s : ℝ) : ℂ) = (c * z + d) / s := by push_cast; field_simp
    rw [e1, e2, div_div_div_cancel_right₀ hsc]
    rfl

/-! ## The three domains -/

theorem strip_exp : ConfOnto Complex.exp quantumStrip hWin := by
  have hS : points quantumStrip = {z : ℂ | 0 < z.im ∧ z.im < π} := by
    show interior stripArea = _
    exact ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)).interior_eq
  refine ⟨Complex.differentiable_exp.differentiableOn, ?_⟩
  rw [hS]
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun w hw => ?_⟩
  · show 0 < (Complex.exp z).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  · rw [← Complex.log_exp (by linarith [hz.1, Real.pi_pos]) hz.2.le, e,
      Complex.log_exp (by linarith [hw.1, Real.pi_pos]) hw.2.le]
  · have hw' : 0 < w.im := hw
    have h0 : w ≠ 0 := fun h => by rw [h] at hw'; simp at hw'
    refine ⟨Complex.log w, ⟨?_, ?_⟩, Complex.exp_log h0⟩
    · rw [Complex.log_im]
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw'.le) fun h => ?_
      exact hw'.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    · rw [Complex.log_im]
      refine lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_
      exact hw'.ne' (Complex.arg_eq_pi_iff.1 h).2

theorem disk_cay : ConfOnto QuantumZipper.CA.cayleyInv dWin hWin := by
  have hD : points dWin = Metric.ball (0 : ℂ) 1 := IGBlueprint.Lib.N21_1Pair.points_diskWin
  unfold ConfOnto
  rw [hD]
  have hne : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → w ≠ 1 := fun {w} hw h => by
    rw [h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw
  refine ⟨fun w hw => (QuantumZipper.CA.differentiableAt_cayleyInv (hne hw)).differentiableWithinAt, ?_⟩
  have hinv : InvOn QuantumZipper.CA.cayley QuantumZipper.CA.cayleyInv (Metric.ball (0 : ℂ) 1) QuantumZipper.H :=
    ⟨fun w hw => QuantumZipper.CA.cayley_cayleyInv (hne hw),
      fun z hz => QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz))⟩
  exact hinv.bijOn (fun w hw => QuantumZipper.CA.cayleyInv_mem_H hw) fun z hz => QuantumZipper.CA.cayley_mem_ball hz

/-- A conformal map onto `ℍ`. -/
theorem exists_chart (U : Window) (hU : U = hWin ∨ U = dWin ∨ U = quantumStrip) : ∃ Φ : ℂ → ℂ, ConfOnto Φ U hWin := by
  rcases hU with rfl | rfl | rfl
  · exact ⟨id, differentiableOn_id, bijOn_id _⟩
  · exact ⟨_, disk_cay⟩
  · exact ⟨_, strip_exp⟩

/-! ## The action -/

/-- The inverse of the chart. -/
def back (Φ : ℂ → ℂ) (U : Window) : ℂ → ℂ := Function.invFunOn Φ (points U)

/-- `ψ_g = Φ⁻¹ ∘ m_g ∘ Φ`. -/
def act (Φ : ℂ → ℂ) (U : Window) (g : Grp) : ℂ → ℂ := back Φ U ∘ mob g ∘ Φ

variable {U : Window} {Φ : ℂ → ℂ}

theorem act_onto (hΦ : ConfOnto Φ U hWin) (g : Grp) : ConfOnto (act Φ U g) U U :=
  confOnto_comp (confOnto_inv hΦ) (confOnto_comp (mob_onto g) hΦ)

theorem act_mul (hΦ : ConfOnto Φ U hWin) (g k : Grp) : EqOn (act Φ U (g * k)) (act Φ U g ∘ act Φ U k) (points U) := by
  intro z hz
  have h1 := hΦ.2.mapsTo hz
  show back Φ U (mob (g * k) (Φ z)) = back Φ U (mob g (Φ (back Φ U (mob k (Φ z)))))
  rw [mob_mul g k h1, show Φ (back Φ U (mob k (Φ z))) = mob k (Φ z) from
    hΦ.2.surjOn.rightInvOn_invFunOn ((mob_onto k).2.mapsTo h1)]

theorem act_one (hΦ : ConfOnto Φ U hWin) : EqOn (act Φ U 1) id (points U) := by
  intro z hz
  show back Φ U (mob 1 (Φ z)) = z
  rw [mob_one]
  exact hΦ.2.injOn.leftInvOn_invFunOn hz

/-- Every conformal map of `U` onto `U` is one of the `ψ_g`. -/
theorem onto_eq (hΦ : ConfOnto Φ U hWin) {f : ℂ → ℂ} (hf : ConfOnto f U U) : ∃ g : Grp, EqOn f (act Φ U g) (points U) := by
  obtain ⟨g, hg⟩ := half_eq (confOnto_comp hΦ (confOnto_comp hf (confOnto_inv hΦ)))
  refine ⟨g, fun z hz => ?_⟩
  have h1 : Φ (f (Function.invFunOn Φ (points U) (Φ z))) = mob g (Φ z) := hg (hΦ.2.mapsTo hz)
  rw [hΦ.2.injOn.leftInvOn_invFunOn hz] at h1
  show f z = back Φ U (mob g (Φ z))
  rw [← h1]
  exact (hΦ.2.injOn.leftInvOn_invFunOn (hf.2.mapsTo hz)).symm

/-- `(g, z) ↦ ψ_g(z)`, set to be zero off `U`, is measurable. -/
theorem measurable_act (hΦ : ConfOnto Φ U hWin) :
    Measurable fun q : Grp × ℂ => (points U).indicator (act Φ U q.1) q.2 := by
  have hS : MeasurableSet {q : Grp × ℂ | q.2 ∈ points U} := measurable_snd U.isOpen.measurableSet
  have hc : ContinuousOn (fun q : Grp × ℂ => act Φ U q.1 q.2) {q | q.2 ∈ points U} := by
    have h1 : ContinuousOn (fun q : Grp × ℂ => Φ q.2) {q | q.2 ∈ points U} :=
      hΦ.1.continuousOn.comp continuousOn_snd fun q hq => hq
    have hco : ∀ i j : Fin 2, Continuous fun q : Grp × ℂ => ((q.1 i j : ℝ) : ℂ) := fun i j =>
      Complex.continuous_ofReal.comp
        (Continuous.matrix_elem (A := fun q : Grp × ℂ => (q.1 : Matrix (Fin 2) (Fin 2) ℝ)) (continuous_subtype_val.comp continuous_fst) i j)
    have h2 : ContinuousOn (fun q : Grp × ℂ => mob q.1 (Φ q.2)) {q | q.2 ∈ points U} := by
      unfold mob QuantumZipper.CA.realMobius
      refine ContinuousOn.div (((hco 0 0).continuousOn.mul h1).add (hco 0 1).continuousOn)
        (((hco 1 0).continuousOn.mul h1).add (hco 1 1).continuousOn) fun q hq =>
        QuantumZipper.CA.realMobius_denom_ne_zero (det_pos q.1) (hΦ.2.mapsTo hq)
    exact (confOnto_inv hΦ).1.continuousOn.comp h2 fun q hq => (mob_onto q.1).2.mapsTo (hΦ.2.mapsTo hq)
  have h3 := hc.measurable_piecewise (g := fun _ : Grp × ℂ => (0 : ℂ)) continuousOn_const hS
  convert h3 using 1
  funext q
  by_cases h : q.2 ∈ points U
  · rw [indicator_of_mem h, piecewise_eq_of_mem _ _ _ (show q ∈ {q : Grp × ℂ | q.2 ∈ points U} from h)]
  · rw [indicator_of_notMem h, piecewise_eq_of_notMem _ _ _ (show q ∉ {q : Grp × ℂ | q.2 ∈ points U} from h)]

end MoT.S03J2
