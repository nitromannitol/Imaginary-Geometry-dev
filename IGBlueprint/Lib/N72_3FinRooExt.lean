import IGBlueprint.Lib.N72_3FinRooDefs
import IGBlueprint.Lib.N56_4FinCht
import IGBlueprint.Lib.N56_4FinCut
import IGBlueprint.Lib.N56_2FinAcc
import IGBlueprint.Lib.N45_1Fin

/-!
# Node 72.3: the domain of the past in the logarithmic plane

`Ex d τ E y`: `E` is the chart of the domain after the past up to the time `τ`, read from the closed half-plane to the logarithmic plane, one turn to a deck
translation; `y` is the later path in the half-plane. `exists_ex`: the lift of the inward path gives it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverLog radialCoverInv_spec radialCoverTip_exp radialCoverTip_im_nonneg)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N45_1Fin (drv lift Chart chart spast drives_pre exp_cl cis_eq)
open IGBlueprint.Lib.N56_4Fin (Dr)

/-- The closed half-plane. -/
def Hc : Set ℂ := {z | 0 ≤ z.im}

theorem H_sub {z : ℂ} (h : z ∈ H) : z ∈ Hc := show 0 ≤ z.im from le_of_lt h
theorem real_Hc (x : ℝ) : (x : ℂ) ∈ Hc := by show 0 ≤ (x : ℂ).im; simp
theorem closed_Hc : IsClosed Hc := isClosed_le continuous_const Complex.continuous_im
theorem add_int_im (z : ℂ) (n : ℤ) : (z + n).im = z.im := by simp

/-- **The domain of the past in the logarithmic plane, and the later path in the half-plane.** -/
structure Ex (d : InwardLift) (τ : ℝ) (E : ℂ → ℂ) (y : ℝ≥0 → ℂ) : Prop where
  cE : ContinuousOn E Hc
  hol : DifferentiableOn ℂ E H
  inj : ∀ z ∈ H, ∀ w ∈ Hc, E z = E w → z = w
  per : ∀ (z : ℂ) (n : ℤ), E (z + n) = deck n (E z)
  cy : Continuous y
  y0 : y 0 = 0
  yH : ∀ t, y t ∈ Hc
  tim : ∀ t, E (y t) = d.L (τ + t)
  out : ∀ z ∈ H, ∀ (j : ℤ), ∀ t ≤ τ, E z ≠ deck j (d.L t)
  max : ∀ G : Set ℂ, IsPreconnected G → (∀ z ∈ G, ∀ (j : ℤ), ∀ t ≤ τ, z ≠ deck j (d.L t)) → (G ∩ E '' H).Nonempty → G ⊆ E '' H
  acc : ∀ (φ : ℂ → ℂ) (ε : ℝ) (u : ℂ), 0 < ε → ContinuousOn φ (H ∩ ball 0 ε) → MapsTo φ (H ∩ ball 0 ε) (E '' H) → Tendsto φ (𝓝[H] 0) (𝓝 u) →
    ∃ v ∈ Hc, E v = u ∧ ∃ g : ℂ → ℂ, (∀ z ∈ H ∩ ball 0 ε, g z ∈ H ∧ E (g z) = φ z) ∧ Tendsto g (𝓝[H] 0) (𝓝 v)
  top : Tendsto (fun t => (y t).im) atTop atTop
  high : ∀ M, ∃ R, ∀ z ∈ Hc, (E z).re < R → M < z.im

/-- The chart. -/
def Ec (d : InwardLift) (w : ℝ → ℝ) (τ : ℝ) (z : ℂ) : ℂ := lift (d.f τ) τ (w τ + 2 * π * z)

/-- The point of the disk. -/
def An (θ : ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * (θ + 2 * π * z))

theorem an_norm (θ : ℝ) (z : ℂ) : ‖An θ z‖ = Real.exp (-(2 * π * z.im)) := by
  unfold An; rw [Complex.norm_exp]; congr 1; simp

theorem an_cont (θ : ℝ) : Continuous (An θ) := by unfold An; fun_prop

theorem an_D {θ : ℝ} {z : ℂ} : An θ z ∈ D ↔ z ∈ H := by
  show An θ z ∈ ball (0:ℂ) 1 ↔ 0 < z.im
  rw [mem_ball_zero_iff, an_norm, Real.exp_lt_one_iff]
  have := Real.two_pi_pos
  constructor <;> intro h <;> nlinarith

theorem an_cl {θ : ℝ} {z : ℂ} : An θ z ∈ closure D ↔ z ∈ Hc := by
  rw [N45_1Fin.mem_cl_D, an_norm, Real.exp_le_one_iff]
  have := Real.two_pi_pos
  show _ ↔ 0 ≤ z.im
  constructor <;> intro h <;> nlinarith

theorem an_ne (θ : ℝ) (z : ℂ) : An θ z ≠ 0 := Complex.exp_ne_zero _

/-- The points of the half-plane over one point of the disk. -/
theorem an_inj {θ : ℝ} {z z' : ℂ} (h : An θ z = An θ z') : ∃ n : ℤ, z = z' + n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have hp : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  apply mul_left_cancel₀ hp
  linear_combination hn

/-- A local inverse near a point. -/
theorem an_back {θ : ℝ} {v : ℂ} {ι : Type*} {l : Filter ι} {ζ : ι → ℂ} (h : Tendsto ζ l (𝓝 (An θ v))) :
    ∃ z : ι → ℂ, Tendsto z l (𝓝 v) ∧ ∀ᶠ i in l, An θ (z i) = ζ i := by
  have h0 := an_ne θ v
  refine ⟨fun i => v + Complex.log (ζ i / An θ v) / (2 * π * Complex.I), ?_, ?_⟩
  · have h1 : Tendsto (fun i => ζ i / An θ v) l (𝓝 1) := by simpa [h0] using h.div_const (An θ v)
    have h2 := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1
    rw [Complex.log_one] at h2
    simpa using (h2.div_const (2 * π * Complex.I)).const_add v
  · filter_upwards [h.eventually_ne h0] with i hi
    have hp : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    show Complex.exp (Complex.I * (θ + 2 * π * (v + Complex.log (ζ i / An θ v) / (2 * π * Complex.I)))) = _
    rw [show Complex.I * (θ + 2 * π * (v + Complex.log (ζ i / An θ v) / (2 * π * Complex.I))) =
      Complex.I * (θ + 2 * π * v) + Complex.log (ζ i / An θ v) by field_simp; ring, Complex.exp_add, Complex.exp_log (div_ne_zero hi h0)]
    exact mul_div_cancel₀ _ h0

theorem tip_turn (W : Angle) (k : ℤ) (hW : Continuous W) (t : ℝ≥0) (hg : diskGenerated W t) :
    radialCoverTip (fun r => W r + fullTurn * k) t = radialCoverTip W t + fullTurn * k := by
  have h1 : radialCoverInv (fun r => W r + fullTurn * k) t = radialCoverInv W t := by
    funext z; unfold radialCoverInv radialCoverLog; rw [N45_1Fin.radialInv_turn]
  show radialCoverInv _ t _ = _
  rw [h1]
  have h2 := (radialCoverInv_spec hW hg).2.2.2.2.2.2 (W t) k
  show _ = radialCoverInv W t (W t) + _
  rw [show ((fullTurn : ℝ) : ℂ) = 2 * π by unfold fullTurn; push_cast; ring, ← h2]
  congr 1; unfold fullTurn; push_cast; ring

variable {d : InwardLift} {w : ℝ → ℝ}

section chart
variable (R : Dr d w) (hb : ∀ s, Bornology.IsBounded (d.regionAt s)) (τ : ℝ)
include R hb

theorem ec_exp {z : ℂ} (hz : z ∈ Hc) : pt (Complex.exp (Ec d w τ z)) = d.f τ (pt (An (w τ) z)) := by
  have h0 : 0 ≤ (w τ + 2 * π * z : ℂ).im := by
    have : 0 ≤ z.im := hz
    have := Real.two_pi_pos
    simp; positivity
  exact (chart R.drv.1 τ).lift_exp h0 (N45_1Fin.fin_cl R.val R.drv.1 hb τ (exp_cl h0))

theorem ec_cont : ContinuousOn (Ec d w τ) Hc := by
  refine (chart R.drv.1 τ).lift_cont.comp (by fun_prop) fun z hz => ?_
  have h0 : 0 ≤ (w τ + 2 * π * z : ℂ).im := by
    have : 0 ≤ z.im := hz
    have := Real.two_pi_pos
    simp; positivity
  exact ⟨h0, N45_1Fin.fin_cl R.val R.drv.1 hb τ (exp_cl h0)⟩

omit hb in
theorem ec_diff : DifferentiableOn ℂ (Ec d w τ) H := by
  have C := chart R.drv.1 τ
  have h1 : ∀ z ∈ H, Ec d w τ z = Complex.I * (w τ + 2 * π * z) + N45_1Fin.lg (d.f τ) τ (An (w τ) z) := fun z hz => by
    show N45_1Fin.lift _ _ _ = _
    unfold N45_1Fin.lift
    rw [show Complex.exp (Complex.I * (w τ + 2 * π * z)) = An (w τ) z from rfl, C.bd_D (an_D.2 hz)]
  refine DifferentiableOn.congr ?_ h1
  refine DifferentiableOn.add (by fun_prop) (C.lg_spec.1.comp (by unfold An; fun_prop) fun z hz => an_D.2 hz)

omit R hb in
theorem ec_per (z : ℂ) (n : ℤ) : Ec d w τ (z + n) = deck n (Ec d w τ z) := by
  unfold Ec deck
  rw [show (w τ + 2 * π * (z + n) : ℂ) = (w τ + 2 * π * z) + 2 * π * n by ring, N45_1Fin.lift_deck]
  unfold fullTurn; push_cast; ring

theorem ec_inj {z z' : ℂ} (hz : z ∈ H) (hz' : z' ∈ Hc) (h : Ec d w τ z = Ec d w τ z') : z = z' := by
  have hp := Real.two_pi_pos
  have h1 : 0 < z.im := hz
  have h2 : 0 ≤ z'.im := hz'
  have := N45_1Fin.lift_inj R.val R.drv.1 hb (s := τ) (p := w τ + 2 * π * z) (q := w τ + 2 * π * z') (by simp; positivity) (by simp; positivity) h
  have h3 : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact mul_left_cancel₀ h3 (add_left_cancel this)

omit hb in
theorem ec_dom : IsComp (spast d τ)ᶜ (onSphere (win (d.regionAt τ))) := by
  unfold InwardLift.regionAt
  rw [R.phys]
  exact N45_1Fin.dom_comp R.val τ

omit R hb in
theorem mem_spast {u : ℂ} {j : ℤ} {t : ℝ} (hd : d.valid) (ht : t ≤ τ) (h : u = deck j (d.L t)) : pt (Complex.exp u) ∈ spast d τ := by
  refine Or.inr ⟨_, ⟨t, ht, rfl⟩, ?_⟩
  rw [← (hd.2.2.2.2.1 t).1, h]
  congr 1
  unfold deck fullTurn
  rw [Complex.exp_add, show (((2 * π : ℝ) : ℂ) * j * Complex.I) = j * (2 * π * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The points over the domain are in the image. -/
theorem ec_over {u : ℂ} {v : ℂ} (hv : v ∈ closure D) (h : d.f τ (pt v) = pt (Complex.exp u)) : ∃ z ∈ Hc, An (w τ) z = v ∧ Ec d w τ z = u := by
  have C := chart R.drv.1 τ
  have h0 : v ≠ 0 := by
    rintro rfl
    rw [C.norm.2.1] at h
    exact Complex.exp_ne_zero _ (OnePoint.coe_injective h).symm
  obtain ⟨z, hz⟩ : ∃ z, An (w τ) z = v := by
    refine ⟨(Complex.log v / Complex.I - w τ) / (2 * π), ?_⟩
    have h3 : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    unfold An
    rw [show Complex.I * (w τ + 2 * π * ((Complex.log v / Complex.I - w τ) / (2 * π))) = Complex.log v by field_simp; ring, Complex.exp_log h0]
  have hzc : z ∈ Hc := an_cl.1 (hz ▸ hv)
  have h1 := ec_exp R hb τ hzc
  rw [hz, h] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
  refine ⟨z + ((-n : ℤ) : ℂ), by show 0 ≤ (z + ((-n : ℤ) : ℂ)).im; rw [add_int_im]; exact hzc, ?_, ?_⟩
  · rw [← hz]
    unfold An
    rw [show Complex.I * (w τ + 2 * π * (z + ((-n : ℤ) : ℂ))) = Complex.I * (w τ + 2 * π * z) + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [ec_per, hn]; unfold deck fullTurn; push_cast; ring

end chart

end IGBlueprint.Lib.N72_3Fin.Roo
