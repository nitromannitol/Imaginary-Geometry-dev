import IGBlueprint.Lib.N72_7FinAboFre
import IGBlueprint.Lib.N72_3FinLapBnd

/-!
# Node 72.7, `AbkOld`: the domain at the time `v` in the coordinate of the cover (not random)

`EE r v`: the points of the half-plane over the domain at the time `v`; it is the image of the lifted chart (`ee_image`). `TT p r t₀`: the lifted path up to `t₀` and its copies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good lg)
open IGBlueprint.Lib.N72_3Fin.Lap (gm gm_loop Loop)
open IGBlueprint.Lib.N49_3Fin (Free)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

variable {p : ConeProfile} {r : Radial} {v : ℝ≥0} {α : ℝ}

theorem gm_eq (t : ℝ) : gm p r t = radialCoverTip r.W ((T p r : ℝ) * t).toNNReal := by
  unfold gm lg; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem gm_time (h : Good p r) (u : ℝ≥0) : gm p r ((u : ℝ) / T p r) = radialCoverTip r.W u := by
  have hT : (0 : ℝ) < T p r := h.sound.pos
  rw [gm_eq, mul_div_cancel₀ _ hT.ne', Real.toNNReal_coe]

theorem gm_exp (h : Good p r) (t : ℝ) (n : ℤ) : Complex.exp (Complex.I * (gm p r t + 2 * π * n)) = r.tip ((T p r : ℝ) * t).toNNReal := by
  rw [mul_add, Complex.exp_add, show Complex.I * (2 * π * n) = (n : ℂ) * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one, gm_eq]
  exact N64_1Fin.exp_path h.sound.gen _

/-- The points over the domain. -/
def EE (r : Radial) (v : ℝ≥0) : Set ℂ := {z | 0 < z.im ∧ Complex.exp (Complex.I * z) ∈ radialDomain r.W v}

/-- The lifted path up to `t₀` and its copies. -/
def TT (p : ConeProfile) (r : Radial) (t₀ : ℝ) : Set ℂ := {z | ∃ t ∈ Icc (0 : ℝ) t₀, ∃ n : ℤ, z = gm p r t + 2 * π * n}

theorem exp_D {z : ℂ} : Complex.exp (Complex.I * z) ∈ D ↔ 0 < z.im := by
  rw [show D = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]; simp

/-- A point over a point of the path. -/
theorem tt_of (h : Good p r) {z : ℂ} {u u₀ : ℝ≥0} (hu : u ≤ u₀) (e : r.tip u = Complex.exp (Complex.I * z)) : z ∈ TT p r (u₀ / T p r) := by
  have hT : (0 : ℝ) < T p r := h.sound.pos
  have e1 : Complex.exp (Complex.I * z) = Complex.exp (Complex.I * gm p r ((u : ℝ) / T p r)) := by
    rw [gm_time h, ← e]; exact (N64_1Fin.exp_path h.sound.gen u).symm
  obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq e1
  exact ⟨_, ⟨div_nonneg u.2 hT.le, div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 hu) hT.le⟩, n, hn⟩

theorem tt_exp (h : Good p r) {z : ℂ} {u₀ : ℝ≥0} (hz : z ∈ TT p r (u₀ / T p r)) : ∃ u ≤ u₀, r.tip u = Complex.exp (Complex.I * z) := by
  have hT : (0 : ℝ) < T p r := h.sound.pos
  obtain ⟨t, ht, n, rfl⟩ := hz
  refine ⟨((T p r : ℝ) * t).toNNReal, ?_, (gm_exp h t n).symm⟩
  rw [Real.toNNReal_le_iff_le_coe]
  have := (le_div_iff₀ hT).1 ht.2; linarith

variable (hA : AllGen r.W)
include hA

theorem ee_image : EE r v = radialCoverInv r.W v '' QuantumZipper.H := by
  obtain ⟨-, -, -, s4, -, s6, s7⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  apply Subset.antisymm
  · rintro z ⟨hz, hd⟩
    obtain ⟨w, hw, e⟩ := (hA.gen0 v).2.2.1.surjOn hd
    have hw0 : w ≠ 0 := by
      rintro rfl
      have h0 := (hA.gen0 v).2.2.2.1.1 hw
      obtain ⟨w', hw', e'⟩ := (hA.gen0 v).2.2.1.surjOn (RadGen.zero_mem_radialDomain (RadSew.contW hA.cont v))
      have h1 := (hA.gen0 v).2.2.2.1.1 hw'
      rw [e'] at h1
      have h2 : radialMap r.W v 0 = 0 := RadGen.radialMap_zero (RadSew.contW hA.cont v)
      rw [h2] at h1
      rw [h1, e'] at e
      exact Complex.exp_ne_zero _ e.symm
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, Complex.exp (Complex.I * ζ) = w := ⟨-Complex.I * Complex.log w, by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log hw0]⟩
    have hζH : 0 < ζ.im := exp_D.1 (by rw [hζ]; exact hw)
    have e1 : Complex.exp (Complex.I * z) = Complex.exp (Complex.I * radialCoverInv r.W v ζ) := by rw [s6 ζ hζH.le, hζ]; exact e.symm
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq e1
    refine ⟨ζ + 2 * π * n, ?_, by rw [s7, hn]⟩
    show 0 < (ζ + 2 * π * n).im
    simpa using hζH
  · rintro _ ⟨ζ, hζ, rfl⟩
    have hζ' : 0 < ζ.im := hζ
    exact ⟨s4 hζ, by rw [s6 ζ hζ'.le]; exact (hA.gen0 v).2.2.1.mapsTo (exp_D.2 hζ')⟩

theorem ee_open : IsOpen (EE r v) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((RadGen.isOpen_radialDomain (RadSew.contW hA.cont v)).preimage (Complex.continuous_exp.comp (continuous_const.mul continuous_id)))

theorem ee_pre : IsPreconnected (EE r v) := by
  rw [ee_image hA]
  exact (convex_halfSpace_im_gt 0).isPreconnected.image _ (radialCoverInv_spec hA.cont (hA.gen0 v)).2.1.continuousOn

theorem ee_exp_cl {z : ℂ} (hz : z ∈ closure (EE r v)) : Complex.exp (Complex.I * z) ∈ closure (radialDomain r.W v) := by
  have hc : Continuous fun z : ℂ => Complex.exp (Complex.I * z) := Complex.continuous_exp.comp (continuous_const.mul continuous_id)
  exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hw.2) (hc.continuousAt.continuousWithinAt.mem_closure_image hz)

/-- A point of the disc off the path in the closure of the domain is in the domain. -/
theorem dom_cl {w : ℂ} (hw : w ∈ D) (hn : ∀ u ≤ v, r.tip u ≠ w) (hc : w ∈ closure (radialDomain r.W v)) : w ∈ radialDomain r.W v := by
  have hcl : IsClosed (radialTip r.W '' Icc 0 v) := (isCompact_Icc.image hA.tip0).isClosed
  have hwt : w ∈ D \ radialTip r.W '' Icc 0 v := ⟨hw, by rintro ⟨u, hu, e⟩; exact hn u hu.2 e⟩
  have hop : IsOpen (connectedComponentIn (D \ radialTip r.W '' Icc 0 v) w) := (isOpen_ball.sdiff hcl).connectedComponentIn
  obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 hc _ hop (mem_connectedComponentIn hwt)
  rw [(hA.gen0 v).2.2.2.2.2] at q2 ⊢
  rw [connectedComponentIn_eq q2, ← connectedComponentIn_eq q1]
  exact mem_connectedComponentIn hwt

/-- A free point of the circle is a limit. -/
theorem ee_free (h0 : r.W 0 = 0) {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) (hf : Free r.W v y) : ∃ ξ : ℝ, radialCoverInv r.W v ξ = (y : ℂ) ∧ (y : ℂ) ∈ closure (EE r v) := by
  obtain ⟨θ, -, -, -, e⟩ := free_line hA (by rw [h0, zero_add]; exact hy) hf
  obtain ⟨s1, -, -, -, -, s6, s7⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  have e1 : Complex.exp (Complex.I * (y : ℂ)) = Complex.exp (Complex.I * radialCoverInv r.W v (θ v)) := by
    rw [N64_1Fin.exp_inv hA, e, N64_1Fin.cis_I]
  obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq e1
  have hF : radialCoverInv r.W v ((θ v + 2 * π * n : ℝ) : ℂ) = (y : ℂ) := by push_cast; rw [s7, hn]
  refine ⟨_, hF, ?_⟩
  rw [ee_image hA, ← hF]
  have hx : ((θ v + 2 * π * n : ℝ) : ℂ) ∈ closure QuantumZipper.H := by
    rw [show QuantumZipper.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]; simp
  exact ((s1 _ (by simp)).mono fun z hz => le_of_lt (show 0 < z.im from hz)).mem_closure_image hx

end IGBlueprint.Lib.N72_7Fin.Abo
