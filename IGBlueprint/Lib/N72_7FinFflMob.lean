import IGBlueprint.Lib.N72_7FinFtuDefs
import IGBlueprint.Lib.N13_1FinSem
import IGBlueprint.Lib.N33_1FinBase

/-!
# Node 72.7, `FlowStep`: the change of coordinate

`Mc e κ z = e (κ z) / (e + κ z)` is the coordinate form of `mv e κ`; `mr` is its restriction to the line. Values, order on the line, continuity, and
`mv e κ` maps the half-plane one to one onto itself.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (mem_half)
open IGBlueprint.Lib.N13_1Fin (Sem)
open QuantumZipper (H)

variable {e κ : ℝ}

/-- The map in coordinates. -/
def Mc (e κ : ℝ) (z : ℂ) : ℂ := e * (κ * z) / (e + κ * z)

theorem dil_pt (z : ℂ) : dilation κ (pt z) = pt (κ * z) := rfl

theorem mv_pole : mv e κ pole = realPt e := rfl

theorem mv_pt {z : ℂ} (h : (e : ℂ) + κ * z ≠ 0) : mv e κ (pt z) = pt (Mc e κ z) := by
  show (if (κ : ℂ) * z = -(e : ℂ) then pole else pt (e * (κ * z) / (e + κ * z))) = _
  exact ite_eq_right fun h' => h (by rw [h']; ring)

theorem mv_bad {z : ℂ} (h : (e : ℂ) + κ * z = 0) : mv e κ (pt z) = pole := by
  show (if (κ : ℂ) * z = -(e : ℂ) then pole else pt (e * (κ * z) / (e + κ * z))) = _
  exact ite_eq_left (by linear_combination h)

theorem mv_zero (he : e ≠ 0) : mv e κ (pt 0) = pt 0 := by
  rw [mv_pt (by simpa using he)]
  unfold Mc; simp

theorem mr_coe (x : ℝ) : ((mr e κ x : ℝ) : ℂ) = Mc e κ x := by unfold mr Mc; push_cast; rfl

theorem mv_real {x : ℝ} (h : e + κ * x ≠ 0) : mv e κ (realPt x) = realPt (mr e κ x) := by
  have h1 := mv_pt (e := e) (κ := κ) (z := (x : ℂ)) (by exact_mod_cast h)
  rw [← mr_coe] at h1; exact h1

theorem mv_real_bad {x : ℝ} (h : e + κ * x = 0) : mv e κ (realPt x) = pole := mv_bad (by exact_mod_cast h)

theorem ne_H (hκ : 0 < κ) {z : ℂ} (hz : z ∈ H) : (e : ℂ) + κ * z ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : 0 < z.im := hz
  simp at h1
  rcases h1 with h1 | h1 <;> linarith

theorem mv_H (hκ : 0 < κ) {z : ℂ} (hz : z ∈ H) : mv e κ (pt z) = pt (Mc e κ z) := mv_pt (ne_H hκ hz)

theorem loc_mv (hκ : 0 < κ) {z : ℂ} (hz : z ∈ H) : localCoord (mv e κ) z = Mc e κ z := by
  show value (mv e κ (pt z)) = _
  rw [mv_H hκ hz]; rfl

theorem loc_tm (hκ : 0 < κ) {z : ℂ} (hz : z ∈ H) : localCoord (targetMap e) (κ * z) = Mc e κ z := loc_mv hκ hz

theorem Mc_im {z : ℂ} : (Mc e κ z).im = e ^ 2 * κ * z.im / Complex.normSq (e + κ * z) := by
  unfold Mc
  rw [Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem Mc_H (he : e ≠ 0) (hκ : 0 < κ) {z : ℂ} (hz : z ∈ H) : Mc e κ z ∈ H := by
  show 0 < (Mc e κ z).im
  have h2 : 0 < z.im := hz
  rw [Mc_im]
  exact div_pos (by positivity) (Complex.normSq_pos.2 (ne_H hκ hz))

/-- The inverse. -/
theorem Mc_inv (he : e ≠ 0) (hκ : 0 < κ) {z : ℂ} (hz : z ∈ H) : Mc e κ (e * z / (κ * (e - z))) = z ∧ e * z / (κ * (e - z)) ∈ H := by
  have h2 : 0 < z.im := hz
  have hc : (e : ℂ) ≠ 0 := by exact_mod_cast he
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have h1 : (e : ℂ) - z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; linarith
  refine ⟨?_, ?_⟩
  · unfold Mc
    have h3 : (e : ℂ) + κ * (e * z / (κ * (e - z))) = e ^ 2 / (e - z) := by field_simp; ring
    rw [h3]; field_simp
  · show 0 < (e * z / (κ * (e - z))).im
    rw [show (e : ℂ) * z / (κ * (e - z)) = ((κ⁻¹ : ℝ) : ℂ) * (e * z / (e - z)) by push_cast; field_simp, Complex.im_ofReal_mul]
    refine mul_pos (inv_pos.2 hκ) ?_
    rw [Complex.div_im]
    have h4 : (e * z).im * (e - z).re / Complex.normSq (e - z) - (e * z).re * (e - z).im / Complex.normSq (e - z) = e ^ 2 * z.im / Complex.normSq (e - z) := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h4]
    exact div_pos (by positivity) (Complex.normSq_pos.2 h1)

theorem Mc_inj (he : e ≠ 0) (hκ : 0 < κ) {z w : ℂ} (hz : (e : ℂ) + κ * z ≠ 0) (hw : (e : ℂ) + κ * w ≠ 0) (h : Mc e κ z = Mc e κ w) : z = w := by
  have hc : (e : ℂ) ≠ 0 := by exact_mod_cast he
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  unfold Mc at h
  rw [div_eq_div_iff hz hw] at h
  have h1 : (e : ℂ) * e * κ * (z - w) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (by simp [hc, hk]))

theorem Mc_deriv {z : ℂ} (hz : (e : ℂ) + κ * z ≠ 0) : HasDerivAt (Mc e κ) (e ^ 2 * κ / (e + κ * z) ^ 2) z := by
  have h1 : HasDerivAt (fun z : ℂ => (e : ℂ) * (κ * z)) (e * (κ * 1)) z := ((hasDerivAt_id z).const_mul _).const_mul _
  have h2 : HasDerivAt (fun z : ℂ => (e : ℂ) + κ * z) (κ * 1) z := ((hasDerivAt_id z).const_mul _).const_add _
  refine (h1.div h2 hz).congr_deriv ?_
  congr 1; ring

theorem Mc_diff (hκ : 0 < κ) : DifferentiableOn ℂ (Mc e κ) H := fun z hz =>
  (Mc_deriv (ne_H hκ hz)).differentiableAt.differentiableWithinAt

theorem cont_mv (he : e ≠ 0) (hκ : 0 < κ) : Continuous (mv e κ) := by
  unfold mv
  refine (N33_1Fin.continuous_targetMap he).comp ?_
  rw [N17_2Chart.dilation_eq]
  exact N17_2Chart.continuous_aff hκ 0

theorem mv_inj (he : e ≠ 0) (hκ : 0 < κ) : Function.Injective (mv e κ) := by
  intro x y h
  have h1 : ∀ x, targetMap (-e) (targetMap e x) = x := fun x => by simpa using N33_1Fin.targetMap_inv (neg_ne_zero.2 he) x
  have h2 : dilation κ x = dilation κ y := (h1 _).symm.trans ((congrArg (targetMap (-e)) h).trans (h1 _))
  have h3 : ∀ x, dilation κ⁻¹ (dilation κ x) = x := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((κ⁻¹ : ℝ) : ℂ) * (κ * z)) = pt z
      congr 1; push_cast
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hκ.ne'), one_mul]
  exact (h3 x).symm.trans ((congrArg (dilation κ⁻¹) h2).trans (h3 y))

theorem mv_sem (he : e ≠ 0) (hκ : 0 < κ) : Sem (mv e κ) where
  cont := (cont_mv he hκ).continuousOn
  injh := (mv_inj he hκ).injOn
  up := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mv_H hκ hz]; exact ⟨_, Mc_H he hκ hz, rfl⟩
  diff := (Mc_diff hκ).congr fun z hz => loc_mv hκ hz

theorem mv_half (he : e ≠ 0) (hκ : 0 < κ) : mv e κ '' half = half := by
  refine Subset.antisymm (mv_sem he hκ).up.image_subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := Mc_inv he hκ hz
  exact ⟨pt _, ⟨_, h2, rfl⟩, by rw [mv_H hκ h2, h1]⟩

theorem mv_mv (g : ℝ) : mv e κ ∘ N17_2Chart.aff g 0 = mv e (κ * g) := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show targetMap e (pt (κ * (g * z + (0 : ℝ)))) = targetMap e (pt (((κ * g : ℝ) : ℂ) * z))
    congr 2; push_cast; ring

/-! ### The line -/

theorem mr_lt (he : 0 < e) {x : ℝ} (h : 0 < e + κ * x) : mr e κ x < e := by
  unfold mr; rw [div_lt_iff₀ h]; nlinarith

theorem mr_gt (he : 0 < e) {x : ℝ} (h : e + κ * x < 0) : e < mr e κ x := by
  unfold mr; rw [lt_div_iff_of_neg h]; nlinarith

theorem mr_sub {x y : ℝ} (hx : e + κ * x ≠ 0) (hy : e + κ * y ≠ 0) :
    mr e κ y - mr e κ x = e ^ 2 * κ * (y - x) / ((e + κ * y) * (e + κ * x)) := by
  unfold mr; field_simp; ring

theorem mr_mono (he : 0 < e) (hκ : 0 < κ) {x y : ℝ} (h : 0 < (e + κ * y) * (e + κ * x)) : mr e κ x < mr e κ y ↔ x < y := by
  have hx : e + κ * x ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h
  have hy : e + κ * y ≠ 0 := fun h' => by rw [h', zero_mul] at h; exact lt_irrefl _ h
  rw [← sub_pos, mr_sub hx hy, ← sub_pos (b := x)]
  constructor
  · intro h1
    have h2 := (div_pos_iff_of_pos_right h).1 h1
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h2
  · intro h1; positivity

theorem mr_sign (he : 0 < e) (hκ : 0 < κ) {x : ℝ} (h : 0 < e + κ * x) (s : Side) : 0 < s.sign * mr e κ x ↔ 0 < s.sign * x := by
  have h1 : s.sign * mr e κ x = (e * κ / (e + κ * x)) * (s.sign * x) := by unfold mr; ring
  rw [h1]; exact mul_pos_iff_of_pos_left (by positivity)

theorem mr_inv (he : 0 < e) (hκ : 0 < κ) {y : ℝ} (hy : y ≠ e) : mr e κ (e * y / (κ * (e - y))) = y ∧ e + κ * (e * y / (κ * (e - y))) = e ^ 2 / (e - y) := by
  have h1 : e - y ≠ 0 := sub_ne_zero.2 hy.symm
  have h2 : e + κ * (e * y / (κ * (e - y))) = e ^ 2 / (e - y) := by field_simp; ring
  refine ⟨?_, h2⟩
  unfold mr; rw [h2]; field_simp

theorem mr_inj (he : 0 < e) (hκ : 0 < κ) {x y : ℝ} (hx : e + κ * x ≠ 0) (hy : e + κ * y ≠ 0) (h : mr e κ x = mr e κ y) : x = y := by
  have h1 := mr_sub hx hy
  rw [h, sub_self, eq_comm, div_eq_zero_iff] at h1
  have h2 : e ^ 2 * κ ≠ 0 := by positivity
  rcases h1 with h1 | h1
  · exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)).symm
  · exact absurd h1 (mul_ne_zero hy hx)

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl
