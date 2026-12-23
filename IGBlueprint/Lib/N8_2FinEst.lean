import IGBlueprint.Lib.N8_2FinEsa
import IGBlueprint.Lib.N8_2FinInf
import IGBlueprint.Lib.N8_2FinRay

/-!
# Node 8.2: the last piece with a mark that disappears into the root

`est_axis`: let the marks of the words `cw k β (e j) 0 (y j, d)` converge with `e j → 0+`. Then the
value of the pass from the limit word is at most the lower limit of the values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.N6_1
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Facts pushed)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k β : ℝ} {m : ℕ}

/-- The values after the next piece are measurable. -/
def Ame (k : ℝ) (s : Side) (Φ : Curve → ℝ≥0∞) (n : ℕ) (x : St) : Prop :=
  AEMeasurable (fun c => outS Φ (val k s Φ n) x (rdr k x.2.1 c)) (chordal k x.2.1)

theorem val_ready {s : Side} {Φ : Curve → ℝ≥0∞} {n : ℕ} {x : St} (hr : x.2.1.ready) :
    val k s Φ (n + 1) x = ∫⁻ c, outS Φ (val k s Φ n) x (rdr k x.2.1 c) ∂chordal k x.2.1 := by
  show (if x.2.1.ready then _ else _) = _
  rw [ite_eq_left hr]

/-- The functional of the driver. -/
def Hf (G : ℝ × ℝ × (Fin m → ℝ) → ℝ) (e : ℝ) (y : Fin m → ℝ) (t : ℝ≥0) (x : Pth) : ℝ :=
  G (pstn e y t (rx x))

theorem Hf_congr {G : ℝ × ℝ × (Fin m → ℝ) → ℝ} {L C : ℝ} (hL : 0 ≤ L)
    (hG : ∀ a b, |G a - G b| ≤ L * dist a b) (hC : ∀ a, |G a| ≤ C) {e : ℝ} {y : Fin m → ℝ} {t : ℝ≥0}
    {x x' : Pth} (hx : Continuous x) (hx' : Continuous x') (h : ∀ u ≤ t, x u = x' u) :
    Hf G e y t x = Hf G e y t x' := by
  have h1 := (lipF_pos hL hG hC e y t).lip x x' hx hx'
  have h2 : dS t x x' ≤ 0 := dS_le fun u hu => by rw [h u hu, sub_self, m1_zero]
  have h3 : |Hf G e y t x - Hf G e y t x'| ≤ 0 :=
    h1.trans (mul_nonpos_of_nonneg_of_nonpos (lipF_pos hL hG hC e y t).nn h2)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)

/-- **Lower semicontinuity of the means of the regularized values.** -/
theorem mean_low (hk : ordinary k) (h81 : StageJoin k) (hβ : -2 < β) {G : ℝ × ℝ × (Fin m → ℝ) → ℝ}
    {L C : ℝ} (hL : 0 ≤ L) (hG0 : ∀ a, 0 ≤ G a) (hG : ∀ a b, |G a - G b| ≤ L * dist a b)
    (hC : ∀ a, G a ≤ C) {e : ℕ → ℝ} (he0 : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    {y : Fin m → ℝ} {ys : ℕ → Fin m → ℝ} (hy : Tendsto ys atTop (𝓝 y)) (t : ℝ≥0) :
    Tendsto (fun j => ∫⁻ a, ENNReal.ofReal (Hf G (e j) (ys j) t a.W) ∂stageLaw k (U (avoid k) β (e j, 0)))
      atTop (𝓝 (∫⁻ a, ENNReal.ofReal (Hf G 0 y t a.W) ∂stageLaw k (U (avoid k) β (0, 0)))) := by
  have hC' : ∀ a, |G a| ≤ C := fun a => by rw [abs_of_nonneg (hG0 a)]; exact hC a
  have hF := lipF_pos hL hG hC' 0 y t
  have hα := avoid_gt hk
  have h1 := phi_axis_tendsto hk h81 hα hβ hF he0 he
  have hp : ∀ e', 0 ≤ e' → IsProbabilityMeasure (stageLaw k (U (avoid k) β (e', 0))) := fun e' he' =>
    isProb_stage hk.1 (legal_U hα hβ he' le_rfl).1
  have hm : ∀ e' y', Measurable fun a : Stage => Hf G e' y' t a.W := fun e' y' =>
    (lipF_pos hL hG hC' e' y' t).meas.comp measurable_drvOf
  have hi : ∀ e' y' e'', 0 ≤ e'' → Integrable (fun a : Stage => Hf G e' y' t a.W)
      (stageLaw k (U (avoid k) β (e'', 0))) := fun e' y' e'' h => by
    haveI := hp e'' h
    exact Integrable.of_bound (hm e' y').aestronglyMeasurable C (ae_of_all _ fun a => hC' _)
  have e1 : ∀ e' y' e'', 0 ≤ e'' → ∫⁻ a, ENNReal.ofReal (Hf G e' y' t a.W)
      ∂stageLaw k (U (avoid k) β (e'', 0)) = ENNReal.ofReal (∫ a, Hf G e' y' t a.W
        ∂stageLaw k (U (avoid k) β (e'', 0))) := fun e' y' e'' h =>
    (ofReal_integral_eq_lintegral_ofReal (hi e' y' e'' h) (ae_of_all _ fun a => hG0 _)).symm
  simp only [fun j => e1 (e j) (ys j) (e j) (he0 j).le, e1 0 y 0 le_rfl]
  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
  rw [phi_eq _ hF.meas] at h1
  have h2 : Tendsto (fun j => L * max |e j - 0| (dist (ys j) y)) atTop (𝓝 0) := by
    have a1 : Tendsto (fun j => |e j - 0|) atTop (𝓝 0) := by simpa using he.abs
    have a2 : Tendsto (fun j => dist (ys j) y) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hy
    simpa using (a1.max a2).const_mul L
  have h3 : Tendsto (fun j => (∫ a, Hf G (e j) (ys j) t a.W ∂stageLaw k (U (avoid k) β (e j, 0))) -
      ∫ a, Hf G 0 y t a.W ∂stageLaw k (U (avoid k) β (e j, 0))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) h2
    haveI := hp (e j) (he0 j).le
    rw [← integral_sub (hi _ _ _ (he0 j).le) (hi _ _ _ (he0 j).le)]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun a => ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    refine (hG _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    have := pstn_near (continuous_rx a.W) (continuous_rx a.W) t.coe_nonneg le_rfl
      (fun s _ => by rw [sub_self, abs_zero]) (e j) 0 (ys j) y
    simpa using this
  have h4 := h3.add h1
  rw [zero_add] at h4
  refine h4.congr fun j => ?_
  rw [phi_eq _ hF.meas]
  exact sub_add_cancel _ _

end IGBlueprint.Lib.N8_2Fin
