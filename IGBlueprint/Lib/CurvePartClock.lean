import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.N1_2Tail

/-! Clock reparametrization of a curve and its terminal part. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-! ### Reparametrization -/

theorem matchCost_comp_zero (r : RawCurve) {φ : I → I} (hc : Continuous φ) (hm : Monotone φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : matchCost (r.comp ⟨φ, hc⟩) r = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (matchCost_nonneg _ _)
  obtain ⟨δ, hδ, h⟩ := unif r hε
  set a := min (δ / 2) 1 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := min_le_right _ _
  have haδ : a ≤ δ / 2 := min_le_left _ _
  have hmem : ∀ u : I, (1 - a) * (φ u : ℝ) + a * u ∈ Icc (0 : ℝ) 1 := fun u => by
    have a0 := (φ u).2.1
    have a1 := (φ u).2.2
    have b0 := u.2.1
    have b1 := u.2.2
    constructor <;> nlinarith
  let m : I → I := fun u => projIcc (0 : ℝ) 1 zero_le_one ((1 - a) * (φ u : ℝ) + a * u)
  have hcoe : ∀ u, (m u : ℝ) = (1 - a) * (φ u : ℝ) + a * u := fun u => by
    show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem _ (hmem u)]
  have hsm : StrictMono m := fun u v huv => by
    show (m u : ℝ) < m v
    rw [hcoe, hcoe]
    have h2 : (φ u : ℝ) ≤ φ v := hm huv.le
    have h3 : (u : ℝ) < v := huv
    nlinarith
  have hms : Function.Surjective m := by
    refine surj_of (continuous_projIcc.comp ((continuous_const.mul
      (continuous_subtype_val.comp hc)).add (continuous_const.mul continuous_subtype_val)))
      (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [hcoe, h0]
      simp
    · rw [hcoe, h1]
      simp
  let e : I ≃o I := StrictMono.orderIsoOfSurjective m hsm hms
  have he : ∀ u, e u = m u := fun u =>
    congrFun (StrictMono.coe_orderIsoOfSurjective m hsm hms) u
  refine (matchCost_le_mc _ _ e).trans ((mc_le _ _ _ fun u => ?_).trans
    (le_of_eq (zero_add ε).symm))
  show sdist (r (φ u)) (r (e u)) ≤ ε
  rw [he]
  refine (h _ _ ?_).le
  rw [hcoe]
  have a0 := (φ u).2.1
  have a1 := (φ u).2.2
  have b0 := u.2.1
  have b1 := u.2.2
  rw [abs_lt]
  constructor <;> nlinarith

theorem ofFun_congr {f g : ℝ → Sph} (h : ∀ u ∈ I, f u = g u) :
    Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  have e : (fun p : RawCurve => ∀ u : I, p u = f u) = fun p => ∀ u : I, p u = g u := by
    funext p
    exact propext (forall_congr' fun u => by rw [h u u.2])
  rw [e]

theorem ofFun_raw (q : RawCurve) :
    Curve.ofFun (fun x => q (projIcc 0 1 zero_le_one x)) = Curve.ofRaw q := by
  unfold Curve.ofFun
  congr 1
  have hs := Classical.epsilon_spec
    (p := fun p : RawCurve => ∀ u : I, p u = q (projIcc 0 1 zero_le_one u))
    ⟨q, fun u => by rw [projIcc_val]⟩
  ext u
  rw [hs u, projIcc_val]

/-- **A curve does not change under a monotone reparametrization fixing the ends.** -/
theorem ofFun_comp {F : ℝ → Sph} (hF : ContinuousOn F I) {φ : ℝ → ℝ}
    (hmap : ∀ u ∈ I, φ u ∈ I) (hc : ContinuousOn φ I) (hm : MonotoneOn φ I) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) : Curve.ofFun (F ∘ φ) = Curve.ofFun F := by
  set R : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : I, p u = F u with hRdef
  have hR : ∀ u : I, R u = F u := N1_2.ofFun_spec hF
  let φI : I → I := fun u => ⟨φ u, hmap u u.2⟩
  have hφc : Continuous φI :=
    (hc.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  have hφm : Monotone φI := fun u v huv => hm u.2 v.2 huv
  have hφ0 : φI 0 = 0 := Subtype.ext h0
  have hφ1 : φI 1 = 1 := Subtype.ext h1
  have e1 : Curve.ofFun (F ∘ φ) =
      Curve.ofFun (fun x => (R.comp ⟨φI, hφc⟩) (projIcc 0 1 zero_le_one x)) := by
    refine ofFun_congr fun x hx => ?_
    rw [projIcc_of_mem _ hx]
    show F (φ x) = R (φI ⟨x, hx⟩)
    rw [hR]
  rw [e1, ofFun_raw]
  exact Quot.sound (matchCost_comp_zero R hφc hφm hφ0 hφ1)

/-! ### Tails -/

/-- The raw curve of `ofFun F`. -/
def rawOf (F : ℝ → Sph) : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : I, p u = F u

theorem run_Phi {F : ℝ → Sph} (hF : ContinuousOn F I) (hL : 0 < Curve.clock (rawOf F) 1)
    (u : I) : (Curve.ofFun F).run (Phi (rawOf F) u) = F u := by
  rw [N1_2.run_eq_rep]
  show (Curve.ofRaw (rawOf F)).rep _ = _
  rw [N1_1.rep_ofRaw_Phi hL]
  exact N1_2.ofFun_spec hF u

/-- **The tail of `ofFun F` after the clock time `Φ(U)`** is `F` on `[U, 1]`. -/
theorem part_Phi {F : ℝ → Sph} (hF : ContinuousOn F I) (hL : 0 < Curve.clock (rawOf F) 1)
    (U : I) (hs : (Phi (rawOf F) U : ℝ) < 1) :
    (Curve.ofFun F).part (Phi (rawOf F) U) 1 =
      Curve.ofFun (fun x => F (U + (1 - U) * x)) := by
  set s : ℝ := (Phi (rawOf F) U : ℝ) with hs_def
  have hU0 := U.2.1
  have hU1 := U.2.2
  have h1s : 0 < 1 - s := by linarith
  let w : ℝ → I := fun x => projIcc 0 1 zero_le_one ((U : ℝ) + (1 - U) * x)
  have hw : ∀ x ∈ I, ((w x : I) : ℝ) = U + (1 - U) * x := fun x hx => by
    show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2]⟩
  have hUw : ∀ x, 0 ≤ x → U ≤ w x := fun x hx => by
    have : projIcc (0 : ℝ) 1 zero_le_one (U : ℝ) = U := projIcc_val zero_le_one U
    rw [← this]
    exact monotone_projIcc zero_le_one (by nlinarith)
  let φ : ℝ → ℝ := fun x => ((Phi (rawOf F) (w x) : ℝ) - s) / (1 - s)
  have hwc : Continuous w := continuous_projIcc.comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have hφc : Continuous φ :=
    ((continuous_subtype_val.comp ((Phi_continuous _).comp hwc)).sub continuous_const).div_const _
  have hsw : ∀ x, 0 ≤ x → s ≤ Phi (rawOf F) (w x) := fun x hx => Phi_mono _ (hUw x hx)
  have hmap : ∀ x ∈ I, φ x ∈ I := fun x hx => by
    have a1 := hsw x hx.1
    have a2 := (Phi (rawOf F) (w x)).2.2
    exact ⟨div_nonneg (by linarith) h1s.le, (div_le_one h1s).2 (by linarith)⟩
  have hmono : MonotoneOn φ I := fun x hx y hy hxy => by
    have hwm : w x ≤ w y := monotone_projIcc zero_le_one (by nlinarith)
    have := Phi_mono (rawOf F) hwm
    have h' : (Phi (rawOf F) (w x) : ℝ) ≤ Phi (rawOf F) (w y) := this
    exact div_le_div_of_nonneg_right (by linarith) h1s.le
  have h0 : φ 0 = 0 := by
    show ((Phi (rawOf F) (w 0) : ℝ) - s) / (1 - s) = 0
    have : w 0 = U := by
      show projIcc (0 : ℝ) 1 zero_le_one ((U : ℝ) + (1 - U) * 0) = U
      rw [mul_zero, add_zero, projIcc_val]
    rw [this, sub_self, zero_div]
  have h1 : φ 1 = 1 := by
    show ((Phi (rawOf F) (w 1) : ℝ) - s) / (1 - s) = 1
    have : w 1 = 1 := by
      show projIcc (0 : ℝ) 1 zero_le_one ((U : ℝ) + (1 - U) * 1) = 1
      rw [show (U : ℝ) + (1 - U) * 1 = 1 by ring]
      exact Subtype.ext (by rw [projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩]; rfl)
    rw [this, Phi_one _ hL]
    exact div_self h1s.ne'
  have e1 : Curve.ofFun (fun x => F (U + (1 - U) * x)) =
      Curve.ofFun ((fun x => (Curve.ofFun F).run (s + (1 - s) * x)) ∘ φ) := by
    refine ofFun_congr fun x hx => ?_
    show F _ = (Curve.ofFun F).run (s + (1 - s) * φ x)
    have : s + (1 - s) * φ x = Phi (rawOf F) (w x) := by
      show s + (1 - s) * (((Phi (rawOf F) (w x) : ℝ) - s) / (1 - s)) = _
      field_simp
      ring
    rw [this, run_Phi hF hL, hw x hx]
  have hGc : ContinuousOn (fun x => (Curve.ofFun F).run (s + (1 - s) * x)) I :=
    ((N17_2Window.continuous_run _).comp (continuous_const.add
      (continuous_const.mul continuous_id))).continuousOn
  rw [e1, ofFun_comp hGc hmap hφc.continuousOn hmono h0 h1]
  rfl

end IGBlueprint.Lib.N5_2
