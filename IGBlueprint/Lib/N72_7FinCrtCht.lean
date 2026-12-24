import IGBlueprint.Lib.N72_7FinCrtMov
import IGBlueprint.Lib.N72_7FinCrtSec
import IGBlueprint.Lib.N72_6FinCarFld
import IGBlueprint.Lib.N37_4FinTipOwJ
import IGBlueprint.Lib.N60_4FinExp

/-!
# Node 72.7, `CriticalStep`: the chart of the walk on the wall

The chart of `Corner` is flat (`corner_flat`). Moved by one it is the chart of the walk from the wall: `shift_ext`, `shift_lift`, `shift_field`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N72_6Fin (up_sub)
open QuantumZipper (Hbar)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {B : Curve} {t t₀ h : ℝ} {Φ : SphereMap} {U : Region} {a : ℂ → ℝ} {G : HField}

/-- The move by one. -/
abbrev tr1 : SphereMap := translate ((1 : ℝ) : ℂ)

theorem tr1_pt (z : ℂ) : tr1 (pt z) = pt (z + 1) := by
  show pt (z + ((1 : ℝ) : ℂ)) = _; rw [Complex.ofReal_one]

theorem tr1_back (y : Sph) : tr1 (translate ((-1 : ℝ) : ℂ) y) = y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + ((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ)) = pt z; congr 1; push_cast; ring

theorem tr1_cl : MapsTo tr1 (closure half) (closure half) := N47_2Fin.Pie.tr_cl 1

theorem tr1_cont : Continuous tr1 := N30_2Trace.continuous_translate _

theorem cl_pt {z : ℂ} (hz : z ∈ Hbar) : pt z ∈ closure half := N6_1.pt_mem_closure_half' hz

theorem Corner.cont (h : Corner p S x B t t₀ Φ U a h G) : ContinuousOn Φ (closure half) := h.chart.1.2

theorem Corner.at_zero (h : Corner p S x B t t₀ Φ U a h G) : Φ (realPt 0) = realPt t₀ := h.chart.2.1

theorem Corner.fin_pt (hC : Corner p S x B t t₀ Φ U a h G) {z : ℂ} (hz : z ∈ Hbar) : Φ (pt z) = pt (localCoord Φ z) := (N17_2Chart.pt_value (hC.fin _ (cl_pt hz))).symm

theorem Corner.maps (hC : Corner p S x B t t₀ Φ U a h G) : MapsTo (localCoord Φ) H H := fun z hz => by
  obtain ⟨w, hw, e⟩ := hC.sub (hC.chart.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  show value (Φ (pt z)) ∈ H
  rw [← e]; exact hw

/-- **The chart is flat.** -/
theorem corner_flat (hC : Corner p S x B t t₀ Φ U a h G) : Flat (localCoord Φ) a 0 := by
  have hc : ContinuousOn (localCoord Φ) Hbar := by
    have h1 : ContinuousOn value (Φ '' closure half) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [← N17_2Chart.pt_value (hC.fin y hy)]
      exact (N1_1.continuousAt_value _).continuousWithinAt
    exact h1.comp (hC.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => cl_pt hz) fun z hz => mem_image_of_mem _ (cl_pt hz)
  refine ⟨hc, fun z hz => (hC.chart.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hC.fin _ (cl_pt (up_sub hz)))).differentiableWithinAt, fun z hz w hw e => ?_, hC.maps, hC.lift, fun y hy => ?_,
    fun y hy => (hC.flat y hy).2⟩
  · have h1 := hC.inj (cl_pt hz) (cl_pt hw) (by rw [hC.fin_pt hz, hC.fin_pt hw, e])
    exact OnePoint.coe_injective h1
  · show (value (Φ (realPt y))).im = 0
    rcases hy.lt_or_eq with h1 | h1
    · obtain ⟨q, h2, -⟩ := hC.arc y h1
      rw [h2]; exact Complex.ofReal_im q
    · rw [h1, hC.at_zero]; exact Complex.ofReal_im t₀

/-! ### The moved chart -/

theorem shift_coord (z : ℂ) : localCoord (Φ ∘ tr1) z = localCoord Φ (z + 1) := by
  show value (Φ (tr1 (pt z))) = _; rw [tr1_pt]; rfl

theorem shift_ext (hC : Corner p S x B t t₀ Φ U a h G) : Extended (Φ ∘ tr1) half U := by
  have hb := N60_4Fin.translate_bij 1
  obtain ⟨⟨u1, u2, u3, u4, u5⟩, hcl⟩ := hC.chart.1
  refine ⟨⟨u1, u2, u3.comp hb, u4.comp tr1_cont.continuousOn hb.mapsTo, fun z hz hne => ?_⟩, hcl.comp tr1_cont.continuousOn tr1_cl⟩
  have h1 : pt (z + 1) ∈ half := by rw [← tr1_pt]; exact hb.mapsTo hz
  have h2 := u5 (z + 1) h1 (by rw [← tr1_pt]; exact hne)
  have e : localCoord (Φ ∘ tr1) = localCoord Φ ∘ fun z => z + 1 := funext shift_coord
  rw [e]
  exact h2.comp z (by fun_prop)

theorem up_one {z : ℂ} (hz : z ∈ H) : z + 1 ∈ H := by
  show 0 < (z + 1).im
  rw [Complex.add_im, Complex.one_im, add_zero]; exact hz

theorem shift_lift (hC : Corner p S x B t t₀ Φ U a h G) : Lift H (localCoord (Φ ∘ tr1)) (fun z => a (z + 1)) := by
  refine ⟨hC.lift.1.comp (by fun_prop) fun z hz => up_one hz, fun z hz => ?_⟩
  have e : localCoord (Φ ∘ tr1) = fun z => localCoord Φ (z + 1) := funext shift_coord
  rw [e, deriv_comp_add_const]
  exact hC.lift.2 _ (up_one hz)

/-- The window on the wall. -/
def wallWin : Window := ⟨Metric.ball (-1) 2 ∩ H, Metric.isOpen_ball.inter N59_2Fin.isOpen_uh⟩

theorem wall_maps : MapsTo (fun z : ℂ => z + ((1 : ℝ) : ℂ)) (points wallWin) (points capWin) := fun z hz => by
  refine ⟨?_, by have := up_one hz.2; simpa using this⟩
  have h1 : dist z (-1) < 2 := hz.1
  show dist (z + ((1 : ℝ) : ℂ)) 0 < 2
  rw [dist_eq_norm] at h1 ⊢
  rwa [Complex.ofReal_one, sub_zero, ← sub_neg_eq_add]

theorem cap_le : capWin ≤ hWin := fun _ hz => hz.2
theorem wall_le : wallWin ≤ hWin := fun _ hz => hz.2

/-- **The field of the walk on the wall.** -/
theorem shift_field (hC : Corner p S x B t t₀ Φ U a h G) :
    restrictField wallWin (moveField hWin ((1 : ℝ) : ℂ) 0 G) = restrictField wallWin (passageField p x (Φ ∘ tr1) fun z => a (z + 1)) := by
  have hF := corner_flat hC
  have hp : ∀ z ∈ H, Φ (pt z) = pt (localCoord Φ z) := fun z hz => hC.fin_pt (up_sub hz)
  have dW : ∀ V : Window, DifferentiableOn ℂ (fun z : ℂ => z + ((1 : ℝ) : ℂ)) (points V) := fun V => (differentiable_id.add_const _).differentiableOn
  have iW : ∀ s : Set ℂ, InjOn (fun z : ℂ => z + ((1 : ℝ) : ℂ)) s := fun s => (add_left_injective _).injOn
  have mH : MapsTo (fun z : ℂ => z + ((1 : ℝ) : ℂ)) H H := fun z hz => by have := up_one hz; simpa using this
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ Φ)) H :=
    (((differentiableOn_const _).div hF.hol fun y hy => N72_6Fin.ne0 (hC.maps hy)).cexp).congr fun z hz => N72_6Fin.Car.proj_val hp hC.maps hz
  have q3 : MapsTo (localCoord (coneProjection ∘ Φ)) H (points dWin) := fun z hz => by
    rw [N46_3Fin.dpts, N72_6Fin.Car.proj_val hp hC.maps hz]
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact N72_6Fin.Car.turn_neg (hC.maps hz)
  have hne : ∀ z ∈ H, coneProjection (Φ (pt z)) = pt (localCoord (coneProjection ∘ Φ) z) := fun z hz => by
    rw [N72_6Fin.Car.proj_val hp hC.maps hz, hp z hz, N72_6Fin.cone_pt (N72_6Fin.ne0 (hC.maps hz))]
  have qi : InjOn (localCoord (coneProjection ∘ Φ)) H := fun z hz w hw e => by
    have h1 : coneProjection (Φ (pt z)) = coneProjection (Φ (pt w)) := by rw [hne z hz, hne w hw, e]
    have h2 := hC.cone (hC.chart.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩) (hC.chart.1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩) h1
    exact OnePoint.coe_injective (hC.inj (cl_pt (up_sub hz)) (cl_pt (up_sub hw)) h2)
  have qa : ContinuousOn (N72_6Fin.Car.padd p Φ a) H := N72_6Fin.Car.padd_cont hF.hol hC.maps hC.lift.1
  -- the moved passage field
  have e : passageField p x (Φ ∘ tr1) (fun z => a (z + 1)) = pullAdd hWin (fun z => z + ((1 : ℝ) : ℂ)) (fun _ => 0) (passageField p x Φ a) := by
    rw [N72_6Fin.Car.passage_eq, N72_6Fin.Car.passage_eq, N4_6FieldCompose.pullAdd_comp (V := hWin) (W := hWin) q2 qi q3 qa (dW _) (iW _) mH continuousOn_const]
    refine N21_2Fin.pullAdd_congr_window _ (fun z _ => ?_) fun z _ => ?_
    · show value (coneProjection (Φ (tr1 (pt z)))) = value (coneProjection (Φ (pt (z + ((1 : ℝ) : ℂ))))); rfl
    · show N72_6Fin.Car.padd p (Φ ∘ tr1) (fun z => a (z + 1)) z = N72_6Fin.Car.padd p Φ a (z + ((1 : ℝ) : ℂ)) + 0
      unfold N72_6Fin.Car.padd
      rw [shift_coord, Complex.ofReal_one, add_zero]
  rw [e]
  unfold moveField
  have r := fun g : HField => N37_4Fin.restrict_view (U := hWin) wall_le (dW hWin) (iW _) mH (continuousOn_const (c := (0 : ℝ))) g
  rw [r G, r,
    ← N25_6Fin.pullAdd_restr (dW wallWin) (iW _) wall_maps cap_le continuousOn_const G, hC.field, N25_6Fin.pullAdd_restr (dW wallWin) (iW _) wall_maps cap_le continuousOn_const]

end IGBlueprint.Lib.N72_7Fin
