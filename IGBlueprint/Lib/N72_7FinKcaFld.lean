import IGBlueprint.Lib.N72_7FinFkrDefs
import IGBlueprint.Lib.N72_7FinFcaChr
import IGBlueprint.Lib.N72_6FinGenVal
import IGBlueprint.Lib.N43_4FinCrd
import IGBlueprint.Lib.N14_1InitialCoupling

/-!
# Node 72.7, `CarryP`: the field one turn down

`turn_const`: at the critical weight the field rises by `π χ` over one turn down. `root_shift`: so `rootField` one turn down, with the same turn `e`, is `rootField` higher by
`π χ`. `field_tr`: the passage field in a moved frame.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N72_7Fin.Fnr (rootField)
open QuantumZipper (H)

variable {p : ConeProfile}

/-- **One turn at the critical weight.** -/
theorem turn_const (hK : 0 < p.K) (hc : p.c = crit p.K) : 2 * π * (chi (dual p.K) + p.circular.strength p.K) = π * chi (dual p.K) := by
  rw [N72_6Fin.Gen.str_eq, hc, N72_5Fin.chi_dual' hK]
  have h1 : 0 < Real.sqrt p.K := Real.sqrt_pos.2 hK
  have h2 : p.K = Real.sqrt p.K * Real.sqrt p.K := (Real.mul_self_sqrt hK.le).symm
  unfold crit chi QuantumZipper.chiC
  set s := Real.sqrt p.K
  rw [h2]
  field_simp
  ring

/-- **The field one turn down.** -/
theorem root_shift (hK : 0 < p.K) (hc : p.c = crit p.K) {w : ℝ} {h : DiskField} {ζ ζ' : ℂ → ℂ} {e : ℂ → ℝ} (h1 : DifferentiableOn ℂ ζ H) (h3 : MapsTo ζ H H)
    (h2 : InjOn (fun y => Complex.exp (2 * π * Complex.I * ζ y)) H) (he : ContinuousOn e H) (h' : ∀ y ∈ H, ζ' y = ζ y - 1) :
    rootField p w h ζ' e = shift (rootField p w h ζ e) (π * chi (dual p.K)) := by
  have hW : points hWin = H := N4_1.points_hWin
  have hζ := h1.continuousOn
  have hn : cis w ≠ 0 := Complex.exp_ne_zero _
  unfold rootField
  have key := N21_2Fin.pullAdd_shift (V := hWin) (U := dWin) (f := fun y => cis w * Complex.exp (2 * π * Complex.I * ζ y))
    (g := fun y => π / 2 * chi (dual p.K) - (chi (dual p.K) + p.circular.strength p.K) * (w + 2 * π * (ζ y).re) - p.b * (2 * π * (ζ y).im) - chi (dual p.K) * e y)
    (g' := fun y => π / 2 * chi (dual p.K) - (chi (dual p.K) + p.circular.strength p.K) * (w + 2 * π * (ζ' y).re) - p.b * (2 * π * (ζ' y).im) - chi (dual p.K) * e y)
    (by rw [hW]; exact (((differentiableOn_const _).mul h1).cexp).const_mul _) (by rw [hW]; exact fun y hy y' hy' e1 => h2 hy hy' (mul_left_cancel₀ hn e1))
    (by
      rw [hW, N46_3Fin.dpts]; intro y hy
      show _ ∈ Metric.ball (0 : ℂ) 1
      have : (0 : ℝ) < (ζ y).im := h3 hy
      rw [mem_ball_zero_iff, norm_mul, show ‖cis w‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_exp, Real.exp_lt_one_iff]
      simp [Complex.mul_re, Complex.mul_im]; positivity)
    (by
      rw [hW]
      exact ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hζ))))).sub
        (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζ)))).sub (continuousOn_const.mul he))
    0 (-(π * chi (dual p.K)))
    (by
      rw [hW]; intro y hy
      have k := turn_const hK hc
      show _ - _ * (w + 2 * π * (ζ' y).re) - p.b * (2 * π * (ζ' y).im) - _ = _
      rw [h' y hy, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      linear_combination k) (-h)
  rw [N21_2.shift_zero_window, zero_sub, neg_neg] at key
  rw [← key]
  refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun _ _ => rfl) _
  rw [hW] at hy
  show cis w * _ = cis w * _
  rw [h' y hy, show 2 * π * Complex.I * (ζ y - 1) = 2 * π * Complex.I * ζ y - 2 * π * Complex.I by ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-! ### The moved frame -/

/-- The window in the moved frame. -/
def tw (x₀ : ℝ) (V : Window) : Window :=
  ⟨H ∩ (fun z : ℂ => z + (x₀ : ℂ)) ⁻¹' points V, N59_2Fin.isOpen_uh.inter (V.isOpen.preimage (by fun_prop))⟩

theorem tr_H (x₀ : ℝ) : MapsTo (fun z : ℂ => z + (x₀ : ℂ)) H H := fun z hz => by
  show 0 < (z + (x₀ : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz

variable {Φ : SphereMap} {a : ℂ → ℝ} {x : DiskPair}

/-- **The field in the moved frame.** -/
theorem field_tr (x₀ : ℝ) (h : Cht Φ) (hU : InjOn coneProjection (Φ '' half)) (ha : ContinuousOn a H) {V : Window} (hV : V ≤ hWin) {g₀ : HField}
    (e : restrictField V g₀ = restrictField V (passageField p x Φ a)) :
    restrictField (tw x₀ V) (moveField hWin x₀ 0 g₀) = restrictField (tw x₀ V) (passageField p x (Φ ∘ translate (x₀ : ℂ)) fun z => a (z + x₀)) := by
  have hW : points hWin = H := N4_1.points_hWin
  have hp : ∀ z ∈ H, Φ (pt z) = pt (localCoord Φ z) := fun z hz => h.pt_eq hz
  have dW : ∀ s : Set ℂ, DifferentiableOn ℂ (fun z : ℂ => z + (x₀ : ℂ)) s := fun s => (differentiable_id.add_const _).differentiableOn
  have iW : ∀ s : Set ℂ, InjOn (fun z : ℂ => z + (x₀ : ℂ)) s := fun s => (add_left_injective _).injOn
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ Φ)) H :=
    (((differentiableOn_const _).div h.diff fun y hy => N72_6Fin.ne0 (h.mapsH hy)).cexp).congr fun z hz => N72_6Fin.Car.proj_val hp h.mapsH hz
  have q3 : MapsTo (localCoord (coneProjection ∘ Φ)) H (points dWin) := fun z hz => by
    rw [N46_3Fin.dpts, N72_6Fin.Car.proj_val hp h.mapsH hz]
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact N72_6Fin.Car.turn_neg (h.mapsH hz)
  have hne : ∀ z ∈ H, coneProjection (Φ (pt z)) = pt (localCoord (coneProjection ∘ Φ) z) := fun z hz => by
    rw [N72_6Fin.Car.proj_val hp h.mapsH hz, hp z hz, N72_6Fin.cone_pt (N72_6Fin.ne0 (h.mapsH hz))]
  have qi : InjOn (localCoord (coneProjection ∘ Φ)) H := fun z hz w hw e => by
    have h1 : coneProjection (Φ (pt z)) = coneProjection (Φ (pt w)) := by rw [hne z hz, hne w hw, e]
    have h2 := hU ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ h1
    exact OnePoint.coe_injective (h.inj (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨w, hw, rfl⟩) h2)
  have qa : ContinuousOn (N72_6Fin.Car.padd p Φ a) H := N72_6Fin.Car.padd_cont h.diff h.mapsH ha
  have wV : MapsTo (fun z : ℂ => z + (x₀ : ℂ)) (points (tw x₀ V)) (points V) := fun z hz => hz.2
  have wle : tw x₀ V ≤ hWin := fun z hz => by show z ∈ points hWin; rw [hW]; exact hz.1
  have e2 : passageField p x (Φ ∘ translate (x₀ : ℂ)) (fun z => a (z + x₀)) = pullAdd hWin (fun z : ℂ => z + (x₀ : ℂ)) (fun _ => 0) (passageField p x Φ a) := by
    rw [N72_6Fin.Car.passage_eq, N72_6Fin.Car.passage_eq, N4_6FieldCompose.pullAdd_comp (V := hWin) (W := hWin) (hW ▸ q2) (hW ▸ qi) (hW ▸ q3) (hW ▸ qa) (dW _)
      (iW _) (hW ▸ tr_H x₀) continuousOn_const]
    refine N21_2Fin.pullAdd_congr_window _ (fun z _ => rfl) fun z _ => ?_
    show N72_6Fin.Car.padd p (Φ ∘ translate (x₀ : ℂ)) (fun z => a (z + x₀)) z = N72_6Fin.Car.padd p Φ a (z + (x₀ : ℂ)) + 0
    unfold N72_6Fin.Car.padd
    rw [add_zero]; rfl
  have r := fun g : HField => N37_4Fin.restrict_view (U := hWin) wle (dW H) (iW _) (hW ▸ tr_H x₀) (continuousOn_const (c := (0 : ℝ))) g
  have s : ∀ k : HField, pullAdd (tw x₀ V) (fun z : ℂ => z + (x₀ : ℂ)) (fun _ => 0) (restrictField V k) = pullAdd (tw x₀ V) (fun z : ℂ => z + (x₀ : ℂ)) (fun _ => 0) k := fun k =>
    N25_6Fin.pullAdd_restr (dW _) (iW _) wV hV continuousOn_const k
  rw [e2]
  unfold moveField
  rw [r, r, ← s g₀, e, s]

/-- **The field of the walk of the right side**, higher by `π χ`. -/
theorem field_walk (x₀ : ℝ) (h : Cht Φ) (hU : InjOn coneProjection (Φ '' half)) (ha : ContinuousOn a H) {V : Window} (hV : V ≤ hWin) {g₀ k : HField}
    (e : restrictField V g₀ = restrictField V k) (e' : passageField p x Φ a = shift k (π * chi (dual p.K))) :
    restrictField (tw x₀ V) (shift (moveField hWin x₀ 0 g₀) (π * chi (dual p.K))) =
      restrictField (tw x₀ V) (passageField p x (Φ ∘ translate (x₀ : ℂ)) fun z => a (z + x₀)) := by
  rw [← field_tr x₀ h hU ha hV (g₀ := shift g₀ (π * chi (dual p.K))) (by rw [e', N14_1.restrictField_shift_H hV, N14_1.restrictField_shift_H hV, e])]
  have hW : points hWin = H := N4_1.points_hWin
  unfold moveField
  have key := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) (f := fun z : ℂ => z + (x₀ : ℂ)) (g := fun _ => 0) (g' := fun _ => 0)
    (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn (hW ▸ tr_H x₀) continuousOn_const (π * chi (dual p.K)) 0 (fun _ _ => (sub_zero _).symm) g₀
  rw [sub_zero] at key
  rw [key]

end IGBlueprint.Lib.N72_7Fin.Kca
