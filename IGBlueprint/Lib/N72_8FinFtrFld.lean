import IGBlueprint.Lib.N72_8FinGoiSee
import IGBlueprint.Lib.N72_7FinFcaChr
import IGBlueprint.Lib.N37_4FinTipOwJ
import IGBlueprint.Lib.N40_3FinPerSlf

/-!
# Node 72.8, B2: the field of a stage in the plane of the banks

`stage_fld`: a stage has the field `h` in the chart `f`, where `h` is the outward field `g₀` moved by `x₀`; near the foot `g₀` is the passage field of the chart `Φ`. So in the chart
`Φ (f · + x₀)` the stage has the field of the plane of the banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Ftr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N72_6Fin.Car (padd passage_eq proj_val turn_neg)
open Goi (plane corr corr_cont proj_facts ne0)

variable {p : ConeProfile} {x : DiskPair} {Φ : SphereMap} {a η : ℂ → ℝ} {f : ℂ → ℂ} {V U W : Window} {x₀ c : ℝ} {g₀ : HField}

/-- **The field of the stage in the plane of the banks.** -/
theorem stage_fld (hΦ : Cht Φ) (ha : Lift H (localCoord Φ) a) (hcone : InjOn coneProjection (Φ '' half)) (hf : Plate f η)
    (e : restrictField V g₀ = restrictField V (passageField p x Φ a)) (hV : V ≤ hWin) (hU : U ≤ hWin) (hUV : MapsTo (fun z => f z + (x₀ : ℂ)) (points U) (points V))
    (hW : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) (hUW : MapsTo (fun z => localCoord Φ (f z + (x₀ : ℂ))) (points U) (points W)) :
    restrictField U (coordField hWin f η (chi (dual p.K)) (shift (moveField hWin (x₀ : ℂ) 0 g₀) c)) =
      coordField U (fun z => localCoord Φ (f z + (x₀ : ℂ))) (fun z => a (f z + (x₀ : ℂ)) + η z) (chi (dual p.K)) (shift (plane p x W) c) := by
  have pH : points hWin = H := N4_1.points_hWin
  have UH : points U ⊆ H := fun z hz => pH ▸ hU hz
  set ψ : ℂ → ℂ := fun z => f z + (x₀ : ℂ) with hψ
  set b : ℂ → ℝ := fun z => -chi (dual p.K) * η z with hb
  have ψd : DifferentiableOn ℂ ψ H := hf.hol.add_const _
  have ψi : InjOn ψ H := fun z hz w hw h => hf.inj hz hw (add_right_cancel h)
  have ψm : MapsTo ψ H H := fun z hz => by
    have h1 : 0 < (f z).im := hf.up hz
    show 0 < (f z + (x₀ : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1
  have cb : ContinuousOn b H := continuousOn_const.mul hf.lift.1
  -- one chart
  have mm : MapsTo (fun w : ℂ => w + (x₀ : ℂ)) (points hWin) (points hWin) := fun z hz => by
    rw [pH] at hz ⊢
    have h1 : 0 < z.im := hz
    show 0 < (z + (x₀ : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1
  have e1 : coordField hWin f η (chi (dual p.K)) (shift (moveField hWin (x₀ : ℂ) 0 g₀) c) = shift (pullAdd hWin ψ b g₀) c := by
    rw [N40_3Fin.coord_shift (pH ▸ hf.hol) (pH ▸ hf.inj) (pH ▸ hf.up) (pH ▸ hf.lift.1)]
    congr 1
    unfold coordField moveField
    rw [N4_6FieldCompose.pullAdd_comp (V := hWin) (W := hWin) (by fun_prop) (add_left_injective _).injOn mm continuousOn_const (pH ▸ hf.hol) (pH ▸ hf.inj) (pH ▸ hf.up) (pH ▸ cb)]
    exact N21_2Fin.pullAdd_congr_window _ (fun z _ => rfl) fun z _ => by show (0 : ℝ) + _ = _; rw [zero_add]
  have dU := ψd.mono UH
  have iU := ψi.mono UH
  have cU := cb.mono UH
  have e2 : restrictField U (pullAdd hWin ψ b g₀) = pullAdd U ψ b (passageField p x Φ a) := by
    rw [N37_4Fin.restrict_view hU ψd ψi (pH ▸ ψm) cb, ← N25_6Fin.pullAdd_restr dU iU hUV hV cU g₀, e, N25_6Fin.pullAdd_restr dU iU hUV hV cU]
  -- the projection of the chart
  have hp : ∀ z ∈ H, Φ (pt z) = pt (localCoord Φ z) := fun z hz => hΦ.pt_eq hz
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ Φ)) H :=
    (((differentiableOn_const _).div hΦ.diff fun y hy => ne0 (hΦ.mapsH hy)).cexp).congr fun z hz => proj_val hp hΦ.mapsH hz
  have q3 : MapsTo (localCoord (coneProjection ∘ Φ)) H (points dWin) := fun z hz => by
    rw [N46_3Fin.dpts, proj_val hp hΦ.mapsH hz]
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact turn_neg (hΦ.mapsH hz)
  have hne : ∀ z ∈ H, coneProjection (Φ (pt z)) = pt (localCoord (coneProjection ∘ Φ) z) := fun z hz => by
    rw [proj_val hp hΦ.mapsH hz, hp z hz, N72_6Fin.cone_pt (ne0 (hΦ.mapsH hz))]
  have qi : InjOn (localCoord (coneProjection ∘ Φ)) H := fun z hz w hw e => by
    have h1 : coneProjection (Φ (pt z)) = coneProjection (Φ (pt w)) := by rw [hne z hz, hne w hw, e]
    have h2 := hcone ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ h1
    exact OnePoint.coe_injective (hΦ.inj (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨w, hw, rfl⟩) h2)
  have qa : ContinuousOn (padd p Φ a) H := N72_6Fin.Car.padd_cont hΦ.diff hΦ.mapsH ha.1
  obtain ⟨g1, g2⟩ := proj_facts hW
  have Fd : DifferentiableOn ℂ (fun z => localCoord Φ (ψ z)) (points U) := hΦ.diff.comp dU fun z hz => ψm (UH hz)
  have Fi : InjOn (fun z => localCoord Φ (ψ z)) (points U) := fun z hz w hw h => iU hz hw (hΦ.injH (ψm (UH hz)) (ψm (UH hw)) h)
  have Fa : ContinuousOn (fun z => a (ψ z) + η z) (points U) := (ha.1.comp dU.continuousOn fun z hz => ψm (UH hz)).add (hf.lift.1.mono UH)
  have Fb : ContinuousOn (fun z => -chi (dual p.K) * (a (ψ z) + η z)) (points U) := continuousOn_const.mul Fa
  rw [e1, N29_12Fin.restrict_shift hU, e2, N40_3Fin.coord_shift Fd Fi hUW Fa]
  congr 1
  rw [passage_eq, N4_6FieldCompose.pullAdd_comp (V := hWin) (pH ▸ q2) (pH ▸ qi) (pH ▸ q3) (pH ▸ qa) dU iU (fun z hz => hV (hUV hz)) cU]
  show _ = pullAdd U (fun z => localCoord Φ (ψ z)) (fun z => -chi (dual p.K) * (a (ψ z) + η z)) (pullAdd W _ _ (-x.2))
  rw [N4_6FieldCompose.pullAdd_comp g1 hWi g2 ((corr_cont (p := p)).mono hW) Fd Fi hUW Fb]
  refine N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z hz => ?_
  · show value (coneProjection (Φ (pt (ψ z)))) = value (coneProjection (pt (localCoord Φ (ψ z))))
    rw [hp _ (ψm (UH hz))]
  · simp only [padd, corr, hb]
    ring

/-- **The projection is one to one close to a point of the half-plane.** -/
theorem proj_ball {P : ℂ} (hP : P ∈ H) : ∃ δ > 0, ball P δ ⊆ H ∧ InjOn (localCoord coneProjection) (ball P δ) := by
  have hz' : P ≠ 0 := ne0 hP
  have hd : HasStrictDerivAt (fun w : ℂ => Complex.exp (coverTurn w)) (Complex.exp (coverTurn P) * (Complex.I / P ^ 2)) P := by
    have h1 : HasStrictDerivAt (fun w : ℂ => -Complex.I / w) (Complex.I / P ^ 2) P := by
      have h2 := (hasStrictDerivAt_inv hz').const_mul (-Complex.I)
      have e : -Complex.I * -(P ^ 2)⁻¹ = Complex.I / P ^ 2 := by rw [neg_mul_neg, div_eq_mul_inv]
      rw [e] at h2
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun w => (div_eq_mul_inv _ _).symm)
    exact h1.cexp
  have hs := hd.hasStrictFDerivAt_equiv (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hz')))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hs.eventually_left_inverse.and (N59_2Fin.isOpen_uh.eventually_mem hP))
  refine ⟨δ, hδ, fun z hz => (h1 z hz).2, fun z hz w hw e => ?_⟩
  rw [Goi.proj_plane (h1 z hz).2, Goi.proj_plane (h1 w hw).2] at e
  rw [← (h1 z hz).1, ← (h1 w hw).1]
  exact congrArg _ e

end IGBlueprint.Lib.N72_8Fin.Ftr
