import IGBlueprint.Lib.N69_1FinFld
import IGBlueprint.Lib.N69_2FinStaGrm

/-!
# Node 69.2, `StartStep`: the field of a half disc is the field of a lens

`AgrW`: the version of `N69_1Fin.Agr` for maps on all windows. **`fld_half`**: `F = v + l.project ∘ P` on a window `W`; then the field in the chart `F` is the field of the
lens `l` in the chart `P`, up to a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (nf)
open IGBlueprint.Lib.N69_1Fin (rep_nf maps_top)

variable {r c : ℝ} {v : ℂ} {V W : Window} {h : HField}

/-- The two fields in one chart near `v`, on every window. -/
def AgrW (r : ℝ) (v : ℂ) (c : ℝ) (V : Window) (h : HField) (x : PlaneField) : Prop :=
  ∃ j : ℤ, ∀ (W : Window) (G : ℂ → ℂ) (a : ℂ → ℝ), DifferentiableOn ℂ G (points W) → InjOn G (points W) → (∀ w ∈ points W, G w + v ∈ points V) →
    ContinuousOn a (points W) → pullAdd W (fun w => G w + v) a h = shift (pullAdd W G a x) (c + j * r)

theorem pull_restrW {U : Window} (hV : V ≤ U) {G : ℂ → ℂ} {a : ℂ → ℝ} (h1 : DifferentiableOn ℂ G (points W)) (h2 : InjOn G (points W))
    (h3 : MapsTo G (points W) (points V)) (h4 : ContinuousOn a (points W)) (h : Fld U) : pullAdd W G a (restrictField V h) = pullAdd W G a h := by
  rw [← N27_3Fin.pullAdd_self hV]
  refine (N4_6FieldCompose.pullAdd_comp (U := U) (V := V) (W := W) (f := fun u => u) (g := G) (a := fun _ => 0) (b := a) differentiableOn_id
    (fun _ _ _ _ h => h) (fun _ hz => hV hz) continuousOn_const h1 h2 h3 h4 h).trans ?_
  congr 1
  funext z; exact zero_add _

theorem pull_shW {U : Window} {G : ℂ → ℂ} {a : ℂ → ℝ} (h1 : DifferentiableOn ℂ G (points W)) (h2 : InjOn G (points W)) (h3 : MapsTo G (points W) (points U))
    (h4 : ContinuousOn a (points W)) (h : Fld U) (c : ℝ) : pullAdd W G a (shift h c) = shift (pullAdd W G a h) c := by
  have := N21_2Fin.pullAdd_shift h1 h2 h3 (g := a) (g' := a) h4 c 0 (fun z _ => by simp) h
  rwa [sub_zero] at this

theorem agrW_of (hr : 0 < r) (hV : V ≤ hWin) {y : PlaneField} (c : ℝ) (H1 : fieldCongr r (restrictField V h) (restrictField V y)) :
    AgrW r v c V h (nf r v (-c) y).rep := by
  obtain ⟨m, hm⟩ := rep_nf hr v (-c) y
  obtain ⟨j, hj⟩ := H1
  refine ⟨-j - m, fun W G a d1 d2 d3 d4 => ?_⟩
  have d1' : DifferentiableOn ℂ (fun w => G w + v) (points W) := d1.add_const v
  have d2' : InjOn (fun w => G w + v) (points W) := fun x hx y hy e => d2 hx hy (add_right_cancel e)
  have e1 := pull_restrW hV d1' d2' d3 d4 h
  have e2 := pull_restrW (le_top : V ≤ ⊤) d1' d2' d3 d4 y
  rw [hj, pull_shW d1' d2' d3 d4, e1] at e2
  have e3 : pullAdd W G a (moveField ⊤ v (-c) y) = shift (pullAdd W (fun w => G w + v) a y) (-c) := by
    refine (N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := ⊤) (W := W) (f := fun u => u + v) (g := G) (a := fun _ => -c) (b := a)
      (differentiableOn_id.add_const v) (fun _ _ _ _ h => add_right_cancel h) (maps_top v) continuousOn_const d1 d2 (fun _ _ => mem_univ _) d4 y).trans ?_
    rw [← pull_cst (U := ⊤) d1' d2' (fun _ _ => mem_univ _) d4]
    congr 1
    funext w; exact add_comm _ _
  rw [hm, pull_shW d1 d2 (fun _ _ => mem_univ _) d4, e3, ← e2]
  simp only [N25_2Pin.shift_shift]
  rw [show (j:ℝ) * r + -c + m * r + (c + ((-j - m : ℤ) : ℝ) * r) = 0 by push_cast; ring, N25_2Pin.shift_zero]

variable {l : Lens} {p : Seed} {q : ℝ}

/-- **The field of the half disc.** -/
theorem fld_half (hv : l.valid) (hi : InjOn l.project H) (pA : p.A = 0) (pb : p.b = 0) (pσ : p.σ = chi q) {F P : ℂ → ℂ} {β : ℂ → ℝ}
    (hβ : Lift (points W) F β) (hPd : DifferentiableOn ℂ P (points W)) (hPi : InjOn P (points W)) (hPm : MapsTo P (points W) H)
    (hF : ∀ z ∈ points W, F z = l.project (P z) + v) (hFV : MapsTo F (points W) (points V)) {x : PlaneField} (hA : AgrW r v c V h x) (θ c' : ℝ) :
    ∃ α, Lift (points W) P α ∧ ∃ e, coordField W F β (chi q) h = shift (coordField W P α (chi q) (l.field p θ (shift x c'))) e := by
  have h3 := (N34_5FinDsk.lift_conf hv).1
  have hp := N69_1Fin.proj_lift hv 0
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  set γ : ℂ → ℝ := fun z => (l.liftMap z).im + l.argument z with hγ
  have hγP : ContinuousOn (fun z => γ (P z)) (points W) := hp.1.comp hPd.continuousOn hPm
  have dG : DifferentiableOn ℂ l.project H := Complex.differentiable_exp.comp_differentiableOn h3
  have hα : Lift (points W) P (fun z => β z - γ (P z)) := by
    refine ⟨hβ.1.sub hγP, fun z hz => ?_⟩
    have e1 : deriv F z = deriv l.project (P z) * deriv P z := by
      have h5 : F =ᶠ[𝓝 z] fun z => l.project (P z) + v := Filter.eventuallyEq_of_mem (W.isOpen.mem_nhds hz) hF
      rw [h5.deriv_eq]
      have h6 := (dG.differentiableAt (hHo.mem_nhds (hPm hz))).hasDerivAt.comp z (hPd.differentiableAt (W.isOpen.mem_nhds hz)).hasDerivAt
      exact (h6.add_const v).deriv
    have e2 : ArgOf (γ (P z)) (deriv l.project (P z)) := by
      have h7 := hp.2 (P z) (hPm hz)
      have h8 : (fun z => (0:ℂ) + Complex.exp (l.liftMap z)) = l.project := by funext z; rw [zero_add]; rfl
      rwa [h8] at h7
    have e3 := hβ.2 z hz
    rw [e1] at e3
    have h9 : deriv P z = (deriv l.project (P z) * deriv P z) * (deriv l.project (P z))⁻¹ := by
      rw [mul_comm (deriv l.project (P z)), mul_assoc, mul_inv_cancel₀ e2.1, mul_one]
    rw [h9]
    show ArgOf (β z - γ (P z)) _
    rw [sub_eq_add_neg]
    refine N4_5X.argOf_mul e3 ⟨inv_ne_zero e2.1, ?_⟩
    have hn : (‖deriv l.project (P z)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 e2.1)
    rw [norm_inv]
    conv_lhs => rw [e2.2]
    rw [mul_inv, Complex.ofReal_inv]
    congr 1
    unfold cis
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  refine ⟨_, hα, ?_⟩
  obtain ⟨j, hj⟩ := hA
  set B : ℂ → ℝ := fun z => θ*p.σ - (p.A+p.σ)*(l.liftMap z).im - p.b*(l.liftMap z).re - p.σ*l.argument z with hB
  have hBγ : ∀ z, B z = -chi q * γ z + θ * p.σ := fun z => by rw [hB, hγ]; simp only [pA, pb, pσ]; ring
  have cB : ContinuousOn B H := ((continuousOn_const.mul hp.1).add continuousOn_const).congr fun z _ => hBγ z
  have cβ : ContinuousOn (fun z => -chi q * β z) (points W) := continuousOn_const.mul hβ.1
  have hQd : DifferentiableOn ℂ (fun z => l.project (P z)) (points W) := dG.comp hPd hPm
  have hQi : InjOn (fun z => l.project (P z)) (points W) := hi.comp hPi hPm
  have e1 : coordField W F β (chi q) h = shift (pullAdd W (fun z => l.project (P z)) (fun z => -chi q * β z) x) (c + j * r) := by
    have h4 : coordField W F β (chi q) h = pullAdd W (fun z => l.project (P z) + v) (fun z => -chi q * β z) h :=
      N14_1.pullAdd_congrOn hF (fun _ _ => rfl) _
    rw [h4]
    exact hj W _ _ hQd hQi (fun z hz => hF z hz ▸ hFV hz) cβ
  have e2 : coordField W P (fun z => β z - γ (P z)) (chi q) (l.field p θ (shift x c')) =
      shift (shift (pullAdd W (fun z => l.project (P z)) (fun z => -chi q * β z) x) (θ * p.σ)) c' := by
    have h5 : coordField W P (fun z => β z - γ (P z)) (chi q) (l.field p θ (shift x c')) =
        pullAdd W (l.project ∘ P) (fun z => B (P z) + -chi q * (β z - γ (P z))) (shift x c') :=
      N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := W) dG hi (fun _ _ => mem_univ _) cB hPd hPi hPm (continuousOn_const.mul hα.1) _
    rw [h5, ← pull_cst (U := ⊤) hQd hQi (fun _ _ => mem_univ _) cβ,
      ← pull_shW (U := ⊤) (a := fun z => -chi q * β z + θ * p.σ) hQd hQi (fun _ _ => mem_univ _) (cβ.add continuousOn_const)]
    refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => ?_) _
    show B (P z) + _ = _
    rw [hBγ]; ring
  refine ⟨c + j * r - (θ * p.σ + c'), ?_⟩
  rw [e1, e2]
  simp only [N25_2Pin.shift_shift]
  congr 1; ring

end IGBlueprint.Lib.N69_2Fin
