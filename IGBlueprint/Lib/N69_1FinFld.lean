import IGBlueprint.Lib.N69_1FinPln
import IGBlueprint.Lib.N69_1FinNer
import IGBlueprint.Lib.N69_1FinMap

/-!
# Node 69.1: the field of a chamber is the field of a gap of the plane

`fld_id`: up to a constant the field of a chamber is the signed field of the gap of the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK dil)
open IGBlueprint.Lib.N48_4Fin (sgn)

variable {K r : ℝ} {p : Seed} {l : Lens} {u : ℂ} {d : RoundCell}

/-- Two angles of one function differ by a constant. -/
theorem lift_const {F : ℂ → ℂ} {A B : ℂ → ℝ} (hA : Lift H F A) (hB : Lift H F B) : ∃ e : ℝ, ∀ z ∈ H, A z = B z + e := by
  have hi : Complex.I ∈ H := show 0 < Complex.I.im by simp
  refine ⟨A Complex.I - B Complex.I, fun z hz => ?_⟩
  have := N4_1Gap.lifts_sub_const (convex_halfSpace_im_gt 0).isPreconnected hA.1 hB.1 (v := deriv F) (fun t ht => ⟨hA.2 t ht, hB.2 t ht⟩) hz hi
  linarith

/-- The angle of the map of a gap to the plane. -/
theorem proj_lift (hv : l.valid) (z₀ : ℂ) : Lift H (fun z => z₀ + Complex.exp (l.liftMap z)) (fun z => (l.liftMap z).im + l.argument z) := by
  obtain ⟨h1, h2⟩ := lens_arg2 hv
  have h3 := (N34_5FinDsk.lift_conf hv).1
  refine ⟨(Complex.continuous_im.comp_continuousOn h3.continuousOn).add h1, fun z hz => ?_⟩
  have h4 : HasDerivAt l.liftMap (deriv l.liftMap z) z :=
    (h3.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).hasDerivAt
  have h5 := (h4.cexp.const_add z₀).deriv
  rw [h5]
  refine N4_5X.argOf_mul ⟨Complex.exp_ne_zero _, ?_⟩ (h2 z hz)
  rw [Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  exact (Complex.re_add_im _).symm

theorem sh_sh {U : Window} (h : Fld U) (e e' : ℝ) : shift (shift h e) e' = shift h (e + e') := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

theorem sh_neg {U : Window} (h : Fld U) (e : ℝ) : -shift h e = shift (-h) (-e) := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply]
  show -(shift h e φ) = -(h φ) + _
  rw [N25_2Pin.shift_apply]; ring

theorem pull_ang {U : Window} {G : ℂ → ℂ} {a : ℂ → ℝ} (h1 : DifferentiableOn ℂ G H) (h2 : InjOn G H) (h3 : MapsTo G H (points U))
    (h4 : ContinuousOn a H) (h : Fld U) (e : ℝ) : pullAdd hWin G (fun z => a z + e) h = shift (pullAdd hWin G a h) e := by
  rw [← N50_2Fin.LowY.id_shift e (pullAdd hWin G a h)]
  rw [N4_6FieldCompose.pullAdd_comp (U := U) (V := hWin) (W := hWin) (f := G) (g := fun u => u) (a := a) (b := fun _ => e) h1 h2 h3 h4
    differentiableOn_id (fun _ _ _ _ h => h) (fun _ hz => hz) continuousOn_const h]
  rfl

theorem sgn_shift (K : ℝ) (f : HField) (e : ℝ) : sgn K (shift f e) = shift (sgn K f) (-e) := by
  have hn := N47_2FinLaw.conf_neginv
  unfold sgn signedIn
  rw [sh_sh, add_comm, ← sh_sh, sh_neg (shift f _) e]
  exact pull_shft (U := hWin) hn.hol hn.inj (fun _ hz => hn.maps hz) (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul N57_2Fin.arg_contH))) _ _

theorem fld_id (hv : l.valid) (hi : InjOn l.project H) (pA : p.A = 0) (pb : p.b = 0) (pσ : p.σ = chi (dual K))
    (hL : Lift H (localCoord ((d.projected u).chart u)) (d.projected u).arg)
    (hc : ∀ z ∈ H, localCoord ((d.projected u).chart u) z = ctr u + Complex.exp (l.liftMap z)) {V : Window}
    (hV : ∀ z ∈ H, ctr u + Complex.exp (l.liftMap z) ∈ points V) {g : HField} {c c' : ℝ} {x : PlaneField}
    (hA : Agr r (ctr u) c V (centeredOut (dual K) g) x) :
    ∃ e, d.coverField K u g = shift (sgn K (l.field p 0 (shift x c'))) e := by
  have h3 := (N34_5FinDsk.lift_conf hv).1
  have hp := proj_lift hv (ctr u)
  have hL' : Lift H (fun z => ctr u + Complex.exp (l.liftMap z)) (d.projected u).arg := by
    refine ⟨hL.1, fun z hz => ?_⟩
    have h1 := hL.2 z hz
    rwa [(Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz) hc : _ =ᶠ[𝓝 z] _).deriv_eq] at h1
  obtain ⟨e₀, he⟩ := lift_const hL' hp
  obtain ⟨j, hj⟩ := hA
  have dG : DifferentiableOn ℂ l.project H := Complex.differentiable_exp.comp_differentiableOn h3
  set B : ℂ → ℝ := fun z => 0*p.σ - (p.A+p.σ)*(l.liftMap z).im - p.b*(l.liftMap z).re - p.σ*l.argument z with hB
  have cB : ContinuousOn B H := by
    have h1 := (lens_arg2 hv).1
    have h2 : ContinuousOn (fun z => (l.liftMap z).im) H := Complex.continuous_im.comp_continuousOn h3.continuousOn
    have h4 : ContinuousOn (fun z => (l.liftMap z).re) H := Complex.continuous_re.comp_continuousOn h3.continuousOn
    exact ((continuousOn_const.sub (continuousOn_const.mul h2)).sub (continuousOn_const.mul h4)).sub (continuousOn_const.mul h1)
  have e1 : coordField hWin (localCoord ((d.projected u).chart u)) (d.projected u).arg (chi (dual K)) (centeredOut (dual K) g) =
      shift (l.field p 0 (shift x c')) (-chi (dual K) * e₀ + (c + j * r) - c') := by
    have h4 : coordField hWin (localCoord ((d.projected u).chart u)) (d.projected u).arg (chi (dual K)) (centeredOut (dual K) g) =
        pullAdd hWin (fun z => l.project z + ctr u) (fun z => B z + -chi (dual K) * e₀) (centeredOut (dual K) g) := by
      refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
      · rw [hc z hz, add_comm]; rfl
      · show -chi (dual K) * (d.projected u).arg z = B z + _
        rw [he z hz, hB]; simp only [pA, pb, pσ]; ring
    rw [h4, hj l.project (fun z => B z + -chi (dual K) * e₀) dG hi (fun z hz => by rw [add_comm]; exact hV z hz) (cB.add continuousOn_const)]
    have h5 : pullAdd hWin l.project (fun z => B z + -chi (dual K) * e₀) x = shift (pullAdd hWin l.project B x) (-chi (dual K) * e₀) := by
      exact pull_ang (U := ⊤) dG hi (fun _ _ => mem_univ _) cB x _
    have h6 : l.field p 0 (shift x c') = shift (pullAdd hWin l.project B x) c' := pull_shft (U := ⊤) dG hi (fun _ _ => mem_univ _) cB x c'
    rw [h5, h6]
    rw [sh_sh, sh_sh]; congr 1; ring
  refine ⟨-(-chi (dual K) * e₀ + (c + j * r) - c' - π * chi (dual K)), ?_⟩
  rw [← sgn_shift]
  show signedIn (dual K) (coordField hWin _ _ _ _) = signedIn (dual K) (shift _ _)
  rw [e1, sh_sh]; congr 2; ring

end IGBlueprint.Lib.N69_1Fin
