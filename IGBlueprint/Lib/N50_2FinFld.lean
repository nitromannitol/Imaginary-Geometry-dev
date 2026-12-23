import IGBlueprint.Lib.N50_2FinStp
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N25_6FinCollar
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N48_1FinLens
import IGBlueprint.Lib.N48_2FinMen
import IGBlueprint.Lib.N49_1FinSur

/-!
# Node 50.2: the field of the common disk

`Frm χ m h g`: `g` is the field `h` in the coordinate `m`, with `χ` times an argument of `m'` added. `fldStep`: both fields of `FldStep` have
this form for the same map, so the difference of the two additive terms is an argument of the lift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_6Fin (argOf_mul argOf_inv)

/-- An additive term which is `χ` times an argument of the derivative. -/
def Cor (χ : ℝ) (A : ℂ → ℝ) (m : ℂ → ℂ) : Prop := ContinuousOn A H ∧ ∀ z ∈ H, ∃ α, ArgOf α (deriv m z) ∧ A z = χ * α

/-- The field `h` in the coordinate `m`. -/
def Frm {U : Window} (χ : ℝ) (m : ℂ → ℂ) (A : ℂ → ℝ) (h : Fld U) (g : HField) : Prop :=
  DifferentiableOn ℂ m H ∧ InjOn m H ∧ MapsTo m H (points U) ∧ Cor χ A m ∧ g = pullAdd hWin m A h

theorem Frm.comp {U : Window} {χ : ℝ} {m ψ : ℂ → ℂ} {A b : ℂ → ℝ} {h : Fld U} {g : HField} (F : Frm χ m A h g)
    (hd : DifferentiableOn ℂ ψ H) (hi : InjOn ψ H) (hm : MapsTo ψ H H) (hb : Cor χ b ψ) :
    Frm χ (m ∘ ψ) (fun z => A (ψ z) + b z) h (pullAdd hWin ψ b g) := by
  obtain ⟨f1, f2, f3, f4, rfl⟩ := F
  refine ⟨f1.comp hd hm, f2.comp hi hm, f3.comp hm, ⟨(f4.1.comp hd.continuousOn hm).add hb.1, fun z hz => ?_⟩,
    N4_6FieldCompose.pullAdd_comp f1 f2 f3 f4.1 hd hi hm hb.1 h⟩
  obtain ⟨α, h1, h2⟩ := f4.2 _ (hm hz)
  obtain ⟨β, h3, h4⟩ := hb.2 z hz
  refine ⟨α + β, ?_, by beta_reduce; rw [h2, h4]; ring⟩
  have e1 := (f1.differentiableAt (N29_7Fin.H_open.mem_nhds (hm hz))).hasDerivAt
  have e2 := (hd.differentiableAt (N29_7Fin.H_open.mem_nhds hz)).hasDerivAt
  rw [(e1.comp z e2).deriv]
  exact argOf_mul h1 h3

theorem cont_arg : ContinuousOn (fun z : ℂ => z.arg) H := fun z hz =>
  (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hz)))).continuousWithinAt

theorem cor_J (χ : ℝ) (n : ℤ) : Cor χ (fun z => χ * (-2 * z.arg + n * (2 * π))) (fun z : ℂ => -z⁻¹) := by
  refine ⟨continuousOn_const.mul ((continuousOn_const.mul cont_arg).add continuousOn_const), fun z hz => ⟨_, ?_, rfl⟩⟩
  have h0 : z ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) hz
  have h1 : deriv (fun z : ℂ => -z⁻¹) z = z⁻¹ * z⁻¹ := by
    refine ((hasDerivAt_inv h0).neg).deriv.trans ?_
    rw [neg_neg, sq, mul_inv]
  rw [h1]
  have h2 := argOf_inv (N25_6Fin.argOf_arg h0)
  have h3 := argOf_mul h2 h2
  refine ⟨h3.1, ?_⟩
  rw [N34_5FinDsk.cis_turn, show -2 * z.arg = -z.arg + -z.arg by ring]
  exact h3.2

/-- **The field of a lens.** -/
theorem frm_lens {k : ℝ} (hk : flowing k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (h : PlaneField) (n : ℤ) :
    ∃ A, Frm (chi k) (fun w => l.project w + z) A (-h) (-(l.unsigned k z (shift h (n * (Seed.flow k 0 0).r)))) := by
  obtain ⟨hd, -⟩ := N34_5FinDsk.lift_conf hv
  obtain ⟨hac, haa⟩ := N34_5FinDsk.arg_lens hv
  obtain ⟨e1, e2, e3⟩ := N34_5FinDsk.seed_flow k hk.1
  have hpd : DifferentiableOn ℂ l.project H := hd.cexp
  set c : ℝ := n * (Seed.flow k 0 0).r with hc
  have hcc := N48_1Fin.corr_cont hv (Seed.flow k 0 0)
  have hdz : ∀ w : ℂ, HasDerivAt (fun w : ℂ => w + z) 1 w := fun w => (hasDerivAt_id w).add_const z
  have hm : moveField ⊤ z 0 (shift h c) = moveField ⊤ z c h := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N28_2Fin.moveField_apply (N28_4Fin.maps_top z), N28_2Fin.moveField_apply (N28_4Fin.maps_top z), N25_2Pin.shift_apply, N28_2Fin.mass_bk]
    ring
  have hP : l.unsigned k z (shift h c) = pullAdd hWin (fun w => l.project w + z) (fun w => c + (0 * (Seed.flow k 0 0).σ -
      ((Seed.flow k 0 0).A + (Seed.flow k 0 0).σ) * (l.liftMap w).im - (Seed.flow k 0 0).b * (l.liftMap w).re -
        (Seed.flow k 0 0).σ * l.argument w)) h := by
    unfold Lens.unsigned Lens.field
    rw [hm]
    exact N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := ⊤) (W := hWin) (f := fun w => w + z) (a := fun _ => c)
      (fun w _ => (hdz w).differentiableAt.differentiableWithinAt)
      (add_left_injective z).injOn (fun _ _ => mem_univ _) continuousOn_const hpd hi (fun _ _ => mem_univ _) hcc h
  have hd' : DifferentiableOn ℂ (fun w => l.project w + z) H := hpd.add_const z
  have hi' : InjOn (fun w => l.project w + z) H := fun x hx y hy e => hi hx hy (add_right_cancel e)
  have hB := (continuousOn_const (c := c)).add hcc
  refine ⟨fun w => -(c + (0 * (Seed.flow k 0 0).σ -
      ((Seed.flow k 0 0).A + (Seed.flow k 0 0).σ) * (l.liftMap w).im - (Seed.flow k 0 0).b * (l.liftMap w).re -
        (Seed.flow k 0 0).σ * l.argument w)), hd', hi', fun _ _ => mem_univ _, ⟨hB.neg, fun w hw => ?_⟩, ?_⟩
  · refine ⟨(l.liftMap w).im + l.argument w + ((-n : ℤ) : ℝ) * (2 * π), ?_, ?_⟩
    · have h1 : HasDerivAt l.liftMap (deriv l.liftMap w) w := (hd.differentiableAt (N29_7Fin.H_open.mem_nhds hw)).hasDerivAt
      have h2 : HasDerivAt (fun w => l.project w + z) (Complex.exp (l.liftMap w) * deriv l.liftMap w) w := h1.cexp.add_const z
      rw [h2.deriv]
      have h3 := argOf_mul (N34_5FinDsk.argOf_exp (l.liftMap w)) (haa w hw)
      exact ⟨h3.1, by rw [N34_5FinDsk.cis_turn]; exact h3.2⟩
    · rw [e1, e2, e3, hc, show (Seed.flow k 0 0).r = _ from N29_11Fin.sd_r hk]
      push_cast
      ring
  · refine Eq.trans ?_ (N34_5FinDsk.pull_neg (U := ⊤) (V := hWin) hd' hi' (fun _ _ => mem_univ _) hB.neg h).symm
    rw [hP]; refine congrArg Neg.neg (congrArg (fun b => pullAdd hWin _ b h) (funext fun w => ?_)); exact (neg_neg _).symm

/-- **The field of a lens in the past.** -/
theorem frm_lower {k : ℝ} (hk : flowing k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (h : PlaneField) (n : ℤ) :
    ∃ A, Frm (chi k) ((fun w => l.project w + z) ∘ fun w => -w⁻¹) A (-h) (l.lowerField k z (shift h (n * (Seed.flow k 0 0).r))) := by
  obtain ⟨A, F⟩ := frm_lens hk hv hi z h n
  have h1 := F.comp N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J (cor_J (chi k) 0)
  refine ⟨_, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, Eq.trans ?_ h1.2.2.2.2⟩
  · clear h1
    set G := l.unsigned k z (shift h (n * (Seed.flow k 0 0).r)) with hG
    show pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (π - 2 * z.arg)) (-(shift G (π * chi k))) = _
    have e : -(shift G (π * chi k)) = shift (-G) (-(π * chi k)) := by
      refine N25_2.fld_ext fun φ => ?_
      rw [N25_2Pin.shift_apply]
      show -(shift G _ φ) = -(G φ) + _
      rw [N25_2Pin.shift_apply]; ring
    rw [e]
    refine (PlaneTurn.pullAdd_shift (U := hWin) (V := hWin) N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J (cor_J (chi k) 0).1
      (-(π * chi k)) (-(π * chi k)) (fun w _ => ?_) (-G)).trans ?_
    · beta_reduce; push_cast; ring
    · rw [sub_self]
      refine N25_2.fld_ext fun φ => ?_
      rw [N25_2Pin.shift_apply, zero_mul, add_zero]

theorem coverIn_mem {u v : ℂ} (hu : u ∈ H) (hv : v ∈ H) : coverIn u (pt v) ∈ half := by
  have h0 : v ≠ 0 := N43_5Fin.ne_zero_of_H hv
  have h1 : coverDisk u (pt v) = pt (cis (2 * u.arg) * Complex.exp (coverTurn v)) :=
    ite_eq_right fun e => h0 (OnePoint.coe_injective e)
  show diskToHalf u (coverDisk u (pt v)) ∈ half
  rw [h1, ← N49_1Fin.toHalf_D hu]
  refine ⟨_, ?_, rfl⟩
  show _ ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, norm_mul, N34_5FinDsk.norm_cis, one_mul, Complex.norm_exp, Real.exp_lt_one_iff]
  have h2 : (coverTurn v).re = -(v.im / Complex.normSq v) := by
    unfold coverTurn
    rw [Complex.div_re]; simp [neg_div]
  rw [h2]
  exact neg_neg_of_pos (div_pos hv (Complex.normSq_pos.2 h0))

/-- **The field step.** -/
theorem fldStep : FldStep := by
  intro d F C hK hc hS hR hF
  have hK0 : 0 < d.K := by linarith [hK.1]
  have hk : flowing d.k := N36_2Fin.flw hK.1
  have hχ : chi d.k = -chi d.K := N72_10Fin.chi_neg_dual hK0
  have hχ0 : chi d.K ≠ 0 := by have := N28_4Fin.chi_pos' hk; rw [hχ] at this; exact fun h => by rw [h] at this; simp at this
  have vC : d.C.valid := hc.2.1.1.1
  have vV : d.V.valid := hS.walls.1.1
  have iC : InjOn d.C.project H := fun x hx y hy e => by
    refine OnePoint.coe_injective (hc.2.2.2.1 (subset_closure ⟨x, hx, rfl⟩) (subset_closure ⟨y, hy, rfl⟩) ?_)
    show d.C.chartAt d.z (pt x) = d.C.chartAt d.z (pt y)
    rw [N34_5FinPrj.chartAt_pt vC _ hx, N34_5FinPrj.chartAt_pt vC _ hy, e]
  obtain ⟨A₁, F₁⟩ := frm_lens hk vC iC d.z d.b.h (d.b.ray d.i .right).groundIndex
  obtain ⟨A₂, F₂⟩ := frm_lower hk vV hS.inj d.u d.b.h (d.b.ray d.j .right).groundIndex
  -- the upper half of the two forms
  have cL := hS.bdd.lift
  have F₃ := F₂.comp (hS.bdd.conf.1) hS.bdd.conf.2.injOn (fun w hw => N48_2Fin.Fc_mem hS.bdd hw) (b := fun z => -chi d.K * N48_2Fin.Ac (cut d) z)
    ⟨continuousOn_const.mul cL.1, fun z hz => ⟨_, cL.2 z hz, by rw [hχ]⟩⟩
  have hW : ∀ w : ℂ, HasDerivAt (fun w : ℂ => w + (driver d : ℂ)) 1 w := fun w => (hasDerivAt_id w).add_const _
  have mW : MapsTo (fun w : ℂ => w + (driver d : ℂ)) H H := fun w hw => by
    show 0 < (w + (driver d : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
  have F₄ := F₃.comp (ψ := fun w : ℂ => w + (driver d : ℂ)) (b := fun _ => 0)
    (fun w _ => (hW w).differentiableAt.differentiableWithinAt) (add_left_injective _).injOn mW
    ⟨continuousOn_const, fun z _ => ⟨0, by rw [(hW z).deriv]; exact ⟨one_ne_zero, by simp [cis]⟩, by simp⟩⟩
  set M₁ : ℂ → ℂ := fun w => d.C.project w + d.z with hM₁
  set M₂ : ℂ → ℂ := (((fun w => d.V.project w + d.u) ∘ fun w => -w⁻¹) ∘ N48_2Fin.Fc (cut d)) ∘ fun w => w + (driver d : ℂ) with hM₂
  obtain ⟨A, G⟩ : ∃ A, Frm (chi d.k) M₂ A (-d.b.h) (field d) := ⟨_, F₄⟩
  set ψ := localCoord (coverIn d.q ∘ F) with hψ
  -- the lift in the half-plane
  have hU : C.U ⊆ half := (SphereTopology.isComp_subset hF.comp).trans inter_subset_left
  have key : ∀ w ∈ H, ψ w ∈ H ∧ M₁ (ψ w) = M₂ w := fun w hw => by
    obtain ⟨v, hv, e1⟩ := hU (hF.strip.1.1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩)
    obtain ⟨y, hy, e2⟩ := coverIn_mem hS.q_mem hv
    have e3 : ψ w = y := by show value (coverIn d.q (F (pt w))) = y; rw [← e1, ← e2]; rfl
    refine ⟨e3 ▸ hy, OnePoint.coe_injective ?_⟩
    rw [e3]
    show pt (d.C.project y + d.z) = pt (M₂ w)
    rw [← N34_5FinPrj.chartAt_pt vC d.z hy]
    have e4 := hF.eq (subset_closure ⟨w, hw, rfl⟩)
    show d.inC (pt y) = _
    have e5 : d.inC (pt y) = inD d (pt w) := by rw [← e4]; show _ = d.inC (coverIn d.q (F (pt w))); rw [← e1, ← e2]
    rw [e5]
    have hw' := mW hw
    have e6 : (cut d).hydroChart (pt (w + (driver d : ℂ))) = pt (N48_2Fin.Fc (cut d) (w + (driver d : ℂ))) := by
      refine (N14_2Fin.pt_value_eq fun e => ?_).symm
      have h7 := hR.2.2.2.2.2.2.2.2.2.1.1.1.2.2.1.mapsTo (show pt (w + (driver d : ℂ)) ∈ half from ⟨_, hw', rfl⟩)
      rw [e] at h7
      obtain ⟨x, -, h8⟩ := h7
      exact OnePoint.coe_ne_infty x h8
    show d.V.chartAt d.u (exchange ((cut d).hydroChart (pt (w + (driver d : ℂ))))) = _
    have h9 := N48_2Fin.Fc_mem hS.bdd hw'
    rw [e6, N6_3.exchange_pt (N43_5Fin.ne_zero_of_H h9), N34_5FinPrj.chartAt_pt vV d.u (N48_2Fin.inv_H h9)]
    rfl
  have hB : SupercriticalConformalCovariance.IsConformalBijection M₁ H (M₁ '' H) :=
    ⟨F₁.1, fun w hw => ⟨w, hw, rfl⟩, F₁.2.1, fun _ hv => hv⟩
  have hI := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hB
  have dψ : DifferentiableOn ℂ ψ H := by
    refine (hI.1.comp G.1 fun w hw => ⟨ψ w, (key w hw).1, (key w hw).2⟩).congr fun w hw => ?_
    show ψ w = Function.invFunOn M₁ H (M₂ w)
    rw [← (key w hw).2, F₁.2.1.leftInvOn_invFunOn (key w hw).1]
  have iψ : InjOn ψ H := fun x hx y hy e => G.2.1 hx hy (by rw [← (key x hx).2, ← (key y hy).2, e])
  have mψ : MapsTo ψ H H := fun w hw => (key w hw).1
  set a : ℂ → ℝ := fun z => (A₁ (ψ z) - A z) / chi d.K with ha
  have ca : ContinuousOn a H := ((F₁.2.2.2.1.1.comp dψ.continuousOn mψ).sub G.2.2.2.1.1).div_const _
  refine ⟨a, ⟨ca, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨α, h1, h2⟩ := F₁.2.2.2.1.2 _ (mψ hz)
    obtain ⟨β, h3, h4⟩ := G.2.2.2.1.2 z hz
    have e : a z = β - α := by
      show (A₁ (ψ z) - A z) / chi d.K = _
      rw [h2, h4, hχ]; field_simp; ring
    have e1 := (F₁.1.differentiableAt (N29_7Fin.H_open.mem_nhds (mψ hz))).hasDerivAt
    have e2 := (dψ.differentiableAt (N29_7Fin.H_open.mem_nhds hz)).hasDerivAt
    have e3 : deriv M₂ z = deriv M₁ (ψ z) * deriv ψ z := by
      refine (e1.comp z e2 |>.congr_of_eventuallyEq ?_).deriv
      filter_upwards [N29_7Fin.H_open.mem_nhds hz] with w hw using (key w hw).2.symm
    have e4 : deriv ψ z = deriv M₂ z / deriv M₁ (ψ z) := by rw [e3, mul_div_cancel_left₀ _ h1.1]
    rw [e, e4]
    exact N27_1Fin.argOf_div h3 h1 h1.1
  · have h1 := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) F₁.1 F₁.2.1 F₁.2.2.1 F₁.2.2.2.1.1 dψ iψ mψ
      (b := fun z => -chi d.K * a z) (continuousOn_const.mul ca) (-d.b.h)
    show pullAdd hWin ψ (fun z => -chi d.K * a z) d.g = _
    have h2 : d.g = pullAdd hWin M₁ A₁ (-d.b.h) := F₁.2.2.2.2
    rw [h2, h1, G.2.2.2.2]
    refine N14_1.pullAdd_congrOn (V := hWin) (fun z hz => (key z hz).2) (fun z hz => ?_) _
    show A₁ (ψ z) + -chi d.K * ((A₁ (ψ z) - A z) / chi d.K) = A z
    field_simp; ring

end IGBlueprint.Lib.N50_2Fin
