import IGBlueprint.Lib.N50_2FinGbg
import IGBlueprint.Lib.N50_2FinFld

/-!
# Node 50.2, `LaterStep` and `InnerStep`: the fields of the lenses, explicitly

`frm_lens_ex`, `frm_lower_ex`: `frm_lens`, `frm_lower` of `N50_2FinFld` with the additive term written out. `cor_quot`: the difference of two additive
terms is an argument of the change of coordinates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_6Fin (argOf_mul argOf_inv)

/-- The angle of the field of a lens. -/
def phs (l : Lens) (w : ℂ) : ℝ := (l.liftMap w).im + l.argument w

/-- **The field of a lens**, explicitly. -/
theorem frm_lens_ex {k : ℝ} (hk : flowing k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (h : PlaneField) (n : ℤ) :
    Frm (chi k) (fun w => l.project w + z) (fun w => chi k * (phs l w - n * (2 * π))) (-h) (-(l.unsigned k z (shift h (n * (Seed.flow k 0 0).r)))) := by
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
  have hAe : ∀ w, chi k * (phs l w - n * (2 * π)) = -(c + (0 * (Seed.flow k 0 0).σ -
      ((Seed.flow k 0 0).A + (Seed.flow k 0 0).σ) * (l.liftMap w).im - (Seed.flow k 0 0).b * (l.liftMap w).re -
        (Seed.flow k 0 0).σ * l.argument w)) := fun w => by
    rw [e1, e2, e3, hc, show (Seed.flow k 0 0).r = _ from N29_11Fin.sd_r hk]
    unfold phs
    ring
  refine ⟨hd', hi', fun _ _ => mem_univ _, ⟨hB.neg.congr fun w _ => hAe w, fun w hw => ?_⟩, ?_⟩
  · refine ⟨(l.liftMap w).im + l.argument w + ((-n : ℤ) : ℝ) * (2 * π), ?_, ?_⟩
    · have h1 : HasDerivAt l.liftMap (deriv l.liftMap w) w := (hd.differentiableAt (N29_7Fin.H_open.mem_nhds hw)).hasDerivAt
      have h2 : HasDerivAt (fun w => l.project w + z) (Complex.exp (l.liftMap w) * deriv l.liftMap w) w := h1.cexp.add_const z
      rw [h2.deriv]
      have h3 := argOf_mul (N34_5FinDsk.argOf_exp (l.liftMap w)) (haa w hw)
      exact ⟨h3.1, by rw [N34_5FinDsk.cis_turn]; exact h3.2⟩
    · unfold phs; push_cast; ring
  · have e : (fun w => chi k * (phs l w - n * (2 * π))) = _ := funext hAe
    rw [e]
    refine Eq.trans ?_ (N34_5FinDsk.pull_neg (U := ⊤) (V := hWin) hd' hi' (fun _ _ => mem_univ _) hB.neg h).symm
    rw [hP]; refine congrArg Neg.neg (congrArg (fun b => pullAdd hWin _ b h) (funext fun w => ?_)); exact (neg_neg _).symm

theorem Frm.congr {U : Window} {χ : ℝ} {m m' : ℂ → ℂ} {A A' : ℂ → ℝ} {h : Fld U} {g : HField} (F : Frm χ m A h g) (hm : EqOn m' m H) (hA : EqOn A' A H) :
    Frm χ m' A' h g := by
  obtain ⟨f1, f2, f3, f4, rfl⟩ := F
  refine ⟨f1.congr hm, f2.congr hm.symm, fun z hz => by rw [hm hz]; exact f3 hz, ⟨f4.1.congr hA, fun z hz => ?_⟩,
    N14_1.pullAdd_congrOn (V := hWin) hm.symm hA.symm h⟩
  obtain ⟨α, h1, h2⟩ := f4.2 z hz
  exact ⟨α, by rw [(hm.eventuallyEq_of_mem (N29_7Fin.H_open.mem_nhds hz)).deriv_eq]; exact h1, (hA hz).trans h2⟩

/-- **The field of a lens in the past**, explicitly. -/
theorem frm_lower_ex {k : ℝ} (hk : flowing k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (h : PlaneField) (n : ℤ) :
    Frm (chi k) ((fun w => l.project w + z) ∘ fun w => -w⁻¹) (fun w => chi k * (phs l (-w⁻¹) - n * (2 * π) - 2 * w.arg)) (-h)
      (l.lowerField k z (shift h (n * (Seed.flow k 0 0).r))) := by
  have F := frm_lens_ex hk hv hi z h n
  have h1 := F.comp N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J (cor_J (chi k) 0)
  have h2 := h1.congr (m' := (fun w => l.project w + z) ∘ fun w => -w⁻¹) (A' := fun w => chi k * (phs l (-w⁻¹) - n * (2 * π) - 2 * w.arg))
    (fun _ _ => rfl) (fun w _ => by
      show chi k * (phs l (-w⁻¹) - n * (2 * π) - 2 * w.arg) = chi k * (phs l (-w⁻¹) - n * (2 * π)) + chi k * (-2 * w.arg + ((0 : ℤ) : ℝ) * (2 * π))
      push_cast; ring)
  refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, Eq.trans ?_ h2.2.2.2.2⟩
  clear h1 h2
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

/-- **The difference of two additive terms.** -/
theorem cor_quot {χ : ℝ} (hχ : χ ≠ 0) {N₁ N₂ m : ℂ → ℂ} {A₁ A₂ : ℂ → ℝ} (h1 : DifferentiableOn ℂ N₁ H) (hm : DifferentiableOn ℂ m H)
    (hmm : MapsTo m H H) (e : ∀ z ∈ H, N₁ (m z) = N₂ z) (c1 : Cor χ A₁ N₁) (c2 : Cor χ A₂ N₂) : Lift H m (fun z => (A₂ z - A₁ (m z)) / χ) := by
  refine ⟨(c2.1.sub (c1.1.comp hm.continuousOn hmm)).div_const _, fun z hz => ?_⟩
  obtain ⟨α, k1, k2⟩ := c1.2 _ (hmm hz)
  obtain ⟨β, k3, k4⟩ := c2.2 z hz
  have ea : (A₂ z - A₁ (m z)) / χ = β - α := by rw [k2, k4]; field_simp
  have e1 := (h1.differentiableAt (N29_7Fin.H_open.mem_nhds (hmm hz))).hasDerivAt
  have e2 := (hm.differentiableAt (N29_7Fin.H_open.mem_nhds hz)).hasDerivAt
  have e3 : deriv N₂ z = deriv N₁ (m z) * deriv m z := by
    refine (e1.comp z e2 |>.congr_of_eventuallyEq ?_).deriv
    filter_upwards [N29_7Fin.H_open.mem_nhds hz] with w hw using (e w hw).symm
  have e4 : deriv m z = deriv N₂ z / deriv N₁ (m z) := by rw [e3, mul_div_cancel_left₀ _ k1.1]
  show ArgOf ((A₂ z - A₁ (m z)) / χ) (deriv m z)
  rw [ea, e4]
  exact N27_1Fin.argOf_div k3 k1 k1.1

/-- **One field in two coordinates.** -/
theorem frm_quot {U : Window} {χ : ℝ} (hχ : χ ≠ 0) {N₁ N₂ m : ℂ → ℂ} {A₁ A₂ : ℂ → ℝ} {h : Fld U} {g₁ g₂ : HField} (F₁ : Frm χ N₁ A₁ h g₁)
    (F₂ : Frm χ N₂ A₂ h g₂) (hm : DifferentiableOn ℂ m H) (hmi : InjOn m H) (hmm : MapsTo m H H) (e : ∀ z ∈ H, N₁ (m z) = N₂ z) :
    Lift H m (fun z => (A₂ z - A₁ (m z)) / χ) ∧ g₂ = pullAdd hWin m (fun z => A₂ z - A₁ (m z)) g₁ := by
  refine ⟨cor_quot hχ F₁.1 hm hmm e F₁.2.2.2.1 F₂.2.2.2.1, ?_⟩
  have h1 := N4_6FieldCompose.pullAdd_comp (U := U) (V := hWin) (W := hWin) F₁.1 F₁.2.1 F₁.2.2.1 F₁.2.2.2.1.1 hm hmi hmm
    (b := fun z => A₂ z - A₁ (m z)) (F₂.2.2.2.1.1.sub (F₁.2.2.2.1.1.comp hm.continuousOn hmm)) h
  rw [F₁.2.2.2.2, h1, F₂.2.2.2.2]
  refine N14_1.pullAdd_congrOn (V := hWin) (fun z hz => (e z hz).symm) (fun z hz => ?_) _
  show A₂ z = A₁ (m z) + (A₂ z - A₁ (m z))
  ring

end IGBlueprint.Lib.N50_2Fin
