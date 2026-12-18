import IGBlueprint.Lib.N29_1CutBankCovariance
import IGBlueprint.Lib.N29_1BankTelescope

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The actual dyadic dilation of the regular representative, before removal
of the integer height offset. -/
def scaledRepresentative (p : Seed) (y : WPField p.r) : PlaneField :=
  pullAdd ⊤ (fun z : ℂ => 2*z) (fun _ => -p.b*Real.log 2) y.rep

def scaledOffset (p : Seed) (y : WPField p.r) : ℤ := ⌊scaledRepresentative p y (unitTest ⊤)/p.r⌋

/-- Actual scaled fields of the two angular representatives differ by the
same height increment, corrected by the two section offsets. -/
theorem scaledOffset_raise {p : Seed} (hp : p.good) (y : WPField p.r) (d : ℝ) :
    scaledOffset p (y.raise d)+angleOffset p d y = scaledOffset p y+angleOffset p d (dyadicField p y) := by
  let k := angleOffset p d y
  let S := fun H : PlaneField => pullAdd ⊤ (fun z : ℂ => 2*z) (fun _ => -p.b*Real.log 2) H
  have hs (H : PlaneField) (c : ℝ) : S (shift H c) = shift (S H) c := by
    have hd : DifferentiableOn ℂ (fun z : ℂ => 2*z) (points (⊤ : Window)) :=
      (differentiable_id.const_mul (2 : ℂ)).differentiableOn
    have hi : InjOn (fun z : ℂ => 2*z) (points (⊤ : Window)) := fun _ _ _ _ h => mul_left_cancel₀ two_ne_zero h
    have h := PlaneTurn.pullAdd_shift hd hi (fun _ _ => mem_univ _) (continuousOn_const (c := -p.b*Real.log 2)) c 0
      (fun _ _ => (sub_zero _).symm) H
    simpa only [S,sub_zero] using h
  have he := congrArg S (rep_raise_shift hp d y)
  change S (shift (y.raise d).rep ((k : ℝ)*p.r)) = S (shift y.rep d) at he
  rw [hs,hs] at he
  have hfloor := congrArg (fun H : PlaneField => ⌊H (unitTest ⊤)/p.r⌋) he
  have h1 : ⌊shift (S (y.raise d).rep) ((k : ℝ)*p.r) (unitTest ⊤)/p.r⌋ = scaledOffset p (y.raise d)+k := by
    rw [N21_2.shift_apply,N21_2.mass_unitTest,mul_one,add_div,mul_div_cancel_right₀ _ (N21_2.seed_r_pos hp).ne',Int.floor_add_intCast]
    rfl
  have h2 : ⌊shift (S y.rep) d (unitTest ⊤)/p.r⌋ = scaledOffset p y+angleOffset p d (dyadicField p y) := floor_shift_eq hp (S y.rep) d
  rw [h1,h2] at hfloor
  exact hfloor

/-- The actual late bank limit is read using the same normalized canonical
section as the initial one, with the precise dilation and driver-turn offsets. -/
theorem dyadic_bank_limits {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (hgen : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ (F y).normalized)
    (J : WPField p.r → ℤ) (B : ℕ → PlaneRay × PlaneField → ℝ)
    (hBe : ∀ n e (he : e.generated) H, B n (e,H) = selectedBankRead p n (⟨e,he⟩,H))
    (hlim : ∀ᵐ y ∂wpField p.r, Tendsto (fun n => B n (F y,y.rep)) atTop (𝓝 ((J y : ℝ)*p.r))) :
    ∀ᵐ y ∂wpField p.r,
      Tendsto (fun n => cutBankRead p (F y) 0 y.rep n) atTop (𝓝 ((J y : ℝ)*p.r)) ∧
      Tendsto (fun n => cutBankRead p (F y) (Real.log 2) y.rep n) atTop
        (𝓝 (((J (dyadicField p y) : ℝ)+(scaledOffset p y : ℝ))*p.r +
          (fracTurn ((F y).U (Real.log 2))-(F y).U (Real.log 2))*(p.r/fullTurn))) := by
  let D := dyadicField p
  let c := Real.log 2
  have hDm : Measurable D := N24_5.measurable_inChart_scale (N21_2.seed_r_pos hp) two_ne_zero _
  have hDlaw := wpField_map_dyadic hp hInv
  have hlate : ∀ᵐ y ∂wpField p.r, Tendsto (fun n => B n (F (D y),(D y).rep)) atTop (𝓝 ((J (D y) : ℝ)*p.r)) := by
    refine ae_of_ae_map hDm.aemeasurable (p := fun y => Tendsto (fun n => B n (F y,y.rep)) atTop (𝓝 ((J y : ℝ)*p.r))) ?_
    rwa [hDlaw]
  filter_upwards [hgen,hlim,hlate,ae_planeVersion_dyadic hp hF hInv] with y ⟨he,hN⟩ h0 h1 hdy
  let e := F y
  let e' := e.viewedAt c
  have he' := N24_5Scale.viewedAt_generated c he
  have heq : F (D y) = e' := hdy
  constructor
  · refine h0.congr' (Eventually.of_forall fun n => ?_)
    change B n (e,y.rep) = cutBankRead p e 0 y.rep n
    rw [cutBankRead_zero he hN,hBe n e he y.rep]
  · let G := scaledRepresentative p y
    let m := scaledOffset p y
    have hscale : G = pullAdd ⊤ (fun z : ℂ => (Real.exp c : ℂ)*z) (fun _ => -p.b*c) y.rep := by
      dsimp [G,scaledRepresentative,c]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rfl
    have hrep : shift (D y).rep ((m : ℝ)*p.r) = G := rep_actual_shift hp G
    rw [heq] at h1
    have hread : Tendsto (fun n => selectedBankRead p n (⟨e',he'⟩,(D y).rep)) atTop (𝓝 ((J (D y) : ℝ)*p.r)) :=
      h1.congr' (Eventually.of_forall fun n => hBe n e' he' (D y).rep)
    have hshift := selectedBankRead_shift hp e' he' (D y).rep ((m : ℝ)*p.r)
    rw [hrep] at hshift
    have hcut := cutBankRead_viewedAt hp he c y.rep
    rw [← hscale] at hcut
    have hl := (hread.add_const ((m : ℝ)*p.r)).add_const ((fracTurn (e.U c)-e.U c)*(p.r/fullTurn))
    have ht := hl.congr' (show ∀ᶠ n in atTop,
      selectedBankRead p n (⟨e',he'⟩,(D y).rep)+(m : ℝ)*p.r+(fracTurn (e.U c)-e.U c)*(p.r/fullTurn) =
        cutBankRead p e c y.rep n from by
      filter_upwards [hshift,hcut] with n hs hc
      rw [← hs,← hc])
    simpa only [add_mul,D,e,c,m] using ht

/-- Equality of the actual bank limits at the two cuts makes the two relative
normalized driver offsets equal after adding the common-field section shifts. -/
theorem relative_driver_of_bank_equality {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (J : WPField p.r → ℤ) (d : ℝ)
    (h : ∀ᵐ y ∂wpField p.r,
      (J y : ℝ)*p.r = ((J (dyadicField p y) : ℝ)+(scaledOffset p y : ℝ))*p.r +
        (fracTurn ((F y).U (Real.log 2))-(F y).U (Real.log 2))*(p.r/fullTurn)) :
    ∀ᵐ y ∂wpField p.r,
      let e := F y
      let f := F (y.raise d)
      let c := Real.log 2
      let j := J (y.raise d)+angleOffset p d y
      let j' := J ((dyadicField p y).raise d)+angleOffset p d (dyadicField p y)
      fracTurn (e.U c)+(J (dyadicField p y) : ℝ)*fullTurn-(e.U c+(J y : ℝ)*fullTurn) =
        fracTurn (f.U c)+(j' : ℝ)*fullTurn-(f.U c+(j : ℝ)*fullTurn) := by
  have hR := ae_of_ae_map (measurable_modField_raise (N21_2.seed_r_pos hp) d).aemeasurable
    (p := fun y => (J y : ℝ)*p.r = ((J (dyadicField p y) : ℝ)+(scaledOffset p y : ℝ))*p.r +
        (fracTurn ((F y).U (Real.log 2))-(F y).U (Real.log 2))*(p.r/fullTurn))
    (by rwa [wpField_map_raise hp d])
  filter_upwards [h,hR] with y h0 h1
  have hTurn : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hr := (N21_2.seed_r_pos hp).ne'
  have hdriver {z : WPField p.r} (hz : (J z : ℝ)*p.r = ((J (dyadicField p z) : ℝ)+(scaledOffset p z : ℝ))*p.r+
        (fracTurn ((F z).U (Real.log 2))-(F z).U (Real.log 2))*(p.r/fullTurn)) :
      fracTurn ((F z).U (Real.log 2))+(J (dyadicField p z) : ℝ)*fullTurn-
        ((F z).U (Real.log 2)+(J z : ℝ)*fullTurn) = -(scaledOffset p z : ℝ)*fullTurn := by
    field_simp [hTurn,hr] at hz
    linear_combination -hz
  have h0' := hdriver h0
  have h1' := hdriver h1
  rw [dyadicField_raise hp d y] at h1'
  have hm := congrArg (fun j : ℤ => (j : ℝ)) (scaledOffset_raise hp y d)
  push_cast at hm ⊢
  push_cast
  linear_combination h0'-h1'+fullTurn*hm

end IGBlueprint.Lib.N29_1
