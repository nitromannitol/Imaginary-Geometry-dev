import IGBlueprint.Lib.N29_1DyadicTip
import IGBlueprint.Lib.N29_1Dyadic
import IGBlueprint.Lib.N29_2CanonicalDrift
import IGBlueprint.Lib.N29_1Sampling
import IGBlueprint.Lib.N21_3Third

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- Viewing from successive capacity origins composes exactly. The angular
normalization is invariant under the first whole-turn change. -/
theorem viewedAt_add (e : PlaneRay) (s t : ℝ) :
    (e.viewedAt s).viewedAt t = e.viewedAt (t+s) := by
  have hangle : fracTurn ((e.viewedAt s).U t) = fracTurn (e.U (t+s)) := by
    apply N24_5Scale.fracTurn_congr
    change cis (fracTurn (e.U s)+(e.U (t+s)-e.U s)) = _
    rw [N21_2.cis_add,N24_5Scale.cis_fracTurn,← N21_2.cis_add]
    congr 1
    ring
  have hU : ((e.viewedAt s).viewedAt t).U = (e.viewedAt (t+s)).U := by
    funext u
    change fracTurn ((e.viewedAt s).U t) + ((e.viewedAt s).U (u+t)-(e.viewedAt s).U t) =
      fracTurn (e.U (t+s))+(e.U (u+(t+s))-e.U (t+s))
    rw [hangle]
    simp only [PlaneRay.viewedAt,add_assoc]
    ring
  have hX : ((e.viewedAt s).viewedAt t).X = (e.viewedAt (t+s)).X := by
    funext u
    simp [PlaneRay.viewedAt,add_assoc]
  have hη : ((e.viewedAt s).viewedAt t).η = (e.viewedAt (t+s)).η := by
    funext u
    simp only [PlaneRay.viewedAt,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,← neg_add,add_assoc]
  cases e
  simp only [PlaneRay.viewedAt] at *
  congr

/-- A normalized ray re-viewed at time zero is itself. -/
theorem viewedAt_zero {e : PlaneRay} (he : e.normalized) : e.viewedAt 0 = e := by
  cases e
  simp [PlaneRay.normalized,PlaneRay.viewedAt] at he ⊢
  exact funext fun u => by rw [← he]; ring

theorem ae_planeVersion_iterate {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (n : ℕ) :
    ∀ᵐ y ∂wpField p.r, F ((dyadicField p)^[n] y) = (F y).viewedAt (n*Real.log 2) := by
  have hD : MeasurePreserving (dyadicField p) (wpField p.r) (wpField p.r) :=
    ⟨N24_5.measurable_inChart_scale (N21_2.seed_r_pos hp) two_ne_zero _,wpField_map_dyadic hp hInv⟩
  have hdy := ae_planeVersion_dyadic hp hF hInv
  induction n with
  | zero =>
    filter_upwards [ae_planeVersion_of_property hp hF ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => h.2.2)]
      with y hy
    simpa using (viewedAt_zero hy).symm
  | succ n ih =>
    have hdy' : ∀ᵐ y ∂wpField p.r, F (dyadicField p ((dyadicField p)^[n] y)) =
        dyadicRay (F ((dyadicField p)^[n] y)) := by
      apply ae_of_ae_map (hD.iterate n).measurable.aemeasurable (p := fun y => F (dyadicField p y) = dyadicRay (F y))
      rwa [(hD.iterate n).map_eq]
    filter_upwards [ih,hdy'] with y h hy
    rw [Function.iterate_succ_apply',hy,h]
    unfold dyadicRay
    rw [viewedAt_add]
    congr 1
    push_cast
    ring

theorem dyadic_iterate_raise {p : Seed} (hp : p.good) (d : ℝ) (n : ℕ) (y : WPField p.r) :
    (dyadicField p)^[n] (y.raise d) = ((dyadicField p)^[n] y).raise d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,dyadicField_raise hp]

/-- The raw turn removed by reducing the driver at a new capacity origin. -/
def rawTurn (e : PlaneRay) (s : ℝ) : ℤ := ⌊(fracTurn (e.U s)-e.U s)/fullTurn⌋

theorem rawTurn_eq {e : PlaneRay} (he : e.generated) (s : ℝ) :
    fracTurn (e.U s) = e.U s+(rawTurn e s : ℝ)*fullTurn ∧
      ∀ t, (e.viewedAt s).tipLog t = deck (rawTurn e s) (e.tipLog (t+s)-s) := by
  obtain ⟨k,hk,ht⟩ := tipLog_viewedAt he s
  have hP : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hh : rawTurn e s = k := by
    unfold rawTurn
    rw [hk,add_sub_cancel_left,mul_div_cancel_right₀ _ hP,Int.floor_intCast]
  rw [hh]
  exact ⟨hk,ht⟩

theorem measurable_rawTurn {Ω : Type} [MeasurableSpace Ω] {e : Ω → PlaneRay}
    (he : Measurable e) (s : ℝ) : Measurable fun ω => rawTurn (e ω) s := by
  have hU := (measurable_pi_apply s).comp (N21_3.measurable_planeU.comp he)
  unfold rawTurn fracTurn
  exact ((Complex.measurable_arg.comp (N21_3.continuous_cis.measurable.comp hU)).sub hU).div_const _ |>.floor

end IGBlueprint.Lib.N29_1
