import IGBlueprint.Lib.PrintedP8bTop
import IGBlueprint.Lib.N29_12FinTwo
import IGBlueprint.Lib.N46_2FinLocG

/-!
The interaction rule for `A = 0`: the field near the two walks, matched with a plane field.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedIV.Zero

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin

/-! ### The plane seed -/

theorem sd_A {k : ℝ} (hk : 0 < k) : (sd k).A = 0 := by
  have h : √k * √k = k := Real.mul_self_sqrt hk.le
  have h0 : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  show ((2 - k + fullTurn * 0 / lam k) + 2) * lam k / fullTurn - chi k = 0
  simp only [fullTurn, lam, chi, InteractingSLE.sleLambda, QuantumZipper.chiC, mul_zero, zero_div,
    add_zero]
  field_simp
  linear_combination h

theorem sd_b (k : ℝ) : (sd k).b = 0 := rfl

theorem sd_r {p : Seed} (hq : 0 < p.q) (hA : p.A = 0) : (sd p.q).r = p.r := by
  have h1 := sd_A hq
  change (sd p.q).r / fullTurn - chi p.q = 0 at h1
  change p.r / fullTurn - chi p.q = 0 at hA
  have h2 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  exact (div_left_inj' h2).1 (by linarith)

/-! ### Fields -/

/-- The logarithmic singularity of the boundary data at the origin. -/
def lw (b : ℝ) : ℂ → ℝ := fun w => -b * Real.log ‖w‖

theorem lw_cont (b : ℝ) : ContinuousOn (lw b) {0}ᶜ :=
  continuousOn_const.mul
    (continuous_norm.continuousOn.log fun _ hw => norm_ne_zero_iff.2 hw)

theorem lw_li (b : ℝ) {V : Window} (h0 : (0 : ℂ) ∉ points V) :
    LocallyIntegrableOn (lw b) (points V) :=
  ((lw_cont b).mono fun _ hw h => h0 (h ▸ hw)).locallyIntegrableOn V.isOpen.measurableSet

theorem restrict_add {U V : Window} (hV : V ≤ U) (h k : Fld U) :
    restrictField V (h + k) = restrictField V h + restrictField V k := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  change restrictField V (h + k) φ = restrictField V h φ + restrictField V k φ
  rw [Lib.N4_7.restrictField_apply hV, Lib.N4_7.restrictField_apply hV,
    Lib.N4_7.restrictField_apply hV]
  rfl

/-- The field `h` with the singularity added is the plane field `g` on `V`. -/
def Match (p : Seed) {U : Window} (V : Window) (h : Fld U) (g : PlaneField) : Prop :=
  fieldCongr p.r (restrictField V h + regular V (lw p.b)) (restrictField V g)

theorem Match.mono {p : Seed} {U V V' : Window} {h : Fld U} {g : PlaneField} (M : Match p V h g)
    (hV : V' ≤ V) (hVU : V ≤ U) (h0 : (0 : ℂ) ∉ points V) : Match p V' h g := by
  have := fc_restrict hV M
  rwa [restrict_add hV, Lib.N21_2Fin.restrict_restrict hV hVU,
    Lib.N21_2Fin.restrict_restrict hV le_top, Lib.N4_1.restrictField_regular hV (lw_li _ h0)]
    at this

theorem sheet_field {p : Seed} {U V : Window} (hA : p.A = 0) {l : Sheet} (hz : l.z = 0)
    (hl : l.over V) (h : Fld U) :
    l.field V p h = restrictField V h + regular V (lw p.b) := by
  unfold Sheet.field
  congr 1
  refine regular_congr fun w hw => ?_
  have e : Complex.exp (l.log w) = w := by rw [hl.2 w hw, hz, sub_zero]
  have e' : Real.log ‖w‖ = (l.log w).re := by
    conv_lhs => rw [← e]
    rw [Complex.norm_exp, Real.log_exp]
  simp only [Sheet.insertion, lw, hA, e']
  ring

theorem sheet_field_sd {k : ℝ} (hk : 0 < k) {U V : Window} (l : Sheet) (h : Fld U) :
    l.field V (sd k) h = restrictField V h := by
  have e : l.insertion (sd k) = fun _ => (0 : ℝ) := by
    funext w
    simp [Sheet.insertion, sd_A hk, sd_b]
  rw [Sheet.field, e, Lib.N25_2.regular_zero, add_zero]

theorem fits_sd {k : ℝ} (hk : 0 < k) (g : PlaneField) (L : Lab) : Fits k (sd k) g L g := by
  unfold Fits
  rw [sheet_field_sd hk]
  exact fc_refl _ _

/-- An independent smooth shift of the plane field keeps null sets. -/
theorem ae_slide {p : Seed} (hp : p.good) (ψ : PlaneTest) {Q : PlaneField → Prop}
    (hQ : ∀ᵐ H ∂plaw p, Q H) :
    ∀ᵐ H ∂plaw p, Q (reduceField p.r (H + regular ⊤ ψ)).rep := by
  have hr := Lib.N21_2.seed_r_pos hp
  have e : plaw p = (wpField p.r).map ModField.rep := Lib.N30_3FinSh.plane_law hr
  rw [e] at hQ ⊢
  have h1 : ∀ᵐ g ∂wpField p.r, Q g.rep :=
    ae_of_ae_map (Lib.N21_2.measurable_rep hr).aemeasurable hQ
  have h2 := Lib.N46_2Fin.ae_add hr ψ h1
  have e2 : ((wpField p.r).map ModField.rep).map (reduceField p.r) = wpField p.r := by
    rw [Measure.map_map (Lib.N21_2.measurable_reduce _) (Lib.N21_2.measurable_rep hr)]
    have : reduceField (U := ⊤) p.r ∘ ModField.rep = id :=
      funext fun g => (Lib.N25_2Pin.rep_spec Lib.N46_2Fin.top_ne hr g).1
    rw [this, Measure.map_id]
  rw [← e2] at h2
  refine (ae_of_ae_map (Lib.N21_2.measurable_reduce _).aemeasurable h2).mono fun H hH => ?_
  have : Lib.N46_2Fin.add ψ (reduceField p.r H) = reduceField p.r (H + regular ⊤ ψ) := by
    obtain ⟨j, hj⟩ := Lib.N25_2Pin.reduce_eq_iff.1
      (Lib.N25_2Pin.rep_spec Lib.N46_2Fin.top_ne hr (reduceField p.r H)).1
    show reduceField p.r ((reduceField p.r H).rep + regular ⊤ ψ) = _
    exact Lib.N25_2Pin.reduce_eq_iff.2
      ⟨j, (congrArg (· + regular ⊤ ⇑ψ) hj).trans (Lib.N22_1Fin.shift_add _ _ _).symm⟩
  rwa [this] at hH

end IGBlueprint.PrintedIV.Zero
