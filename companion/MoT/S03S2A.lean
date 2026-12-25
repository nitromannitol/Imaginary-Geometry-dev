import MoT.S03F1D

/-!
# 3.S2, part A: rules for continuous additions, restrictions and charts

Everything here is about one field. `fromC v` extends a continuous function on a set `A` by zero; so a random function
which is continuous on `A` is a random element of the Polish space `C(A, ℝ)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2

variable {U V W : Window}

/-! ## Regular distributions -/

theorem loc_cont {g : ℂ → ℝ} (hg : ContinuousOn g (points W)) : LocallyIntegrableOn g (points W) :=
  hg.locallyIntegrableOn W.isOpen.measurableSet

theorem reg_apply {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points W)) (φ : Test W) : regular W g φ = ∫ z, g z * φ z :=
  Lib.N25_2.regular_apply hg φ

theorem fext {a b : Fld W} (h : ∀ φ : Test W, a φ = b φ) : a = b := ContinuousLinearMap.ext h

theorem add_app (a b : Fld W) (φ : Test W) : (a + b) φ = a φ + b φ := rfl

theorem int_test {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points W)) (φ : Test W) : Integrable fun z => g z * φ z := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have h1 : IntegrableOn g (tsupport φ) := hg.integrableOn_compact_subset φ.tsupport_subset hK
  have hon : IntegrableOn (fun z => g z * φ z) (tsupport φ) := h1.mul_continuousOn φ.continuous.continuousOn hK
  refine hon.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem reg_add {f g : ℂ → ℝ} (hf : LocallyIntegrableOn f (points W)) (hg : LocallyIntegrableOn g (points W)) :
    regular W (fun z => f z + g z) = regular W f + regular W g := by
  refine fext fun φ => ?_
  have hs : LocallyIntegrableOn (fun z => f z + g z) (points W) := hf.add hg
  rw [add_app, reg_apply hs, reg_apply hf, reg_apply hg, ← integral_add (int_test hf φ) (int_test hg φ)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)

theorem reg_add3 {f g k : ℂ → ℝ} (hf : LocallyIntegrableOn f (points W)) (hg : LocallyIntegrableOn g (points W))
    (hk : LocallyIntegrableOn k (points W)) :
    regular W (fun z => f z + (g z + k z)) = regular W f + (regular W g + regular W k) := by
  have h : LocallyIntegrableOn (fun z => g z + k z) (points W) := hg.add hk
  rw [reg_add hf h, reg_add hg hk]

/-- Only the values on the window count. -/
theorem reg_congr {f g : ℂ → ℝ} (h : EqOn f g (points W)) : regular W f = regular W g := by
  unfold regular
  congr 1
  funext k
  refine propext (forall_congr' fun φ => ?_)
  have e : (fun z => f z * φ z) = fun z => g z * φ z := by
    funext z
    by_cases hz : z ∈ points W
    · rw [h hz]
    · rw [S03F1.test_off φ hz, mul_zero, mul_zero]
  rw [e]

theorem rest_add (hVU : V ≤ U) (a b : Fld U) : restrictField V (a + b) = restrictField V a + restrictField V b := by
  refine fext fun φ => ?_
  rw [add_app, S03F1.restrict_eval hVU, S03F1.restrict_eval hVU, S03F1.restrict_eval hVU, add_app]

theorem rest_reg (hVU : V ≤ U) {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points U)) :
    restrictField V (regular U g) = regular V g := by
  refine fext fun φ => ?_
  rw [S03F1.restrict_eval hVU, reg_apply hg, reg_apply (hg.mono_set hVU)]
  simp only [S03F1.asTest_apply hVU]

/-! ## Charts -/

theorem conf_mono {f : ℂ → ℂ} (h : Conf f V U) (hWV : W ≤ V) : Conf f W U :=
  ⟨h.diff.mono hWV, h.inj.mono hWV, h.maps.mono_left hWV⟩

theorem pull_add {f : ℂ → ℂ} (hf : Conf f V U) {b : ℂ → ℝ} (hb : ContinuousOn b (points V)) (h : Fld U) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U)) :
    pullAdd V f b (h + regular U u) = pullAdd V f b h + regular V fun z => u (f z) := by
  obtain ⟨P, -, hP, hI, -⟩ := Lib.N4_6FieldCompose.pullAdd_rule hf.diff hf.inj hf.maps hb
  have hc : ContinuousOn (fun z => u (f z)) (points V) := hu.comp hf.diff.continuousOn hf.maps
  refine fext fun φ => ?_
  rw [add_app, hP, hP, add_app, reg_apply (loc_cont hu), hI, reg_apply (loc_cont hc)]
  ring

theorem chg_add (γ : ℝ) {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    chg γ V f (h + regular U u) = chg γ V f h + regular V fun z => u (f z) := pull_add hf (hf.corr_cont γ) h hu

theorem comp_add {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    S03F1.comp V f (h + regular U u) = S03F1.comp V f h + regular V fun z => u (f z) := pull_add hf continuousOn_const h hu

theorem chg_eq (γ : ℝ) {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) :
    chg γ V f h = S03F1.comp V f h + regular V (corr γ f) := by
  refine fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  unfold chg S03F1.comp
  rw [add_app, hψ.apply hf.diff hf.inj hf.maps (hf.corr_cont γ), hψ.apply hf.diff hf.inj hf.maps continuousOn_const,
    reg_apply (loc_cont (hf.corr_cont γ))]
  simp

/-- The chart sees only the field on a window which contains its image. -/
theorem pull_rest {f : ℂ → ℂ} (hf : Conf f V W) (hWU : W ≤ U) {b : ℂ → ℝ} (hb : ContinuousOn b (points V)) (h : Fld U) :
    pullAdd V f b (restrictField W h) = pullAdd V f b h := by
  rw [← Lib.N21_2.pullAdd_id_restrict hWU, Lib.N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hWU
    continuousOn_const hf.diff hf.inj hf.maps hb]
  exact Lib.N21_2Fin.pullAdd_congr_window h (fun _ _ => rfl) fun z _ => zero_add _

theorem chg_rest (γ : ℝ) {f : ℂ → ℂ} (hf : Conf f V W) (hWU : W ≤ U) (h : Fld U) :
    chg γ V f (restrictField W h) = chg γ V f h := pull_rest hf hWU (hf.corr_cont γ) h

theorem comp_rest {f : ℂ → ℂ} (hf : Conf f V W) (hWU : W ≤ U) (h : Fld U) :
    S03F1.comp V f (restrictField W h) = S03F1.comp V f h := pull_rest hf hWU continuousOn_const h

theorem rest_chg (γ : ℝ) {f : ℂ → ℂ} (hf : Conf f V U) (hWV : W ≤ V) (h : Fld U) :
    restrictField W (chg γ V f h) = chg γ W f h :=
  Lib.N21_2.restrictField_pullAdd hWV hf.diff hf.inj hf.maps (hf.corr_cont γ) h

theorem chg_congr' (γ : ℝ) {f g : ℂ → ℂ} (h : EqOn f g (points V)) (k : Fld U) : chg γ V f k = chg γ V g k :=
  Lib.N21_2Fin.pullAdd_congr_window k h fun z hz => by unfold corr; rw [h.deriv V.isOpen hz]

theorem rest_rest (hWV : W ≤ V) (hVU : V ≤ U) (h : Fld U) : restrictField W (restrictField V h) = restrictField W h := by
  refine fext fun φ => ?_
  rw [S03F1.restrict_eval hWV, S03F1.restrict_eval hVU, S03F1.restrict_eval (hWV.trans hVU)]
  congr 1
  ext z
  rw [S03F1.asTest_apply hVU, S03F1.asTest_apply hWV, S03F1.asTest_apply (hWV.trans hVU)]

theorem corr_id (γ : ℝ) (z : ℂ) : corr γ id z = 0 := by simp [corr, deriv_id]

theorem conf_incl (h : V ≤ U) : Conf id V U := ⟨differentiableOn_id, injOn_id _, h⟩

theorem chg_incl (γ : ℝ) (hVU : V ≤ U) (h : Fld U) : chg γ V id h = restrictField V h := by
  unfold chg
  rw [Lib.N21_2Fin.pullAdd_congr_window (b := fun _ => 0) h (fun _ _ => rfl) (fun z _ => corr_id γ z),
    Lib.N21_2.pullAdd_id_restrict hVU]

/-! ## Random additions -/

theorem meas_add {S : Type} [MeasurableSpace S] {a b : S → Fld W} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun s => a s + b s :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ =>
    (Lib.N2_3R.measurable_fld_iff.1 ha φ).add (Lib.N2_3R.measurable_fld_iff.1 hb φ)

theorem meas_reg {S : Type} [MeasurableSpace S] {u : S → ℂ → ℝ} (hu : Measurable fun p : S × ℂ => u p.1 p.2)
    (hl : ∀ s, LocallyIntegrableOn (u s) (points W)) : Measurable fun s => regular W (u s) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [reg_apply (hl _)]
  have h1 : Measurable fun p : S × ℂ => u p.1 p.2 * φ p.2 := hu.mul (φ.continuous.measurable.comp measurable_snd)
  exact (h1.stronglyMeasurable.integral_prod_right').measurable

/-- A continuous function on `A`, extended by zero. -/
def fromC {A : Set ℂ} (v : C(A, ℝ)) (z : ℂ) : ℝ := if h : z ∈ A then v ⟨z, h⟩ else 0

theorem fromC_cont {A : Set ℂ} (v : C(A, ℝ)) : ContinuousOn (fromC v) A := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert v.continuous using 1
  funext z
  simp [domRestrict, fromC]

/-- The function `f`, continuous on `A`, as an element of `C(A, ℝ)`. -/
def toC {A : Set ℂ} (f : ℂ → ℝ) (h : ContinuousOn f A) : C(A, ℝ) := ⟨A.domRestrict f, h.domRestrict⟩

theorem fromC_toC {A : Set ℂ} {f : ℂ → ℝ} (h : ContinuousOn f A) : EqOn (fromC (toC f h)) f A := fun z hz => by
  simp [fromC, toC, hz, domRestrict]

theorem meas_toC {S : Type} [MeasurableSpace S] {A : Set ℂ} [LocallyCompactSpace A] {u : S → ℂ → ℝ}
    (hu : ∀ z, Measurable fun s => u s z)
    (h : ∀ s, ContinuousOn (u s) A) : Measurable fun s => toC (u s) (h s) :=
  ContinuousMap.measurable_iff_eval.2 fun z => hu z

theorem meas_fromC {A : Set ℂ} [LocallyCompactSpace A] (hA : MeasurableSet A) :
    Measurable fun p : C(A, ℝ) × ℂ => fromC p.1 p.2 := by
  have hs : MeasurableSet {p : C(A, ℝ) × ℂ | p.2 ∈ A} := measurable_snd hA
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have e : ({p : C(A, ℝ) × ℂ | p.2 ∈ A}.domRestrict fun p => fromC p.1 p.2) =
        fun p => (fun q : C(A, ℝ) × A => q.1 q.2) (p.1.1, ⟨p.1.2, p.2⟩) := by
      funext p
      have hp : p.1.2 ∈ A := p.2
      simp [domRestrict, fromC, hp]
    rw [e]
    have h1 : Measurable fun q : C(A, ℝ) × A => q.1 q.2 :=
      (continuous_eval : Continuous fun q : C(A, ℝ) × A => q.1 q.2).measurable
    exact h1.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
      ((measurable_snd.comp measurable_subtype_coe).subtype_mk))
  · have e : ({p : C(A, ℝ) × ℂ | p.2 ∈ A}ᶜ.domRestrict fun p => fromC p.1 p.2) = fun _ => 0 := by
      funext p
      have hp : p.1.2 ∉ A := p.2
      simp [domRestrict, fromC, hp]
    rw [e]; exact measurable_const

theorem meas_reg_fromC {A : Set ℂ} [LocallyCompactSpace A] (hA : MeasurableSet A) (hWA : points W ⊆ A) :
    Measurable fun v : C(A, ℝ) => regular W (fromC v) :=
  meas_reg (meas_fromC hA) fun v => loc_cont ((fromC_cont v).mono hWA)

end MoT.S03S2
