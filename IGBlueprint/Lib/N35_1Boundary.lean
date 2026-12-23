import IGBlueprint.Lib.N35_1BranchScaled
import IGBlueprint.Lib.N35_1Dense
import IGBlueprint.Lib.N35_1Invert
import IGBlueprint.Lib.N34_2_Restore
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N35_1Reverse
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N34_3_BranchEnds
import IGBlueprint.Lib.N34_3_Future
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N8_2Cap
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.N72_10Scalar
import IGBlueprint.Lib.N28_4PathLimit
import IGBlueprint.Lib.N21_3Ray
import IGBlueprint.Lib.N9_8D
import IGBlueprint.S32Walls
import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.N26_1Posterior
import IGBlueprint.Lib.N4_6PullCongr

/-! Node 35.1: the branch of a visited label stays outside the disk, and its image stays in the
past of the growth. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

/-- All exit paths of the branches from the seeds. -/
def branch351 (Y : OpenPath) : Set ℂ := ⋃ n, (Y n).finiteTrace

/-! ### The inverted field -/

/-- **The inverted field of the whole plane is the inversion of the field.** -/
theorem ae_inverted (p : Seed) (hp : p.good) :
    ∀ᵐ h ∂wpField p.r, (invertedField p h).part deletedPlane
      = reduceField p.r
          (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-h.rep)) := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hne : (points deletedPlane).Nonempty := ⟨1, by rw [points_deletedPlane]; simp⟩
  have htop : (points (⊤ : IGBlueprint.Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨φd, hφd⟩ := Lib.N30_2BoundaryHilbertSchmidt.exists_unit_anchor hne
  obtain ⟨R, hR, hback, hchar⟩ := N34_2.Restore p hp
  obtain ⟨hY, hlaw⟩ := inversion_law hr (p.σ*π)
  set Y : WPField p.r → ModField deletedPlane p.r := fun h => reduceField p.r
    (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-h.rep)) with hYd
  have hpart : Measurable (fun h : WPField p.r => h.part deletedPlane) :=
    measurable_mod_part hr le_top htop
  have hrep : Measurable (fun y : ModField deletedPlane p.r => y.rep) :=
    Lib.N29_1.measurable_rep_window (U := deletedPlane) hne hr
  have hS : MeasurableSet {y : ModField deletedPlane p.r | (R y).part deletedPlane = y} := by
    have e : {y : ModField deletedPlane p.r | (R y).part deletedPlane = y}
        = {y | ((R y).part deletedPlane).rep = y.rep} := by
      ext y
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [mem_setOf_eq] at h ⊢
        rw [h]
      · have h' := congrArg (reduceField p.r) h
        rwa [(Lib.N21_2.rep_spec_window hr hφd _).1,
          (Lib.N21_2.rep_spec_window hr hφd _).1] at h'
    rw [e]
    exact N26_1.measurableSet_fld_eq (hrep.comp (hpart.comp hR)) hrep
  have hS' : ∀ᵐ y ∂(wpField p.r).map Y, (R y).part deletedPlane = y := by
    rw [hlaw, ae_map_iff hpart.aemeasurable hS]
    filter_upwards [hback] with h hh
    rw [hh]
  have hmap : (wpField p.r).map (fun h => R (Y h)) = wpField p.r := by
    rw [show (fun h => R (Y h)) = R ∘ Y from rfl, ← Measure.map_map hR hY, hlaw,
      Measure.map_map hR hpart]
    have : (R ∘ fun h : WPField p.r => h.part deletedPlane) =ᵐ[wpField p.r] id := hback
    rw [Measure.map_congr this, Measure.map_id]
  have hreg : ∀ᵐ h ∂wpField p.r, NegSobolev (1/8) (R (Y h)).rep := by
    have h := N34_2.WholeRegular p hp
    rw [← hmap] at h
    exact ae_of_ae_map (hR.comp hY).aemeasurable h
  filter_upwards [hreg, ae_of_ae_map hY.aemeasurable hS'] with h hh hs
  have := hchar h (R (Y h)) hh hs
  rw [this]
  exact hs

/-! ### Pullbacks -/

private theorem neg_pullAdd {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) (h : Fld U) :
    -(pullAdd V f b h) = pullAdd V f (fun z => -b z) (-h) := by
  obtain ⟨P, -, hP⟩ := PlaneTurn.pullAdd_formula hd hi hm
  refine DFunLike.ext _ _ fun φ => ?_
  have e : (∫ z, (-b z) * φ z) = -(∫ z, b z * φ z) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun z => neg_mul _ _)
  rw [hP (fun z => -b z) hb.neg (-h) φ, e]
  change -(pullAdd V f b h φ) = -(h (P φ)) + -(∫ z, b z * φ z)
  rw [hP b hb h φ]
  ring

private theorem reduce_shift {U : Window} (r : ℝ) (g : Fld U) (j : ℤ) :
    reduceField r (shift g (j*r)) = reduceField r g :=
  (Quot.sound (r := fieldCongr r) ⟨j, rfl⟩).symm

private theorem reduce_pullAdd_congr {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ} {r : ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) {g g' : Fld U}
    (h : reduceField r g = reduceField r g') :
    reduceField r (pullAdd V f b g) = reduceField r (pullAdd V f b g') := by
  obtain ⟨j, hj⟩ := N21_2.reduce_eq_iff_window.1 h
  rw [hj, N21_2.pullAdd_shift_window hd hi hm hb, reduce_shift]

private theorem reduce_neg_congr {U : Window} {r : ℝ} {g g' : Fld U}
    (h : reduceField r g = reduceField r g') : reduceField r (-g) = reduceField r (-g') := by
  obtain ⟨j, hj⟩ := N21_2.reduce_eq_iff_window.1 h
  have e : -g' = shift (-g) (((-j : ℤ) : ℝ)*r) := by
    refine DFunLike.ext _ _ fun φ => ?_
    change -(g' φ) = shift (-g) (((-j : ℤ) : ℝ)*r) φ
    rw [hj, N21_2.shift_apply_window, N21_2.shift_apply_window]
    change -(g φ + _) = -(g φ) + _
    push_cast
    ring
  rw [e, reduce_shift]

private theorem pullAdd_restrictField {U V W : Window} {f : ℂ → ℂ} {b : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W))
    (hm : MapsTo f (points W) (points V)) (hb : ContinuousOn b (points W)) (hVU : V ≤ U)
    (g : Fld U) : pullAdd W f b (restrictField V g) = pullAdd W f b g := by
  rw [← N21_2.pullAdd_id_restrict hVU,
    N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) (fun z hz => hVU hz)
      continuousOn_const hd hi hm hb]
  simp only [Function.id_comp, zero_add]

/-! ### The local field on the two sides -/

/-- The local field near the seed, read from a field on a window of the disk. -/
private def localOf (r : ℝ) (A O : Window) (f : ℂ → ℂ) (c : ℝ) (g : Fld A) : ModField O r :=
  reduceField r (pullAdd O f (fun _ => c) (-g))

private theorem measurable_localOf (r : ℝ) {A O : Window} {f : ℂ → ℂ} (c : ℝ)
    (hd : DifferentiableOn ℂ f (points O)) (hi : InjOn f (points O))
    (hm : MapsTo f (points O) (points A)) : Measurable (localOf r A O f c) := by
  have hneg : Measurable (fun g : Fld A => -g) := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    exact (N25_2.measurable_eval φ).neg
  have hred : Measurable (reduceField (U := O) r) := fun _ h => h
  exact hred.comp ((N25_6.measurable_pullAdd_window (b := fun _ => c) hd hi hm
    continuousOn_const).comp hneg)

private theorem localOf_congr (r : ℝ) {A O : Window} {f : ℂ → ℂ} (c : ℝ)
    (hd : DifferentiableOn ℂ f (points O)) (hi : InjOn f (points O))
    (hm : MapsTo f (points O) (points A)) {g g' : Fld A}
    (h : reduceField r g = reduceField r g') : localOf r A O f c g = localOf r A O f c g' :=
  reduce_pullAdd_congr hd hi hm continuousOn_const (reduce_neg_congr h)

variable {a : ℂ} {R : ℝ}

/-- The map from the window at the seed `w` into the disk. -/
private def toDisk (a : ℂ) (R : ℝ) (w : ℂ) (u : ℂ) : ℂ := (R:ℂ)/(u+w-a)

private theorem toDisk_facts (hR : 0 < R) {w : ℂ} {O : Set ℂ} (hO : ∀ u ∈ O, R < ‖u+w-a‖) :
    DifferentiableOn ℂ (toDisk a R w) O ∧ InjOn (toDisk a R w) O ∧
      ∀ u ∈ O, toDisk a R w u ∈ ball (0:ℂ) 1 ∧ toDisk a R w u ≠ 0 := by
  have h0 : ∀ u ∈ O, u+w-a ≠ 0 := fun u hu => norm_pos_iff.1 (hR.trans (hO u hu))
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine ⟨?_, ?_, fun u hu => ⟨?_, div_ne_zero hR' (h0 u hu)⟩⟩
  · exact (differentiableOn_const _).div
      ((differentiableOn_id.add_const w).sub_const a) h0
  · intro u _ v _ huv
    have h : (u+w-a)/(R:ℂ) = (v+w-a)/(R:ℂ) := by
      have := congrArg (fun x : ℂ => x⁻¹) huv
      simpa only [toDisk, inv_div] using this
    have h' := (div_left_inj' hR').1 h
    linear_combination h'
  · rw [mem_ball_zero_iff, toDisk, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_lt_one (hR.trans (hO u hu))]
    exact hO u hu

private theorem points_punctured : points punctured = ball (0:ℂ) 1 \ {0} := by
  change interior (ball (0:ℂ) 1 \ {0}) = _
  exact (isOpen_ball.sdiff isClosed_singleton).interior_eq

/-- **The disk side.** The local field of the disk field is the local field of the sample. -/
private theorem disk_local (hR : 0 < R) {U A O : Window} {w : ℂ} {r s c : ℝ}
    (hext : ∀ v : ℂ, R < ‖v-a‖ → v ∈ points (ext351 a R))
    (hAd : A ≤ dWin) (hOU : O ≤ U)
    (hUext : ∀ u ∈ points U, u + w ∈ points (ext351 a R))
    (hO : ∀ u ∈ points O, R < ‖u+w-a‖)
    (hOA : MapsTo (toDisk a R w) (points O) (points A))
    (field : Fld (ext351 a R)) (disk : DiskField)
    (hrel : PullAdd (fun v : ℂ => a + (R : ℂ) / v) (fun _ => s) (-field)
      (restrictField punctured disk)) :
    localOf r A O (toDisk a R w) (s + c) (restrictDist A disk)
      = reduceField r (restrictField O (moveField U w c field)) := by
  obtain ⟨hfd, hfi, hfm⟩ := toDisk_facts (a := a) hR hO
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hpun : punctured ≤ dWin := fun v hv => by
    have hv' : v ∈ points punctured := hv
    rw [points_punctured] at hv'
    change v ∈ points dWin
    rw [points_dWin_ball]
    exact hv'.1
  set e : ℂ → ℂ := fun v => a + (R : ℂ) / v with he
  have h0 : ∀ v ∈ points punctured, v ≠ 0 := fun v hv => by
    rw [points_punctured] at hv
    exact hv.2
  have hed : DifferentiableOn ℂ e (points punctured) :=
    (differentiableOn_const _).add ((differentiableOn_const _).div differentiableOn_id h0)
  have hei : InjOn e (points punctured) := by
    intro u _ v _ huv
    have h : (R:ℂ)/u = (R:ℂ)/v := add_left_cancel huv
    rw [div_eq_mul_inv, div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ hR' h)
  have hem : MapsTo e (points punctured) (points (ext351 a R)) := by
    intro v hv
    refine hext _ ?_
    have hv' := hv
    rw [points_punctured] at hv'
    have h1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv'.1
    have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv'.2
    rw [he, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      lt_div_iff₀ h2]
    nlinarith
  have hfp : MapsTo (toDisk a R w) (points O) (points punctured) := fun u hu => by
    rw [points_punctured]
    exact hfm u hu
  have hder : ∀ z ∈ points punctured, deriv e z ≠ 0 := by
    intro z hz
    have hz0 := h0 z hz
    have h : HasDerivAt e (-(R:ℂ)/z^2) z := by
      have h1 := ((hasDerivAt_inv hz0).const_mul (R:ℂ)).const_add a
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
      · exact Eventually.of_forall fun v => by simp only [he, div_eq_mul_inv]
      · ring
    rw [h.deriv]
    exact div_ne_zero (neg_ne_zero.2 hR') (pow_ne_zero _ hz0)
  have hres : restrictField punctured disk = pullAdd punctured e (fun _ => s) (-field) :=
    N4_1.pullAdd_unique hder hrel (Classical.epsilon_spec
      (p := PullAdd e (fun _ => s) (-field)) ⟨_, hrel⟩)
  have hneg : -(restrictField punctured disk) = pullAdd punctured e (fun _ => -s) field := by
    rw [hres, neg_pullAdd hed hei hem continuousOn_const, neg_neg]
  have h1 : pullAdd O (toDisk a R w) (fun _ => s + c) (-(restrictDist A disk))
      = pullAdd O (toDisk a R w) (fun _ => s + c) (-(restrictField punctured disk)) := by
    have eA : -(restrictDist A disk) = restrictField A (-disk) := by
      rw [restrictField_eq hAd]; rfl
    have ep : -(restrictField punctured disk) = restrictField punctured (-disk) := by
      rw [restrictField_eq hpun, restrictField_eq hpun]; rfl
    rw [eA, ep, pullAdd_restrictField hfd hfi hOA continuousOn_const hAd,
      pullAdd_restrictField hfd hfi hfp continuousOn_const hpun]
  have h2 : pullAdd O (toDisk a R w) (fun _ => s + c) (-(restrictDist A disk))
      = restrictField O (moveField U w c field) := by
    rw [h1, hneg, N4_6FieldCompose.pullAdd_comp hed hei hem continuousOn_const hfd hfi hfp
      continuousOn_const]
    unfold moveField
    rw [N21_2.restrictField_pullAdd (f := fun u => u + w) (b := fun _ => c) hOU
      (differentiableOn_id.add_const w) (add_left_injective w).injOn hUext continuousOn_const]
    refine N4_6FieldRead.pullAdd_congr_on field (fun u hu => ?_) (fun u _ => ?_)
    · have hu0 : u+w-a ≠ 0 := norm_pos_iff.1 (hR.trans (hO u hu))
      change a + (R:ℂ)/((R:ℂ)/(u+w-a)) = u+w
      rw [div_div_cancel₀ hR']
      ring
    · change -s + (s + c) = c
      ring
  unfold localOf
  rw [h2]

/-- **The plane side.** The local field of the inverted field is the local field of the plane,
seen from the point `(w-a)/R` and dilated. -/
private theorem plane_local (hR : 0 < R) {A O : Window} {w : ℂ} {r σ c c' : ℝ}
    (hc : -(σ*π) + c = c')
    (hO : ∀ u ∈ points O, R < ‖u+w-a‖)
    (hOA : MapsTo (toDisk a R w) (points O) (points A))
    (D F h : PlaneField) (hF : reduceField r F = reduceField r h)
    (hD : reduceField r (restrictField deletedPlane D)
      = reduceField r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => σ*π) (-F))) :
    localOf r A O (toDisk a R w) c (restrictDist A D)
      = reduceField r (restrictField O
          (pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => 0) (moveField ⊤ ((w-a)/R) c' h))) := by
  obtain ⟨hfd, hfi, hfm⟩ := toDisk_facts (a := a) hR hO
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hid : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (points deletedPlane) := by
    rw [points_deletedPlane]; exact differentiableOn_inv
  have hii : InjOn (fun z : ℂ => z⁻¹) (points deletedPlane) := inv_injective.injOn
  have him : MapsTo (fun z : ℂ => z⁻¹) (points deletedPlane) (points (⊤ : Window)) :=
    fun _ _ => trivial
  have hfp : MapsTo (toDisk a R w) (points O) (points deletedPlane) := fun u hu => by
    rw [points_deletedPlane]
    exact (hfm u hu).2
  have h1 : pullAdd O (toDisk a R w) (fun _ => c) (-(restrictDist A D))
      = pullAdd O (toDisk a R w) (fun _ => c) (-(restrictField deletedPlane D)) := by
    have eA : -(restrictDist A D) = restrictField A (-D) := by
      rw [restrictField_eq (show A ≤ ⊤ from le_top)]; rfl
    have ep : -(restrictField deletedPlane D) = restrictField deletedPlane (-D) := by
      rw [restrictField_eq (show deletedPlane ≤ ⊤ from le_top),
        restrictField_eq (show deletedPlane ≤ ⊤ from le_top)]
      rfl
    rw [eA, ep, pullAdd_restrictField hfd hfi hOA continuousOn_const le_top,
      pullAdd_restrictField hfd hfi hfp continuousOn_const le_top]
  have h2 : reduceField r (pullAdd O (toDisk a R w) (fun _ => c)
        (-(restrictField deletedPlane D)))
      = reduceField r (pullAdd O (toDisk a R w) (fun _ => c)
          (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => -(σ*π)) F)) := by
    have e : -(pullAdd deletedPlane (fun z => z⁻¹) (fun _ => σ*π) (-F))
        = pullAdd deletedPlane (fun z => z⁻¹) (fun _ => -(σ*π)) F := by
      rw [neg_pullAdd hid hii him continuousOn_const, neg_neg]
    rw [← e]
    exact reduce_pullAdd_congr hfd hfi hfp continuousOn_const (reduce_neg_congr hD)
  have h3 : pullAdd O (toDisk a R w) (fun _ => c)
        (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => -(σ*π)) F)
      = pullAdd O (fun u => (R:ℂ)⁻¹*u + (w-a)/R) (fun _ => c') F := by
    rw [N4_6FieldCompose.pullAdd_comp hid hii him continuousOn_const hfd hfi hfp
      continuousOn_const]
    refine N4_6FieldRead.pullAdd_congr_on F (fun u _ => ?_) (fun u _ => hc)
    change ((R:ℂ)/(u+w-a))⁻¹ = (R:ℂ)⁻¹*u + (w-a)/R
    rw [inv_div]
    ring
  have hld : DifferentiableOn ℂ (fun u : ℂ => (R:ℂ)⁻¹*u + (w-a)/R) (points O) :=
    ((differentiableOn_id.const_mul _).add_const _)
  have hli : InjOn (fun u : ℂ => (R:ℂ)⁻¹*u + (w-a)/R) (points O) :=
    fun u _ v _ huv => mul_left_cancel₀ (inv_ne_zero hR') (add_right_cancel huv)
  have h4 : restrictField O (pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => 0)
      (moveField ⊤ ((w-a)/R) c' h))
      = pullAdd O (fun u => (R:ℂ)⁻¹*u + (w-a)/R) (fun _ => c') h := by
    rw [N21_2.restrictField_pullAdd (f := fun u => (R:ℂ)⁻¹*u) (b := fun _ => (0:ℝ))
      (show O ≤ ⊤ from le_top) (differentiableOn_id.const_mul _)
      (fun u _ v _ huv => mul_left_cancel₀ (inv_ne_zero hR') huv)
      (show MapsTo (fun u => (R:ℂ)⁻¹*u) (points (⊤ : Window)) (points (⊤ : Window)) from
        fun _ _ => trivial)
      continuousOn_const]
    unfold moveField
    rw [N4_6FieldCompose.pullAdd_comp (f := fun u => u + (w-a)/R) (a := fun _ => c')
      (differentiableOn_id.add_const _)
      (add_left_injective _).injOn
      (show MapsTo (fun u => u + (w-a)/R) (points (⊤ : Window)) (points (⊤ : Window)) from
        fun _ _ => trivial) continuousOn_const
      (differentiableOn_id.const_mul _)
      (fun u _ v _ huv => mul_left_cancel₀ (inv_ne_zero hR') huv)
      (show MapsTo (fun u => (R:ℂ)⁻¹*u) (points O) (points (⊤ : Window)) from
        fun _ _ => trivial)
      continuousOn_const]
    refine N4_6FieldRead.pullAdd_congr_on h (fun _ _ => rfl) (fun _ _ => ?_)
    change c' + 0 = c'
    ring
  change reduceField r (pullAdd O (toDisk a R w) (fun _ => c) (-(restrictDist A D))) = _
  rw [h1, h2, h3, h4]
  have hlm : MapsTo (fun u : ℂ => (R:ℂ)⁻¹*u + (w-a)/R) (points O)
      (points (⊤ : IGBlueprint.Window)) := fun _ _ => trivial
  exact reduce_pullAdd_congr hld hli hlm continuousOn_const hF

/-! ### The past of a ray -/

/-- `p` is visited before every visit of `z`, told by the rational times. -/
private def Past (η : ℝ → ℂ) (z p : ℂ) : Prop :=
  ∀ q : ℚ, z ∈ closure ((fun r : ℚ => η r) '' Iio q) →
    p ∈ closure ((fun r : ℚ => η r) '' Iio q)

private theorem closure_rat {η : ℝ → ℂ} (hη : Continuous η) (q : ℚ) :
    closure ((fun r : ℚ => η r) '' Iio q) = closure (η '' Iio (q:ℝ)) := by
  refine Subset.antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, by simpa using hr, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨r, hr1, hr2⟩ := Rat.denseRange_cast.exists_mem_open
      (isOpen_Iio.inter (isOpen_ball.preimage hη) :
        IsOpen (Iio (q:ℝ) ∩ η ⁻¹' ball (η t) ε))
      ⟨t, ht, mem_ball_self hε⟩
    exact ⟨η r, ⟨r, by simpa using hr1, rfl⟩, by rw [dist_comm]; exact hr2⟩

private theorem mem_image_Iic {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0))
    {x : ℂ} (hx : x ≠ 0) {t : ℝ} (h : x ∈ closure (η '' Iic t)) : x ∈ η '' Iic t := by
  have hx' : 0 < ‖x‖/2 := by
    have := norm_pos_iff.2 hx
    linarith
  obtain ⟨b, hb⟩ := eventually_atBot.1 (h0 (Metric.ball_mem_nhds (0:ℂ) hx'))
  have hsub : η '' Iic t ⊆ closedBall 0 (‖x‖/2) ∪ η '' Icc b t := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases h : s ≤ b
    · exact Or.inl (ball_subset_closedBall (hb s h))
    · exact Or.inr ⟨s, ⟨(not_le.1 h).le, hs⟩, rfl⟩
  have hcl : IsClosed (closedBall (0:ℂ) (‖x‖/2) ∪ η '' Icc b t) :=
    isClosed_closedBall.union ((isCompact_Icc.image hη).isClosed)
  rcases closure_minimal hsub hcl h with h | ⟨s, hs, rfl⟩
  · rw [mem_closedBall_zero_iff] at h
    linarith [norm_pos_iff.2 hx]
  · exact ⟨s, hs.2, rfl⟩

private theorem image_Iic_subset {η : ℝ → ℂ} (hη : Continuous η) (t : ℝ) :
    η '' Iic t ⊆ closure (η '' Iio t) := by
  rw [← closure_Iio]
  exact image_closure_subset_closure_image hη

private theorem past_of_real {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0))
    {z p : ℂ} (hz : z ≠ 0) (h : ∀ t : ℝ, η t = z → p ∈ η '' Iic t) : Past η z p := by
  intro q hq
  rw [closure_rat hη] at hq ⊢
  obtain ⟨t, ht, htz⟩ := mem_image_Iic hη h0 hz
    (closure_mono (image_mono Iio_subset_Iic_self) hq)
  exact image_Iic_subset hη _ (image_mono (Iic_subset_Iic.2 ht) (h t htz))

private theorem real_of_past {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0))
    {z p : ℂ} (hp : p ≠ 0) (h : Past η z p) : ∀ t : ℝ, η t = z → p ∈ η '' Iic t := by
  intro t htz
  have hq : ∀ q : ℚ, t < q → p ∈ closure (η '' Iio (q:ℝ)) := by
    intro q hq
    rw [← closure_rat hη]
    refine h q ?_
    rw [closure_rat hη]
    exact subset_closure ⟨t, hq, htz⟩
  refine mem_image_Iic hη h0 hp ?_
  by_contra hne
  have hle : ∀ ε > 0, dist p (η t) ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hη t ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t+δ by linarith)
    have hsub : η '' Iio (q:ℝ) ⊆ η '' Iic t ∪ closedBall (η t) ε := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases h : s ≤ t
      · exact Or.inl ⟨s, h, rfl⟩
      · refine Or.inr (mem_closedBall.2 (hd s ?_).le)
        rw [Real.dist_eq, abs_of_pos (by linarith [not_le.1 h])]
        linarith [mem_Iio.1 hs]
    have hmem := closure_mono hsub (hq q hq1)
    rw [closure_union, isClosed_closedBall.closure_eq] at hmem
    exact mem_closedBall.1 (hmem.resolve_left hne)
  have heq : p = η t := dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => by
    rw [zero_add]; exact hle ε hε)
  exact hne (subset_closure ⟨t, self_mem_Iic, heq.symm⟩)

/-! ### The measurable property -/

/-- The traced branch stays outside the disk and its image is in the past of the ray. -/
private def Good {A O : Window} {r : ℝ} (a : ℂ) (R : ℝ) (w : ℂ) (G : ModField O r → Curve)
    (T : Fld A → ModField O r) : Set (PlaneCode × Fld A) :=
  {c | ∀ v : ℂ, pt v ∈ (G (T c.2)).trace → R ≤ ‖v+w-a‖ ∧
    Past (decodePlane c.1).η ((R:ℂ)/(w-a)) ((R:ℂ)/(v+w-a))}

private theorem measurableSet_Good {A O : Window} {r : ℝ} (hR : 0 < R) (w : ℂ)
    {G : ModField O r → Curve} {T : Fld A → ModField O r} (hG : Measurable G)
    (hT : Measurable T) : MeasurableSet (Good a R w G T) := by
  set meets : Set ℂ → Set (PlaneCode × Fld A) := fun W =>
    {c | ∃ v ∈ W, pt v ∈ (G (T c.2)).trace} with hmeets
  have hm : ∀ W : Set ℂ, IsOpen W → MeasurableSet (meets W) := by
    intro W hW
    have hO : IsOpen (pt '' W) := OnePoint.isOpenMap_coe W hW
    have e : meets W = (fun c : PlaneCode × Fld A => G (T c.2)) ⁻¹'
        {γ : Curve | ¬ Disjoint γ.trace (pt '' W)} := by
      ext c
      simp only [hmeets, mem_setOf_eq, mem_preimage, not_disjoint_iff]
      exact ⟨fun ⟨v, hv, ht⟩ => ⟨pt v, ht, v, hv, rfl⟩,
        fun ⟨_, ht, v, hv, e⟩ => ⟨v, hv, e ▸ ht⟩⟩
    rw [e]
    exact (N10_7.measurableSet_trace_meets hO).preimage (hG.comp (hT.comp measurable_snd))
  set hits : ℚ → Set ℂ → Set (PlaneCode × Fld A) := fun q B =>
    {c | ∃ s : ℚ, s < q ∧ (decodePlane c.1).η s ∈ B} with hhits
  have hh : ∀ (q : ℚ) (B : Set ℂ), IsOpen B → MeasurableSet (hits q B) := by
    intro q B hB
    have e : hits q B = ⋃ s : ℚ, ⋃ _ : s < q, {c | (decodePlane c.1).η s ∈ B} := by
      ext c; simp [hhits]
    rw [e]
    exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
      hB.measurableSet.preimage ((measurable_code_eta s).comp measurable_fst)
  set far : Set ℂ := {v | ‖v+w-a‖ < R} with hfar
  set near : Set ℂ → Set ℂ := fun B => {v | v+w-a ≠ 0 ∧ (R:ℂ)/(v+w-a) ∈ B} with hnear
  have hfo : IsOpen far :=
    isOpen_lt (((continuous_id.add continuous_const).sub continuous_const).norm) continuous_const
  have hno : ∀ B : Set ℂ, IsOpen B → IsOpen (near B) := by
    intro B hB
    have hc : ContinuousOn (fun v : ℂ => (R:ℂ)/(v+w-a)) {v | v+w-a ≠ 0} :=
      continuousOn_const.div
        (((continuous_id.add continuous_const).sub continuous_const).continuousOn)
        fun v hv => hv
    exact hc.isOpen_inter_preimage (isOpen_ne_fun
      ((continuous_id.add continuous_const).sub continuous_const) continuous_const) hB
  have hbasis := TopologicalSpace.isBasis_countableBasis ℂ
  have hmem : ∀ (c : PlaneCode × Fld A) (q : ℚ) (x : ℂ),
      x ∈ closure ((fun s : ℚ => (decodePlane c.1).η s) '' Iio q) ↔
        ∀ B ∈ TopologicalSpace.countableBasis ℂ, x ∈ B → c ∈ hits q B := by
    intro c q x
    rw [hbasis.mem_closure_iff]
    refine forall₃_congr fun B _ _ => ?_
    constructor
    · rintro ⟨_, hy, s, hs, rfl⟩
      exact ⟨s, hs, hy⟩
    · rintro ⟨s, hs, hy⟩
      exact ⟨_, hy, s, hs, rfl⟩
  set S : Set (PlaneCode × Fld A) := (meets far)ᶜ ∩
    ⋂ q : ℚ, ⋂ B ∈ TopologicalSpace.countableBasis ℂ,
      ({c | (R:ℂ)/(w-a) ∈ closure ((fun s : ℚ => (decodePlane c.1).η s) '' Iio q)} ∩
        meets (near B))ᶜ ∪ hits q B with hS
  have e : Good a R w G T = S := by
    ext c
    have hfarc : c ∈ (meets far)ᶜ ↔ ∀ v : ℂ, pt v ∈ (G (T c.2)).trace → R ≤ ‖v+w-a‖ := by
      simp only [hmeets, hfar, mem_compl_iff, mem_setOf_eq, not_exists, not_and]
      exact ⟨fun h v hv => le_of_not_gt fun hlt => h v hlt hv,
        fun h v hlt hv => absurd hlt (not_lt.2 (h v hv))⟩
    have h0 : ∀ v : ℂ, R ≤ ‖v+w-a‖ → v+w-a ≠ 0 := fun v hv => norm_pos_iff.1 (hR.trans_le hv)
    rw [hS, mem_inter_iff, hfarc]
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_inter_iff, mem_setOf_eq, not_and]
    constructor
    · intro h
      refine ⟨fun v hv => (h v hv).1, fun q B hB => ?_⟩
      by_cases hz : (R:ℂ)/(w-a) ∈ closure ((fun s : ℚ => (decodePlane c.1).η s) '' Iio q)
      · by_cases hn : c ∈ meets (near B)
        · obtain ⟨v, ⟨-, hvB⟩, hv⟩ := hn
          exact Or.inr ((hmem c q _).1 ((h v hv).2 q hz) B hB hvB)
        · exact Or.inl fun _ => hn
      · exact Or.inl fun h' => absurd h' hz
    · rintro ⟨hfar', h⟩ v hv
      refine ⟨hfar' v hv, fun q hz => (hmem c q _).2 fun B hB hvB => ?_⟩
      rcases h q B hB with h' | h'
      · exact absurd ⟨v, ⟨h0 v (hfar' v hv), hvB⟩, hv⟩ (h' hz)
      · exact h'
  rw [e, hS]
  refine (hm _ hfo).compl.inter (MeasurableSet.iInter fun q => ?_)
  refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℂ) fun B hB => ?_
  have hBo : IsOpen B := hbasis.isOpen hB
  have hzm : MeasurableSet {c : PlaneCode × Fld A |
      (R:ℂ)/(w-a) ∈ closure ((fun s : ℚ => (decodePlane c.1).η s) '' Iio q)} := by
    have e : {c : PlaneCode × Fld A |
        (R:ℂ)/(w-a) ∈ closure ((fun s : ℚ => (decodePlane c.1).η s) '' Iio q)}
        = ⋂ B ∈ TopologicalSpace.countableBasis ℂ, ⋂ _ : (R:ℂ)/(w-a) ∈ B, hits q B := by
      ext c
      simp only [mem_setOf_eq, hmem, mem_iInter]
    rw [e]
    exact MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℂ) fun B hB =>
      MeasurableSet.iInter fun _ => hh q B (hbasis.isOpen hB)
  exact (hzm.inter (hm _ (hno B hBo))).compl.union (hh q B hBo)

/-! ### The branch and the inversion ray on the plane -/

private theorem reduce_rep {r : ℝ} (hr : 0 < r) (q : ModField (⊤ : IGBlueprint.Window) r) :
    reduceField r q.rep = q := by
  obtain ⟨φ, hφ⟩ := Lib.N30_2BoundaryHilbertSchmidt.exists_unit_anchor
    (U := (⊤ : IGBlueprint.Window)) ⟨0, trivial⟩
  exact (Lib.N21_2.rep_spec_window hr hφ q).1

private theorem measurable_restrictTop (A : Window) :
    Measurable (fun g : PlaneField => restrictDist A g) :=
  N25_2.measurable_fld_iff.2 fun φ => N25_2.measurable_eval (testIncl A ⊤ φ)

private theorem inversion_r : (ordinaryInversion 2).r = (Seed.flow 2 0 0).r := by
  have hper : (Seed.flow 2 0 0).r = period 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).2.2.1
  rw [hper]
  change (dual 2 - 6 + 2) * (π / Real.sqrt (dual 2)) = 2 * π * (2 / Real.sqrt 2 - Real.sqrt 2 / 2)
  have e : dual 2 = 2^2 * 2 := by norm_num [dual]
  have h8 : Real.sqrt (dual 2) = 2 * Real.sqrt 2 := by
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have ht : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [h8, e]
  set t := Real.sqrt 2 with htd
  have h : 2 * π * (2 / t - t / 2) = π * (4 - t ^ 2) / t := by
    field_simp
    ring
  rw [h, ht]
  field_simp
  ring

private theorem inversion_sigma : (ordinaryInversion 2).σ = -(Seed.flow 2 0 0).σ :=
  N72_10.chi_dual_eq_neg (K := 2) two_pos

/-- A space of samples of the plane on which every branch from `zz i` is in the past of the
inversion ray at each of its visits of `(zz i)⁻¹`. -/
private theorem plane_past (h32_2 : type_of% @IGBlueprint.n32_2)
    (h32_3 : type_of% @IGBlueprint.n32_3) (h34_5 : type_of% @IGBlueprint.n34_5)
    (zz : ℕ → ℂ) :
    ∃ (P : Measure PlaneField) (Y : ℕ → PlaneField → Ray) (X : PlaneField → PlaneRay)
      (D : PlaneField → WPField (ordinaryInversion 2).r) (F : PlaneField → PlaneField),
      IsProbabilityMeasure P ∧
      (∀ i, RaySample (.plane (period 2)) (Seed.flow 2 0 0) P (zz i) (π/2) id (Y i)) ∧
      HasLawOn P (fun x => (X x, D x)) (entrance (ordinaryInversion 2)) ∧
      (∀ x, reduceField (ordinaryInversion 2).r (F x)
        = reduceField (ordinaryInversion 2).r x) ∧
      ∀ᵐ x ∂P,
        reduceField (ordinaryInversion 2).r (restrictField deletedPlane (D x).rep)
          = reduceField (ordinaryInversion 2).r (pullAdd deletedPlane (fun z => z⁻¹)
              (fun _ => (ordinaryInversion 2).σ*π) (-(F x))) ∧
        Continuous (X x).η ∧ X x ∈ N20_0.planeCont ∧ Tendsto (X x).η atBot (𝓝 0) ∧
        ∀ (i : ℕ) (s : Window), 0 ∈ points s → Bornology.IsBounded (points s) →
          (∀ᶠ m in atTop, points s ⊆ points (exhauster ⊤ m)) →
            ∀ k, points s ⊆ points (exhauster ⊤ k) →
              ∀ u ∈ ((Y i x k).exitPath s).finiteTrace, u ∈ closure (points s) ∧
                (u + zz i ≠ 0 → ∀ t : ℝ, (X x).η t = (zz i)⁻¹ →
                  (u + zz i)⁻¹ ∈ (X x).η '' Iic t) := by
  have hk2 : flowing 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).1
  have hper : (Seed.flow 2 0 0).r = period 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).2.2.1
  set s2 := Seed.flow 2 0 0 with hs
  have hgood : s2.good := PlaneTurn.flow_good hk2
  have hrs : 0 < s2.r := N21_2.seed_r_pos hgood
  have hp : (ordinaryInversion 2).good := good_inversion
  have hpr : (ordinaryInversion 2).r = s2.r := inversion_r
  set p := ordinaryInversion 2 with hpd
  set P : Measure PlaneField := (Background.plane (period 2)).law with hP
  have hlaw : P = (wpField s2.r).map ModField.rep := by
    rw [hP, ← hper]
    exact N28_3.plane_background_law hgood
  haveI : IsProbabilityMeasure (wpField s2.r) := (N21_2.wpField_isWP s2 hgood).1
  haveI : IsProbabilityMeasure P := by
    rw [hlaw]
    exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hrs).aemeasurable).2
      inferInstance
  have hh : HasLawOn P (id : PlaneField → PlaneField) (Background.plane (period 2)).law :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  obtain ⟨Fv, hFv⟩ := N29_1.exists_planeVersion_of_good hgood (by
    change (2 : ℝ) < 4
    norm_num)
  have hsample : ∀ (w : ℂ) (θ : ℝ), ∃ Y : PlaneField → Ray,
      RaySample (.plane (period 2)) s2 P w θ id Y := by
    intro w θ
    have h1 := N34_3.exists_sample_at hgood (P := P) (h := id) (by rw [hper]; exact hh) hFv w θ
    rwa [hper] at h1
  have hfit : (Background.plane (period 2)).fits (.flow 2 0 0) := by
    refine ⟨Or.inr ⟨rfl, rfl, ?_⟩, ?_, fun _ => by rw [← hs, hper]; rfl⟩
    · change 0 < period 2
      exact hper ▸ hrs
    · exact isConnected_univ
  choose YL hYL using fun i => hsample (zz i) (π/2)
  choose YR hYR using fun i => hsample (zz i) (-π/2)
  -- the contour fills the area: a dense list of seeds
  obtain ⟨dd, -, hdd⟩ := N34_3.exists_seedList 0
  choose DL hDL using fun i => hsample (dd i) (π/2)
  choose DR hDR using fun i => hsample (dd i) (-π/2)
  have harea := (h32_2 2 hk2).1.2 P dd id (fun x i => DL i x) (fun x i => DR i x)
    ⟨hdd, ⟨hk2, hfit, inferInstance, hh, hDL⟩, ⟨hk2, hfit, inferInstance, hh, hDR⟩⟩
  obtain ⟨-, hproj⟩ := h34_5 2 P zz (fun _ => 0) id (fun i => YL i) (fun i => YR i) hk2
    inferInstance (fun i => ⟨hfit, hh, hYL i⟩) (fun i => ⟨hfit, hh, hYR i⟩)
  obtain ⟨e, X, hX, -, -, hae, -⟩ := hproj 0
  have hwall : ∀ i, ∀ᵐ x ∂P, (planeContour 2 (reduceField (period 2) x)).commonBoundary (zz i)
      (planeBranch (zz i) (YL i x)) (planeBranch (zz i) (YR i x)) := fun i =>
    (h32_3 2 P (zz i) id (YL i) (YR i) hk2 inferInstance ⟨hfit, hh, hYL i⟩
      ⟨hfit, hh, hYR i⟩).1
  have hmove : ∀ x : PlaneField, moveField ⊤ 0 0 x = x := N34_3.moveField_zero_zero
  set F : PlaneField → PlaneField := fun x => (reduceField p.r (moveField ⊤ 0 0 x)).rep with hF
  set D : PlaneField → WPField p.r :=
    fun x => invertedField p (reduceField p.r (moveField ⊤ 0 0 x)) with hD
  have hFx : ∀ x, reduceField p.r (F x) = reduceField p.r x := fun x => by
    simp only [hF, hmove]
    exact reduce_rep (N21_2.seed_r_pos hp) _
  have hinv : ∀ᵐ x ∂P, reduceField p.r (restrictField deletedPlane (D x).rep)
      = reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(F x))) := by
    have hlawr : P.map (reduceField p.r) = wpField p.r := by
      rw [hlaw, hpr, Measure.map_map (show Measurable (reduceField (U := ⊤) s2.r) from
        fun _ h => h) (N21_2.measurable_rep hrs)]
      have : (reduceField (U := ⊤) s2.r ∘ ModField.rep) = id := funext (reduce_rep hrs)
      rw [this, Measure.map_id]
    have h := ae_inverted p hp
    rw [← hlawr] at h
    have hred : Measurable (reduceField (U := (⊤ : IGBlueprint.Window)) p.r) := fun _ h => h
    filter_upwards [ae_of_ae_map hred.aemeasurable h] with x hx
    simp only [hD, hF, hmove]
    exact hx
  have hcont : ∀ᵐ q ∂entrance p, q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0) := by
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    filter_upwards [hgen, entrance_planeCont p hp] with q hg hc
    exact ⟨hc, (hg 0).1⟩
  have hcontP : ∀ᵐ x ∂P, X x ∈ N20_0.planeCont ∧ Tendsto (X x).η atBot (𝓝 0) := by
    have h := hcont
    rw [← hX.2] at h
    exact ae_of_ae_map hX.1 h
  -- the rays of the branches
  have hray : ∀ i, ∃ E : PlaneField → PlaneRay, ∀ᵐ x ∂P, (E x).generated ∧ Continuous (E x).η ∧
      ∃ j : ℤ, YL i x = ((E x).addIndex j).sequence := by
    intro i
    have h := (hYL i).2.2
    dsimp only at h
    rw [ite_eq_left (c := (Background.plane (period 2)).U = ⊤) rfl] at h
    obtain ⟨E, hE, hseq⟩ := h
    have hq : ∀ᵐ q ∂entrance s2, q.1.generated ∧ Continuous q.1.η := by
      have hgen : ∀ᵐ q ∂entrance s2, q.1.generated :=
        (N24_5.isEntrance hgood).2.2.1.mono fun q hq t => (hq.2 t).1
      filter_upwards [hgen, entrance_planeCont s2 hgood] with q hg hc
      exact ⟨hg, hc.1.2⟩
    rw [← hE.2] at hq
    refine ⟨E, ?_⟩
    filter_upwards [ae_of_ae_map hE.1 hq, hseq] with x hx hs
    obtain ⟨j, -, hj⟩ := hs
    exact ⟨hx.1, hx.2, j, hj⟩
  choose E hE using hray
  have hlim : ∀ i, ∀ᵐ x ∂P, directedLimit atTop (Ray.geometry ⊤ (zz i) (YL i x))
      (planeBranch (zz i) (YL i x)) := fun i =>
    (N28_4.path_limit hk2 rfl (hYL i)).mono fun _ h => h.1
  refine ⟨P, YL, X, D, F, inferInstance, hYL, hX, hFx, ?_⟩
  filter_upwards [hinv, hae, hcontP, harea, ae_all_iff.2 hwall, ae_all_iff.2 hE,
    ae_all_iff.2 hlim] with x hxinv hx hxc hxa hxw hxE hxl
  refine ⟨hxinv, hxc.1.1.2, hxc.1, hxc.2, fun i s hs0 hsb hsub k hsk => ?_⟩
  obtain ⟨hg, hcE, j, hj⟩ := hxE i
  have h0E : Tendsto (E i x).η atBot (𝓝 0) := (hg 0).1
  -- the stop at `s`
  have hhit : ∃ t, (E i x).η t ∉ points s := generated_has_exit hg hs0 hsb
  obtain ⟨hout, hin⟩ := first_hit hs0 hcE h0E hhit
  set τ := (E i x).exitTime s with hτ
  have hex : Exhausts ⊤ (exhauster ⊤) :=
    exhausts_of (show IsConnected (points (⊤ : IGBlueprint.Window)) from isConnected_univ) trivial
  have hbm : ∀ m, Bornology.IsBounded (points (exhauster (⊤ : IGBlueprint.Window) m)) := fun m =>
    (hex.1 m).1.2.2.1.isBounded.subset subset_closure
  have hstopm : ∀ (m : ℕ) (V : Window), 0 ∈ points V →
      points V ⊆ points (exhauster (⊤ : IGBlueprint.Window) m) →
      (YL i x m).exitPath V = (E i x).exitPath V := by
    intro m V hV0 hVm
    rw [hj]
    change (((E i x).addIndex j).exitRay (exhauster ⊤ m)).exitPath V = _
    rw [exitPath_exitRay (e := (E i x).addIndex j) hV0 hVm hcE h0E
      (show ∃ t, ((E i x).addIndex j).η t ∉ points (exhauster ⊤ m) from
        generated_has_exit (fun T => N26_1.geometricTo_addIndex (hg T) j) (hex.1 m).1.1 (hbm m))]
    rfl
  have hstop : (YL i x k).exitPath s = (E i x).prefixTo τ := hstopm k s hs0 hsk
  intro u hu
  rw [hstop] at hu
  have htr : u ∈ (E i x).trace τ := by
    change pt u ∈ ((E i x).prefixTo τ).trace at hu
    rw [N23_1.prefix_trace_eq hg τ] at hu
    obtain ⟨v, hv, e⟩ := hu
    exact (OnePoint.coe_injective e) ▸ hv
  have hucl : u ∈ closure (points s) := by
    rcases htr with rfl | ⟨v, hv, rfl⟩
    · exact subset_closure hs0
    · rcases lt_or_eq_of_le (mem_Iic.1 hv) with h | h
      · exact subset_closure (hin v h)
      · subst h
        refine closure_mono ?_ (image_Iic_subset hcE τ (mem_image_of_mem _ self_mem_Iic))
        rintro _ ⟨v, hv, rfl⟩
        exact hin v hv
  refine ⟨hucl, fun hu0 t ht => ?_⟩
  -- the point is on the limit path
  have hlimit : pt (u + zz i) ∈ (planeBranch (zz i) (YL i x)).trace := by
    letI : TopologicalSpace Curve :=
      (inferInstance : PseudoMetricSpace Curve).toUniformSpace.toTopologicalSpace
    refine (N17_2Ends.isClosed_mem_trace _).mem_of_tendsto
      ((CurveMeas.directedLimit_iff _ _).1 (hxl i)) ?_
    filter_upwards [hsub] with m hm
    change pt (u + zz i) ∈ (Ray.geometry ⊤ (zz i) (YL i x) m).trace
    have ha : around (⊤ : IGBlueprint.Window) (zz i) = ⊤ := if_pos rfl
    have hg1 : Ray.geometry ⊤ (zz i) (YL i x) m
        = ((E i x).prefixTo ((E i x).exitTime (exhauster ⊤ m))).map (translate (zz i)) := by
      unfold Ray.geometry
      change ((Ray.code (around ⊤ (zz i)) (YL i x) m).map (translate (zz i))) = _
      rw [ha]
      change ((YL i x m).exitPath (exhauster ⊤ m)).map (translate (zz i)) = _
      rw [hstopm m _ (hex.1 m).1.1 subset_rfl]
      rfl
    have : u + zz i ∈ (Ray.geometry ⊤ (zz i) (YL i x) m).finiteTrace := by
      rw [hg1, N25_1.finiteTrace_map_eq hcE h0E]
      exact ⟨u, N21_3.trace_mono _ (N34_3.exitTime_mono_window hg hs0 hm (hbm m)) htr, rfl⟩
    exact this
  -- and on the past side of the contour
  set c := planeContour 2 (reduceField (period 2) x) with hc
  have hca : c.atArea := hxa.1
  have hS : pt (u + zz i) ∈ (c.side (zz i) .left).trace := by
    have h := (hxw i).2.1 .left
    have hmem : pt (u + zz i) ∈ frontier (c.side (zz i) .left).trace := by
      rw [h]
      exact Or.inr (Or.inl hlimit)
    exact (N9_8.isClosed_trace _).frontier_subset hmem
  rw [N34_3.side_trace hca.1] at hS
  obtain ⟨s1, hs1, hs1u⟩ : ∃ s1 ≤ c.through (zz i), c.η s1 = u + zz i := by
    rcases N34_3.sideRun_left c (zz i) hS with h | ⟨y, ⟨s1, hs1, rfl⟩, h⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact ⟨s1, hs1, OnePoint.coe_injective h⟩
  obtain ⟨-, hfrom, hprojx, hmono⟩ := hx
  have hm : StrictMonoOn (e x).A (e x).I := hmono (by
    change (8 : ℝ) ≤ 16 / 2
    norm_num)
  obtain ⟨hI, hη, hchain⟩ := hfrom
  obtain ⟨⟨-, -, -, -, -, -, hAs, hne⟩, -⟩ := hchain
  have heq : ∀ t ∈ (e x).I, (e x).η t = c.η t := fun t ht => by
    rw [hη t ht, sub_zero]
    rfl
  have h0 : ∀ t ∈ (e x).I, c.η t ≠ 0 := fun t ht => by
    rw [← heq t ht]
    exact (hne t ht).1
  have hval : ∀ t ∈ (e x).I, (X x).η ((e x).A t) = (c.η t)⁻¹ := by
    intro t ht
    have hinc : (e x).increasingAt t := by
      refine ⟨ht, fun ⟨u, hu, v, hv, hut, htv, huv⟩ => ?_⟩
      exact absurd huv (hm hu hv (hut.trans htv)).ne
    have h := hprojx.2 t hinc
    have hz := h0 t ht
    rw [heq t ht, N21_3.invert_pt, if_neg hz] at h
    exact (OnePoint.coe_injective h).symm
  obtain ⟨s0, hs0I, hs0A⟩ : t ∈ (e x).A '' (e x).I := hAs ▸ mem_univ t
  have hs0z : c.η s0 = zz i := by
    have h := ht
    rw [← hs0A, hval s0 hs0I] at h
    exact inv_injective h
  have hs0t : s0 = c.through (zz i) := by
    have h : s0 ∈ c.η ⁻¹' ({zz i} : Set ℂ) := hs0z
    rw [(hxw i).1] at h
    exact h
  have hs10 : s1 ≤ s0 := hs0t ▸ hs1
  have hs1I : s1 ∈ (e x).I := by
    rw [hI] at hs0I ⊢
    exact lt_of_le_of_lt hs10 hs0I
  refine ⟨(e x).A s1, ?_, ?_⟩
  · rw [← hs0A]
    exact (hm.le_iff_le hs1I hs0I).2 hs10
  · rw [hval s1 hs1I, hs1u]

variable {Ω : Type} [MeasurableSpace Ω] {m θ : ℝ} {P : Measure Ω} {z w : ℕ → ℂ}
  {A B : View351 a R Ω}

/-- **Node 35.1, the branch of a visited label.** It stays outside the disk, and its image is in
the past of the growth. -/
theorem boundary351 (h32_2 : type_of% @IGBlueprint.n32_2)
    (h32_3 : type_of% @IGBlueprint.n32_3) (h34_5 : type_of% @IGBlueprint.n34_5)
    (d : Pair351 P m θ z w A B) (C : View351 a R Ω) (hC : Law351 P m θ z w C) :
    ∀ᵐ x ∂P, ∀ i t, At351 a R w (C.growth x) i t →
      ∀ v ∈ branch351 (C.sample.additional w x i),
        R ≤ ‖v-a‖ ∧ push351 a R v ∈ closure (Ray.atPoint dWin 0 (C.growth x) '' Iic t) := by
  have hR : 0 < R := d.radius
  have hv := hC.1
  have hlaw := hC.2.1
  set c0 := shift351 θ - m with hc0
  set p := ordinaryInversion 2 with hpd
  have hp : p.good := good_inversion
  have hflow : (Seed.flow 2 0 0).good := PlaneTurn.flow_good (by norm_num [flowing])
  have hpr : p.r = (Seed.flow 2 0 0).r := inversion_r
  have hσ : p.σ = -(Seed.flow 2 0 0).σ := inversion_sigma
  have hn := n22_1 p dWin (fun _ => c0) hp (properData_disk c0)
  have hex := exhausts_disk
  have hmax : Maximal p dWin (fun _ => c0) (exhauster dWin) (maximal p dWin (fun _ => c0)) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have hpres : ∀ M, ExitPrescription p (fun _ => c0) (exhauster dWin M)
      (exitJoint p (fun _ => c0) (exhauster dWin M) dWin) :=
    fun M => Classical.epsilon_spec (hn.1 _ (hex.1 M).1).1.exists
  -- the windows at the seeds
  set U : ℕ → Window := fun i => around (ext351 a R) (w i) with hUd
  obtain ⟨hGr, htop, hcon, hharm⟩ := hv.1
  have hwi : ∀ i, w i ∈ points (ext351 a R) := fun i => (hv.2.2.2.2.2.2.2 i).1
  have hpe : points (ext351 a R) = {v : ℂ | R < ‖v - a‖} :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).interior_eq
  have hext : ∀ v : ℂ, R < ‖v - a‖ → v ∈ points (ext351 a R) := fun v hv => by
    rw [hpe]; exact hv
  have hw : ∀ i, R < ‖w i - a‖ := fun i => by
    have h := hwi i
    rwa [hpe] at h
  have hptU : ∀ i u, u ∈ points (U i) ↔ R < ‖u + w i - a‖ := by
    intro i u
    have h : points (win {u | u + w i ∈ points (ext351 a R)})
        = {u | u + w i ∈ points (ext351 a R)} :=
      ((ext351 a R).isOpen.preimage (continuous_id.add continuous_const)).interior_eq
    simp only [hUd, around]
    rw [if_neg htop, h, mem_setOf_eq, hpe]
    rfl
  have hexU : ∀ i, Exhausts (U i) (exhauster (U i)) := by
    intro i
    have hb : (Background.proper (ext351 a R) (fun _ => m)).valid :=
      Or.inl ⟨hGr, htop, hharm, rfl⟩
    have hpd := N25_1.properData_around hb hcon htop (hwi i) (θ * (Seed.flow 2 0 0).σ)
    exact exhausts_of hpd.2.1 hpd.2.2.1
  set W : ℕ → ℕ → Window := fun i n => exhauster (U i) n with hWd
  have hW : ∀ i n, exitWindow (W i n) (U i) := fun i n => ((hexU i).1 n).1
  have hOU : ∀ i n, W i (n+1) ≤ U i := fun i n u hu =>
    (hW i (n+1)).2.2.2 (subset_closure hu)
  have hO : ∀ i n, ∀ u ∈ points (W i (n+1)), R < ‖u + w i - a‖ := fun i n u hu =>
    (hptU i u).1 (hOU i n hu)
  have hOcl : ∀ i n, ∀ u ∈ closure (points (W i (n+1))), R < ‖u + w i - a‖ := fun i n u hu =>
    (hptU i u).1 ((hW i (n+1)).2.2.2 hu)
  -- late windows of the disk contain the images
  have hM0 : ∀ i n, ∃ M0, ∀ M, M0 ≤ M →
      MapsTo (toDisk a R (w i)) (points (W i (n+1))) (points (exhauster dWin M)) := by
    intro i n
    have hf := toDisk_facts (a := a) (w := w i) hR (hOcl i n)
    have hK : IsCompact (toDisk a R (w i) '' closure (points (W i (n+1)))) :=
      (hW i (n+1)).2.2.1.image_of_continuousOn hf.1.continuousOn
    have hmono : Monotone (fun M => points (exhauster dWin M)) :=
      monotone_nat_of_le_succ fun M => subset_closure.trans (hex.1 M).2.2
    have hsub : toDisk a R (w i) '' closure (points (W i (n+1)))
        ⊆ ⋃ M, points (exhauster dWin M) := by
      rw [hex.2, points_dWin_ball]
      rintro _ ⟨u, hu, rfl⟩
      exact (hf.2.2 u hu).1
    obtain ⟨M0, hM0⟩ := hK.elim_directed_cover (fun M => points (exhauster dWin M))
      (fun M => (exhauster dWin M).isOpen) hsub hmono.directed_le
    exact ⟨M0, fun M hM u hu => hmono hM (hM0 ⟨u, subset_closure hu, rfl⟩)⟩
  choose M0 hM0 using hM0
  have hdf := fun i n => toDisk_facts (a := a) (w := w i) hR (hO i n)
  have hdisk : ∀ i n M : ℕ, ∃ Aw : Window, Aw ≤ dWin ∧
      closure (points (exhauster dWin M)) ⊆ points Aw ∧
      ∀ Mset : Set (PlaneCode × Fld Aw), MeasurableSet Mset →
        (∀ᵐ q ∂entrance p, ∀ (j : ℤ) (g : PlaneField), reduceField p.r g = q.2 →
          (encodePlane ((liftRay q.1 j).exitRay (exhauster dWin M)), restrictDist Aw g)
            ∈ Mset) →
        ∀ J : Measure (ExitPair dWin), ExitPrescription p (fun _ => c0) (exhauster dWin M) J →
          ∀ᵐ x ∂J, (encodePlane x.1, restrictDist Aw x.2) ∈ Mset := fun i n M =>
    disk_of_plane p hp dWin (exhauster dWin M) (fun _ => c0) (properData_disk c0) (hex.1 M).1
  choose Aw hAd hAV htr using hdisk
  -- the branch as a function of the local field
  have hbr := fun i n => branch_sample_scaled C.sample hv i n
  choose G hGm hGdisk hGplane using hbr
  -- the plane
  obtain ⟨Pl, Y, X, D, F, hPl, hY, hX, hFx, hpl⟩ := plane_past h32_2 h32_3 h34_5
    (fun i => (w i - a)/R)
  set cc := shift351 θ + θ * (Seed.flow 2 0 0).σ with hcc
  set T : ∀ i n M, Fld (Aw i n M) → ModField (W i (n+1)) (Seed.flow 2 0 0).r :=
    fun i n M => localOf (Seed.flow 2 0 0).r (Aw i n M) (W i (n+1)) (toDisk a R (w i)) cc with hT
  have hOA : ∀ i n M, M0 i n ≤ M →
      MapsTo (toDisk a R (w i)) (points (W i (n+1))) (points (Aw i n M)) := fun i n M hM u hu =>
    hAV i n M (subset_closure (hM0 i n M hM hu))
  have hgood : ∀ i n M, M0 i n ≤ M →
      ∀ᵐ y ∂maximal p dWin (fun _ => c0),
        (encodePlane (y.1 M), restrictDist (Aw i n M) y.2)
          ∈ Good a R (w i) (G i n) (T i n M) ∧
        y.1 M ∈ N20_0.planeCont ∧ Tendsto (y.1 M).η atBot (𝓝 0) := by
    intro i n M hM
    have hTm : Measurable (T i n M) := measurable_localOf _ _ (hdf i n).1 (hdf i n).2.1
      (hOA i n M hM)
    have hGs : MeasurableSet (Good a R (w i) (G i n) (T i n M)) :=
      measurableSet_Good hR (w i) (hGm i n) hTm
    have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have hwa : w i - a ≠ 0 := norm_pos_iff.1 (hR.trans (hw i))
    -- on the plane
    have hplane : ∀ᵐ x ∂Pl, (encodePlane (X x), restrictDist (Aw i n M) (D x).rep)
        ∈ Good a R (w i) (G i n) (T i n M) := by
      have hsc := hGplane i n Pl ((w i - a)/R) id (Y i) (hY i) R hR
      filter_upwards [hsc, hpl] with x hxs hx
      obtain ⟨hinv, hXc, hXp, hX0, hbrx⟩ := hx
      have hloc : T i n M (restrictDist (Aw i n M) (D x).rep) = reduceField (Seed.flow 2 0 0).r
          (restrictField (W i (n+1)) (pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => 0)
            (moveField ⊤ ((w i - a)/R) (π/2 * (Seed.flow 2 0 0).σ) x))) := by
        refine plane_local hR (σ := p.σ) ?_ (hO i n) (hOA i n M hM) (D x).rep (F x) x
          (by rw [← hpr]; exact hFx x) (by rw [← hpr]; exact hinv)
        have hsf : (Seed.flow 2 0 0).σ = chi 2 := rfl
        rw [hσ, hcc]
        unfold shift351
        rw [hsf]
        ring
      intro v hv'
      change pt v ∈ (G i n (T i n M (restrictDist (Aw i n M) (D x).rep))).trace at hv'
      change R ≤ ‖v + w i - a‖ ∧
        Past (decodePlane (encodePlane (X x))).η ((R:ℂ)/(w i - a)) ((R:ℂ)/(v + w i - a))
      rw [hloc] at hv'
      set s := shrink R (W i n) with hs
      have hsb : Bornology.IsBounded (points s) := by
        obtain ⟨C0, hC0⟩ := (hW i n).2.2.1.isBounded.exists_norm_le
        refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := C0/R)).subset fun u hu => ?_
        rw [hs, points_shrink] at hu
        rw [mem_closedBall_zero_iff, le_div_iff₀ hR]
        have h := hC0 _ (subset_closure hu)
        rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_comm] at h
      have hs0 : 0 ∈ points s := by
        rw [hs, points_shrink]
        change (R:ℂ)*0 ∈ points (W i n)
        rw [mul_zero]
        exact (hW i n).1
      have hsub : ∀ᶠ k in atTop, points s ⊆ points (exhauster ⊤ k) :=
        shrink_subset_exhauster hR (W := W i n) (hW i n).2.2.1
      obtain ⟨k, hk⟩ := hsub.exists
      simp only [id_eq] at hxs
      rw [← hxs _ rfl k hk] at hv'
      have hv'' : ∃ u ∈ ((Y i x k).exitPath s).finiteTrace, (R:ℂ)*u = v := by
        change pt v ∈ (((Y i x k).exitPath s).map (dilation R)).trace at hv'
        rw [N30_2Trace.trace_map _ (N61_1.continuous_dilation hR.ne')] at hv'
        obtain ⟨q, hq, hqv⟩ := hv'
        induction q using OnePoint.rec with
        | infty => exact absurd hqv (OnePoint.infty_ne_coe v)
        | coe u => exact ⟨u, hq, OnePoint.coe_injective hqv⟩
      obtain ⟨u, hu, huv⟩ := hv''
      obtain ⟨hucl, hpast⟩ := hbrx i s hs0 hsb hsub k hk u hu
      have hmem : (R:ℂ)*u ∈ closure (points (W i n)) := by
        refine map_mem_closure (continuous_const.mul continuous_id) hucl fun y hy => ?_
        rw [hs, points_shrink] at hy
        exact hy
      have hfar : R < ‖v + w i - a‖ := by
        rw [← huv]
        exact (hptU i _).1 ((hW i n).2.2.2 hmem)
      refine ⟨hfar.le, ?_⟩
      have hne : v + w i - a ≠ 0 := norm_pos_iff.1 (hR.trans hfar)
      have hsum : u + (w i - a)/R = (v + w i - a)/R := by
        rw [← huv]
        field_simp
        ring
      rw [decodePlane_encode hXp]
      refine past_of_real hXc hX0 ?_ (fun t ht => ?_)
      · exact div_ne_zero hR' hwa
      · have h := hpast (by rw [hsum]; exact div_ne_zero hne hR') t (by rw [ht, inv_div])
        rwa [hsum, inv_div] at h
    -- the entrance law
    have hentr : ∀ᵐ q ∂entrance p, (encodePlane q.1, restrictDist (Aw i n M) q.2.rep)
        ∈ Good a R (w i) (G i n) (T i n M) := by
      have hm : Measurable (fun q : PlaneRay × WPField p.r =>
          (encodePlane q.1, restrictDist (Aw i n M) q.2.rep)) :=
        (N21_2.measurable_encodePlane.comp measurable_fst).prodMk
          ((measurable_restrictTop (Aw i n M)).comp
            ((N21_2.measurable_rep (N21_2.seed_r_pos hp)).comp measurable_snd))
      rw [← hX.2, ae_map_iff hX.1 (hGs.preimage hm)]
      exact hplane
    have hcontq : ∀ᵐ q ∂entrance p, q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0) := by
      have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
        (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
      filter_upwards [hgen, entrance_planeCont p hp] with q hg hc
      exact ⟨hc, (hg 0).1⟩
    have hJ := htr i n M _ hGs (by
      filter_upwards [hentr, hcontq] with q hq hqc j g hg
      have hTg : T i n M (restrictDist (Aw i n M) g)
          = T i n M (restrictDist (Aw i n M) q.2.rep) := by
        refine localOf_congr _ _ (hdf i n).1 (hdf i n).2.1 (hOA i n M hM) ?_
        rw [← restrictQuot_reduce, ← restrictQuot_reduce]
        congr 1
        rw [← hpr]
        exact hg.trans (reduce_rep (N21_2.seed_r_pos hp) q.2).symm
      have hec : liftRay q.1 j ∈ N20_0.planeCont := liftRay_cont hqc.1 j
      have he0 : Tendsto (liftRay q.1 j).η atBot (𝓝 0) := hqc.2
      set y := (liftRay q.1 j).exitRay (exhauster dWin M) with hy
      have hyc : y ∈ N20_0.planeCont := N27_5.exitRay_mem_planeCont hec _
      intro v hv'
      dsimp only at hv'
      rw [hTg] at hv'
      obtain ⟨hfar, hpast⟩ := hq v hv'
      refine ⟨hfar, ?_⟩
      rw [decodePlane_encode hyc]
      rw [decodePlane_encode hqc.1] at hpast
      have hp0 : (R:ℂ)/(v + w i - a) ≠ 0 :=
        div_ne_zero (by exact_mod_cast hR.ne') (norm_pos_iff.1 (hR.trans_le hfar))
      have hz0 : (R:ℂ)/(w i - a) ≠ 0 :=
        div_ne_zero (by exact_mod_cast hR.ne') (norm_pos_iff.1 (hR.trans (hw i)))
      have hreal := real_of_past hqc.1.1.2 hqc.2 hp0 hpast
      refine past_of_real hyc.1.2 (tendsto_absolute he0 _) hz0 (fun t ht => ?_)
      set τ := (liftRay q.1 j).exitTime (exhauster dWin M) with hτ
      have hyη : y.η = fun t => q.1.η (min τ t) := rfl
      rw [hyη] at ht ⊢
      obtain ⟨s', hs', hsv⟩ := hreal (min τ t) ht
      refine ⟨s', (mem_Iic.1 hs').trans (min_le_right _ _), ?_⟩
      show q.1.η (min τ s') = _
      rw [min_eq_right ((mem_Iic.1 hs').trans (min_le_left _ _))]
      exact hsv) _ (hpres M)
    have hreg : ∀ᵐ x ∂exitJoint p (fun _ => c0) (exhauster dWin M) dWin,
        (encodePlane x.1, restrictDist (Aw i n M) x.2)
          ∈ Good a R (w i) (G i n) (T i n M) ∧
        x.1 ∈ N20_0.planeCont ∧ Tendsto x.1.η atBot (𝓝 0) := by
      filter_upwards [hJ, (hpres M).2.1, N22_1.exit_continuous (hpres M)] with y h1 h2 h3
      exact ⟨h1, h3, h2.2.1.1.1⟩
    rw [← (hlevel M).2] at hreg
    exact ae_of_ae_map (hlevel M).1 hreg
  have hall : ∀ᵐ x ∂P, ∀ i n M, M0 i n ≤ M →
      (encodePlane (C.growth x M), restrictDist (Aw i n M) (C.disk x))
        ∈ Good a R (w i) (G i n) (T i n M) ∧
      C.growth x M ∈ N20_0.planeCont ∧ Tendsto (C.growth x M).η atBot (𝓝 0) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ae_all_iff.2 fun M => ?_
    refine eventually_imp_distrib_left.2 fun hM => ?_
    have h := hgood i n M hM
    rw [← hlaw.2] at h
    exact ae_of_ae_map hlaw.1 h
  filter_upwards [hall, growth_regular hlaw, hC.2.2,
    ae_all_iff.2 fun i => ae_all_iff.2 fun n => hGdisk i n] with x hx hreg hrel hxG i t hAt v hv'
  obtain ⟨⟨m1, hm1⟩, hpt⟩ := hAt
  obtain ⟨_, ⟨n, rfl⟩, hvn⟩ := hv'
  have hvn' : ∃ v', v' + w i = v ∧
      pt v' ∈ ((C.sample.extra x i n).exitPath (exhauster (U i) n)).trace := by
    change v ∈ (((C.sample.extra x i n).exitPath (exhauster (U i) n)).map
      (translate (w i))).finiteTrace at hvn
    rw [N8_2Cap.finiteTrace_translate] at hvn
    obtain ⟨v', h1, h2⟩ := hvn
    exact ⟨v', h2, h1⟩
  obtain ⟨v', hv'v, hv'tr⟩ := hvn'
  set M := max m1 (M0 i n) with hMd
  have hM : M0 i n ≤ M := le_max_right _ _
  obtain ⟨hgd, hMc, hM0'⟩ := hx i n M hM
  have htM : t ≤ Ray.endTime dWin (C.growth x) M :=
    hm1.trans (endTime_mono hreg.1 hreg.2 (le_max_left _ _)).1
  have hloc : T i n M (restrictDist (Aw i n M) (C.disk x))
      = reduceField (Seed.flow 2 0 0).r (restrictField (W i (n+1))
          (moveField (U i) (w i) (θ * (Seed.flow 2 0 0).σ) (C.sample.field x))) :=
    disk_local (a := a) (R := R) hR (U := U i) (A := Aw i n M) (O := W i (n+1)) (w := w i)
      (r := (Seed.flow 2 0 0).r) (s := shift351 θ) (c := θ * (Seed.flow 2 0 0).σ) hext
      (hAd i n M) (hOU i n) (fun u hu => hext _ ((hptU i u).1 hu)) (hO i n) (hOA i n M hM)
      (C.sample.field x) (C.disk x) hrel
  have hG' : pt v' ∈ (G i n (T i n M (restrictDist (Aw i n M) (C.disk x)))).trace := by
    rw [hloc, ← hxG i n]
    exact hv'tr
  obtain ⟨hfar, hpast⟩ := hgd v' hG'
  dsimp only at hfar hpast
  rw [hv'v] at hfar hpast
  refine ⟨hfar, subset_closure ?_⟩
  rw [decodePlane_encode hMc] at hpast
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hreal := real_of_past hMc.1.2 hM0'
    (div_ne_zero hR' (norm_pos_iff.1 (hR.trans_le hfar))) hpast
  have hat : (C.growth x M).η t = (R:ℂ)/(w i - a) := by
    rw [← atPoint_disk hreg.1 hreg.2 htM]
    exact hpt
  obtain ⟨s, hs, hsv⟩ := hreal t hat
  refine ⟨s, hs, ?_⟩
  rw [atPoint_disk hreg.1 hreg.2 ((mem_Iic.1 hs).trans htM)]
  exact hsv

end IGBlueprint.Lib.N35_1
