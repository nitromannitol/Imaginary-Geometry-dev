import IGBlueprint.Lib.N11_4ArwNrm
import IGBlueprint.Lib.N16_1FinMob

/-! # Node 11.4, the middle of a walk: the chart of a part of the half plane which an arc cuts off, scaled at a moving point

`exists_chart`: `N11_4Arw.exists_borel_inner` with an inner point which depends on the parameter: an affine map of the half plane carries this point to `i`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N16_1Fin
open IGBlueprint.Lib.N11_4Arw (NormalI normalI_unique exists_borel_inner)
open IGBlueprint.Lib.N11_4BorelChart (region measurable_value)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The affine map which carries `z` to `i`. -/
def af (z : ℂ) (q : Sph) : Sph := if q = pole then pole else pt (((z.im⁻¹ : ℝ) : ℂ) * (value q + ((-z.re : ℝ) : ℂ)))

/-- Its inverse. -/
def fa (z : ℂ) (q : Sph) : Sph := if q = pole then pole else pt (((z.im : ℝ) : ℂ) * value q + ((z.re : ℝ) : ℂ))

theorem af_eq (z : ℂ) : af z = dilation z.im⁻¹ ∘ translate ((-z.re : ℝ) : ℂ) := by
  funext q
  induction q using OnePoint.rec with
  | infty => exact ite_eq_left rfl
  | coe w => exact ite_eq_right (OnePoint.coe_ne_infty w)

theorem fa_eq (z : ℂ) : fa z = translate ((z.re : ℝ) : ℂ) ∘ dilation z.im := by
  funext q
  induction q using OnePoint.rec with
  | infty => exact ite_eq_left rfl
  | coe w => exact ite_eq_right (OnePoint.coe_ne_infty w)

theorem af_pt (z w : ℂ) : af z (pt w) = pt (((z.im⁻¹ : ℝ) : ℂ) * (w + ((-z.re : ℝ) : ℂ))) := ite_eq_right (OnePoint.coe_ne_infty w)
theorem fa_pt (z w : ℂ) : fa z (pt w) = pt (((z.im : ℝ) : ℂ) * w + ((z.re : ℝ) : ℂ)) := ite_eq_right (OnePoint.coe_ne_infty w)

theorem af_mob {z : ℂ} (hz : 0 < z.im) : Mob (af z) := by
  rw [af_eq]; exact (mob_dilation (inv_pos.2 hz)).comp (mob_translate _)

theorem fa_af {z : ℂ} (hz : 0 < z.im) (q : Sph) : fa z (af z q) = q := by
  have h1 : ((z.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
  induction q using OnePoint.rec with
  | infty => exact (congrArg (fa z) (ite_eq_left rfl : af z pole = pole)).trans (ite_eq_left rfl)
  | coe w =>
    show fa z (af z (pt w)) = pt w
    rw [af_pt, fa_pt]
    refine congrArg pt ?_
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ h1]; ring

theorem af_self {z : ℂ} (hz : 0 < z.im) : af z (pt z) = pt Complex.I := by
  have h1 : ((z.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
  rw [af_pt]
  refine congrArg pt ?_
  have : z + ((-z.re : ℝ) : ℂ) = ((z.im : ℝ) : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
  rw [this, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ h1, one_mul]

section meas
variable {X : Type*} [MeasurableSpace X] {z : X → ℂ} {q : X → Sph}

theorem meas_pole (hq : Measurable q) : MeasurableSet {x | q x = pole} := measurableSet_eq_fun hq measurable_const

theorem meas_af (hz : Measurable z) (hq : Measurable q) : Measurable fun x => af (z x) (q x) := by
  refine Measurable.ite (meas_pole hq) measurable_const (OnePoint.continuous_coe.measurable.comp ?_)
  have h1 : Measurable fun x => (((z x).im⁻¹ : ℝ) : ℂ) := Complex.measurable_ofReal.comp (Complex.measurable_im.comp hz).inv
  have h2 : Measurable fun x => ((-(z x).re : ℝ) : ℂ) := Complex.measurable_ofReal.comp (Complex.measurable_re.comp hz).neg
  exact h1.mul ((measurable_value.comp hq).add h2)

theorem meas_fa (hz : Measurable z) (hq : Measurable q) : Measurable fun x => fa (z x) (q x) := by
  refine Measurable.ite (meas_pole hq) measurable_const (OnePoint.continuous_coe.measurable.comp ?_)
  have h1 : Measurable fun x => (((z x).im : ℝ) : ℂ) := Complex.measurable_ofReal.comp (Complex.measurable_im.comp hz)
  have h2 : Measurable fun x => (((z x).re : ℝ) : ℂ) := Complex.measurable_ofReal.comp (Complex.measurable_re.comp hz)
  exact (h1.mul (measurable_value.comp hq)).add h2

end meas

/-- A homeomorphism carries `LocalAt`. -/
theorem local_image (A : Sph ≃ₜ Sph) {U : Region} {p : Sph} (h : LocalAt U p) : LocalAt (A '' U) (A p) := by
  intro s hs
  have e : map A (𝓝[U] p) = 𝓝[A '' U] (A p) := A.isEmbedding.map_nhdsWithin_eq U p
  rw [← e] at hs
  obtain ⟨W, hW, hWn, hWc⟩ := h _ hs
  refine ⟨A '' W, image_subset_iff.2 hW, ?_, hWc.image _ A.continuous.continuousOn⟩
  rw [← e]
  exact image_mem_map hWn

/-- The closed lower half plane with an arc. -/
def wall (γ : ℂ → Sph) (T : Set ℂ) : Set Sph := halfᶜ ∪ γ '' T

theorem wall_compl (γ : ℂ → Sph) (T : Set ℂ) : (wall γ T)ᶜ = half \ γ '' T := by
  rw [wall, compl_union, compl_compl, sdiff_eq]

theorem wall_closed {γ : ℂ → Sph} {T : Set ℂ} (hT : IsCompact T) (h : ContinuousOn γ T) : IsClosed (wall γ T) :=
  N17_2Far.isOpen_half.isClosed_compl.union (hT.image_of_continuousOn h).isClosed

theorem wall_meets {X : Type*} [MeasurableSpace X] {γ : X → ℂ → Sph} {T : Set ℂ} (h : ∀ x, ContinuousOn (γ x) T) (hm : ∀ p ∈ T, Measurable fun x => γ x p)
    {W : Set Sph} (hW : IsOpen W) : MeasurableSet {x | (wall (γ x) T ∩ W).Nonempty} := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have e : {x : X | (wall (γ x) ∅ ∩ W).Nonempty} = {_x : X | ((halfᶜ : Set Sph) ∩ W).Nonempty} := by ext x; simp [wall]
    rw [e]; exact MeasurableSet.const _
  have : Nonempty T := hT.to_subtype
  let d : ℕ → T := denseSeq T
  have e : {x | (wall (γ x) T ∩ W).Nonempty} = {_x : X | ((halfᶜ : Set Sph) ∩ W).Nonempty} ∪ ⋃ n, {x | γ x (d n) ∈ W} := by
    ext x
    simp only [mem_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp | ⟨w, hw, rfl⟩, hpW⟩
      · exact Or.inl ⟨p, hp, hpW⟩
      · have hc : Continuous fun y : T => γ x y := (h x).domRestrict
        obtain ⟨n, hn⟩ := (denseRange_denseSeq T).exists_mem_open (hW.preimage hc) ⟨⟨w, hw⟩, hpW⟩
        exact Or.inr ⟨n, hn⟩
    · rintro (⟨p, hp, hpW⟩ | ⟨n, hn⟩)
      · exact ⟨p, Or.inl hp, hpW⟩
      · exact ⟨_, Or.inr ⟨_, (d n).2, rfl⟩, hn⟩
  rw [e]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun n => hm _ (d n).2 hW.measurableSet)

/-- **A Borel chart of the part of the half plane at `v x` off the arc**, with given values at `0` and at the pole, and `v x` over the unit circle. -/
theorem exists_chart {X : Type*} [MeasurableSpace X] {γ : X → ℂ → Sph} {T : Set ℂ} (hT : IsCompact T) (h : ∀ x, ContinuousOn (γ x) T)
    (hm : ∀ p ∈ T, Measurable fun x => γ x p) {v a c : X → Sph} (mv : Measurable v) (ma : Measurable a) (mc : Measurable c) (hv : ∀ x, v x ∈ half) :
    ∃ Φ : X × Sph → Sph, Measurable Φ ∧ ∀ (x : X) (f : SphereMap), Extended f half (connectedComponentIn (wall (γ x) T)ᶜ (v x)) → f (pt 0) = a x → f pole = c x →
      (∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ f (pt p) = v x) → LocalAt (connectedComponentIn (wall (γ x) T)ᶜ (v x)) (a x) →
      LocalAt (connectedComponentIn (wall (γ x) T)ᶜ (v x)) (c x) → EqOn (fun y => Φ (x, y)) f (closure half) := by
  let z : X → ℂ := fun x => value (v x)
  have mz : Measurable z := measurable_value.comp mv
  have hz : ∀ x, 0 < (z x).im := fun x => by obtain ⟨w, hw, e⟩ := hv x; show 0 < (value (v x)).im; rw [← e]; exact hw
  have ez : ∀ x, pt (z x) = v x := fun x => pt_value_half (hv x)
  let γ' : X → ℂ → Sph := fun x p => af (z x) (γ x p)
  have h' : ∀ x, ContinuousOn (γ' x) T := fun x => (af_mob (hz x)).cont.comp_continuousOn (h x)
  have hm' : ∀ p ∈ T, Measurable fun x => γ' x p := fun p hp => meas_af mz (hm p hp)
  obtain ⟨Φ, mΦ, hΦ⟩ := exists_borel_inner (fun x => wall (γ' x) T) (fun x => wall_closed hT (h' x)) (fun W hW => wall_meets h' hm' hW) Complex.I
    (fun x => af (z x) (a x)) (fun x => af (z x) (c x)) (meas_af mz ma) (meas_af mz mc)
  refine ⟨fun q => fa (z q.1) (Φ q.1 q.2), meas_fa (mz.comp measurable_fst) mΦ, fun x f hf ha hc hu l0 l1 => ?_⟩
  have M := af_mob (hz x)
  set U := connectedComponentIn (wall (γ x) T)ᶜ (v x) with hU
  have hUh : U ⊆ half := (connectedComponentIn_subset _ _).trans (by rw [wall_compl]; exact sdiff_subset)
  obtain ⟨p, hp1, hp2, hp3⟩ := hu
  have hvU : v x ∈ U := by rw [← hp3]; exact hf.1.2.2.1.mapsTo ⟨p, hp2, rfl⟩
  have eA : ⇑M.homeo = af (z x) := rfl
  have eU : region (wall (γ' x) T) Complex.I = af (z x) '' U := by
    have hw : (wall (γ' x) T)ᶜ = M.homeo '' (wall (γ x) T)ᶜ := by
      rw [wall_compl, wall_compl, image_sdiff M.homeo.injective, eA, M.half.image_eq, image_image]
    show connectedComponentIn (wall (γ' x) T)ᶜ (pt Complex.I) = _
    rw [hw, ← af_self (hz x), ez x]
    show connectedComponentIn (M.homeo '' (wall (γ x) T)ᶜ) (M.homeo (v x)) = M.homeo '' U
    rw [hU]
    exact (M.homeo.image_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hvU⟩)).symm
  have hsub : af (z x) '' U ⊆ half := by rintro _ ⟨y, hy, rfl⟩; exact M.half.mapsTo (hUh hy)
  have hN : NormalI (af (z x) '' U) Complex.I (af (z x) (a x)) (af (z x) (c x)) (af (z x) ∘ f) :=
    ⟨M.post hUh hf, congrArg _ ha, congrArg _ hc, p, hp2, hp1, by show af (z x) (f (pt p)) = _; rw [hp3, ← ez x, af_self (hz x)]⟩
  have l0' := local_image M.homeo l0
  have l1' := local_image M.homeo l1
  have k := hΦ x
  rw [eU] at k
  have k1 := k ⟨_, hN⟩ fun f' g' hf' hg' => normalI_unique hsub hf' hg' l0' l1'
  have k2 := normalI_unique hsub k1 hN l0' l1'
  intro y hy
  show fa (z x) (Φ x y) = f y
  rw [k2 hy]
  exact fa_af (hz x) _

end IGBlueprint.Lib.N11_4Sqd
