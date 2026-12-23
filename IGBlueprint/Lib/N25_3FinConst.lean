import IGBlueprint.Lib.N25_3FinCore
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N2_3Patch
import IGBlueprint.Lib.N25_2Plane

/-!
# Node 25.3: every background field has the structure `Core`

For a proper window and for the plane modulo `r` this is node 25.1. For the plane modulo constants
(`coreConst`) an independent uniform height is added on a larger probability space: the field with
height has the characters of the plane field modulo `1`, whose isometry only reads mean-zero tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  LQGMetric.MarkovGauss N25_1Fin N21_2Fin

/-- The plane modulo constants. -/
def cstB : Background := ⟨⊤, fun _ => 0, .constants⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → PlaneField}

/-- The uniform height. -/
def unif : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

theorem integral_cis_unif {n : ℤ} (hn : n ≠ 0) : ∫ u, cis (u * (2 * π * n)) ∂unif = 0 := by
  have hc : ((n : ℂ) * (2 * π) * Complex.I) ≠ 0 := by
    have h1 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    have h2 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero h1 (mul_ne_zero two_ne_zero h2)) Complex.I_ne_zero
  have e : ∀ u : ℝ, cis (u * (2 * π * n)) = Complex.exp ((n : ℂ) * (2 * π) * Complex.I * u) :=
    fun u => by unfold cis; congr 1; push_cast; ring
  simp only [e]
  unfold unif
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_exp_mul_complex hc]
  have h1 : Complex.exp ((n : ℂ) * (2 * π) * Complex.I * (1 : ℝ)) = 1 := by
    rw [Complex.ofReal_one, mul_one, mul_assoc]; exact Complex.exp_int_mul_two_pi_mul_I n
  rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- The field with a height. -/
def lifted (h : Ω → PlaneField) (y : Ω × ℝ) : PlaneField := shift (h y.1) y.2

omit mΩ in
theorem lifted_apply (h : Ω → PlaneField) (y : Ω × ℝ) (φ : TestC) :
    lifted h y φ = h y.1 φ + y.2 * mass φ := N25_2Pin.shift_apply _ _ _

omit mΩ in
theorem lifted_zero (h : Ω → PlaneField) (y : Ω × ℝ) {φ : TestC} (hφ : mass φ = 0) :
    lifted h y φ = h y.1 φ := by rw [lifted_apply, hφ, mul_zero, add_zero]

omit [IsProbabilityMeasure P] in
theorem measurable_lifted (hh : Measurable h) : Measurable (lifted h) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  have e : (fun y => lifted h y φ) = fun y : Ω × ℝ => h y.1 φ + y.2 * mass φ :=
    funext fun y => lifted_apply h y φ
  rw [e]
  exact ((measurable_distOn_apply φ).comp (hh.comp measurable_fst)).add
    (measurable_snd.mul_const _)

omit [IsProbabilityMeasure P] in
theorem cst_law (hl : P.map h = cstB.law) :
    P.map h = (wpField 1).map fun x : WPField 1 => Gauge.constants.localize ⊤ x.rep := by
  rw [hl]; unfold Background.law; exact ite_eq_left rfl

theorem measurable_cst_loc : Measurable fun x : WPField 1 =>
    Gauge.constants.localize (⊤ : Window) x.rep :=
  N25_2Pin.measurable_pin_constants.comp
    ((N2_3R.measurable_restrictField le_rfl).comp (measurable_rep one_pos))

theorem cst_loc_apply {V : Window} (hV : V ≤ (⊤ : Window)) (g : PlaneField) (φ : Test V) :
    Gauge.constants.localize V g φ = g (asTest ⊤ φ) - g (asTest ⊤ (unitTest V)) * mass φ := by
  show Gauge.constants.pin (restrictField V g) φ = _
  rw [N25_2Pin.pin_constants_apply, N2_3R.restrictField_apply hV, N2_3R.restrictField_apply hV]

theorem asTest_top (φ : TestC) : asTest (⊤ : Window) φ = φ := N2_3.asTest_self φ

omit [IsProbabilityMeasure P] in
theorem cst_pinned (hh : Measurable h) (hl : P.map h = cstB.law) :
    ∀ᵐ x ∂P, h x (unitTest ⊤) = 0 := by
  have hs : MeasurableSet {g : PlaneField | g (unitTest ⊤) = 0} :=
    measurable_distOn_apply (unitTest (⊤ : Window)) (measurableSet_singleton 0)
  have h1 : ∀ᵐ g ∂P.map h, g (unitTest ⊤) = 0 := by
    rw [cst_law hl]
    refine (ae_map_iff measurable_cst_loc.aemeasurable hs).2 (ae_of_all _ fun x => ?_)
    rw [cst_loc_apply le_rfl, N25_2Pin.mass_unitTest (V := ⊤) ⟨0, trivial⟩, mul_one, asTest_top, sub_self]
  exact ae_of_ae_map hh.aemeasurable h1

theorem planeChar_lifted (hh : Measurable h) (hl : P.map h = cstB.law) :
    PlaneChar 1 (P.prod unif) (lifted h) := by
  intro χ hχ
  have hm : Measurable fun x => h x χ := (measurable_distOn_apply χ).comp hh
  by_cases h0 : mass χ = 0
  · rw [ite_eq_left h0]
    have e1 : ∫ y, cis (lifted h y χ) ∂(P.prod unif) = ∫ x, cis (h x χ) ∂P := by
      simp only [lifted_zero h _ h0]
      have h3 := integral_map (μ := P.prod unif) (φ := Prod.fst) measurable_fst.aemeasurable
        (f := fun x => cis (h x χ)) (by
          rw [Measure.map_fst_prod, measure_univ, one_smul]
          exact (measurable_cis.comp hm).aestronglyMeasurable)
      rw [Measure.map_fst_prod, measure_univ, one_smul] at h3
      exact h3.symm
    have h1 : ∫ x, cis (h x χ) ∂P = ∫ g, cis (g χ) ∂(P.map h) :=
      (integral_map hh.aemeasurable (measurable_cis_pair χ).aestronglyMeasurable).symm
    have h2 := (N22_1Fin.isWPField_wpField one_pos).2 χ (resonant_zero h0)
    rw [ite_eq_left h0] at h2
    rw [e1, h1, cst_law hl, integral_map measurable_cst_loc.aemeasurable
      (measurable_cis_pair χ).aestronglyMeasurable, ← h2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show cis (Gauge.constants.localize ⊤ x.rep χ) = cis (x.rep χ)
    rw [cst_loc_apply le_rfl, asTest_top, h0, mul_zero, sub_zero]
  · rw [ite_eq_right h0]
    obtain ⟨n, hn⟩ := hχ
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, mul_zero, one_mul] at hn
      exact h0 hn
    have e1 : ∀ y : Ω × ℝ, cis (lifted h y χ) = cis (h y.1 χ) * cis (y.2 * (2 * π * n)) :=
      fun y => by rw [lifted_apply, cis_add, ← hn, one_mul]
    simp only [e1]
    rw [integral_prod_mul (fun x => cis (h x χ)) fun u => cis (u * (2 * π * n)),
      integral_cis_unif hn0, mul_zero]

/-! ### Reading modulo constants -/

omit mΩ in
theorem sees_cst_le (h : Ω → PlaneField) (O : Window) :
    sees cstB (fun y : Ω × ℝ => h y.1) O ≤ sees (Background.plane 1) (lifted h) O := by
  refine measurable_iff_comap_le.1 ?_
  by_cases hO : (points O).Nonempty
  · have e : (fun y : Ω × ℝ => cstB.gauge.localize O (h y.1)) =
        fun y => Gauge.constants.pin ((Background.plane 1).gauge.localize O (lifted h y)) := by
      funext y
      show Gauge.constants.pin (restrictField O (h y.1)) =
        Gauge.constants.pin ((Gauge.turns 1).pin (restrictField O (shift (h y.1) y.2)))
      obtain ⟨j, hj⟩ := pin_congr hO one_pos (restrictField O (shift (h y.1) y.2))
      rw [hj, N25_2.restrictField_shift, N25_2Pin.pin_constants_shift hO,
        N25_2Pin.pin_constants_shift hO]
    exact e ▸ N25_2Pin.measurable_pin_constants.comp
      (comap_measurable fun y => (Background.plane 1).gauge.localize O (lifted h y))
  · have := N25_2.subsingleton_fld hO
    have e : (fun y : Ω × ℝ => cstB.gauge.localize O (h y.1)) = fun _ => 0 :=
      funext fun y => Subsingleton.elim (α := Fld O) _ _
    exact e ▸ (@measurable_const _ _ _ (sees (Background.plane 1) (lifted h) O) (0 : Fld O))

omit mΩ in
theorem cst_read {Ω : Type} {k : Ω → PlaneField} {O : Window} {φ : TestC}
    (hφ : mass φ = 0) (hs : tsupport (φ : ℂ → ℝ) ⊆ points O) :
    Measurable[sees cstB k O] fun x => k x φ := by
  let φ' : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have hφ' : mass φ' = 0 := hφ
  have e : (fun x => k x φ) = fun x => cstB.gauge.localize O (k x) φ' := funext fun x => by
    have h1 := fld_apply_cut (le_top : O ≤ ⊤) (k x) φ hs
    rw [← h1]
    show _ = Gauge.constants.pin (restrictField O (k x)) φ'
    rw [N25_2Pin.pin_constants_apply, hφ', mul_zero, sub_zero]
  rw [e]
  exact (measurable_distOn_apply φ').comp (comap_measurable _)

theorem sees_cst_le' {Ω : Type} [MeasurableSpace Ω] (k : Ω → PlaneField) (O : Window) :
    sees cstB k O ≤ observed k :=
  measurable_iff_comap_le.1 ((N25_2Pin.measurable_pin_constants.comp
    (N2_3R.measurable_restrictField le_top)).comp (comap_measurable k))

/-- **The structure for the field modulo constants.** -/
def coreConst (hh : Measurable h) (hl : P.map h = cstB.law) :
    Core cstB (P.prod unif) fun y : Ω × ℝ => h y.1 := by
  have hh' := measurable_lifted hh
  have hl' := planeChar_lifted hh hl
  have hk : Measurable fun y : Ω × ℝ => h y.1 := hh.comp measurable_fst
  have hin : ∀ O, sees cstB (fun y : Ω × ℝ => h y.1) O ≤ Prod.instMeasurableSpace := fun O =>
    (sees_cst_le' _ O).trans hk.comap_le
  have hlap : ∀ f : zsSub ((⊤ : Opens ℂ) : Set ℂ), mass (cmTestOn f : TestC) = 0 := fun f => by
    rw [lap0_eq]; exact (lap0 f).2
  refine ⟨plL hh' hl', fun f => ?_, fun T hT v hv B hB => ?_, ?_, hk, ?_, ?_,
    fun O _ => sees_cst_le' _ O⟩
  · have e := plL_gd hh' hl' f
    have e2 : (plL hh' hl' (gd f) : Ω × ℝ → ℝ) =ᵐ[P.prod unif] fun y => lifted h y (lap0 f).1 := by
      rw [e]; exact (plane_memLp hh' hl' (lap0 f)).coeFn_toLp
    refine e2.trans (ae_of_all _ fun y => ?_)
    exact (lifted_zero h y (lap0 f).2).trans (congrArg (h y.1) (lap0_eq f).symm)
  · exact (isoPlane one_pos hh' hl').decor T hT v hv B (sees_cst_le h _ _ hB)
  · intro T hT ε S O hε hTS _ hW hTi _ hSO (φ : TestC) (hφ : mass φ = 0)
    have hSO' : S ⊆ points O := fun x hx => hSO ⟨trivial, hx⟩
    have h1 := meas_of_closure (P := P.prod unif) (hin O) (plL hh' hl') (A := pr ''
      {χ : TestC0 | tsupport (χ.1 : ℂ → ℝ) ⊆ S}) (fun v hv => by
        obtain ⟨χ, hχ, rfl⟩ := hv
        rw [plL_pr]
        exact ⟨_, (cst_read (k := fun y : Ω × ℝ => h y.1) χ.2 (hχ.trans hSO')).stronglyMeasurable,
          (plane_memLp hh' hl' χ).coeFn_toLp.trans
            (ae_of_all _ fun y => lifted_zero h y χ.2)⟩)
      (split_plane hT hε hTS (hTi rfl) hW (mk0 φ hφ))
    have e : plL hh' hl' (pr (mk0 φ hφ) - rv (off ⊤ T hT) φ) =
        (plane_memLp hh' hl' (mk0 φ hφ)).toLp _ - plL hh' hl' (rv (off ⊤ T hT) φ) := by
      rw [map_sub, plL_pr]
    have h5 : (plL hh' hl' (pr (mk0 φ hφ) - rv (off ⊤ T hT) φ) : Ω × ℝ → ℝ) =ᵐ[P.prod unif]
        fun y => h y.1 φ - plL hh' hl' (rv (off ⊤ T hT) φ) y := by
      rw [e]
      filter_upwards [(plane_memLp hh' hl' (mk0 φ hφ)).coeFn_toLp,
        Lp.coeFn_sub ((plane_memLp hh' hl' (mk0 φ hφ)).toLp _) (plL hh' hl' (rv (off ⊤ T hT) φ))]
        with y h3 h4
      rw [h4, Pi.sub_apply, h3]
      exact congrArg (· - _) (lifted_zero h y hφ)
    refine (continuous_cis.comp_aestronglyMeasurable (h1.congr h5)).congr
      (ae_of_all _ fun y => ?_)
    exact congrArg (fun χ : TestC => cis (h y.1 φ - plL hh' hl' (rv (off ⊤ T hT) χ) y))
      (extC_top φ).symm
  · intro T hT f (χ : TestC) (hχ : mass χ = 0)
    have h1 := plane_far one_pos hh' hl' f χ (resonant_zero hχ)
    have e1 : ∀ y, lifted h y χ = h y.1 χ := fun y => lifted_zero h y hχ
    have e2 : ∀ y, lifted h y (cmTestOn (upU f)) = h y.1 (cmTestOn (upU f)) := fun y =>
      lifted_zero h y (hlap _)
    simp only [e1] at h1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h1
    exact congrArg (fun t => ((1 : ℝ) : ℂ) * (cis (h y.1 χ) * cis t)) (e2 y).symm
  · intro u hu h0
    have hpin : ∀ᵐ y ∂(P.prod unif), h y.1 (unitTest ⊤) = 0 :=
      Measure.quasiMeasurePreserving_fst.ae (cst_pinned hh hl)
    refine condExp_zero_of_char hk (fun (φ : TestC) g => cis (g φ))
      (fun φ => measurable_cis_pair φ) (fun φ g => (norm_cis _).le)
      (fun μ ν _ _ he => finite_law_fld he) hu fun φ => ?_
    have hm : mass (φ - mass φ • (unitTest ⊤ : TestC) : TestC) = 0 := by
      show ∫ z, (φ z - mass φ * (unitTest ⊤ : TestC) z) = 0
      rw [integral_sub (integrable_testC _) ((integrable_testC _).const_mul _),
        integral_const_mul]
      have := N25_2Pin.mass_unitTest (V := ⊤) ⟨0, trivial⟩
      rw [show (∫ z, (unitTest ⊤ : TestC) z) = 1 from this, mul_one]
      exact sub_self _
    rw [← h0 _ hm]
    refine integral_congr_ae ?_
    filter_upwards [hpin] with y hy
    show (u y : ℂ) * cis (h y.1 φ) = (u y : ℂ) * cis (h y.1 (φ - mass φ • (unitTest ⊤ : TestC)))
    rw [map_sub, map_smul, hy, smul_zero, sub_zero]

/-- **Every background field, on a larger space, has the structure `Core`.** -/
theorem exists_core (b : Background) (hb : b.valid) {h : Ω → Fld b.U} (hh : Measurable h)
    (hl : P.map h = b.law) : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (p : Ω' → Ω), IsProbabilityMeasure P' ∧ Measurable p ∧ P'.map p = P ∧
      Nonempty (Core b P' fun y => h (p y)) := by
  obtain ⟨U, m, g⟩ := b
  rcases hb with ⟨hU, hne, hm, hg⟩ | ⟨hU, hm, hg⟩
  · dsimp only at hU hne hm hg
    subst hg
    have hmi : LocallyIntegrableOn m (points U) :=
      (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
    have hlaw : (⟨U, m, .absolute⟩ : Background).law = gffLaw U m := ite_eq_right hne
    have hG : GFF P h m := N22_1Fin.gff_map hmi (N25_2.gff_gffLaw hU.2 hmi) inferInstance hh (by
      rw [Measure.map_id]; exact hl.trans hlaw)
    exact ⟨Ω, mΩ, P, id, inferInstance, measurable_id, Measure.map_id,
      ⟨coreOf (fdProper hU hm hG) fun φ => ⟨fun _ => ⟨0, by simp⟩, fun _ => trivial⟩⟩⟩
  · dsimp only at hU hm hg
    subst hU hm
    cases g with
    | absolute => exact hg.elim
    | constants =>
      refine ⟨Ω × ℝ, inferInstance, P.prod unif, Prod.fst, inferInstance, measurable_fst, ?_,
        ⟨coreConst hh hl⟩⟩
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    | turns r =>
      exact ⟨Ω, mΩ, P, id, inferInstance, measurable_id, Measure.map_id,
        ⟨coreOf (fdPlane (r := r) hg hh hl) fun φ => Iff.rfl⟩⟩

end IGBlueprint.Lib.N25_3Fin
