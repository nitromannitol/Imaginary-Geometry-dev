import IGBlueprint.Lib.N25_1FinLoc
import LQGMetric.Field.StandardBorelRange

/-!
# Node 25.1: the two kinds of field

`fdProper` and `fdPlane` collect what is used about a field with the background law: the isometry,
the rule for translations, and determination by the allowed characters.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  QuantumZipper QuantumZipper.K3 N30_2ZeroBoundaryIso
open N21_2Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U} {r : ℝ}

omit [IsProbabilityMeasure P] in
theorem cmTestOn_upU {U : Opens ℂ} {T : Set ℂ} {hT : IsClosed T}
    (f : zsSub (off U T hT : Set ℂ)) :
    extC U (cmTestOn (upU f)) = cmTest (zsTest (up f).2) := by
  ext z; rw [coe_extC]; rfl

/-- Characters of Gaussian vectors. -/
theorem Iso.char (I : Iso b P h r) {v : HH} (hv : v ∈ rg b.U) :
    ∫ x, cis (I.L v x) ∂P = egau (‖v‖ ^ 2) := by
  have he : off b.U ∅ isClosed_empty = b.U := by
    ext z; show z ∈ (b.U : Set ℂ) ∩ ∅ᶜ ↔ _
    rw [compl_empty, inter_univ]
  have h1 := I.decor ∅ isClosed_empty v (by rw [he]; exact hv) univ (@MeasurableSet.univ _ _)
  rw [setIntegral_univ, probReal_univ, one_smul] at h1
  exact h1

/-- If allowed pairings are Gaussian vectors up to a constant, translations act as expected. -/
theorem far_of_affine (I : Iso b P h r) {χ : Test b.U} {u : HH}
    {c : ℝ} (hu : u ∈ rg b.U) (he : (I.L u : Ω → ℝ) =ᵐ[P] fun x => h x χ - c)
    {T : Set ℂ} {hT : IsClosed T} (f : zsSub (off b.U T hT : Set ℂ))
    (hin : ⟪u, gd (up f)⟫ = ∫ z, extC b.U χ z * f.1 z) :
    ∫ x, ((1 : ℝ) : ℂ) * (cis (h x χ) * cis (h x (cmTestOn (upU f)))) ∂P =
      ((Real.exp (-(‖gd (up f)‖ ^ 2 / 2) - ∫ z, extC b.U χ z * f.1 z) : ℝ) : ℂ) *
        ∫ x, ((1 : ℝ) : ℂ) * cis (h x χ) ∂P := by
  have hg : gd (up f) ∈ rg b.U := gd_mem (W := b.U) (upU f)
  have e1 : ∫ x, ((1 : ℝ) : ℂ) * (cis (h x χ) * cis (h x (cmTestOn (upU f)))) ∂P =
      cis c * egau (‖u + gd (up f)‖ ^ 2) := by
    rw [← I.char (add_mem hu hg), ← integral_const_mul]
    refine integral_congr_ae ?_
    have h2 := I.lap (upU f)
    rw [map_add]
    filter_upwards [he, h2, Lp.coeFn_add (I.L u) (I.L (gd (up f)))] with x h3 h4 h5
    have h4' : (I.L (gd (up f)) : Ω → ℝ) x = h x (cmTestOn (upU f)) := h4
    show ((1 : ℝ) : ℂ) * _ = _
    rw [h5, Pi.add_apply, h3, h4', Complex.ofReal_one, one_mul, ← cis_add, ← cis_add]
    congr 1; ring
  have e2 : ∫ x, ((1 : ℝ) : ℂ) * cis (h x χ) ∂P = cis c * egau (‖u‖ ^ 2) := by
    rw [← I.char hu, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [he] with x h3
    show ((1 : ℝ) : ℂ) * _ = _
    rw [h3, Complex.ofReal_one, one_mul, ← cis_add]
    congr 1; ring
  rw [e1, e2, mul_left_comm]
  congr 1
  unfold egau
  rw [← Complex.ofReal_mul, ← Real.exp_add, norm_add_sq_real, hin]
  congr 2; ring

/-! ### The proper case -/

theorem isoProper_affine {U : Window} {m : ℂ → ℝ} {h : Ω → Fld U} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hh : GFF P h m) (χ : Test U) :
    ((isoProper hU hm hh).L (rv U (extC U χ)) : Ω → ℝ) =ᵐ[P] fun x => h x χ - ∫ z, m z * χ z := by
  have hmi : LocallyIntegrableOn m (points U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  have hz : IsZeroBoundaryGFF U (fun ω => h ω - regular U m) P := ((N25_2.gff_iff hmi).1 hh).2.2
  have e : rv U (extC U χ) = cmIso hgm.1 U ⟨zbRiesz U χ, zbRiesz_mem χ⟩ := by
    rw [rv, extVec, indicator_extC]; rfl
  have e2 : (isoProper hU hm hh).L (rv U (extC U χ)) = zbIso hz hU.2 ⟨zbRiesz U χ, zbRiesz_mem χ⟩ := by
    show zbIso hz hU.2 (back U (rv U (extC U χ))) = _
    rw [e, back_cmIso]
  rw [e2, zbIso_riesz hz hU.2]
  refine (memLp_eval hz χ).coeFn_toLp.trans (ae_of_all _ fun x => ?_)
  show h x χ - regular U m χ = _
  rw [N25_2.regular_apply hmi]

def fdProper {U : Window} {m : ℂ → ℝ} {h : Ω → Fld U} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hh : GFF P h m) : Fd (Background.proper U m) P h 0 where
  iso := isoProper hU hm hh
  meas := hh.2.1
  far T hT f χ _ := far_of_affine (isoProper hU hm hh) (rv_mem _ _)
    (isoProper_affine hU hm hh χ) f (inner_rv_gd hU.2 (extC U χ) (upU f))
  det u hu h0 := condExp_zero_of_char hh.2.1 (fun (φ : Test U) g => cis (g φ))
    (fun φ => measurable_cis_pair φ) (fun φ g => (norm_cis _).le)
    (fun μ ν _ _ he => finite_law_fld he) hu fun φ => h0 φ ⟨0, by simp⟩
  le O hO := by
    refine measurable_iff_comap_le.1 ?_
    exact (N2_3R.measurable_restrictField hO).comp (comap_measurable h)

/-! ### The plane -/

omit [IsProbabilityMeasure P] in
theorem pinned_of_law {h : Ω → PlaneField} (hr : 0 < r) (hh : Measurable h)
    (hl : P.map h = (Background.plane r).law) : ∀ᵐ x ∂P, (reduceField r (h x)).rep = h x := by
  have hne : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have : Fact (points (⊤ : Window)).Nonempty := ⟨hne⟩
  have e : (Background.plane r).law = (wpField r).map fun g => (Gauge.turns r).localize ⊤ g.rep := by
    unfold Background.law; exact ite_eq_left rfl
  have hm : Measurable fun g : WPField r => (Gauge.turns r).localize ⊤ g.rep :=
    (N25_2Pin.measurable_pin_turns hne hr).comp
      ((N2_3R.measurable_restrictField le_top).comp (measurable_rep hr))
  have hs : MeasurableSet {g : PlaneField | (reduceField r g).rep = g} :=
    measurableSet_eq_fun ((measurable_rep hr).comp (measurable_reduce r)) measurable_id
  have h1 : ∀ᵐ g ∂P.map h, (reduceField r g).rep = g := by
    rw [hl, e]
    refine (ae_map_iff hm.aemeasurable hs).2 (ae_of_all _ fun g => ?_)
    show (reduceField r (reduceField r _).rep).rep = (reduceField r _).rep
    rw [(N25_2Pin.rep_spec hne hr _).1]
  exact ae_of_ae_map hh.aemeasurable h1

omit [IsProbabilityMeasure P] in
theorem char_zero_of_mass {h : Ω → PlaneField} (hl : PlaneChar r P h) {χ : TestC}
    (hχ : resonant r χ) (h0 : mass χ ≠ 0) : ∫ x, cis (h x χ) ∂P = 0 := by
  rw [hl χ hχ]; exact ite_eq_right h0

theorem plane_far {h : Ω → PlaneField} (hr : 0 < r) (hh : Measurable h) (hl : PlaneChar r P h)
    {T : Set ℂ} {hT : IsClosed T} (f : zsSub (off (⊤ : Opens ℂ) T hT : Set ℂ)) (χ : TestC)
    (hχ : resonant r χ) :
    ∫ x, ((1 : ℝ) : ℂ) * (cis (h x χ) * cis (h x (cmTestOn (upU f)))) ∂P =
      ((Real.exp (-(‖gd (up f)‖ ^ 2 / 2) - ∫ z, extC ⊤ χ z * f.1 z) : ℝ) : ℂ) *
        ∫ x, ((1 : ℝ) : ℂ) * cis (h x χ) ∂P := by
  by_cases h0 : mass χ = 0
  · let χ0 : TestC0 := mk0 χ h0
    have hex : extC (⊤ : Opens ℂ) χ = χ0.1 := extC_top χ
    refine far_of_affine (b := Background.plane r) (isoPlane hr hh hl) (χ := χ) (u := pr χ0)
      (c := 0) (pr_mem _) ?_ f ?_
    · have e : (isoPlane hr hh hl).L (pr χ0) = (plane_memLp hh hl χ0).toLp _ := plL_pr hh hl χ0
      rw [e]
      exact (plane_memLp hh hl χ0).coeFn_toLp.trans (ae_of_all _ fun x => (sub_zero _).symm)
    · refine (inner_pr_gd χ0 (up f)).trans ?_
      show _ = ∫ z, extC ⊤ χ z * f.1 z
      rw [hex]; rfl
  · let ψ : TestC := (lap0 (up f)).1
    have hψ : mass ψ = 0 := (lap0 (up f)).2
    have hm : mass (χ + ψ) = mass χ := by rw [N22_1Fin.mass_add, hψ, add_zero]
    have h1 := char_zero_of_mass hl hχ h0
    have h2 := char_zero_of_mass hl
      (N22_1Fin.resonant_add hχ (N22_1Fin.resonant_of_mass hψ)) (by rwa [hm])
    have e1 : ∫ x, ((1 : ℝ) : ℂ) * (cis (h x χ) * cis (h x (cmTestOn (upU f)))) ∂P = 0 := by
      rw [← h2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show ((1 : ℝ) : ℂ) * (cis (h x χ) * cis (h x ψ)) = _
      rw [Complex.ofReal_one, one_mul, ← cis_add, ← map_add]
    have e2 : ∫ x, ((1 : ℝ) : ℂ) * cis (h x χ) ∂P = 0 := by
      rw [← h1]
      exact integral_congr_ae (ae_of_all _ fun x => by
        show ((1 : ℝ) : ℂ) * _ = _
        rw [Complex.ofReal_one, one_mul])
    rw [e1, e2, mul_zero]

def fdPlane {h : Ω → PlaneField} (hr : 0 < r) (hh : Measurable h)
    (hl : P.map h = (Background.plane r).law) : Fd (Background.plane r) P h r where
  iso := isoPlane hr hh (planeChar_of_law hr hh hl)
  meas := hh
  far T hT f χ hχ := plane_far hr hh (planeChar_of_law hr hh hl) f χ hχ
  det u hu h0 := by
    have : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
    let X : Ω → WPField r := fun x => reduceField r (h x)
    have hX : Measurable X := (measurable_reduce r).comp hh
    have h1 := condExp_zero_of_char hX (fun (φ : {φ : TestC // resonant r φ}) g => g.character φ.1)
      (fun φ => measurable_character hr φ.2) (fun φ g => (N22_1Fin.norm_character _ _).le)
      (fun μ ν _ _ he => finite_law hr fun φ hφ => he ⟨φ, hφ⟩) hu fun φ => by
        refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h0 φ.1 φ.2)
        exact congrArg ((u x : ℂ) * ·) (character_reduce hr φ.2 (h x))
    -- the field is a function of its reduction
    have hle : observed X ≤ observed h := by
      refine measurable_iff_comap_le.1 ?_
      exact (measurable_reduce r).comp (comap_measurable h)
    have hge : observed h ≤ cmp (observed X) P := by
      rintro _ ⟨D, hD, rfl⟩
      refine ⟨hh hD, X ⁻¹' (ModField.rep ⁻¹' D), ⟨_, measurable_rep hr hD, rfl⟩, ?_⟩
      filter_upwards [pinned_of_law hr hh hl] with x hx
      show h x ∈ D ↔ (reduceField r (h x)).rep ∈ D
      rw [hx]
    refine (ae_eq_condExp_of_forall_setIntegral_eq hh.comap_le hu
      (fun _ _ _ => integrableOn_zero) (fun B hB _ => ?_) aestronglyMeasurable_zero).symm
    obtain ⟨-, C, hC, hBC⟩ := hge B hB
    have h2 : ∫ x in B, u x ∂P = ∫ x in C, u x ∂P :=
      setIntegral_congr_set (hBC.mono fun x hx => propext hx)
    rw [h2, ← setIntegral_condExp hX.comap_le hu hC]
    have h3 : ∫ x in C, (P[u | observed X]) x ∂P = ∫ x in C, (0 : ℝ) ∂P :=
      integral_congr_ae (ae_restrict_of_ae h1)
    have h4 : ∫ x in C, (P[u | MeasurableSpace.comap X inferInstance]) x ∂P = ∫ x in C, (0 : ℝ) ∂P := h3
    rw [h4]
    simp
  le O hO := by
    rcases (points O).eq_empty_or_nonempty with h0 | hne
    · have hsub : ∀ g k : Fld O, g = k := fun g k => N25_2.fld_ext fun φ => by
        have h0 : φ = 0 := by
          ext z
          exact image_eq_zero_of_notMem_tsupport fun hz => by
            have : z ∈ points O := φ.tsupport_subset hz
            rw [h0] at this; exact this
        rw [h0, map_zero, map_zero]
      refine measurable_iff_comap_le.1 ?_
      have e : (fun x => (Background.plane r).gauge.localize O (h x)) = fun _ => 0 :=
        funext fun x => hsub _ _
      exact e ▸ (@measurable_const _ _ _ (observed h) (0 : Fld O))
    · refine measurable_iff_comap_le.1 ?_
      exact ((N25_2Pin.measurable_pin_turns hne hr).comp
        (N2_3R.measurable_restrictField hO)).comp (comap_measurable h)

end IGBlueprint.Lib.N25_1Fin
