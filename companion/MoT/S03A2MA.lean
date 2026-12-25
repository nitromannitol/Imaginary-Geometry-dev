import MoT.S03A2F

/-!
# A2m, part A: area and length are Borel functions of the field

`meas_dens_seq`: measures with jointly measurable densities `G j (h, ·)` have a vague limit on an open set for a Borel set of `h`, and
the limit is a Borel function (`IGBlueprint.Lib.N76_1VagueReader`: countably many tests decide). `Sch.meas_den2`: the averaged density of
a scheme (area or length) is measurable in the field and the point together.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A2M

open MoT.Anc MoT.S03A1A MoT.S03A2 IGBlueprint.Lib.N76_1VagueLocal

/-! ## The limit of measures with measurable densities -/

section limit
variable {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {A : Type} [MeasurableSpace A]

theorem vg_iff {U : Set X} {m : ℕ → Measure X} (hm : LocFin U m) (μ : Measure X) : Vg U m μ ↔ LocalVague U m μ :=
  ⟨fun H => ⟨H.1, fun K hKU hK => H.2.1 K hK hKU, fun K hKU hK => hm K hK hKU, H.2.2⟩,
    fun H => ⟨H.1, fun K hK hKU => H.2.1 K hKU hK, H.2.2.2⟩⟩

theorem meas_wd (ρ : Measure X) [SFinite ρ] {g : A × X → ℝ} (hg : Measurable g) :
    Measurable fun a => ρ.withDensity fun x => ENNReal.ofReal (g (a, x)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [withDensity_apply _ hB]
  exact Measurable.lintegral_prod_right' (ν := ρ.restrict B) hg.ennreal_ofReal

theorem meas_wd_int (ρ : Measure X) [SFinite ρ] {g : A × X → ℝ} (hg : Measurable g) {f : X → ℝ} (hf : Continuous f) :
    Measurable fun a => ∫ x, f x ∂ρ.withDensity fun x => ENNReal.ofReal (g (a, x)) := by
  have e : (fun a => ∫ x, f x ∂ρ.withDensity fun x => ENNReal.ofReal (g (a, x))) =
      fun a => ∫ x, (ENNReal.ofReal (g (a, x))).toReal • f x ∂ρ := funext fun a =>
    integral_withDensity_eq_integral_toReal_smul (hg.comp measurable_prodMk_left).ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top) f
  rw [e]
  have h1 : Measurable fun p : A × X => (ENNReal.ofReal (g p)).toReal • f p.2 :=
    hg.ennreal_ofReal.ennreal_toReal.smul (hf.measurable.comp measurable_snd)
  exact (StronglyMeasurable.integral_prod_right' (ν := ρ) h1.stronglyMeasurable).measurable

theorem meas_dens_seq [NoncompactSpace X] {U : Set X} (hU : IsOpen U) (ρ : Measure X) [SFinite ρ] {g : ℕ → A × X → ℝ}
    (hg : ∀ j, Measurable (g j)) {m : A → ℕ → Measure X}
    (hm : ∀ a j, m a j = ρ.withDensity fun x => ENNReal.ofReal (g j (a, x))) (hfin : ∀ a, LocFin U (m a))
    {L : A → Measure X} (hL : ∀ a μ, Vg U (m a) μ → L a = μ) (h0 : ∀ a, (¬ ∃ μ, Vg U (m a) μ) → L a = 0) :
    Measurable L ∧ MeasurableSet {a | Vg U (m a) (L a)} := by
  classical
  have h1 : ∀ j, Measurable fun a => m a j := fun j => by simp only [hm]; exact meas_wd ρ (hg j)
  have h2 : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U → ∀ j, Measurable fun a => ∫ z, f z ∂m a j :=
    fun f hf _ _ j => by simp only [hm]; exact meas_wd_int ρ (hg j) hf
  constructor
  · convert Lib.N76_1VagueReader.measurable_measure_choice hU (m := fun j a => m a j) h1 h2 using 1
    funext a
    by_cases h : ∃ μ, LocalVague U (fun n => m a n) μ
    · rw [dite_eq_left h]
      exact hL a _ ((vg_iff (hfin a) _).2 h.choose_spec)
    · rw [dite_eq_right h]
      exact h0 a fun ⟨μ, hμ⟩ => h ⟨μ, (vg_iff (hfin a) _).1 hμ⟩
  · convert Lib.N76_1VagueCertificate.measurableSet_exists_localVague hU (m := fun j a => m a j) h1 h2 using 1
    ext a
    refine ⟨fun h => ⟨_, (vg_iff (hfin a) _).1 h⟩, fun ⟨μ, hμ⟩ => ?_⟩
    have h3 := (vg_iff (hfin a) _).2 hμ
    show Vg U (m a) (L a)
    rw [hL a μ h3]; exact h3

end limit

/-! ## The density of a scheme -/

variable {T : Type} [MetricSpace T] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]

theorem _root_.MoT.S03A2.Sch.meas_D2 (S : Sch T) (U : Window) : Measurable fun p : (Fld U × T) × ℝ => S.D p.1.1 p.2 p.1.2 := by
  have h1 : Measurable fun p : (Fld U × T) × ℝ => (p.2, p.1.2) := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have h2 : Measurable fun p : (Fld U × T) × ℝ => ((p.2 + S.a, S.y p.2 p.1.2), p.1.1) :=
    ((measurable_snd.add_const _).prodMk (S.cont_y.measurable.comp h1)).prodMk (measurable_fst.comp measurable_fst)
  have h3 := (measurable_ev S.moll U).comp h2
  have h4 : Measurable fun p : (Fld U × T) × ℝ => S.c p.2 * Real.exp (S.lam * ev U S.φ ((p.2 + S.a, S.y p.2 p.1.2), p.1.1)) :=
    (S.cont_c.measurable.comp measurable_snd).mul (Real.measurable_exp.comp (h3.const_mul _))
  have h5 : MeasurableSet {p : (Fld U × T) × ℝ | (p.2, p.1.2) ∈ S.ok U} := h1 (S.isOpen_ok U).measurableSet
  convert h4.indicator h5 using 1
  funext p
  by_cases hp : (p.2, p.1.2) ∈ S.ok U
  · rw [S.D_ok _ hp, indicator_of_mem (show p ∈ {p : (Fld U × T) × ℝ | (p.2, p.1.2) ∈ S.ok U} from hp)]
    have e : ev U S.φ ((p.2 + S.a, S.y p.2 p.1.2), p.1.1) = p.1.1 (S.test U p.2 p.1.2) := ite_eq_left hp
    rw [e]
  · rw [indicator_of_notMem (show p ∉ {p : (Fld U × T) × ℝ | (p.2, p.1.2) ∈ S.ok U} from hp)]; exact ite_eq_right hp

theorem meas_int2 {B : Type} [MeasurableSpace B] {F : B × ℝ → ℝ} (hF : Measurable F) (a b : ℝ) :
    Measurable fun t => ∫ s in a..b, F (t, s) := by
  have h2 : ∀ c d : ℝ, Measurable fun t => ∫ s in Ioc c d, F (t, s) := fun c d =>
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc c d))).measurable
  exact (h2 a b).sub (h2 b a)

theorem _root_.MoT.S03A2.Sch.meas_den2 (S : Sch T) (U : Window) (n : ℕ) : Measurable fun p : Fld U × T => S.den p.1 n p.2 :=
  (meas_int2 (S.meas_D2 U) (n : ℝ) (2 * n)).const_mul (n : ℝ)⁻¹

/-! ## Area and length -/

theorem area_borel (γ : ℝ) (U : Window) : Measurable (qArea γ : Fld U → Measure ℂ) ∧
    MeasurableSet {h : Fld U | QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)} := by
  refine meas_dens_seq (g := fun j (p : Fld U × ℂ) => (areaS γ).den p.1 (2 ^ j) p.2) U.isOpen (volume.restrict (points U))
    (fun j => (areaS γ).meas_den2 U (2 ^ j)) (m := fun h => areaSeq γ h) (fun h j => ?_)
    (fun h => (area_rep γ h).locFin (areaS_fits γ U)) (L := qArea γ) (fun h μ H => qArea_unique H) fun h H => ?_
  · unfold areaSeq areaApp Sch.den
    simp only [areaS_D]
  · unfold qArea; exact dite_eq_right H

theorem edge_borel (γ : ℝ) {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) : Measurable (edgeLen γ J : Fld U → Measure ℝ) ∧
    MeasurableSet {h : Fld U | QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h)} := by
  refine meas_dens_seq (g := fun j (p : Fld U × ℝ) => (edgeS γ).den p.1 (2 ^ j) p.2) hJ.1 volume
    (fun j => (edgeS γ).meas_den2 U (2 ^ j)) (m := fun h => edgeSeq γ h) (fun h j => ?_)
    (fun h => (edge_rep γ h J).locFin (edgeS_fits γ hJ)) (L := edgeLen γ J)
    (fun h μ H => (edgeLen_spec H).unique hJ.1 H) fun h H => ?_
  · unfold edgeSeq edgeApp Sch.den
    simp only [edgeS_D]
  · unfold edgeLen; exact dite_eq_right H

end MoT.S03A2M
