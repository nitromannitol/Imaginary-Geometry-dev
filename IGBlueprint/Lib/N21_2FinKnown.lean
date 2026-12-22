import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N21_3FinCanon
import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.ArcNonconstancy

/-! # Node 21.2: small facts which the library proves above the statement of node 21.2

These lemmas are proved in `N22_1FinMeas`, `N26_1FinCut`, `N74_1Ray`, `N74_1Refl` and `N4_5L`. Those files
import the statement of node 21.2, so the proofs are repeated here from files below it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2FinK

open IGBlueprint IGBlueprint.Lib.N21_3

section Read

variable {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}

theorem known_iff {F : Ω → H} {A : Set Ω} :
    Known P (observed F) A ↔ ∃ C, MeasurableSet C ∧ ∀ᵐ x ∂P, x ∈ A ↔ F x ∈ C := by
  constructor
  · rintro ⟨B, ⟨C, hC, rfl⟩, h⟩; exact ⟨C, hC, h⟩
  · rintro ⟨C, hC, h⟩; exact ⟨_, ⟨C, hC, rfl⟩, h⟩

theorem mem_readSigma {F : Ω → H} {A : Set Ω} :
    MeasurableSet[readSigma P F] A ↔
      MeasurableSet A ∧ ∃ C, MeasurableSet C ∧ ∀ᵐ x ∂P, x ∈ A ↔ F x ∈ C := by
  constructor
  · intro h
    exact ⟨readSigma_le P F _ h, known_iff.1 (known_of_readSigma P F h)⟩
  · rintro ⟨h1, h2⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨h1, known_iff.2 h2⟩

/-- **A map all of whose events are read from `F` is a measurable function of `F`.** -/
theorem known_factor {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {F : Ω → H} {M : Ω → Z}
    (h : ∀ B : Set Z, MeasurableSet B → ∃ C, MeasurableSet C ∧ ∀ᵐ x ∂P, x ∈ M ⁻¹' B ↔ F x ∈ C) :
    ∃ g : H → Z, Measurable g ∧ ∀ᵐ x ∂P, M x = g (F x) := by
  have he : MeasurableEmbedding (MeasurableSpace.mapNatBool Z) :=
    (MeasurableSpace.measurable_mapNatBool Z).measurableEmbedding
      (MeasurableSpace.injective_mapNatBool Z)
  choose C hC hCM using fun n : ℕ =>
    h ((fun z => MeasurableSpace.mapNatBool Z z n) ⁻¹' {true})
      (((measurable_pi_apply n).comp (MeasurableSpace.measurable_mapNatBool Z))
        (measurableSet_singleton _))
  let G : H → ℕ → Bool := fun y n => decide (y ∈ C n)
  have hG : Measurable G := measurable_pi_iff.2 fun n => measurable_to_bool (by
    have : (fun y => decide (y ∈ C n)) ⁻¹' {true} = C n := by ext; simp
    rw [this]; exact hC n)
  obtain ⟨r, hr, hre⟩ := he.exists_measurable_extend (g := (id : Z → Z)) measurable_id
    fun _ => ‹Nonempty Z›
  refine ⟨r ∘ G, hr.comp hG, ?_⟩
  filter_upwards [ae_all_iff.2 hCM] with x hx
  have : G (F x) = MeasurableSpace.mapNatBool Z (M x) := by
    funext n
    have := hx n
    simp only [mem_preimage, mem_singleton_iff] at this
    show decide (F x ∈ C n) = _
    by_cases hc : F x ∈ C n
    · rw [decide_eq_true hc, this.2 hc]
    · rw [decide_eq_false hc]
      exact (Bool.eq_false_iff.2 fun hh => hc (this.1 hh)).symm
  show M x = r (G (F x))
  rw [this]
  exact (congrFun hre (M x)).symm

end Read

theorem measurable_test {U : Window} {Ω : Type} [MeasurableSpace Ω] {h : Ω → Fld U} (hh : Measurable h) (φ : Test U) :
    Measurable fun ω => cis (h ω φ) :=
  (show Continuous cis by unfold cis; fun_prop).measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp hh)

theorem continuous_charGaussian : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
  unfold charGaussian
  fun_prop

theorem arg_cis {x : ℝ} (hx : x ∈ Ioc (-π) π) : Complex.arg (cis x) = x := by
  rw [cis, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hx]

/-- Images of two old points approach each other. -/
theorem old_contract {e : PlaneRay} (hU : Continuous e.U) {s t x y x' y' : ℝ} (hst : s ≤ t)
    (h : e.oldPoint s t x y) (h' : e.oldPoint s t x' y') :
    Real.exp (t / 2) * (y' - y) ≤ max 0 (Real.exp (s / 2) * (x' - x)) := by
  obtain ⟨Z, hZ, hZc, hZs, hZt, -, -⟩ := N21_3Fin.WP_of_old hU hst h
  obtain ⟨Z', hZ', hZc', hZs', hZt', -, -⟩ := N21_3Fin.WP_of_old hU hst h'
  have := N21_3Fin.WP.le hst hZ hZ' hZc hZc'
  rw [hZs, hZt, hZs', hZt'] at this
  have e1 : ∀ a b : ℝ, 2 * π - a - (2 * π - b) = b - a := fun a b => by ring
  rwa [e1, e1] at this

/-- A generated ray is not at `0` for all times up to `u`. -/
theorem not_forall_eta_eq_zero {e : PlaneRay} (hg : e.generated) (u : ℝ) :
    ¬ ∀ s ≤ u, e.η s = 0 := by
  intro h
  have htr : e.trace u = {0} := by
    ext z
    simp only [PlaneRay.trace, mem_insert_iff, mem_image, mem_Iic, mem_singleton_iff]
    constructor
    · rintro (hz | ⟨s, hs, rfl⟩)
      · exact hz
      · exact h s hs
    · exact Or.inl
  have hf : Extended (e.inv u) disc (e.domain u) := ((hg u).2.2.2 u le_rfl).2.1.1.1
  have hU : IsComp (pt '' {0})ᶜ (e.domain u) :=
    ⟨pole, fun ⟨_, _, h0⟩ => OnePoint.coe_ne_infty _ h0, by
      rw [PlaneRay.domain, unboundedComp, htr]⟩
  have hcl : IsClosed (pt '' ({0} : Set ℂ)) := by
    rw [image_singleton]
    exact isClosed_singleton
  have hm := ArcNonconstancy.mapsTo_of_isComp hcl hU hf
  refine ArcNonconstancy.not_const_on_arc hf zero_lt_one (pt 0) fun t _ => ?_
  obtain ⟨z, hz, hzt⟩ := hm (SectorSeparation.cpt_mem_unitCircle t)
  rw [← hzt, mem_singleton_iff.1 hz]

end IGBlueprint.Lib.N21_2FinK
