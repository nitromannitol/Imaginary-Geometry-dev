import IGBlueprint.Lib.N25_3FinCore
import IGBlueprint.Lib.N25_3FinMeas
import IGBlueprint.Lib.N25_3FinTrans
import IGBlueprint.Lib.N22_1FinIdx

/-!
# Node 25.3: a local field does not see translations off the wall

Let `h = M + N` where `M` is harmonic in the random window `A` and `N` is the zero-boundary field of
`A` given `A` and the pinned `M`. Then the weight of the event `wall A ⊆ T`, `A ∈ B` reacts to
translations supported off the closed set `T` as a constant does (`far_law`, `far_ev`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  N25_1Fin

variable {b : Background}

/-- Allowed characters do not see the pin. -/
theorem pin_fr (hb : b.valid) {φ : Test b.U} (hφ : Fr b φ) (k : Fld b.U) :
    cis (b.gauge.pin k φ) = cis (k φ) := by
  obtain ⟨U, m, g⟩ := b
  cases g with
  | absolute => rfl
  | constants =>
    show cis (Gauge.constants.pin k φ) = _
    rw [N25_2Pin.pin_constants_apply, show mass φ = 0 from hφ, mul_zero, sub_zero]
  | turns r =>
    rcases hb with ⟨-, -, -, hg⟩ | ⟨hU, -, hg⟩
    · exact Gauge.noConfusion hg
    · dsimp only at hU
      subst hU
      exact (N21_2Fin.cis_respects (show resonant r φ from hφ) _ _
        (pin_congr (V := ⊤) ⟨0, trivial⟩ hg k)).symm

theorem adm_allowed (hb : b.valid) {A : Window} (hA : b.allowed A) : ZBAdmissible A := by
  rcases hb with ⟨hU, -⟩ | ⟨hU, -⟩
  · exact InteractingSLE.GFF.zbAdmissible_mono hA.1 hU.2
  · exact hA.2 hU

theorem mass_cmTestOn {U : Opens ℂ} (f : zsSub (U : Set ℂ)) : mass (cmTestOn f) = 0 :=
  (lap0 (up f)).2

/-- The Green form of a translated test. -/
theorem gc_add_lap {U A : Window} (hA : ZBAdmissible A) (χ : Test U) (f : zsSub (U : Set ℂ))
    (hf : tsupport f.1 ⊆ points A) :
    greenCov (points A) (χ + cmTestOn f : Test U) (χ + cmTestOn f : Test U) =
      greenCov (points A) χ χ + 2 * (∫ z, extC U χ z * f.1 z) + ‖gd (up f)‖ ^ 2 := by
  let f' : zsSub (A : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, hf⟩
  have e1 : ((χ + cmTestOn f : Test U) : ℂ → ℝ) = (extC U χ + cmTest (zsTest f'.2) : TestC) := by
    funext z
    show χ z + cmTest (zsTest f.2) z = extC U χ z + cmTest (zsTest f'.2) z
    rw [coe_extC]; rfl
  have e2 : (χ : ℂ → ℝ) = extC U χ := (coe_extC χ).symm
  have h1 := norm_rv_sq hA (extC U χ + cmTest (zsTest f'.2))
  rw [rv_add hA, rv_lap hA f', norm_add_sq_real, inner_rv_gd hA, norm_rv_sq hA] at h1
  have h2 : greenCov (points A) (χ + cmTestOn f : Test U) (χ + cmTestOn f : Test U) =
      greenCov (A : Set ℂ) (extC U χ + cmTest (zsTest f'.2) : TestC)
        (extC U χ + cmTest (zsTest f'.2) : TestC) := by rw [e1]; rfl
  have h3 : greenCov (points A) χ χ = greenCov (A : Set ℂ) (extC U χ) (extC U χ) := by
    rw [← e2]; rfl
  rw [h2, h3, ← h1]; rfl

/-- the weight of an event, as a complex number -/
def wt {Ω : Type} (E : Set Ω) (x : Ω) : ℂ := ((E.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)

theorem ae_wt {Ω : Type} {G : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} (hE : Known P G E) :
    ∃ C, MeasurableSet[G] C ∧ wt E =ᵐ[P] wt C := by
  obtain ⟨C, hC, h1⟩ := hE
  exact ⟨C, hC, h1.mono fun x hx => congrArg (fun t : ℝ => (t : ℂ)) (ind_congr hx)⟩

section Law

variable {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Ω → H} {h M : Ω → Fld b.U} {A : Ω → Window}

theorem norm_wt {Ω : Type} (E : Set Ω) (x : Ω) : ‖wt E x‖ ≤ 1 := by
  unfold wt
  rw [Complex.norm_real]
  by_cases hx : x ∈ E <;> simp [hx]

theorem aesm_mean (hb : b.valid) (hS : Recorded P (readSigma P F) (b.gauge.pin ∘ M))
    {φ : Test b.U} (hφ : Fr b φ) :
    AEStronglyMeasurable[readSigma P F] (fun x => cis (M x φ)) P := by
  have hp : Measurable fun g : Fld b.U => g φ := measurable_distOn_apply φ
  have h1 : AEStronglyMeasurable[readSigma P F] (fun x => b.gauge.pin (M x) φ) P :=
    N22_1Fin.aesm_of_known (hp.comp_aemeasurable hS.1) fun B hB => hS.2 _ (hp hB)
  exact (continuous_cis.comp_aestronglyMeasurable h1).congr (ae_of_all _ fun x => pin_fr hb hφ _)

theorem mean_char (hb : b.valid) (hh : AEMeasurable h P)
    (hS : SplitMean b P (readSigma P F) h A M) {φ : Test b.U} (hφ : Fr b φ) {B : Set Window}
    (hB : MeasurableSet B) :
    ∫ x, wt (A ⁻¹' B) x * cis (h x φ) ∂P =
      ∫ x, wt (A ⁻¹' B) x * (cis (M x φ) * egau (greenCov (points (A x)) φ φ)) ∂P := by
  obtain ⟨hA, hM, hpM, -, hG⟩ := hS
  have hle := N21_3.readSigma_le P F
  have hev : Measurable fun g : Fld b.U => g φ := measurable_distOn_apply φ
  obtain ⟨C, hC, hCE⟩ := ae_wt (hA.2 B hB)
  have hm1 : AEStronglyMeasurable[readSigma P F] (fun x => wt (A ⁻¹' B) x * cis (M x φ)) P := by
    have h1 : StronglyMeasurable[readSigma P F] (wt C) :=
      Complex.continuous_ofReal.comp_stronglyMeasurable (stronglyMeasurable_one.indicator hC)
    exact (h1.aestronglyMeasurable.mul (aesm_mean hb hpM hφ)).congr
      (hCE.mono fun x hx => congrArg (· * cis (M x φ)) hx.symm)
  have hd : AEMeasurable (fun x => h x φ - M x φ) P :=
    (hev.comp_aemeasurable hh).sub (hev.comp_aemeasurable hM)
  have h2 := integral_mul_condExp hle hm1 (C := 1) (fun x => by
    rw [norm_mul, norm_cis, mul_one]; exact norm_wt _ _) (integrable_cis hd)
  have e1 : ∫ x, wt (A ⁻¹' B) x * cis (h x φ) ∂P =
      ∫ x, wt (A ⁻¹' B) x * cis (M x φ) * cis (h x φ - M x φ) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = wt (A ⁻¹' B) x * cis (M x φ) * cis (h x φ - M x φ)
    rw [mul_assoc, ← cis_add, add_sub_cancel]
  rw [e1, h2]
  refine integral_congr_ae ?_
  filter_upwards [hG.2.2 φ] with x hx
  have hx' : (P[fun x => cis (h x φ - M x φ) | readSigma P F]) x =
      charGaussian 0 (greenCov (points (A x)) φ φ) := hx
  show _ * (P[fun x => cis (h x φ - M x φ) | readSigma P F]) x = _
  rw [hx', charGaussian_zero, mul_assoc]

theorem far_law (hb : b.valid) (hh : AEMeasurable h P)
    (hS : SplitMean b P (readSigma P F) h A M) (hall : ∀ᵐ x ∂P, b.allowed (A x)) {T : Set ℂ}
    (hT : IsClosed T) {B : Set Window} (hB : MeasurableSet B) (hBT : ∀ V ∈ B, b.wall V ⊆ T)
    (f : zsSub (off b.U T hT : Set ℂ)) {χ : Test b.U} (hχ : Fr b χ) :
    ∫ x, wt (A ⁻¹' B) x * (cis (h x χ) * cis (h x (cmTestOn (upU f)))) ∂P =
      ((Real.exp (-(‖gd (up f)‖ ^ 2 / 2) - ∫ z, extC b.U χ z * f.1 z) : ℝ) : ℂ) *
        ∫ x, wt (A ⁻¹' B) x * cis (h x χ) ∂P := by
  have h1 := mean_char hb hh hS (fr_add hχ (fr_of_mass (mass_cmTestOn (upU f)))) hB
  have h2 := mean_char hb hh hS hχ hB
  have e : ∀ x, cis (h x χ) * cis (h x (cmTestOn (upU f))) = cis (h x (χ + cmTestOn (upU f))) :=
    fun x => by rw [map_add, cis_add]
  simp only [e]
  rw [h1, h2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hS.2.2.2.1, hall] with x hx hax
  by_cases hxB : A x ∈ B
  swap
  · have : wt (A ⁻¹' B) x = 0 := by
      unfold wt
      rw [indicator_of_notMem (show x ∉ A ⁻¹' B from hxB), Complex.ofReal_zero]
    simp only [this, zero_mul, mul_zero]
  have hsub : tsupport f.1 ⊆ points (A x) := fun z hz => by
    have h3 := f.2.2.2 hz
    by_contra h4
    exact h3.2 (hBT _ hxB ⟨h3.1, h4⟩)
  have hA := adm_allowed hb hax
  have hM0 : M x (cmTestOn (upU f)) = 0 := by
    obtain ⟨g, hg, hgM⟩ := hx
    rw [hgM _ ((tsupport_cmTest_subset (upU f).2).trans hsub)]
    exact HarmLoc.integral_mul_cmTest_of_harmonic (A x).isOpen hg (zsTest (upU f).2) hsub
  have hg := gc_add_lap hA χ (upU f) hsub
  show wt _ x * (cis (M x (χ + cmTestOn (upU f))) * _) = _ * (wt _ x * (cis (M x χ) * _))
  rw [map_add, hM0, add_zero, hg]
  have e2 : egau (greenCov (points (A x)) χ χ + 2 * (∫ z, extC b.U χ z * (upU f).1 z) +
      ‖gd (up (upU f))‖ ^ 2) = ((Real.exp (-(‖gd (up f)‖ ^ 2 / 2) - ∫ z, extC b.U χ z * f.1 z) : ℝ)
        : ℂ) * egau (greenCov (points (A x)) χ χ) := by
    unfold egau
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    show -((_ + 2 * (∫ z, extC b.U χ z * f.1 z) + ‖gd (up f)‖ ^ 2) / 2) = _
    ring
  rw [e2]; ring

end Law

/-- **Transfer to another space with the same joint law.** -/
theorem far_ev {Ω₁ Ω₂ H : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace H]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {F : Ω₂ → H}
    {h₁ : Ω₁ → Fld b.U} {A₁ : Ω₁ → Window} {h₂ M : Ω₂ → Fld b.U} {A₂ : Ω₂ → Window}
    (hb : b.valid) (h1m : Measurable h₁) (hA1m : Measurable A₁)
    (hl : HasLawOn P₂ (fun x => (h₂ x, A₂ x)) (P₁.map fun x => (h₁ x, A₁ x)))
    (hS : SplitMean b P₂ (readSigma P₂ F) h₂ A₂ M) (hall : ∀ᵐ x ∂P₁, b.allowed (A₁ x))
    {T : Set ℂ} (hT : IsClosed T) {B : Set Window} (hB : MeasurableSet B)
    (hBT : ∀ V ∈ B, b.wall V ⊆ T) :
    FarG b P₁ h₁ T hT ((A₁ ⁻¹' B).indicator fun _ => (1 : ℝ)) := by
  intro f χ hχ
  have h12 : Measurable fun x => (h₁ x, A₁ x) := h1m.prodMk hA1m
  have hh₂ : AEMeasurable h₂ P₂ := measurable_fst.comp_aemeasurable hl.1
  have hA₂ : AEMeasurable A₂ P₂ := hS.1.1
  have hall₂ : ∀ᵐ x ∂P₂, b.allowed (A₂ x) := by
    have h3 : P₂.map A₂ = P₁.map A₁ := by
      have h4 := congrArg (Measure.map Prod.snd) hl.2
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hl.1,
        Measure.map_map measurable_snd h12] at h4
      exact h4
    have h5 : ∀ᵐ V ∂P₁.map A₁, b.allowed V :=
      (ae_map_iff hA1m.aemeasurable (measurableSet_allowed b)).2 hall
    exact ae_of_ae_map hA₂ (by rw [h3]; exact h5)
  have key := far_law hb hh₂ hS hall₂ hT hB hBT f hχ
  have tr : ∀ G : Fld b.U × Window → ℂ, Measurable G →
      ∫ x, G (h₂ x, A₂ x) ∂P₂ = ∫ x, G (h₁ x, A₁ x) ∂P₁ := fun G hG => by
    rw [← integral_map hl.1 hG.aestronglyMeasurable, hl.2,
      integral_map h12.aemeasurable hG.aestronglyMeasurable]
  have hw : Measurable fun y : Fld b.U × Window => wt B y.2 :=
    (Complex.measurable_ofReal.comp (measurable_const.indicator hB)).comp measurable_snd
  have hc : ∀ φ : Test b.U, Measurable fun y : Fld b.U × Window => cis (y.1 φ) := fun φ =>
    (N21_2Fin.measurable_cis_pair φ).comp measurable_fst
  have t1 := tr (fun y => wt B y.2 * (cis (y.1 χ) * cis (y.1 (cmTestOn (upU f)))))
    (hw.mul ((hc χ).mul (hc _)))
  have t2 := tr (fun y => wt B y.2 * cis (y.1 χ)) (hw.mul (hc χ))
  exact t1.symm.trans (key.trans (congrArg _ t2))

end IGBlueprint.Lib.N25_3Fin
