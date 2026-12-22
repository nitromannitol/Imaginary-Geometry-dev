import IGBlueprint.Lib.N22_1FinRs
import IGBlueprint.Lib.N22_1FinGlue
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N25_2Plane

/-!
# Node 22.1: the plane ray next to a proper field

`paste` is the law of a plane pair `x` and a proper field `h` on `U`, where the restriction of `h`
to the window `O`, modulo `r`, is that of the field of `x`, and the rest of `h` is conditionally
independent of `x`. For a bounded function `w` of the past at a stop and a direction `θ` in `U`
off the trace where `w` does not vanish, the characters of `h` weighted by `w` transform under `Lθ`
as those of a field with zero boundary values off the trace (`paste_dir`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U O : Window} {m : ℂ → ℝ} {r : ℝ}

/-- the reading of a field on `U` in the window `O` modulo `r` -/
def rd (r : ℝ) (O : Window) (h : Fld U) : ModField O r := reduceField r (restrictField O h)

theorem measurable_rd (hOU : O ≤ U) : Measurable (rd (U := U) r O) :=
  (measurable_reduceField r).comp (N2_3R.measurable_restrictField hOU)

theorem gff_map_eq (hU : properData U m) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fld U} (hG : GFF P h m) : P.map h = gffLaw U m := by
  have hml := locallyIntegrableOn_of_proper hU
  have hZ := hU.1.2
  have h1 := N25_2.gff_gffLaw hZ hml
  have hP := hG.1
  have := N25_2.isProbabilityMeasure_gffLaw hZ hml
  have : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hG.2.1.aemeasurable).2 inferInstance
  refine N21_2Fin.finite_law_fld fun φ => ?_
  rw [integral_map hG.2.1.aemeasurable
    (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable, N26_1Fin.gff_char hZ hG φ]
  exact (N26_1Fin.gff_char hZ h1 φ).symm

/-- **The local laws modulo `r` are equivalent.** -/
theorem read_equiv (hr : 0 < r) (hU : properData U m) (hOU : insideCompactly O U)
    (hO : (points O).Nonempty) :
    Equivalent ((gffLaw U m).map (rd r O)) ((wpField r).map fun x => x.part O) := by
  have : Fact (points O).Nonempty := ⟨hO⟩
  have hOU' : O ≤ U := subset_closure.trans hOU.2
  have h1 := N25_2.clause_one (g := Gauge.turns r) hr hU.1 hU.2.2.2.2 hOU
  have hm := measurable_reduceField (U := O) r
  have h2 := N25_2.equivalent_map hm h1
  have hrep := N21_2Fin.measurable_rep (V := O) hr
  have e1 : ((Gauge.turns r).properLaw U m O).map (reduceField r) = (gffLaw U m).map (rd r O) := by
    refine (Measure.map_map (μ := gffLaw U m) (f := fun h => (rd r O h).rep) hm
      (hrep.comp (measurable_rd hOU'))).trans ?_
    congr 1
    funext h
    exact N21_2Fin.reduce_rep hr _
  have e2 : ((Gauge.turns r).planeLaw O).map (reduceField r) =
      (wpField r).map fun x => x.part O := by
    refine (Measure.map_map (μ := wpField r) (f := fun x => (x.part O).rep) hm
      (hrep.comp (measurable_part hr O))).trans ?_
    congr 1
    funext h
    exact N21_2Fin.reduce_rep hr _
  rwa [e1, e2] at h2

/-! ### Shifts seen in the window -/

theorem rd_shift (hr : 0 < r) (hO : (points O).Nonempty) (hOU : O ≤ U) (θ : zsSub (U : Set ℂ))
    (s : ℝ) (h : Fld U) :
    rd r O (h + dirFld U θ s) = slide (dirFld O θ s) (rd r O h) := by
  have : Fact (points O).Nonempty := ⟨hO⟩
  unfold rd
  rw [slide_reduce hr]
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  show restrictField O (h + dirFld U θ s) φ = restrictField O h φ + dirFld O θ s φ
  rw [N2_3R.restrictField_apply hOU, N2_3R.restrictField_apply hOU, N2_3R.asTest_eq hOU]
  show h _ + dirFld U θ s _ = _
  rw [dirFld_apply, dirFld_apply]
  congr 3
  funext z
  simp [N2_3R.incl, TestFunction.monoCLM_apply, hOU]

theorem part_slide (hr : 0 < r) (hO : (points O).Nonempty) (θ : zsSub (U : Set ℂ)) (s : ℝ)
    (x : WPField r) : (slide (dirFld ⊤ θ s) x).part O = slide (dirFld O θ s) (x.part O) := by
  have : Fact (points O).Nonempty := ⟨hO⟩
  have hf : ∀ g : PlaneField, (reduceField r g).part O = rd r O g := fun g => by
    unfold rd ModField.part
    rw [← partMap_reduce r le_top, ← partMap_reduce r le_top, N21_2Fin.reduce_rep hr]
  let θ' : zsSub ((⊤ : Window) : Set ℂ) := ⟨θ.1, θ.2.1, θ.2.2.1, subset_univ _⟩
  show (reduceField r _).part O = _
  rw [hf]
  exact rd_shift hr hO le_top θ' s x.rep

/-- **Transfer of the invariance to the proper field.** -/
theorem read_invariant (hr : 0 < r) (hU : properData U m) (hOU : insideCompactly O U)
    (hO : (points O).Nonempty) {β : ModField O r → ℂ} (hβ : Measurable β) {B : ℝ}
    (hB : ∀ y, ‖β y‖ ≤ B) (θ : zsSub (U : Set ℂ))
    (h : DirInv (wpField r) (fun x => β (x.part O)) θ) (s : ℝ) :
    ∀ᵐ g ∂gffLaw U m, β (rd r O (g + dirFld U θ s)) = β (rd r O g) := by
  have : Fact (points O).Nonempty := ⟨hO⟩
  have hOU' : O ≤ U := subset_closure.trans hOU.2
  have hpart := measurable_part hr O
  have h1 := shift_invariant hr θ (b := fun x => β (x.part O)) (hβ.comp hpart) (C := B)
    (fun x => hB _) h s
  simp only [part_slide hr hO] at h1
  have hS : MeasurableSet {y : ModField O r | β (slide (dirFld O θ s) y) = β y} :=
    measurableSet_eq_fun (hβ.comp (measurable_slide hr _)) hβ
  have h2 : ∀ᵐ y ∂(wpField r).map (fun x => x.part O), β (slide (dirFld O θ s) y) = β y :=
    (ae_map_iff hpart.aemeasurable hS).2 h1
  have h3 := (read_equiv hr hU hOU hO).1.ae_le h2
  filter_upwards [ae_of_ae_map (measurable_rd hOU').aemeasurable h3] with g hg
  rw [rd_shift hr hO hOU']
  exact hg

/-- **Characters of the proper field weighted by an invariant function of its reading.** -/
theorem gff_dir (hr : 0 < r) (hU : properData U m) (hOU : insideCompactly O U)
    (hO : (points O).Nonempty) {β : ModField O r → ℂ} (hβ : Measurable β) {B : ℝ}
    (hB : ∀ y, ‖β y‖ ≤ B) (θ : zsSub (U : Set ℂ))
    (h : DirInv (wpField r) (fun x => β (x.part O)) θ) (χ : Test U) :
    ∫ g, cis (g (χ + cmTestOn θ)) * β (rd r O g) ∂gffLaw U m =
      (Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, χ z * θ.1 z) : ℂ) *
        ∫ g, cis (g χ) * β (rd r O g) ∂gffLaw U m := by
  have hml := locallyIntegrableOn_of_proper hU
  have hZ := hU.1.2
  have hG := N25_2.gff_gffLaw hZ hml
  have hP := hG.1
  have hOU' : O ≤ U := subset_closure.trans hOU.2
  have hrd := measurable_rd (r := r) hOU'
  set P := gffLaw U m with hPdef
  set c := ∫ g, cis (g χ) * β (rd r O g) ∂P with hc
  set I := ∫ z, χ z * θ.1 z with hI
  have hXm : Measurable fun g : Fld U => g (cmTestOn θ) := measurable_distOn_apply _
  have hfm : Measurable fun g : Fld U => cis (g χ) * β (rd r O g) :=
    (N21_2Fin.measurable_cis_pair χ).mul (hβ.comp hrd)
  have hfB : ∀ g : Fld U, ‖cis (g χ) * β (rd r O g)‖ ≤ B := fun g => by
    rw [norm_mul, norm_cis, one_mul]; exact hB _
  have hm0 : ∫ z, m z * cmTestOn θ z = 0 :=
    LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hU.2.2.2.2 (zsTest θ.2) θ.2.2.2
  have hreal : ∀ s : ℝ, ∫ g, cis (g χ) * β (rd r O g) * Complex.exp (s * (g (cmTestOn θ) : ℂ)) ∂P =
      c * Complex.exp ((gradEnergy θ.1 / 2 : ℂ) * (s : ℂ) ^ 2 + Complex.I * I * s) := fun s => by
    set D : Fld U → ℝ := fun g => N26_1Fin.dens m θ s g with hD
    have hDm : Measurable D := Real.measurable_exp.comp ((hXm.const_mul s).add_const _)
    have htilt := N26_1Fin.gff_tilt hZ hml hG θ s
    have hlaw := gff_map_eq hU htilt
    have hshift : ∀ g : Fld U, g + (-s) • regular U θ.1 = g + dirFld U θ (-s) := fun g => rfl
    have hSm : Measurable fun g : Fld U => g + dirFld U θ (-s) := N25_2.measurable_add_fld _
    have e1 : c = ∫ g, cis ((g + dirFld U θ (-s)) χ) * β (rd r O (g + dirFld U θ (-s)))
        ∂P.withDensity fun g => ENNReal.ofReal (D g) := by
      have e0 : c = ∫ g, cis (g χ) * β (rd r O g) ∂(P.withDensity fun g =>
          ENNReal.ofReal (D g)).map fun g => g + dirFld U θ (-s) := by
        rw [hc]
        exact congrArg (fun μ : Measure (Fld U) => ∫ g, cis (g χ) * β (rd r O g) ∂μ) hlaw.symm
      rw [e0]
      exact integral_map (f := fun g : Fld U => cis (g χ) * β (rd r O g)) hSm.aemeasurable
        hfm.aestronglyMeasurable
    have e2 : ∀ᵐ g ∂P.withDensity fun g => ENNReal.ofReal (D g),
        cis ((g + dirFld U θ (-s)) χ) * β (rd r O (g + dirFld U θ (-s))) =
          cis (-(s * I)) * (cis (g χ) * β (rd r O g)) := by
      filter_upwards [(withDensity_absolutelyContinuous P _).ae_le
        (read_invariant hr hU hOU hO hβ hB θ h (-s))] with g hg
      rw [hg]
      show cis (g χ + dirFld U θ (-s) χ) * _ = _
      rw [dirFld_apply, cis_add', neg_mul]; ring
    have e3 : (P.withDensity fun g => ENNReal.ofReal (D g)) =
        P.withDensity fun g => ((D g).toNNReal : ℝ≥0∞) := rfl
    rw [integral_congr_ae e2, integral_const_mul, e3,
      integral_withDensity_eq_integral_smul hDm.real_toNNReal] at e1
    have e4 : ∀ g : Fld U, (D g).toNNReal • (cis (g χ) * β (rd r O g)) =
        cis (g χ) * β (rd r O g) * Complex.exp (s * (g (cmTestOn θ) : ℂ)) *
          (Real.exp (-(s ^ 2 * gradEnergy θ.1 / 2)) : ℂ) := fun g => by
      have h1 : D g = Real.exp (s * g (cmTestOn θ)) *
          Real.exp (-(s ^ 2 * gradEnergy θ.1 / 2)) := by
        rw [← Real.exp_add, hD]
        show Real.exp _ = _
        rw [hm0, show energy (points U) θ.1 = gradEnergy θ.1 from en_eq_grad θ.2]
        congr 1; ring
      rw [NNReal.smul_def, Real.coe_toNNReal _ (by rw [h1]; positivity), Complex.real_smul, h1]
      push_cast; ring
    simp only [e4] at e1
    rw [integral_mul_const] at e1
    set A := ∫ g, cis (g χ) * β (rd r O g) * Complex.exp (s * (g (cmTestOn θ) : ℂ)) ∂P
    rw [e1]
    have e5 : cis (-(s * I)) * (A * (Real.exp (-(s ^ 2 * gradEnergy θ.1 / 2)) : ℂ)) *
        Complex.exp ((gradEnergy θ.1 / 2 : ℂ) * (s : ℂ) ^ 2 + Complex.I * I * s) =
        A * (cis (-(s * I)) * (Real.exp (-(s ^ 2 * gradEnergy θ.1 / 2)) : ℂ) *
        Complex.exp ((gradEnergy θ.1 / 2 : ℂ) * (s : ℂ) ^ 2 + Complex.I * I * s)) := by ring
    rw [e5]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    have : ((-(s * I) : ℝ) : ℂ) * Complex.I + ((-(s ^ 2 * gradEnergy θ.1 / 2) : ℝ) : ℂ) +
        ((gradEnergy θ.1 / 2 : ℂ) * (s : ℂ) ^ 2 + Complex.I * I * s) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  have h2 := exp_of_real (μ := P) (X := fun g => g (cmTestOn θ)) hXm.aemeasurable
    (fun a => N26_1Fin.gff_exp hG (cmTestOn θ) a) hfm.aestronglyMeasurable
    (Eventually.of_forall hfB) hreal Complex.I
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun g => ?_)) (h2.trans ?_)
  · show cis (g (χ + cmTestOn θ)) * β (rd r O g) = cis (g χ) * β (rd r O g) * _
    rw [map_add, cis_add']
    have : Complex.exp (Complex.I * (g (cmTestOn θ) : ℂ)) = cis (g (cmTestOn θ)) := by
      unfold cis; rw [mul_comm]
    rw [this]; ring
  · rw [mul_comm]
    congr 1
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring

/-! ### The pasted law -/

section Paste

variable {p : Seed} {ν : Measure (PlanePair p)}

instance fldStd : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
instance fldNe : Nonempty (Fld U) := ⟨0⟩

/-- the plane field read in `O` -/
def pr (O : Window) (x : PlanePair p) : ModField O p.r := x.2.part O

theorem measurable_pr (hp : p.good) : Measurable (pr (p := p) O) :=
  (measurable_part (r_pos hp) O).comp measurable_snd

variable (hp : p.good) (hJ : PlanePrescription p ν) (hsnd : ν.map Prod.snd = wpField p.r)
  (hU : properData U m) (hOU : insideCompactly O U) (hO : (points O).Nonempty)

/-- **the pasted law** -/
def paste (ν : Measure (PlanePair p)) (hp : p.good) (hU : properData U m) (O : Window) :
    Measure (PlanePair p × Fld U) :=
  have := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  glue ν (gffLaw U m) (pr O) (rd p.r O) (measurable_pr hp)

include hp hU hOU hO hsnd in
theorem paste_equiv : Equivalent ((gffLaw U m).map (rd p.r O)) (ν.map (pr O)) := by
  have e : ν.map (pr O) = (wpField p.r).map fun x => x.part O := by
    rw [← hsnd, Measure.map_map (measurable_part (r_pos hp) O) measurable_snd]; rfl
  rw [e]
  exact read_equiv (r_pos hp) hU hOU hO

section Facts

include hp hU hOU hO hsnd hJ

theorem paste_prob : IsProbabilityMeasure (paste ν hp hU O) := by
  have := hJ.1
  have := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  exact isProb_glue (measurable_pr hp) (measurable_rd (subset_closure.trans hOU.2))
    (paste_equiv hp hsnd hU hOU hO).1

theorem paste_fst : (paste ν hp hU O).map Prod.fst ≪ ν := by
  have := hJ.1
  have := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  exact glue_fst (measurable_pr hp) (measurable_rd (subset_closure.trans hOU.2))
    (paste_equiv hp hsnd hU hOU hO).1

theorem paste_fst' : ν ≪ (paste ν hp hU O).map Prod.fst := by
  have := hJ.1
  have := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  have h := paste_equiv hp hsnd hU hOU hO
  exact glue_fst' (measurable_pr hp) (measurable_rd (subset_closure.trans hOU.2)) h.1 h.2

theorem paste_snd : (paste ν hp hU O).map Prod.snd = gffLaw U m := by
  have := hJ.1
  have := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  exact glue_snd (measurable_pr hp) (measurable_rd (subset_closure.trans hOU.2))
    (paste_equiv hp hsnd hU hOU hO).1

theorem paste_read : ∀ᵐ x ∂paste ν hp hU O, rd p.r O x.2 = x.1.2.part O := by
  have := hJ.1
  have := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  have : Fact (points O).Nonempty := ⟨hO⟩
  have hr := r_pos hp
  have hrd := measurable_rd (r := p.r) (subset_closure.trans hOU.2 : O ≤ U)
  have hrep := N21_2Fin.measurable_rep (V := O) hr
  have h := glue_read (measurable_pr hp) hrd (paste_equiv hp hsnd hU hOU hO).1
  have hS : MeasurableSet {y : ModField O p.r × Fld U | y.1.rep = (rd p.r O y.2).rep} :=
    measurableSet_eq_fun (hrep.comp measurable_fst) (hrep.comp (hrd.comp measurable_snd))
  have h1 : ∀ᵐ y ∂(gffLaw U m).map fun g => (rd p.r O g, g), y.1.rep = (rd p.r O y.2).rep :=
    (ae_map_iff (hrd.prodMk measurable_id).aemeasurable hS).2 (ae_of_all _ fun g => rfl)
  rw [← h] at h1
  have h2 := ae_of_ae_map (((measurable_pr hp).comp measurable_fst).prodMk
    measurable_snd).aemeasurable h1
  filter_upwards [h2] with x hx
  have h3 := congrArg (reduceField p.r) hx
  rw [N21_2Fin.reduce_rep hr, N21_2Fin.reduce_rep hr] at h3
  exact h3.symm

/-- **The characters of the proper field weighted by the past.** -/
theorem paste_dir {K : Set ℂ} (hK : IsCompact K) (hKne : (interior K).Nonempty)
    (hKO : K ⊆ points O) {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ}
    (h : StopData ν τ M n) (hτ : ∀ᵐ x ∂ν, x.1.trace (τ x.1) ⊆ K) {w : PlanePair p → ℂ}
    (hw : AEStronglyMeasurable[Fst ν τ] w ν) {C : ℝ} (hC : ∀ᵐ x ∂ν, ‖w x‖ ≤ C)
    (θ : zsSub (U : Set ℂ)) (hθ : ∀ᵐ x ∂ν, w x ≠ 0 → tsupport θ.1 ⊆ x.1.outside (τ x.1))
    (χ : Test U) :
    ∫ x, cis (x.2 (χ + cmTestOn θ)) * w x.1 ∂paste ν hp hU O =
      (Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, χ z * θ.1 z) : ℂ) *
        ∫ x, cis (x.2 χ) * w x.1 ∂paste ν hp hU O := by
  have := hJ.1
  have := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  have hr := r_pos hp
  have hrd := measurable_rd (r := p.r) (subset_closure.trans hOU.2 : O ≤ U)
  obtain ⟨β, hβ, ⟨B, hB⟩, hβw, hβd⟩ := exists_local hp hJ hsnd hK hKne hKO h hτ hw hC
  -- a bounded measurable version of the weight
  have hw' := hw.mono (fst_le (ν := ν) τ)
  let w₁ : PlanePair p → ℂ := fun x => if ‖hw'.mk w x‖ ≤ C then hw'.mk w x else 0
  have hw₁m : Measurable w₁ :=
    Measurable.ite (measurableSet_le hw'.stronglyMeasurable_mk.measurable.norm measurable_const)
      hw'.stronglyMeasurable_mk.measurable measurable_const
  have hw₁B : ∀ x, ‖w₁ x‖ ≤ max C 0 := fun x => by
    by_cases hx : ‖hw'.mk w x‖ ≤ C
    · rw [show w₁ x = hw'.mk w x from ite_eq_left hx]; exact hx.trans (le_max_left _ _)
    · rw [show w₁ x = 0 from ite_eq_right hx, norm_zero]; exact le_max_right _ _
  have hw₁e : ∀ᵐ x ∂ν, w₁ x = w x := by
    filter_upwards [hw'.ae_eq_mk, hC] with x h1 h2
    rw [h1] at h2
    rw [show w₁ x = hw'.mk w x from ite_eq_left h2, h1]
  have hQe : ∀ᵐ x ∂paste ν hp hU O, w₁ x.1 = w x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable ((paste_fst hp hJ hsnd hU hOU hO).ae_le hw₁e)
  have hred : ∀ φ : Test U, ∫ x, cis (x.2 φ) * w x.1 ∂paste ν hp hU O =
      ∫ g, cis (g φ) * β (rd p.r O g) ∂gffLaw U m := fun φ => by
    have e : ∫ x, cis (x.2 φ) * w₁ x.1 ∂paste ν hp hU O = ∫ x, cis (x.2 φ) * w x.1
        ∂paste ν hp hU O := integral_congr_ae (hQe.mono fun x hx => by
      show _ * w₁ x.1 = _ * w x.1
      rw [hx])
    refine e.symm.trans ?_
    refine glue_integral (measurable_pr hp) hrd (paste_equiv hp hsnd hU hOU hO).1 hw₁m hw₁B hβ hB
      (fun g hg => ?_) (F := fun g : Fld U => cis (g φ)) (N21_2Fin.measurable_cis_pair φ) (D := 1)
      fun g => (norm_cis _).le
    have e' : ∫ x, g (pr O x) * w₁ x ∂ν = ∫ x, g (pr O x) * w x ∂ν :=
      integral_congr_ae (hw₁e.mono fun x hx => by
        show _ * w₁ x = _ * w x
        rw [hx])
    exact e'.trans (hβw g hg)
  rw [hred, hred]
  exact gff_dir hr hU hOU hO hβ hB θ (hβd _ θ hθ) χ

end Facts

end Paste

end IGBlueprint.Lib.N22_1Fin
