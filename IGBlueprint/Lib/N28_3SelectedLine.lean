import IGBlueprint.Lib.N28_3EntranceBank
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N29_2CanonicalDrift

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- The logarithmic line is read from the actual capacity ray and regular
field together. The selector does not presuppose a field-measurable ray
version and is Borel even off the generated-ray support. -/
theorem exists_selected_line_reader {p : Seed} (hp : p.good) :
    ∃ (J : PlanePair p → ℤ) (L : WPField p.r → PlaneRay → ℝ → ℂ), Measurable J ∧
      (∀ t, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 t)) ∧
      (∀ x : PlanePair p, x.1.generated → (∀ t, x.1.η t ≠ 0) →
        L x.2 x.1 = deck (J x) ∘ x.1.tipLog) ∧
      (∀ x : PlanePair p, x.1.generated → ∀ j : ℤ,
        Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((j : ℝ)*p.r)) → J x = j) := by
  choose B hB hBe using fun n : ℕ => exists_measurable_cutBankRead p 0 n
  let R := fun n (x : PlanePair p) => B n (x.1,x.2.rep)
  have hR (n : ℕ) : Measurable (R n) :=
    (hB n).comp (measurable_fst.prodMk ((N21_2.measurable_rep (N21_2.seed_r_pos hp)).comp measurable_snd))
  let J := fun x : PlanePair p => ⌊limUnder atTop (fun n => R n x)/p.r⌋
  have hJ : Measurable J := ((StronglyMeasurable.limUnder fun n => (hR n).stronglyMeasurable).measurable.div_const _).floor
  choose M hM heM using exists_measurable_tipLog_at
  let L := fun h e t => deck (J (e,h)) (M t e)
  refine ⟨J,L,hJ,fun t => ?_,?_,?_⟩
  · have hj : Measurable (fun z : WPField p.r × PlaneRay => ((J (z.2,z.1) : ℤ) : ℂ)) :=
      (measurable_of_countable (fun j : ℤ => (j : ℂ))).comp (hJ.comp (measurable_snd.prodMk measurable_fst))
    unfold L deck
    exact ((hM t).comp measurable_snd).add ((hj.const_mul _).mul_const _)
  · intro x he hη
    funext t
    exact congrArg (deck (J x)) (heM t x.1 he (hη t))
  · intro x he j hj
    have hl : Tendsto (fun n => R n x) atTop (𝓝 ((j : ℝ)*p.r)) :=
      hj.congr fun n => (hBe n x.1 he x.2.rep).symm
    change ⌊limUnder atTop (fun n => R n x)/p.r⌋ = j
    rw [hl.limUnder_eq,mul_div_cancel_right₀ _ (N21_2.seed_r_pos hp).ne',Int.floor_intCast]

/-- The same measurable reader is calibrated on the actual entrance law.
Its logarithmic line is proper and projects to the original tip curve. -/
theorem exists_entrance_selected_line {p : Seed} (hp : p.good) (hk : p.q < 4) :
    ∃ (J : PlanePair p → ℤ) (L : WPField p.r → PlaneRay → ℝ → ℂ), Measurable J ∧
      (∀ t, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 t)) ∧
      (∀ x : PlanePair p, x.1.generated → (∀ t, x.1.η t ≠ 0) →
        L x.2 x.1 = deck (J x) ∘ x.1.tipLog) ∧
      ∀ᵐ x ∂entrance p, x.1.generated ∧ ProperLine (L x.2 x.1) ∧
        (∀ t, Complex.exp (L x.2 x.1 t) = x.1.η t) ∧
        Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((J x : ℝ)*p.r)) := by
  obtain ⟨J,L,hJ,hL,hform,hselect⟩ := exists_selected_line_reader hp
  have hreg : ∀ᵐ x ∂entrance p, LogProps x.1 ∧ Continuous x.1.tipLog := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun e : PlaneRay => LogProps e ∧ Continuous e.tipLog) measurable_fst.aemeasurable ?_
    rw [N24_5.map_fst_entrance hp]
    exact (ae_logProps hp hk).and (ae_continuous_tipLog hp hk)
  refine ⟨J,L,hJ,hL,hform,?_⟩
  filter_upwards [(N24_5.isEntrance hp).2.2.1,hreg,ae_entrance_bank_integer hp] with x hcan hreg hbank
  have he : x.1.generated := fun t => (hcan.2 t).1
  obtain ⟨hlog,hcont⟩ := hreg
  have hη : ∀ t, x.1.η t ≠ 0 := hlog.ne
  have hF := hform x he hη
  obtain ⟨j,hj⟩ := hbank
  have hJj := hselect x he j hj
  refine ⟨he,?_,?_,?_⟩
  · rw [hF]
    have hl := properLine_of_isLine (isLine_logLine hlog hcont 0 0 p 0)
    rw [logLine_pos hlog.toTipProps 0 0 ⊤ rfl p 0] at hl
    have hL0 : deck (0+0) ∘ x.1.tipLog = x.1.tipLog := by funext t; simp [deck]
    rw [hL0] at hl
    exact properLine_deck hl _
  · intro t
    rw [hF,Function.comp_apply,exp_deck,exp_tipLog (hlog.tip t) (hlog.ne t)]
  · rw [hJj]
    exact hj

end IGBlueprint.Lib.N28_3
