import IGBlueprint.Lib.N28_2P9LowAux
import IGBlueprint.Lib.N28_2P2Two

/-!
# Node 28.2, piece P9c: the field behind the contact is independent of the past

`low_fresh`: at the first contact of two lines whose height gap is above `-πχ`, the field in the pocket of the first line
on the side `e` is a flat field (`FreshField`), independent of the chart at the contact and of the first line.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N28_2P2 IGBlueprint.Lib.N5_2Fin
open InteractingSLE InteractingSLE.Restart InteractingSLE.Supp9B

namespace IGBlueprint.Lib.N28_2P9Low

/-- The partial sum on the side `e` beside the auxiliary line. -/
def lowSum (k θ₁ θ₂ : ℝ) : ℝ := (θ₂ - θ₁) * chi k / lam k - k / 4

/-- The two boundary values differ by the height gap. -/
theorem low_gap {k : ℝ} (hk : flowing k) (e : Side) (θ₁ θ₂ : ℝ) :
    lowR k e (k / 4 - 2) (lowSum k θ₁ θ₂) - lowL k e (k / 4 - 2) (lowSum k θ₁ θ₂) = (θ₂ - θ₁) * chi k := by
  have hl : lam k ≠ 0 := (N4_3.lam_pos hk.1).ne'
  have h1 : lam k * ((θ₂ - θ₁) * chi k / lam k) = (θ₂ - θ₁) * chi k := mul_div_cancel₀ _ hl
  unfold lowR lowL lowSum
  cases e
  · show lam k * (1 + (k / 4 - 2)) - -(lam k * (1 + ((θ₂ - θ₁) * chi k / lam k - k / 4))) = _
    linear_combination h1
  · show lam k * (1 + ((θ₂ - θ₁) * chi k / lam k - k / 4)) - -(lam k * (1 + (k / 4 - 2))) = _
    linear_combination h1

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The field behind the contact.** -/
theorem low_fresh {k : ℝ} (hk : flowing k) (e : Side) {θ₁ θ₂ : ℝ} (h1 : -(π * chi k) < (θ₂ - θ₁) * chi k)
    {d : PairData Ω} (hd : d.IsMeasGood) {h : Ω → HField} {A : Ω → Curve}
    (mE : MeasurableSet (meetSet d))
    (hA : P (meetSet d) ≠ 0 → PathOf k (wordA k e θ₁ θ₂) (P[|meetSet d])
      (fun ω => shift (hd.chartField k h ω) (e.select θ₁ θ₂ * chi k)) A)
    {R : Type} [MeasurableSpace R] {r : Ω → R} (mr : AEMeasurable r P)
    (hind : P (meetSet d) ≠ 0 → IndepFun r (hd.chartField k h) (P[|meetSet d]))
    {F₀ : R → ℂ → ℂ} (mF₀ : ∀ p : Curve → ℂ, Measurable p → (∀ c, p c ∈ QuantumZipper.H) →
      Measurable fun q : R × Curve => F₀ q.1 (p q.2))
    (eF : ∀ᵐ ω ∂P, (d.chart ω).2.1 = F₀ (r ω)) {b₀ : R → ℂ → ℝ} (eb : ∀ ω, backArg d ω = b₀ (r ω)) :
    N28_2P9.FreshField P k (lowL k e (k / 4 - 2) (lowSum k θ₁ θ₂)) (lowR k e (k / 4 - 2) (lowSum k θ₁ θ₂))
        (auxAng k e θ₁ θ₂ * chi k) h (meetSet d) (fun ω => (r ω, A ω)) (fun v z => F₀ v.1 (fullCoord e v.2 z))
        (fun v z => b₀ v.1 (markCoord e v.2 z) + markArg e v.2 z)
        (fun ω => coordField hWin (fun z => F₀ (r ω) (fullCoord e (A ω) z))
          (fun z => b₀ (r ω) (markCoord e (A ω) z) + markArg e (A ω) z) (chi k)
          (shift (h ω) (auxAng k e θ₁ θ₂ * chi k))) ∧
      ∀ᵐ ω ∂P, ω ∈ meetSet d → A ω ∈ Clear e ∧ (∀ x : ℝ, x ≠ 0 → realPt x ∉ (A ω).trace) ∧
        (fun z => F₀ (r ω) (fullCoord e (A ω) z)) = d.inv ω ∘ markCoord e (A ω) := by
  obtain ⟨lA, -, hav⟩ := low_legal hk e h1
  have hac : P[|meetSet d] ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  have hE : ∀ ω ∈ meetSet d, ω ∈ d.E := fun ω hω => (mem_meetSet_iff.1 hω).1
  have hcl : P (meetSet d) ≠ 0 → ∀ᵐ ω ∂P[|meetSet d], A ω ∈ Clear e ∧ ∀ x : ℝ, x ≠ 0 → realPt x ∉ (A ω).trace :=
    fun h0 => by
      have h3 := ae_clear hk lA hav e
      rw [← N15_6.paired_fst hk.1 lA.1, ← (hA h0).2] at h3
      exact ae_of_ae_map (hA h0).1 (ae_of_ae_map measurable_fst.aemeasurable h3)
  have key : ∀ᵐ ω ∂P, ω ∈ meetSet d → A ω ∈ Clear e ∧ (∀ x : ℝ, x ≠ 0 → realPt x ∉ (A ω).trace) ∧
      (fun z => F₀ (r ω) (fullCoord e (A ω) z)) = d.inv ω ∘ markCoord e (A ω) := by
    filter_upwards [ae_of_cond mE hcl, eF] with ω h2 h3 h4
    refine ⟨(h2 h4).1, (h2 h4).2, ?_⟩
    rw [← h3, PairData.chart_of_mem (hE ω h4), fullCoord_eq (h2 h4).1]
    rfl
  set μ := N28_2P9.flat (lowL k e (k / 4 - 2) (lowSum k θ₁ θ₂)) (lowR k e (k / 4 - 2) (lowSum k θ₁ θ₂)) with hμ
  have hμp : IsProbabilityMeasure μ :=
    N42_1Fin.prob_law hk (b := ⟨twoSided (lowL k e (k / 4 - 2) (lowSum k θ₁ θ₂))
      (lowR k e (k / 4 - 2) (lowSum k θ₁ θ₂)), {0}⟩) (twoSided_valid _ _)
  have hL := law_of_cond (P := P) (E := meetSet d) (y := fun ω => (r ω, A ω))
    (x := fun ω => coordField hWin (fun z => F₀ (r ω) (fullCoord e (A ω) z))
      (fun z => b₀ (r ω) (markCoord e (A ω) z) + markArg e (A ω) z) (chi k)
      (shift (h ω) (auxAng k e θ₁ θ₂ * chi k))) (μ := μ) fun h0 => by
    have : IsProbabilityMeasure (P[|meetSet d]) := cond_isProbabilityMeasure h0
    have hAm : AEMeasurable A (P[|meetSet d]) := measurable_fst.comp_aemeasurable (hA h0).1
    obtain ⟨B, hB⟩ := aux_cond hk h1 (hA h0)
    obtain ⟨q1, q2⟩ := pocket_flat hk (ρ := lowSum k θ₁ θ₂) (fun r hr => (low_words hk e θ₁ θ₂ hr).2.2.2) hB
      ((hcl h0).mono fun _ h => h.1)
    obtain ⟨Φ, hΦ, hΦe⟩ := exists_markField k e
    set f : Ω → HField := fun ω => markField k e (A ω, shift (hd.chartField k h ω) (auxAng k e θ₁ θ₂ * chi k)) with hf
    have hsh : ∀ c : ℝ, Measurable fun T : HField => shift T c := fun c => N25_2.measurable_add_fld _
    let g : HField → Curve × HField := fun T =>
      (graphPath k (wordA k e θ₁ θ₂) (shift T (e.select θ₁ θ₂ * chi k)),
        Φ (graphPath k (wordA k e θ₁ θ₂) (shift T (e.select θ₁ θ₂ * chi k)), shift T (auxAng k e θ₁ θ₂ * chi k)))
    have hg : Measurable g := by
      have h3 : Measurable fun T : HField => graphPath k (wordA k e θ₁ θ₂) (shift T (e.select θ₁ θ₂ * chi k)) :=
        (N15_6.fieldGraph_graphPath hk.1 lA.1).1.comp (hsh _)
      exact h3.prodMk (hΦ.comp (h3.prodMk (hsh _)))
    have hge : (fun ω => g (hd.chartField k h ω)) =ᵐ[P[|meetSet d]] fun ω => (A ω, f ω) := by
      filter_upwards [N6_3Fin.ae_graph hk.1 lA.1 (hA h0), hcl h0] with ω h3 h4
      show (graphPath k (wordA k e θ₁ θ₂) _, Φ (graphPath k (wordA k e θ₁ θ₂) _, _)) = _
      rw [h3, hΦe _ h4.1]
    have i1 : IndepFun r (fun ω => (A ω, f ω)) (P[|meetSet d]) :=
      ((hind h0).comp measurable_id hg).congr (ae_eq_refl _) hge
    have hfl : (P[|meetSet d]).map f = μ := by
      have h3 := congrArg Measure.snd q2
      have hpr : IsProbabilityMeasure ((P[|meetSet d]).map A) :=
        (Measure.isProbabilityMeasure_map_iff hAm).2 inferInstance
      rw [Measure.snd_prod, Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hAm.prodMk q1)] at h3
      exact h3
    have i2 : IndepFun A f (P[|meetSet d]) := by
      refine (indepFun_iff_map_prod_eq_prod_map_map hAm q1).2 ?_
      rw [hfl]; exact q2
    have i3 : IndepFun (fun ω => (r ω, A ω)) f (P[|meetSet d]) := indep_assoc (mr.mono_ac hac) hAm q1 i1 i2
    have h5 : f =ᵐ[P[|meetSet d]] fun ω => coordField hWin (fun z => F₀ (r ω) (fullCoord e (A ω) z))
        (fun z => b₀ (r ω) (markCoord e (A ω) z) + markArg e (A ω) z) (chi k)
        (shift (h ω) (auxAng k e θ₁ θ₂ * chi k)) := by
      filter_upwards [hac.ae_le key, ae_cond_mem mE] with ω h3 h4
      obtain ⟨c1, -, c3⟩ := h3 h4
      rw [c3, ← eb ω]
      exact chart_field hd k (auxAng k e θ₁ θ₂) h c1 (hE ω h4)
    refine ⟨(mr.mono_ac hac).prodMk hAm, q1.congr h5, i3.congr (ae_eq_refl _) h5, ?_⟩
    rw [← Measure.map_congr h5]; exact hfl
  refine ⟨⟨mE.nullMeasurableSet, hL.1, fun z hz => ?_, hL.2.1, ?_, ?_, ?_⟩, key⟩
  · exact mF₀ (fun c => fullCoord e c z) (meas_fullCoord e z) fun c => (full_facts k e c).2.2.1 hz
  · exact hL.2.2 ▸ Measure.AbsolutelyContinuous.rfl
  · refine (ae_restrict_iff' mE).2 (key.mono fun ω h2 h3 => ?_)
    obtain ⟨c1, c2, c3⟩ := h2 h3
    show Lift H (fun z => F₀ (r ω) (fullCoord e (A ω) z)) (fun z => b₀ (r ω) (markCoord e (A ω) z) + markArg e (A ω) z)
    rw [c3, ← eb ω]
    exact ((contact_plate hd (hE ω h3)).comp (pocket_map c1 fun x hx => c2 x (ray_ne hx)).plate).lift
  · exact Eventually.of_forall fun ω => rfl

end IGBlueprint.Lib.N28_2P9Low
