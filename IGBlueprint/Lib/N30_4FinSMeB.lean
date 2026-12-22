import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N24_5Scale
import IGBlueprint.Lib.N20_0RecordMeas

/-!
# Node 30.4, starts: the exterior chart at a random time

`exists_reading`: for a continuous ray whose exterior map at the time `s` exists, the exterior chart
at `s` and its field correction are Borel functions of the path seen from the time `s` at unit size,
up to a factor `exp s` and a term `b * s`.  `measurable_chart`, `measurable_chartTerm`: both are
measurable when the ray, the time and the point are.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinSMe

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin
open TopologicalSpace (NonemptyCompacts)

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The chosen exterior map is `pole` off the closed disc as soon as one exists. -/
theorem inv_spec' {e : PlaneRay} {u : ℝ} (h : reciprocalDisk (e.trace u) u (e.inv u)) :
    reciprocalDisk (e.trace u) u (e.inv u) ∧ ∀ x ∉ closure disc, e.inv u x = pole := by
  let f' : SphereMap := fun x => if x ∈ closure disc then e.inv u x else pole
  have hex : ∃ f, reciprocalDisk (e.trace u) u f ∧ ∀ x ∉ closure disc, f x = pole :=
    ⟨f', N24_5Scale.reciprocalDisk_congr h fun x hx => by simp [f', hx], fun x hx => by simp [f', hx]⟩
  exact Classical.epsilon_spec hex

/-- The exterior map of the ray seen from the time `s`. -/
theorem inv_view {e : PlaneRay} {s : ℝ} (h : reciprocalDisk (e.trace s) s (e.inv s)) :
    (e.viewedAt s).inv 0 = dilation (Real.exp (-s)) ∘ e.inv s ∧
      reciprocalDisk ((e.viewedAt s).trace 0) 0 ((e.viewedAt s).inv 0) := by
  have hs := inv_spec' h
  have hs1 : reciprocalDisk (e.trace (0 + s)) (0 + s) (e.inv s) := by rw [zero_add]; exact hs.1
  have h1 := N24_5Scale.reciprocalDisk_scale hs1
  rw [← N24_5Scale.trace_viewedAt] at h1
  have h2 : (e.viewedAt s).inv 0 = dilation (Real.exp (-s)) ∘ e.inv s :=
    N24_5Scale.exteriorInverse_eq (N21_3.zero_mem_trace _ _) h1 fun x hx => by
      rw [Function.comp_apply, hs.2 x hx, N24_5Scale.dilation_pole]
  exact ⟨h2, by rw [h2]; exact h1⟩

/-- The reciprocal chart at time zero read from the path. -/
theorem exists_recip0 : ∃ F : (ℝ → ℂ) → ℂ → ℂ, Measurable F ∧
    ∀ e : PlaneRay, GoodRay e → reciprocalDisk (e.trace 0) 0 (e.inv 0) →
      ∀ z ∈ D, F e.η z = recipChart (e.inv 0) z := by
  let grid (η : ℝ → ℂ) (n : ℕ) := finNC fun i : Fin (n+1) => η (tq 0 i)
  let hull (η : ℝ → ℂ) : NonemptyCompacts ℂ := limUnder atTop (grid η)
  have hgrid (n : ℕ) : Measurable fun η : ℝ → ℂ => grid η n :=
    (continuous_finNC _).measurable.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (tq 0 i))
  have hHullMeas : Measurable hull :=
    (StronglyMeasurable.limUnder fun n => (hgrid n).stronglyMeasurable).measurable
  have hHull {e : PlaneRay} (hgood : GoodRay e) : (hull e.η : Set ℂ) = e.trace 0 := by
    have hclosed := isClosed_trace e 0 hgood.2 hgood.1.continuousOn
    rw [show hull e.η = hullNC e 0 from (tendsto_gridNC hgood 0).limUnder_eq,
      coe_hullNC hgood 0, hclosed.closure_eq]
  have hex (z : ℂ) : ∃ ψ : NonemptyCompacts ℂ → ℂ, Measurable ψ ∧
      ∀ K ∈ chartSet 0, z ∈ D → ψ K = chartFn 0 z K := by
    by_cases hz : z ∈ D
    · obtain ⟨ψ, hm, he⟩ := exists_measurable_chartFn 0 hz
      exact ⟨ψ, hm, fun K hK _ => he K hK⟩
    · exact ⟨fun _ => 0, measurable_const, fun _ _ h => (hz h).elim⟩
  choose ψ hm he using hex
  refine ⟨fun η z => ψ z (hull η), Measurable.of_eval (fun z => (hm z).comp hHullMeas), ?_⟩
  intro e hgen hd z hz
  have hmem : hull e.η ∈ chartSet 0 := by
    change (0 : ℂ) ∈ (hull e.η : Set ℂ) ∧
      reciprocalDisk (hull e.η : Set ℂ) 0 (exteriorInverse (hull e.η : Set ℂ) 0)
    rw [hHull hgen]
    exact ⟨N21_3.zero_mem_trace e 0, hd⟩
  change ψ z (hull e.η) = _
  rw [he z (hull e.η) hmem hz, chartFn, hHull hgen]
  rfl

theorem goodRay_view {e : PlaneRay} (h : GoodRay e) (s : ℝ) : GoodRay (e.viewedAt s) := by
  refine ⟨continuous_const.mul (h.1.comp (continuous_id.add continuous_const)), ?_⟩
  have h1 : Tendsto (fun u : ℝ => u + s) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  have h2 := (h.2.comp h1).const_mul (Real.exp (-s) : ℂ)
  rwa [mul_zero] at h2

/-- **The exterior chart and its field correction** are Borel functions of the path seen from the
time `s`, up to explicit terms in `s`. -/
theorem exists_reading (p : Seed) : ∃ F : (ℝ → ℂ) → ℂ → ℂ, ∃ G : (ℝ → ℂ) → ℂ → ℝ, Measurable F ∧ Measurable G ∧
    ∀ (e : PlaneRay) (s : ℝ), GoodRay e → reciprocalDisk (e.trace s) s (e.inv s) → ∀ w ∈ (puncDisc : Set ℂ),
      localCoord (e.inv s) w = Real.exp s * F (e.viewedAt s).η w ∧
      e.chartTerm p s (localCoord (e.inv s) w) = G (e.viewedAt s).η w + p.b * s := by
  obtain ⟨R, hR, hr⟩ := exists_recip0
  let Q := fun (η : ℝ → ℂ) (w : ℂ) => (if w = 0 then 1 else R η w / w)⁻¹
  let L := fun (η : ℝ → ℂ) (w : ℂ) => (derivativeRead (R η) w)⁻¹
  let q := fun (η : ℝ → ℂ) (w : ℂ) => normalizedLogRead (Q η) w
  let l := fun (η : ℝ → ℂ) (w : ℂ) => normalizedLogRead (L η) w
  have hQm : Measurable Q := Measurable.of_eval fun w => by
    by_cases hw : w = 0
    · simp only [Q, ite_eq_left hw, inv_one]
      exact measurable_const
    · simp only [Q, ite_eq_right hw]
      exact (((measurable_pi_apply w).comp hR).div_const w).inv
  have hLm : Measurable L := Measurable.of_eval fun w => ((measurable_derivativeRead w).comp hR).inv
  have hqm (w : ℂ) : Measurable fun η => q η w := (measurable_normalizedLogRead w).comp hQm
  have hlm (w : ℂ) : Measurable fun η => l η w := (measurable_normalizedLogRead w).comp hLm
  let c := fun (η : ℝ → ℂ) (w : ℂ) =>
    p.a * (q η w).im - p.σ * (l η w).im + p.b * (q η w).re - Real.pi * p.σ
  refine ⟨fun η w => (R η w)⁻¹, c, Measurable.of_eval (fun w => ((measurable_pi_apply w).comp hR).inv),
    Measurable.of_eval (fun w => ?_), ?_⟩
  · exact (((Complex.continuous_im.measurable.comp (hqm w)).const_mul p.a).sub
      ((Complex.continuous_im.measurable.comp (hlm w)).const_mul p.σ)).add
      ((Complex.continuous_re.measurable.comp (hqm w)).const_mul p.b) |>.sub_const (Real.pi * p.σ)
  · intro e s he hf
    have hv := inv_view hf
    have hex : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
    set ζ := (e.viewedAt s).η with hζ
    have hh : EqOn (R ζ) (fun w => (Real.exp s : ℂ) * recipChart (e.inv s) w) D := by
      intro w hw
      rw [hr _ (goodRay_view he s) hv.2 w hw]
      show value (invert ((e.viewedAt s).inv 0 (pt w))) = Real.exp s * value (invert (e.inv s (pt w)))
      rw [N24_5Ray.value_invert, N24_5Ray.value_invert, hv.1, Function.comp_apply, N24_5Scale.value_dilation,
        mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
    have hQ : EqOn (Q ζ) (fun w => (denQ e s w)⁻¹) D := by
      intro w hw
      by_cases hz : w = 0
      · subst w
        simp [Q, (denQ_props hf).2.2]
      · have h0 := recipChart_zero hf
        simp only [Q, ite_eq_right hz, denQ, hh hw, dslope_of_ne _ hz, slope_def_field, h0, sub_zero, mul_div_assoc]
    have hL : EqOn (L ζ) (fun w => (denL e s w)⁻¹) D := by
      intro w hw
      have hd := differentiableOn_recipChart hf (N21_3.zero_mem_trace e s)
      have hd' := ((hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).const_mul (Real.exp s : ℂ)
      have heq : R ζ =ᶠ[𝓝 w] fun w => (Real.exp s : ℂ) * recipChart (e.inv s) w :=
        eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) (fun z hz => hh hz)
      have hDr := hd'.congr_of_eventuallyEq heq
      simp only [L, denL, derivativeRead_eq hDr.differentiableAt, hDr.deriv]
    have hq (w : ℂ) (hw : w ∈ D) : q ζ w = extQ e s w :=
      normalizedLogRead_eq hw ((differentiableOn_extDisc hf (extLog_Q_spec hf).1
        (extLog_Q_spec hf).2.1).continuousOn) (extDisc_zero _)
        (fun z hz => (N21_2Fin.exp_extQ_eq hf hz).trans (hQ hz).symm)
    have hl (w : ℂ) (hw : w ∈ D) : l ζ w = extL e s w :=
      normalizedLogRead_eq hw ((differentiableOn_extDisc hf (extLog_L_spec hf).1
        (extLog_L_spec hf).2.1).continuousOn) (extDisc_zero _)
        (fun z hz => (N21_2Fin.exp_extL_eq hf hz).trans (hL hz).symm)
    intro w hw
    constructor
    · change chart (e.inv s) w = _ * (R ζ w)⁻¹
      have h1 : R ζ w = (Real.exp s : ℂ) * recipChart (e.inv s) w := hh hw.1
      rw [h1, recipChart_eq hf hw, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hex, one_mul]
    · change e.chartTerm p s (chart (e.inv s) w) =
        p.a * (q ζ w).im - p.σ * (l ζ w).im + p.b * (q ζ w).re - Real.pi * p.σ + p.b * s
      rw [hq w hw.1, hl w hw.1]
      simp only [PlaneRay.chartTerm, extQ, extL, extDisc_of_ne _ hw.2]
      ring

/-! ### Joint measurability -/

variable {Ω : Type} [MeasurableSpace Ω] {e : Ω → PlaneRay} {s : Ω → ℝ}

theorem measurable_view (he : Measurable e) (hc : ∀ ω, e ω ∈ N20_0.planeCont) (hs : Measurable s) :
    Measurable fun ω => ((e ω).viewedAt (s ω)).η := by
  refine Measurable.of_eval fun u => ?_
  have h1 := (N20_0.measurable_planeEval he hc (hs.const_add u)).2.2
  exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp hs.neg)).mul h1

/-- A family of functions continuous on a set may be read at a random point of the set. -/
theorem measurable_at_point {β : Type} [TopologicalSpace β] [MeasurableSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] {S : Set ℂ} {g : Ω → ℂ → β}
    (hc : ∀ ω, ContinuousOn (g ω) S) (hm : ∀ w ∈ S, Measurable fun ω => g ω w)
    {w : Ω → ℂ} (hw : Measurable w) (hwS : ∀ ω, w ω ∈ S) : Measurable fun ω => g ω (w ω) := by
  have h1 : Measurable (Function.uncurry fun (w : S) ω => g ω w) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hc ω).domRestrict) fun w => hm w w.2
  have hw' : Measurable fun ω => ((⟨w ω, hwS ω⟩ : S), ω) := hw.subtype_mk.prodMk measurable_id
  exact h1.comp hw'

theorem continuousOn_chart {e : PlaneRay} {s : ℝ} (p : Seed) (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ContinuousOn (localCoord (e.inv s)) (puncDisc : Set ℂ) ∧
      ContinuousOn (fun w => e.chartTerm p s (localCoord (e.inv s) w)) (puncDisc : Set ℂ) := by
  have h1 : ContinuousOn (localCoord (e.inv s)) (puncDisc : Set ℂ) :=
    (isConformalBijection_chart hf).1.continuousOn
  refine ⟨h1, (continuousOn_chartTerm hf p).comp h1 fun w hw => ?_⟩
  rw [← N21_3.exterior_eq hf]
  exact ⟨w, hw, rfl⟩

theorem measurable_chart_point (p : Seed) (he : Measurable e) (hc : ∀ ω, e ω ∈ N20_0.planeCont) (hs : Measurable s)
    (hg : ∀ ω, GoodRay (e ω)) (hf : ∀ ω, reciprocalDisk ((e ω).trace (s ω)) (s ω) ((e ω).inv (s ω)))
    {w : Ω → ℂ} (hw : Measurable w) (hwD : ∀ ω, w ω ∈ (puncDisc : Set ℂ)) :
    Measurable (fun ω => localCoord ((e ω).inv (s ω)) (w ω)) ∧
      Measurable fun ω => (e ω).chartTerm p (s ω) (localCoord ((e ω).inv (s ω)) (w ω)) := by
  obtain ⟨F, G, hF, hG, hread⟩ := exists_reading p
  have hv := measurable_view he hc hs
  constructor
  · refine measurable_at_point (g := fun ω => localCoord ((e ω).inv (s ω)))
      (fun ω => (continuousOn_chart p (hf ω)).1) (fun w hw => ?_) hw hwD
    rw [show (fun ω => localCoord ((e ω).inv (s ω)) w) = fun ω =>
      Real.exp (s ω) * F ((e ω).viewedAt (s ω)).η w from funext fun ω => (hread _ _ (hg ω) (hf ω) w hw).1]
    exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp hs)).mul
      (((measurable_pi_apply w).comp hF).comp hv)
  · refine measurable_at_point (g := fun ω w => (e ω).chartTerm p (s ω) (localCoord ((e ω).inv (s ω)) w))
      (fun ω => (continuousOn_chart p (hf ω)).2) (fun w hw => ?_) hw hwD
    rw [show (fun ω => (e ω).chartTerm p (s ω) (localCoord ((e ω).inv (s ω)) w)) = fun ω =>
      G ((e ω).viewedAt (s ω)).η w + p.b * s ω from funext fun ω => (hread _ _ (hg ω) (hf ω) w hw).2]
    exact (((measurable_pi_apply w).comp hG).comp hv).add (hs.const_mul _)

end IGBlueprint.Lib.N30_4FinSMe
