import IGBlueprint.Lib.N22_1ZerNoise
import IGBlueprint.Lib.N20_0GapRestart

/-!
# Node 22.1, weight zero: the separator equation started from the ray

`ae_exists_gap`: if the increments of the continued centre value after `S` have the law of a
Brownian motion on every event read from `Z`, then for almost every ray there is a continuation of
its centre value for which the gap equation started from `Z` at the time `S` has a solution. The
joint law of the start and the increments (on rational times) is the product law, for which the
gap equation is solved in `N20_0RandomGap`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Zer

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N22_1Noise IGBlueprint.Lib.N20_0 IGBlueprint.Lib.RadTransfer
open QuantumZipper.RS (canonBM toCPath measurable_toCPath isBrownianReal_canonBM)
open IGBlueprint.Lib.OneRad (GoodGap)

/-- A continuous path on the rational times. -/
def ratP (f : QuantumZipper.RS.CPath) (q : ℚ) : ℝ := f.1 (q : ℝ).toNNReal

theorem measurable_ratP : Measurable ratP :=
  Measurable.of_eval fun q => (measurable_pi_apply (q : ℝ).toNNReal).comp measurable_subtype_coe

/-- Measurability into paths is read on the rational times. -/
theorem measurable_of_ratP {α : Type*} [MeasurableSpace α] {f : α → QuantumZipper.RS.CPath}
    (h : Measurable fun a => ratP (f a)) : Measurable f := by
  have h1 : Measurable fun a => (f a).1 := by
    refine Measurable.of_eval fun t => ?_
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast (𝕜 := ℝ) (t : ℝ))
    choose u hu using hx
    refine measurable_of_tendsto_metrizable (f := fun k a => ratP (f a) (u k))
      (fun k => (measurable_pi_apply (u k)).comp h) (tendsto_pi_nhds.2 fun a => ?_)
    have h2 : Tendsto (fun k => (x k).toNNReal) atTop (𝓝 t) := by
      have := (continuous_real_toNNReal.tendsto (t : ℝ)).comp hlim
      rwa [Real.toNNReal_coe] at this
    have h3 := ((f a).2.tendsto t).comp h2
    refine h3.congr fun k => ?_
    simp only [Function.comp, ratP, hu]
  exact h1.subtype_mk (h := fun a => (f a).2)

/-- An event on pairs of a number and a path is read on the rational times. -/
theorem exists_ratP_event {D : Set (ℝ × QuantumZipper.RS.CPath)} (hD : MeasurableSet D) :
    ∃ G : Set (ℝ × (ℚ → ℝ)), MeasurableSet G ∧ ∀ x f, (x, f) ∈ D ↔ (x, ratP f) ∈ G := by
  let r : ℝ × QuantumZipper.RS.CPath → ℝ × (ℚ → ℝ) := fun z => (z.1, ratP z.2)
  have hid : @Measurable (ℝ × QuantumZipper.RS.CPath) (ℝ × QuantumZipper.RS.CPath)
      (MeasurableSpace.comap r inferInstance) _ id := by
    let m' : MeasurableSpace (ℝ × QuantumZipper.RS.CPath) :=
      MeasurableSpace.comap r inferInstance
    have hr : @Measurable _ _ m' _ r := comap_measurable r
    have h1 : @Measurable _ ℝ m' _ (Prod.fst : ℝ × QuantumZipper.RS.CPath → ℝ) :=
      (measurable_fst : Measurable (Prod.fst : ℝ × (ℚ → ℝ) → ℝ)).comp hr
    have h2 : @Measurable _ QuantumZipper.RS.CPath m' _
        (Prod.snd : ℝ × QuantumZipper.RS.CPath → QuantumZipper.RS.CPath) :=
      @measurable_of_ratP _ m' _ ((measurable_snd :
        Measurable (Prod.snd : ℝ × (ℚ → ℝ) → ℚ → ℝ)).comp hr)
    have h3 := h1.prodMk h2
    exact h3
  obtain ⟨G, hG, hGD⟩ := hid hD
  refine ⟨G, hG, fun x f => ?_⟩
  have : (x, f) ∈ r ⁻¹' G ↔ (x, f) ∈ D := by rw [hGD]; rfl
  exact this.symm

section Brown

variable {V : Window} {p : Seed} {Ω₀ : Type} [MeasurableSpace Ω₀] {W₀ : Measure Ω₀}
  [IsProbabilityMeasure W₀] {β : ℝ≥0 → Ω₀ → ℝ} {S₀ : ℝ}

/-- The gap equation driven by the added Brownian motion, from an independent start. -/
theorem ae_gap_indep (hβ : IsPreBrownianReal β W₀) (hβm : ∀ t, Measurable (β t))
    (hβc : ∀ ω, Continuous fun t => β t ω - β 0 ω) {Q : Measure RayPath} [IsFiniteMeasure Q]
    {Z : RayPath → ℝ} (hZ : Measurable Z) (hZI : ∀ᵐ s ∂Q, Z s ∈ Icc 0 (2 * π))
    {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∀ᵐ x ∂Q.prod W₀, (Z x.1, toCPath (fun t ω => β t ω - β 0 ω) hβc x.2) ∈
      canonicalGapEvent q ρ μ := by
  set β' : ℝ≥0 → Ω₀ → ℝ := fun t ω => β t ω - β 0 ω with hβ'
  have hβ'm : ∀ t, Measurable (β' t) := fun t => (hβm t).sub (hβm 0)
  have hH := measurable_toCPath hβ'm hβc
  have hB' : IsPreBrownianReal β' W₀ := hβ.congr fun t => by
    filter_upwards [hβ.eval_zero_ae_eq_zero] with ω hω
    simp only [hβ', hω, sub_zero]
  have hCH := isBrownianReal_canonBM hB' hβ'm hβc
  have hH₀ : ∀ᵐ f ∂W₀.map (toCPath β' hβc), f.1 0 = 0 :=
    (ae_map_iff hH.aemeasurable (measurableSet_eq_fun
      (QuantumZipper.RS.measurable_canonBM 0) measurable_const)).2 (ae_of_all _ fun ω =>
        sub_self (β 0 ω))
  have hCH₀ : IsBrownianReal canonBM0 (W₀.map (toCPath β' hβc)) := by
    refine ⟨hCH.toIsPreBrownianReal.congr fun u => ?_, ae_of_all _ continuous_canonBM0⟩
    filter_upwards [hH₀] with f hf
    simp [canonBM, canonBM0, hf]
  have hs : MeasurableSet {x : RayPath × Ω₀ | (Z x.1, toCPath β' hβc x.2) ∈
      canonicalGapEvent q ρ μ} :=
    ((hZ.comp measurable_fst).prodMk (hH.comp measurable_snd))
      (measurableSet_canonicalGapEvent hq hρ)
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hs).2 ?_
  filter_upwards [hZI] with s hsI
  exact ae_canonicalGapEvent_indep hq hρ measurable_const hH (indepFun_const_left _ _)
    (ae_of_all _ fun _ => hsI) hCH₀

/-- **The gap equation driven by the continued centre value, from a start read at `S`.** -/
theorem ae_exists_gap (hβ : IsPreBrownianReal β W₀) (hβm : ∀ t, Measurable (β t))
    (hβc : ∀ ω, Continuous (β · ω)) {Q : Measure RayPath} [IsFiniteMeasure Q]
    (hT : ∀ᵐ s ∂Q, S₀ ≤ Tx V s) {S : ℝ} {Z : RayPath → ℝ} (hZ : Measurable Z)
    (hZI : ∀ᵐ s ∂Q, Z s ∈ Icc 0 (2 * π))
    (hQ : ∀ B : Set ℝ, MeasurableSet B → ∀ (t : ℕ → ℝ), Monotone t → t 0 = S →
      ∀ (n : ℕ) (ξ : ℕ → ℝ),
      ∫ s in Z ⁻¹' B, ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂Q =
        ∫ _ in Z ⁻¹' B, (1 : ℂ) ∂Q)
    {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∀ᵐ s ∂Q, ∃ ω G, GoodGap q ρ μ (Z s) (fun u => incP p V S₀ β S u (s, ω)) G := by
  have hc1 := continuous_incP (p := p) (V := V) (S₀ := S₀) hβc S
  have hc2 : ∀ ω, Continuous fun t => β t ω - β 0 ω := fun ω => (hβc ω).sub continuous_const
  set H1 : RayPath × Ω₀ → QuantumZipper.RS.CPath := toCPath (incP p V S₀ β S) hc1 with hH1
  set H2 : Ω₀ → QuantumZipper.RS.CPath := toCPath (fun t ω => β t ω - β 0 ω) hc2 with hH2
  have m1 : Measurable H1 := measurable_toCPath (measurable_incP hβm hβc S) hc1
  have m2 : Measurable H2 := measurable_toCPath (fun t => (hβm t).sub (hβm 0)) hc2
  have r1 : Measurable fun x => ratP (H1 x) := measurable_ratP.comp m1
  have r2 : Measurable fun x : RayPath × Ω₀ => ratP (H2 x.2) :=
    measurable_ratP.comp (m2.comp measurable_snd)
  have z1 : Measurable fun x : RayPath × Ω₀ => Z x.1 := hZ.comp measurable_fst
  have hlaw : (Q.prod W₀).map (fun x => (Z x.1, ratP (H1 x))) =
      (Q.prod W₀).map (fun x => (Z x.1, ratP (H2 x.2))) := by
    refine Measure.ext_prod fun {B D} hB hD => ?_
    have hBm := hZ hB
    have key : ((Q.restrict (Z ⁻¹' B)).prod W₀).map (fun x => ratP (H1 x)) =
        ((Q.restrict (Z ⁻¹' B)).prod W₀).map (fun x => ratP (H2 x.2)) :=
      map_incP_eq (p := p) (V := V) (S₀ := S₀) hβ hβm hβc (ae_restrict_of_ae hT) (hQ B hB)
    have e : (Q.restrict (Z ⁻¹' B)).prod W₀ =
        (Q.prod W₀).restrict ((Z ⁻¹' B) ×ˢ (univ : Set Ω₀)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have k2 := congrArg (fun M => M D) key
    beta_reduce at k2
    rw [Measure.map_apply r1 hD, Measure.map_apply r2 hD, e,
      Measure.restrict_apply (r1 hD), Measure.restrict_apply (r2 hD)] at k2
    rw [Measure.map_apply (z1.prodMk r1) (hB.prod hD), Measure.map_apply (z1.prodMk r2)
      (hB.prod hD)]
    refine Eq.trans (congrArg _ ?_) (k2.trans (congrArg _ ?_))
    · ext x
      show (Z x.1 ∈ B ∧ ratP (H1 x) ∈ D) ↔ (ratP (H1 x) ∈ D ∧ Z x.1 ∈ B ∧ True)
      tauto
    · ext x
      show (ratP (H2 x.2) ∈ D ∧ Z x.1 ∈ B ∧ True) ↔ (Z x.1 ∈ B ∧ ratP (H2 x.2) ∈ D)
      tauto
  obtain ⟨G, hG, hDG⟩ := exists_ratP_event (measurableSet_canonicalGapEvent (μ := μ) hq hρ)
  have h2 := ae_gap_indep (μ := μ) hβ hβm hc2 hZ hZI hq hρ
  have h3 : ∀ᵐ z ∂(Q.prod W₀).map (fun x => (Z x.1, ratP (H2 x.2))), z ∈ G :=
    (ae_map_iff (z1.prodMk r2).aemeasurable hG).2 (h2.mono fun x hx => (hDG _ _).1 hx)
  rw [← hlaw] at h3
  have h3 := (ae_map_iff (z1.prodMk r1).aemeasurable hG).1 h3
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with s hs
  obtain ⟨ω, hω⟩ := hs.exists
  have h4 := goodGap_of_canonicalGapEvent hρ ((hDG _ _).2 hω)
  have h5 : (fun t => canonBM0 t (H1 (s, ω))) = fun u => incP p V S₀ β S u (s, ω) := by
    funext u
    show incP p V S₀ β S u (s, ω) - incP p V S₀ β S 0 (s, ω) = _
    rw [incP_zero, sub_zero]
  rw [h5] at h4
  exact ⟨ω, _, h4⟩

end Brown

end IGBlueprint.Lib.N22_1Zer
