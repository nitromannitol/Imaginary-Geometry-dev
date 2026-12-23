import IGBlueprint.Lib.N13_1FinRat

/-!
# Node 13.1: the conditional law depends measurably on the end segments

`mass_lsc`: the reference law weighted by the density is lower semicontinuous in the end segments, on open sets.
`finite_part`: hence, up to a null set of end segments, the pairs of finite mass form a measurable set, and the
normalized law is a measurable function on it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N31_6 (start_part finish_part start_rev finish_rev start_join finish_join)
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The reference law weighted by the density. -/
def Mw (G : Channel) (p : Profile) (k : ℝ) (e : StubPair) : Measure Curve := weight (G.base k e) (G.density p k e)

variable {G : Channel} {p : Profile} {k n : ℝ}

theorem Mw_apply (hG : G.good) (hp : p.valid) (hw : p.one = none) (hk : ordinary k) {e : StubPair}
    (he : e.inside G.region n) {F A B h₁ h₂ : SphereMap} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ}
    (hF : F '' half = G.region) (T : Two F e A B a b h₁ h₂ r₁ r₂) {O : Set Curve} (hO : MeasurableSet O) :
    AEMeasurable (fun C => O.indicator (fun x => ENNReal.ofReal (G.density p k e x)) (e.attach (C.map B)))
      (chordal k .bare) ∧ Mw G p k e O =
        ∫⁻ C, O.indicator (fun x => ENNReal.ofReal (G.density p k e x)) (e.attach (C.map B)) ∂chordal k .bare := by
  obtain ⟨-, -, -, -, -, -, -, ad, -⟩ := part_two hG hp hw hk he
  have x0 := (T.aem_xi (bare_mid hk)).2.2
  rw [T.base_eq hG he hF hk] at ad
  have h1 := ad.ennreal_ofReal.indicator hO
  refine ⟨h1.comp_aemeasurable x0, ?_⟩
  unfold Mw weight
  rw [withDensity_apply _ hO, ← lintegral_indicator hO, T.base_eq hG he hF hk, lintegral_map' h1 x0]

/-- **Lower semicontinuity on open sets.** -/
theorem mass_lsc (hG : G.good) (hp : p.valid) (hw : p.one = none) (hk : ordinary k) {e : StubPair}
    (he : e.inside G.region n) {E : ℕ → StubPair} (hE : ∀ i, (E i).inside G.region n) (hl : Tendsto E atTop (𝓝 e))
    {O : Set Curve} (hO : IsOpen O) : Mw G p k e O ≤ liminf (fun i => Mw G p k (E i) O) atTop := by
  obtain ⟨a, b, h₁, h₂, r₁, r₂, T⟩ := exists_two hG he
  have hs := fr_spec hG
  have l1 : Tendsto (fun i => (E i).1) atTop (𝓝 e.1) := (continuous_fst.tendsto e).comp hl
  have l2 : Tendsto (fun i => (E i).2) atTop (𝓝 e.2) := (continuous_snd.tendsto e).comp hl
  obtain ⟨An, Bn, hT, -, cB⟩ := two_lim T (Fn := fun _ => fr G) (fun _ => hs.emb) (fun _ => hs.zero)
    (N8_1Fin.CC.const hs.emb.cont) (fun i => ins_of hs.img (hE i)) l1 l2
  choose an bn g₁ g₂ ρ₁ ρ₂ Tn using hT
  have hOm := hO.measurableSet
  rw [(Mw_apply hG hp hw hk he hs.img T hOm).2]
  simp only [fun i => (Mw_apply hG hp hw hk (hE i) hs.img (Tn i) hOm).2]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' fun i => (Mw_apply hG hp hw hk (hE i) hs.img (Tn i) hOm).1)
  filter_upwards [bare_mid hk] with C hC
  have hx := (T.xi_adm hG he hs.img hC).1
  have hxn := fun i => ((Tn i).xi_adm hG (hE i) hs.img hC).1
  -- the attachments converge
  have m : Tendsto (fun i => C.map (Bn i)) atTop (𝓝 (C.map (G.chartB e))) :=
    cB.map (fun i => (Tn i).fB.cont) T.fB.cont tendsto_const_nhds (fun _ => hC.1.2.2) hC.1.2.2
  have hr : Continuous fun c : Curve => c.rev := N17_2Rev.continuous_rev
  have mr := (hr.tendsto _).comp m
  have lx : Tendsto (fun i => (E i).attach (C.map (Bn i))) atTop (𝓝 (e.attach (C.map (G.chartB e)))) := by
    refine N8_1Fin.tendsto_join (N8_1Fin.tendsto_join l1 mr (fun i => ((Tn i).finB hC).1) (T.finB hC).1)
      ((hr.tendsto _).comp l2) (fun i => ?_) ?_
    · exact (finish_join ((Tn i).finB hC).1).trans ((Tn i).finB hC).2
    · exact (finish_join (T.finB hC).1).trans (T.finB hC).2
  by_cases h : e.attach (C.map (G.chartB e)) ∈ O
  · rw [indicator_of_mem h]
    have h1 := (dens_lim hp hw k hx (U := fun _ => G) hxn (approaches_self G) l1 l2 lx).2
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
    refine (h2.congr' ?_).liminf_eq.ge
    filter_upwards [lx.eventually (hO.mem_nhds h)] with i hi
    exact (indicator_of_mem hi fun x => ENNReal.ofReal (G.density p k (E i) x)).symm
  · rw [indicator_of_notMem h]; exact zero_le

/-- Lower semicontinuity along sequences of a measurable set gives measurability. -/
theorem measurable_of_lsc {X : Type} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {g : X → ℝ≥0∞} {J : Set X}
    (hJ : MeasurableSet J) (h : ∀ x ∈ J, ∀ y : ℕ → X, (∀ i, y i ∈ J) → Tendsto y atTop (𝓝 x) →
      g x ≤ liminf (fun i => g (y i)) atTop) : Measurable (J.indicator g) := by
  refine measurable_of_Iic fun t => ?_
  have e : J.indicator g ⁻¹' Iic t = (J ∩ closure (J ∩ {x | g x ≤ t})) ∪ Jᶜ := by
    ext x; constructor
    · intro hx
      by_cases hxJ : x ∈ J
      · refine .inl ⟨hxJ, subset_closure ⟨hxJ, ?_⟩⟩
        rwa [mem_preimage, indicator_of_mem hxJ] at hx
      · exact .inr hxJ
    · rintro (⟨hxJ, hx⟩ | hx)
      · obtain ⟨y, hy, hl⟩ := mem_closure_iff_seq_limit.1 hx
        rw [mem_preimage, indicator_of_mem hxJ]
        refine (h x hxJ y (fun i => (hy i).1) hl).trans ?_
        exact liminf_le_of_frequently_le' (Frequently.of_forall fun i => (hy i).2)
      · rw [mem_preimage, indicator_of_notMem hx]; exact mem_Iic.2 zero_le
  rw [e]
  exact (hJ.inter isClosed_closure.measurableSet).union hJ.compl

theorem normalize_smul' {X : Type} [MeasurableSpace X] (μ : Measure X) {c : ℝ≥0} (hc : 0 < c) :
    normalize (c • μ) = normalize μ := by
  have h0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  refine Measure.ext fun A hA => ?_
  unfold normalize
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def]
  rw [ENNReal.mul_inv (.inl h0) (.inl ENNReal.coe_ne_top), mul_mul_mul_comm, ENNReal.inv_mul_cancel h0 ENNReal.coe_ne_top,
    one_mul]

/-- The pairs of finite mass, up to a null set. -/
theorem finite_part (hG : G.good) (hp : p.valid) (hw : p.one = none) (hk : ordinary k) {ν : Measure StubPair}
    (hν : ∀ᵐ e ∂ν, e.inside G.region n) : ∃ J K : Set StubPair, MeasurableSet J ∧ (∀ᵐ e ∂ν, e ∈ J) ∧
      (∀ e ∈ J, e.inside G.region n) ∧ MeasurableSet K ∧ (∀ e, e ∈ K ↔ e ∈ J ∧ G.R p k e univ < ⊤) ∧
      Measurable (K.indicator fun e => normalize (G.R p k e)) := by
  set I := {e : StubPair | e.inside G.region n}
  set J := (toMeasurable ν Iᶜ)ᶜ with hJ
  have hJm : MeasurableSet J := (measurableSet_toMeasurable _ _).compl
  have hJI : J ⊆ I := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  have h0 : ν Jᶜ = 0 := by rw [hJ, compl_compl, measure_toMeasurable]; exact hν
  have hR : ∀ e ∈ J, ∃ c : ℝ≥0, 0 < c ∧ G.R p k e = c • Mw G p k e := fun e he =>
    (part_two hG hp hw hk (hJI he)).2.2.2.2.2.1
  have hop : ∀ O : Set Curve, IsOpen O → Measurable (J.indicator fun e => Mw G p k e O) := fun O hO =>
    measurable_of_lsc hJm fun x hx y hy hl => mass_lsc hG hp hw hk (hJI hx) (fun i => hJI (hy i)) hl hO
  have hS : {e ∈ J | G.R p k e univ < ⊤} = J ∩ (J.indicator fun e => Mw G p k e univ) ⁻¹' Iio ⊤ := by
    ext e
    refine and_congr_right fun he => ?_
    obtain ⟨c, hc, h⟩ := hR e he
    rw [mem_preimage, indicator_of_mem he, h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mem_Iio]
    constructor
    · intro h1
      by_contra h2
      rw [not_lt, top_le_iff] at h2
      rw [h2, ENNReal.mul_top (by exact_mod_cast hc.ne')] at h1
      exact lt_irrefl _ h1
    · exact fun h1 => ENNReal.mul_lt_top ENNReal.coe_lt_top h1
  have hSm : MeasurableSet {e ∈ J | G.R p k e univ < ⊤} := by
    rw [hS]; exact hJm.inter (hop univ isOpen_univ measurableSet_Iio)
  refine ⟨J, _, hJm, h0, hJI, hSm, fun _ => Iff.rfl, ?_⟩
  set K := {e ∈ J | G.R p k e univ < ⊤}
  let M' : StubPair → Measure Curve := K.indicator (Mw G p k)
  have hf : ∀ e, IsFiniteMeasure (M' e) := fun e => by
    show IsFiniteMeasure (K.indicator (Mw G p k) e)
    by_cases h : e ∈ K
    · rw [indicator_of_mem h]
      refine ⟨?_⟩
      have h1 : e ∈ J ∩ (J.indicator fun e => Mw G p k e univ) ⁻¹' Iio ⊤ := hS ▸ h
      have h2 := h1.2
      rwa [mem_preimage, indicator_of_mem h1.1] at h2
    · rw [indicator_of_notMem h]; infer_instance
  have hM' : ∀ O : Set Curve, IsOpen O → Measurable fun e => M' e O := fun O hO => by
    have : (fun e => M' e O) = K.indicator (J.indicator fun e => Mw G p k e O) := funext fun e => by
      show (K.indicator (Mw G p k) e) O = _
      by_cases h : e ∈ K
      · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h.1]
      · rw [indicator_of_notMem h, indicator_of_notMem h]; rfl
    rw [this]; exact (hop O hO).indicator hSm
  have hMm : Measurable M' := Measurable.measure_of_isPiSystem (S := {s | IsOpen s}) (BorelSpace.measurable_eq)
    isPiSystem_isOpen (fun O hO => hM' O hO) (hM' univ isOpen_univ)
  have e : (K.indicator fun e => normalize (G.R p k e)) = fun e => normalize (M' e) := funext fun e => by
    show _ = normalize (K.indicator (Mw G p k) e)
    by_cases h : e ∈ K
    · obtain ⟨c, hc, h1⟩ := hR e h.1
      rw [indicator_of_mem h, indicator_of_mem h, h1, normalize_smul' _ hc]
    · rw [indicator_of_notMem h, indicator_of_notMem h]; unfold normalize; rw [smul_zero]
  rw [e]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  exact ((hM' univ isOpen_univ).inv).mul (Measure.measurable_measure.1 hMm s hs)

end IGBlueprint.Lib.N13_1Fin
