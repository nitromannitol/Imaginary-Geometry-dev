import IGBlueprint.Lib.N13_3FinExt

/-!
# Node 13.3: conditional laws and the abstract system

`cond_form`: the integral form of the conditional law of a channel. `bal_of_red`: a law of a path and its shields for
which the redraw is the conditional law given the shields has the abstract property `Sys.Bal`. `wd_of_cond`,
`cond_of_wd`: the conditional law without shields in terms of the abstract system.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory

namespace IGBlueprint.Lib.N13_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N13_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k n : ℝ} {p : Profile} {T : Sys Curve Shields StubPair}

theorem Mw_none (hT : Spec k n p T) {x : Curve} (hx : Middle x) :
    Mw whole p k (takeStubs n x) = (T.kb x).withDensity T.a := by
  have h1 := hT.ok.hb x (hT.hX ▸ hx)
  rw [hT.hX, hT.he] at h1
  unfold Mw weight
  rw [← hT.kb x hx]
  refine withDensity_congr_ae (h1.mono fun y hy => ?_)
  rw [hT.ha]
  show ENNReal.ofReal (whole.density p k (takeStubs n x) y) = ENNReal.ofReal (fa k n p y)
  unfold fa
  rw [ite_eq_left hy.1, hy.2]

theorem Mw_some (hT : Spec k n p T) {w : Curve × Shields} (hw : w ∈ GP) :
    Mw (ch w.2) p k (takeStubs n w.1) = (T.kg w).withDensity fun y => T.b (y, w.2) := by
  have h1 := hT.ok.hg w (hT.hG ▸ hw)
  rw [hT.hG, hT.he] at h1
  unfold Mw weight
  rw [← hT.kg w hw]
  refine withDensity_congr_ae (h1.mono fun y hy => ?_)
  rw [hT.hb]
  show ENNReal.ofReal ((ch w.2).density p k (takeStubs n w.1) y) = ENNReal.ofReal (fb k n p (y, w.2))
  unfold fb
  rw [ite_eq_left hy.1, hy.2]

theorem wd_univ {Y : Type} [MeasurableSpace Y] (m : Measure Y) (r : Y → ℝ≥0∞) :
    m.withDensity r univ = ∫⁻ y, r y ∂m := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem norm_lint {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (Λ : Y → ℝ≥0∞) :
    ∫⁻ y, Λ y ∂normalize μ = (μ univ)⁻¹ * ∫⁻ y, Λ y ∂μ := by
  unfold normalize; rw [lintegral_smul_measure, smul_eq_mul]

/-- The density form of the law of a channel, for a pair of end segments. -/
theorem R_Mw (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {G : Channel} (hG : G.good) {e : StubPair}
    (he : e.inside G.region n) : normalize (G.R p k e) = normalize (Mw G p k e) ∧
      (G.R p k e univ < ⊤ ↔ Mw G p k e univ < ⊤) := by
  obtain ⟨c, hc, h⟩ := (part_two hG hp hw hk he).2.2.2.2.2.1
  change G.R p k e = c • Mw G p k e at h
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨by rw [h, normalize_smul' _ hc], ?_⟩
  rw [h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  constructor
  · intro h1
    by_contra h2
    rw [not_lt, top_le_iff] at h2
    rw [h2, ENNReal.mul_top hc0] at h1
    exact lt_irrefl _ h1
  · exact fun h1 => ENNReal.mul_lt_top ENNReal.coe_lt_top h1

/-- **The integral form of the conditional law of a channel.** -/
theorem cond_form (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {G : Channel} (hG : G.good) {μ : Measure Curve}
    [IsProbabilityMeasure μ] (h : G.conditioned p k n μ) : (∀ᵐ x ∂μ, Mw G p k (takeStubs n x) univ < ⊤) ∧ ∀ Λ : Curve → ℝ≥0∞, Measurable Λ →
      ∫⁻ x, Λ x ∂μ = ∫⁻ x, (Mw G p k (takeStubs n x) univ)⁻¹ * ∫⁻ y, Λ y ∂Mw G p k (takeStubs n x) ∂μ := by
  obtain ⟨h1, h2⟩ := h
  have h3 := ae_of_ae_map (measurable_stubs n).aemeasurable h2
  refine ⟨h3.mono fun x hx => (R_Mw hk hp hw hG hx.1).2.1 hx.2.2, fun Λ hΛ => ?_⟩
  have h4 := (N8_1Fin.given_lint h1 (Λ := fun z : StubPair × Curve => Λ z.2) hΛ.aemeasurable).2.2
  refine h4.symm.trans (lintegral_congr_ae (h3.mono fun x hx => ?_))
  show ∫⁻ y, Λ y ∂normalize (G.R p k (takeStubs n x)) = _
  rw [(R_Mw hk hp hw hG hx.1).1, norm_lint]

/-- The redraw is the conditional law of the path given its shields. -/
def Red (k : ℝ) (T : Sys Curve Shields StubPair) (ν : Measure Curve) : Prop := ∀ Λ : Curve × Shields → ℝ≥0∞, Measurable Λ →
  ∫⁻ w, Λ w ∂ν ⊗ₘ T.ks = ∫⁻ w, ∫⁻ y, Λ (y, w.2) ∂rd k w.2 ∂ν ⊗ₘ T.ks

theorem bal_of_red (hT : Spec k n p T) (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hn : 0 < n)
    {ν : Measure Curve} [IsProbabilityMeasure ν] (h0 : ∀ᵐ x ∂ν, Middle x) (hR : Red k T ν) : T.Bal ν := by
  have := hT.ok.ps
  have := hT.ok.pg
  have hG : ∀ᵐ w ∂ν ⊗ₘ T.ks, w ∈ GP := by
    have := Sys.ae_Gd hT.ok (μ := ν) (by rw [hT.hX]; exact h0)
    rwa [hT.hG] at this
  -- one pair of shields
  have key : ∀ w ∈ GP, (∀ᵐ x ∂rd k w.2, T.q (x, w.2) < ⊤) ∧ ∀ Λ : Curve → ℝ≥0∞, Measurable Λ →
      ∫⁻ x, Λ x ∂rd k w.2 = ∫⁻ x, (T.q (x, w.2))⁻¹ * ∫⁻ y, T.b (y, w.2) * Λ y ∂T.kg (x, w.2) ∂rd k w.2 := fun w h => by
    have hc := cond_some hk hp hw hn (gp_usable h)
    change (ch w.2).conditioned p k n (p.redraw k w.2) at hc
    have hg : ∀ᵐ x ∂p.redraw k w.2, (x, w.2) ∈ GP := by
      have h2 := (P0_mid (good_gp h) hp hw hk).2
      rw [redraw_eq hw]
      exact h2.mono fun x hx => gp_region (gp_usable h) hx.1 hx.2
    have : IsProbabilityMeasure (p.redraw k w.2) := by rw [redraw_eq hw]; exact rd_prob hk h
    obtain ⟨c1, c2⟩ := cond_form hk hp hw (good_gp h) hc
    rw [redraw_eq hw] at c1 c2 hg
    have mb : Measurable fun y => T.b (y, w.2) := hT.ok.mb.comp measurable_prodMk_right
    refine ⟨?_, fun Λ hΛ => ?_⟩
    · filter_upwards [c1, hg] with x hx hx2
      rw [Mw_some hT hx2, wd_univ] at hx
      exact hx
    · rw [c2 Λ hΛ]
      refine lintegral_congr_ae (hg.mono fun x hx => ?_)
      show (Mw (ch (x, w.2).2) p k (takeStubs n (x, w.2).1) univ)⁻¹ * _ = _
      rw [Mw_some hT hx, wd_univ, wd_lint mb hΛ]
      rfl
  have mq := Sys.mq hT.ok
  refine ⟨?_, fun Λ hΛ => ?_⟩
  · have mS : MeasurableSet {w | T.q w = ⊤} := mq (measurableSet_singleton ⊤)
    have h1 := hR _ (measurable_one.indicator mS)
    rw [lintegral_indicator_one mS] at h1
    have h2 : ∫⁻ w, ∫⁻ y, {w | T.q w = ⊤}.indicator (1 : Curve × Shields → ℝ≥0∞) (y, w.2) ∂rd k w.2 ∂ν ⊗ₘ T.ks = 0 := by
      refine (lintegral_congr_ae (g := fun _ => 0) (hG.mono fun w h => ?_)).trans lintegral_zero
      refine (lintegral_congr_ae (g := fun _ => 0) ((key w h).1.mono fun x hx => ?_)).trans lintegral_zero
      exact indicator_of_notMem (show (x, w.2) ∉ {w | T.q w = ⊤} from fun h => hx.ne h) _
    rw [h2] at h1
    exact ae_iff.2 (by simpa [not_lt, top_le_iff] using h1)
  · have mΛ : Measurable fun w : Curve × Shields => (T.q w)⁻¹ * ∫⁻ y, T.b (y, w.2) * Λ (y, w.2) ∂T.kg w := by
      refine mm mq.inv ?_
      exact (mm (Sys.mb2 hT.ok) (hΛ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        ).lintegral_kernel_prod_right' (κ := T.kg)
    rw [hR Λ hΛ, hR _ mΛ]
    exact lintegral_congr_ae (hG.mono fun w h => (key w h).2 _ (hΛ.comp measurable_prodMk_right))

/-- The density form of the conditional law without shields. -/
theorem wd_of_cond (hT : Spec k n p T) (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {μ : Measure Curve}
    [IsProbabilityMeasure μ] (h0 : ∀ᵐ x ∂μ, Middle x) (h : whole.conditioned p k n μ) : (∀ᵐ x ∂μ, T.q0 x < ⊤) ∧
      μ = (μ.bind T.kb).withDensity fun x => T.a x * (T.q0 x)⁻¹ := by
  obtain ⟨c1, c2⟩ := cond_form hk hp hw good_none h
  have e : ∀ x, Middle x → Mw whole p k (takeStubs n x) univ = T.q0 x := fun x hx => by
    rw [Mw_none hT hx, wd_univ]; rfl
  refine ⟨by filter_upwards [c1, h0] with x hx hx2; rwa [e x hx2] at hx, Measure.ext_of_lintegral _ fun Λ hΛ => ?_⟩
  have m1 : Measurable fun x => T.a x * (T.q0 x)⁻¹ := mm hT.ok.ma (Sys.mq0 hT.ok).inv
  rw [wd_lint m1 hΛ, Measure.lintegral_bind T.kb.aemeasurable (mm m1 hΛ).aemeasurable, c2 Λ hΛ]
  refine lintegral_congr_ae (h0.mono fun x hx => ?_)
  show (Mw whole p k (takeStubs n x) univ)⁻¹ * _ = _
  rw [e x hx, Mw_none hT hx, wd_lint hT.ok.ma hΛ, ← lintegral_const_mul _ (mm hT.ok.ma hΛ)]
  refine lintegral_congr_ae ((hT.ok.hb x (hT.hX ▸ hx)).mono fun y hy => ?_)
  show (T.q0 x)⁻¹ * (T.a y * Λ y) = T.a y * (T.q0 y)⁻¹ * Λ y
  rw [Sys.q0_eq hT.ok hy.1 (hT.hX ▸ hx) hy.2]
  ring

/-- **The conditional law without shields from its density form.** -/
theorem cond_of_wd (hT : Spec k n p T) (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hn : 0 < n)
    {μ : Measure Curve} [IsProbabilityMeasure μ] (h0 : ∀ᵐ x ∂μ, Middle x) (hq : ∀ᵐ x ∂μ, T.q0 x < ⊤)
    (h : μ = (μ.bind T.kb).withDensity fun x => T.a x * (T.q0 x)⁻¹) : whole.conditioned p k n μ := by
  have ms := measurable_stubs n
  have e : ∀ x, Middle x → Mw whole p k (takeStubs n x) univ = T.q0 x := fun x hx => by
    rw [Mw_none hT hx, wd_univ]; rfl
  have good : ∀ᵐ x ∂μ, (takeStubs n x).inside whole.region n ∧ 0 < whole.R p k (takeStubs n x) univ ∧
      whole.R p k (takeStubs n x) univ < ⊤ := by
    filter_upwards [h0, hq] with x hx hx2
    have h1 := (adm_none (n := n) hx hn).2.1
    exact ⟨h1, (part_two good_none hp hw hk h1).2.2.2.1, (R_Mw hk hp hw good_none h1).2.2 (by rwa [e x hx])⟩
  obtain ⟨J, K, -, hJP, -, hK, hKe, hκ⟩ := finite_part (ν := μ.map (takeStubs n)) good_none hp hw hk
    (AeFactor.ae_map_of_ae ms (good.mono fun _ h => h.1))
  have hKm : ∀ᵐ e ∂μ.map (takeStubs n), e ∈ K := by
    refine (ae_map_iff ms.aemeasurable hK).2 ?_
    filter_upwards [ae_of_ae_map ms.aemeasurable hJP, good] with x h1 h2
    exact (hKe _).2 ⟨h1, h2.2.2⟩
  have all : ∀ᵐ e ∂μ.map (takeStubs n), e.inside whole.region n ∧ 0 < whole.R p k e univ ∧ whole.R p k e univ < ⊤ :=
    AeFactor.ae_map_of_ae ms good
  refine ⟨⟨ms.aemeasurable, aemeasurable_id, ?_, ?_, fun A B hA hB => ?_⟩, all⟩
  · exact hκ.aemeasurable.congr (hKm.mono fun e he => indicator_of_mem he _)
  · refine all.mono fun e he => ⟨?_⟩
    show normalize (whole.R p k e) univ = 1
    unfold normalize
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel he.2.1.ne' he.2.2.ne]
  · have m1 : Measurable fun x => T.a x * (T.q0 x)⁻¹ := mm hT.ok.ma (Sys.mq0 hT.ok).inv
    have hS : MeasurableSet (takeStubs n ⁻¹' A ∩ B) := (ms hA).inter hB
    have hi : Measurable ((takeStubs n ⁻¹' A ∩ B).indicator (1 : Curve → ℝ≥0∞)) := measurable_one.indicator hS
    change μ (takeStubs n ⁻¹' A ∩ B) = _
    rw [← lintegral_indicator_one hS]
    conv_lhs => rw [h]
    rw [wd_lint m1 hi, Measure.lintegral_bind T.kb.aemeasurable (mm m1 hi).aemeasurable, ← lintegral_indicator (ms hA)]
    refine lintegral_congr_ae ((h0.and good).mono fun x hx => ?_)
    have hX := hT.ok.hb x (hT.hX ▸ hx.1)
    show ∫⁻ y, T.a y * (T.q0 y)⁻¹ * (takeStubs n ⁻¹' A ∩ B).indicator 1 y ∂T.kb x = _
    by_cases hxA : x ∈ takeStubs n ⁻¹' A
    · rw [indicator_of_mem hxA]
      show _ = normalize (whole.R p k (takeStubs n x)) B
      rw [(R_Mw hk hp hw good_none hx.2.1).1]
      unfold normalize
      rw [Measure.smul_apply, smul_eq_mul, e x hx.1, Mw_none hT hx.1, withDensity_apply _ hB, ← lintegral_indicator hB,
        ← lintegral_const_mul _ (hT.ok.ma.indicator hB)]
      refine lintegral_congr_ae (hX.mono fun y hy => ?_)
      rw [hT.he] at hy
      have hyA : y ∈ takeStubs n ⁻¹' A := by rw [mem_preimage, hy.2]; exact hxA
      show T.a y * (T.q0 y)⁻¹ * _ = (T.q0 x)⁻¹ * B.indicator (fun z => T.a z) y
      rw [Sys.q0_eq hT.ok hy.1 (show x ∈ T.X₀ by rw [hT.hX]; exact hx.1) (by rw [hT.he]; exact hy.2)]
      by_cases hyB : y ∈ B
      · rw [indicator_of_mem (show y ∈ takeStubs n ⁻¹' A ∩ B from ⟨hyA, hyB⟩), indicator_of_mem hyB, Pi.one_apply, mul_one, mul_comm]
      · rw [indicator_of_notMem (fun h => hyB h.2), indicator_of_notMem hyB, mul_zero, mul_zero]
    · rw [indicator_of_notMem hxA]
      refine (lintegral_congr_ae (g := fun _ => 0) (hX.mono fun y hy => ?_)).trans lintegral_zero
      rw [hT.he] at hy
      show T.a y * (T.q0 y)⁻¹ * _ = 0
      rw [indicator_of_notMem (fun h => hxA ?_), mul_zero]
      have h1 : takeStubs n y ∈ A := h.1
      rw [hy.2] at h1
      exact h1

end IGBlueprint.Lib.N13_3Fin
