import MoT.S06O4N
import MoT.S03S2A

/-!
# 6.O4, part O: the law of the fresh field, the coefficients at the cut, and conditioning on an event
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open Anc6 (Frame.ker Frame.win Frame.model Frame.mean FreeEnd FreeGiven FreeGivenOn rightStrip leftStrip mixKer mixField GoodModes fresh exterior seenPatch seen seenMod mode modeTest)
open S03F1 (pair)
open S05M6 (KnownBy)

variable {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D : Anc6.Frame} {F : Ω → ℂ → ℂ}
  {h : Ω → Fld D.win} {U V : Ω → ℂ} {γ w : ℝ}

/-- A map into the distributions is a.e. measurable if its pairings with the tests are. -/
theorem aem_fld {U : Window} {μ : Measure Ω} {f : Ω → Fld U} (h : ∀ φ : Test U, AEMeasurable (fun ω => f ω φ) μ) :
    AEMeasurable f μ := by
  have hm : Measurable fun (g : Fld U) (j : ℕ × ℕ) => g (LQGMetric.distGen U j) :=
    measurable_pi_iff.2 fun j => LQGMetric.measurable_distOn_apply _
  have he := hm.measurableEmbedding (LQGMetric.injective_distOn_pairings U)
  exact he.aemeasurable_comp_iff.1 (aemeasurable_pi_iff.2 fun j => h _)

/-! ## The coefficients at the cut -/

theorem points_left : points leftStrip = {z | z ∈ stripArea ∧ z.re < 0} :=
  (S06O1.isOpen_strip.inter (isOpen_lt Complex.continuous_re continuous_const)).interior_eq

theorem left_sub : leftStrip ≤ quantumStrip := fun z hz => by
  have h1 : z ∈ points leftStrip := hz
  rw [points_left] at h1; exact st.2 h1.1

theorem left_ext {f : ℂ → ℂ} (h : Conf f quantumStrip D.win) : MapsTo f (points leftStrip) (points (exterior D f)) := by
  intro z hz
  have hz' := hz
  rw [points_left] at hz'
  obtain ⟨c, hc, h2⟩ := sep_pt h hz'.1
  have hz0 : z.re < 0 := hz'.2
  refine interior_maximal (s := points D.win \ closure (f '' points rightStrip)) subset_rfl
    (D.win.isOpen.sdiff isClosed_closure) ⟨h.maps (left_sub hz), fun hcl => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hcl (c * min 1 (-z.re)) (mul_pos hc (lt_min one_pos (by linarith)))
  rw [dist_comm, dist_eq_norm] at hd
  have h3 := h2 x (right_iff.1 hx).1
  have h4 : min 1 (-z.re) ≤ min 1 ‖x - z‖ := min_le_min_left _ (by
    have := Complex.abs_re_le_norm (x - z)
    rw [Complex.sub_re] at this
    have h5 := (right_iff.1 hx).2
    exact (by linarith : -z.re ≤ x.re - z.re).trans ((le_abs_self _).trans this))
  exact absurd (h3.trans_lt hd) (not_lt.2 (mul_le_mul_of_nonneg_left h4 hc.le))

section
variable (hh : FreeGiven 𝒟 P D.win D.ker (fun ω => D.mean γ (w + 2) (U ω) (V ω)) h)
  (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P fun ω => F ω z)
  (hE : ∀ᵐ ω ∂P, FreeEnd D (F ω) (U ω) (V ω))
  (hH : ∀ᵐ ω ∂P, GoodModes (chg γ quantumStrip (F ω) (h ω)))

include hF hE in
/-- The field in the strip left of the cut is known. -/
theorem left_known (χ : Test quantumStrip) (hχ : tsupport (χ : ℂ → ℝ) ⊆ points leftStrip) :
    KnownBy (seen 𝒟 D F h) P fun ω => chg γ quantumStrip (F ω) (h ω) χ := by
  have h1 : KnownBy (seen 𝒟 D F h) P (seenPatch D F h) :=
    KnownBy.of_measurable (measurable_iff_comap_le.2 le_sup_right)
  have hconf : ∀ᵐ ω ∂P, Conf (F ω) leftStrip (exterior D (F ω)) := hE.mono fun ω hω =>
    ⟨hω.conf.diff.mono left_sub, hω.conf.inj.mono left_sub, left_ext hω.conf⟩
  have h2 := S05M6.knownBy_chg_patch γ (V := fun _ => leftStrip) h1
    (KnownBy.of_measurable (@measurable_const _ _ _ (seen 𝒟 D F h) _)) hconf fun z => by
      by_cases hz : z ∈ points leftStrip
      · obtain ⟨g, hg, e⟩ := hF z (left_sub hz)
        refine ⟨g, hg.mono le_sup_left le_rfl, ?_⟩
        simpa only [indicator_of_mem hz] using e
      · simpa only [indicator_of_notMem hz] using KnownBy.of_measurable (@measurable_const _ _ _ (seen 𝒟 D F h) _)
  obtain ⟨g, hg, e⟩ := h2
  let χ' : PlaneTest := asTest ⊤ χ
  have hχ' : ⇑χ' = ⇑χ := Lib.N2_3.coe_asTest χ (subset_univ _)
  have hr : Measurable fun p : Patch => p.read χ' := by
    have : Measurable fun p : Patch => (p.dom, p.read) := comap_measurable _
    exact (measurable_pi_apply χ').comp (measurable_snd.comp this)
  refine ⟨fun ω => (g ω).read χ', hr.comp hg, ?_⟩
  filter_upwards [e, hE] with ω hω h4
  rw [← hω]
  have hc := h4.conf
  have h5 : chg γ leftStrip (F ω) (restrictField (exterior D (F ω)) (h ω)) =
      restrictField leftStrip (chg γ quantumStrip (F ω) (h ω)) := by
    rw [S03S2.rest_chg γ hc left_sub, S03S2.chg_rest γ
      ⟨hc.diff.mono left_sub, hc.inj.mono left_sub, left_ext hc⟩ (ext_le _ _)]
  show _ = Patch.read ⟨leftStrip, chg γ leftStrip (F ω) (restrictField (exterior D (F ω)) (h ω))⟩ χ'
  unfold Patch.read
  rw [ite_eq_left (by rw [hχ']; exact hχ), h5, Lib.N2_3R.restrictField_apply left_sub]
  congr 1
  refine DFunLike.ext' ?_
  have e1 : ⇑(asTest leftStrip χ') = ⇑χ' := Lib.N2_3.coe_asTest χ' (by rw [hχ']; exact hχ)
  rw [Lib.N2_3.coe_asTest _ (by rw [e1, hχ']; exact hχ.trans left_sub), e1, hχ']

theorem hat_tsupp (n k l : ℕ) : tsupport (asTest quantumStrip (modeTest n l (hat k)) : ℂ → ℝ) ⊆ points leftStrip := by
  have hq := S06O2.ver_chi l n
  obtain ⟨a, ha, hedge⟩ := hq.edge
  set c : ℝ := 1 / 4 / 2 ^ k
  have hc : 0 < c := by positivity
  set K : Set ℂ := {z | z.re ≤ -c ∧ a ≤ z.im ∧ z.im ≤ π - a}
  have hK : IsClosed K := (isClosed_le Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const))
  have h1 : tsupport (asTest quantumStrip (modeTest n l (hat k)) : ℂ → ℝ) ⊆ K := by
    refine closure_minimal (fun z hz => ?_) hK
    rw [← hat_mode, Function.mem_support, S06O2.prodTest_apply (hat_hor k) hq] at hz
    have h2 := left_ne_zero_of_mul hz
    have h3 := right_ne_zero_of_mul hz
    refine ⟨?_, ?_, ?_⟩
    · have h4 : 2 ^ k * (0 - z.re) ∈ Function.support (S06O2.bump.normed volume) := right_ne_zero_of_mul h2
      rw [S06O2.bump.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h4
      have h5 : S06O2.bump.rOut = 1 / 4 := rfl
      rw [h5] at h4
      have h6 : 1 / 4 ≤ -z.re * 2 ^ k := by linarith [h4.1]
      have h7 : c ≤ -z.re := (div_le_iff₀ (by positivity)).2 h6
      show z.re ≤ -c; linarith
    · by_contra h; exact h3 (hedge _ (Or.inl (not_le.1 h)))
    · by_contra h; exact h3 (hedge _ (Or.inr (not_le.1 h)))
  refine h1.trans fun z hz => ?_
  rw [points_left]
  exact ⟨⟨ha.trans_le hz.2.1, by have := hz.2.2; show z.im < π; linarith⟩, by have := hz.1; show z.re < 0; linarith⟩

omit mΩ in
/-- An almost sure limit of known functions is known. -/
theorem known_lim {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, KnownBy m P (f n)) (hl : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) : KnownBy m P g := by
  set C : Set Ω := {ω | Tendsto (fun n => f n ω) atTop (𝓝 (g ω))}
  have hC : MeasurableSet[S05M6.star m P] C := S05M6.star_of_ae hl
  have h1 : Measurable[S05M6.star m P] (C.indicator g) := by
    refine @measurable_of_tendsto_metrizable _ _ (S05M6.star m P) _ _ _ _ (fun n => C.indicator (f n)) _
      (fun n => Measurable.indicator (hf n).star hC) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ C
    · simp only [indicator_of_mem hω]; exact hω
    · simp only [indicator_of_notMem hω]; exact tendsto_const_nhds
  refine (S05M6.knownBy_of_star h1).congr ?_
  filter_upwards [hl] with ω hω
  exact indicator_of_mem (show ω ∈ C from hω) g

include hF hE hH in
/-- **Clause (1)**: the coefficients at the cut are known from the observations. -/
theorem coef_known (n : ℕ) : ∃ a : Ω → ℝ, Measurable[seen 𝒟 D F h] a ∧
    ∀ᵐ ω ∂P, mode n (chg γ quantumStrip (F ω) (h ω)) 0 = a ω := by
  have h1 : ∀ k, KnownBy (seen 𝒟 D F h) P fun ω => ∫ x, mode n (chg γ quantumStrip (F ω) (h ω)) x * hat k x := fun k =>
    known_lim (fun l => left_known hF hE (asTest quantumStrip (modeTest n l (hat k))) (hat_tsupp n k l))
      (hH.mono fun ω hω => (hω.exist n).2 _ (hat_hor k).smooth (hat_hor k).cpt)
  obtain ⟨a, ha, e⟩ := known_lim h1 (hH.mono fun ω hω => hat_lim (hω.exist n).1)
  exact ⟨a, ha, e⟩

include hh hF hE hH in
/-- **Clause (2) without an event**: the fresh field is a mixed field, independent of the observations. -/
theorem fresh_law (hγ : γ ≠ 0) (hpin : ∀ A, MeasurableSet[seen 𝒟 D F h] A → Known P (seenMod 𝒟 D F h) A) :
    AEMeasurable (fr γ w D F h) P ∧ ∀ A, MeasurableSet[seen 𝒟 D F h] A → ∀ B, MeasurableSet B →
      P (A ∩ {ω | fr γ w D F h ω ∈ B}) = P A * mixField B := by
  have hP := hh.prob
  have hm : AEMeasurable (fr γ w D F h) P :=
    aem_fld fun φ => (free_char hh hF hE hH hγ (@MeasurableSet.univ _ 𝒟) ∅ 0 φ).1
  refine ⟨hm, fun A hA B hB => ?_⟩
  obtain ⟨A', hA', e⟩ := hpin A hA
  have e' : A =ᵐ[P] A' := e.mono fun ω h => propext h
  have e1 : P (A ∩ {ω | fr γ w D F h ω ∈ B}) = P (A' ∩ {ω | fr γ w D F h ω ∈ B}) :=
    measure_congr (e'.inter (ae_eq_refl _))
  rw [e1, measure_congr e']
  by_cases h0 : P A' = 0
  · rw [h0, zero_mul]; exact measure_mono_null inter_subset_left h0
  have hQ : IsProbabilityMeasure (P[|A']) := cond_isProbabilityMeasure h0
  have hac : P[|A'] ≪ P := (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict
  have hA'n : NullMeasurableSet A' P := (mod_char hh hF hE hH hγ 0 A' hA').1
  have hG : S03F1.IsGauss rightStrip mixKer (P[|A']) (fr γ w D F h) := by
    refine ⟨hQ, hm.mono_ac hac, fun φ => ?_⟩
    rw [cond_int, (mod_char hh hF hE hH hγ φ A' hA').2, measureReal_def, ENNReal.toReal_inv, Complex.real_smul]
    have h1 : ((P A').toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩)
    push_cast
    field_simp
  have h2 : (P[|A']).map (fr γ w D F h) = mixField := hG.map_eq
  rw [← h2, Measure.map_apply_of_aemeasurable (hm.mono_ac hac) hB, ProbabilityTheory.cond, Measure.smul_apply,
    Measure.restrict_apply₀' hA'n, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
    inter_comm]
  rfl

end

/-! ## Conditioning on an event -/

/-- Free on the event `E` gives free, without event, for the conditioned measure. -/
theorem free_cond {E : Set Ω} {U : Window} {K : ℂ → ℂ → ℝ} {M : Ω → ℂ → ℝ} {h : Ω → Fld U}
    (H : FreeGivenOn 𝒟 P E U K M h) (hE : P E ≠ 0) : FreeGiven 𝒟 (P[|E]) U K M h := by
  have := H.prob
  have hEm : MeasurableSet E := H.le _ H.event
  have hQ : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure hE
  have hac : P[|E] ≪ P.restrict E := Measure.smul_absolutelyContinuous
  have hm : AEMeasurable h (P[|E]) := H.meas.mono_ac hac
  refine ⟨hQ, H.le, MeasurableSet.univ, by rwa [Measure.restrict_univ], fun φ hφ => ?_⟩
  have hev : Measurable fun g : Fld U => cis (g φ) := S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval φ)
  have hf1 : AEStronglyMeasurable (fun ω => cis (h ω φ)) (P.restrict E) :=
    (hev.comp_aemeasurable H.meas).aestronglyMeasurable
  have hb : ∀ ω, ‖cis (h ω φ)‖ ≤ 1 := fun ω => (S03F1.norm_cis _).le
  have hi : IntegrableOn (fun ω => cis (h ω φ)) E P := Integrable.of_bound hf1 1 (ae_of_all _ hb)
  have hI : Integrable (E.indicator fun ω => cis (h ω φ)) P := (integrable_indicator_iff hEm).2 hi
  have hQi : ∀ {g : Ω → ℂ}, IntegrableOn g E P → Integrable g (P[|E]) := fun hg =>
    hg.smul_measure (ENNReal.inv_ne_top.2 hE)
  have key : (P[E.indicator fun ω => cis (h ω φ) | 𝒟]) =ᵐ[P[|E]] (P[|E])[fun ω => cis (h ω φ) | 𝒟] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq H.le (hQi hi)
      (fun s _ _ => (hQi integrable_condExp.integrableOn).integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    have e : ∀ g : Ω → ℂ, ∫ x in s, g x ∂(P[|E]) = ((P E)⁻¹).toReal • ∫ x in s ∩ E, g x ∂P := fun g => by
      rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict (H.le _ hs)]
    rw [e, e, setIntegral_condExp H.le hI (hs.inter H.event), setIntegral_indicator hEm, inter_assoc, inter_self]
  have hae : ∀ᵐ ω ∂P[|E], ω ∈ E := hac.ae_le (ae_restrict_mem hEm)
  filter_upwards [key, hae, (hac.trans Measure.absolutelyContinuous_restrict).ae_le (H.char φ hφ)] with ω h1 h2 h3 _
  rw [indicator_univ, ← h1, h3 h2]

/-- **6.O4 on an event.** -/
theorem on_event (hγ : γ ≠ 0) {E : Set Ω}
    (hh : FreeGivenOn 𝒟 P E D.win D.ker (fun ω => D.mean γ (w + 2) (U ω) (V ω)) h)
    (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P (E.indicator fun ω => F ω z))
    (hE : ∀ᵐ ω ∂P, ω ∈ E → FreeEnd D (F ω) (U ω) (V ω))
    (hH : ∀ᵐ ω ∂P, ω ∈ E → GoodModes (chg γ quantumStrip (F ω) (h ω)))
    (hpin : ∀ A, MeasurableSet[seen 𝒟 D F h] A → Known P (seenMod 𝒟 D F h) (A ∩ E)) :
    (∀ n, ∃ a : Ω → ℝ, Measurable[seen 𝒟 D F h] a ∧
      ∀ᵐ ω ∂P, ω ∈ E → mode n (chg γ quantumStrip (F ω) (h ω)) 0 = a ω) ∧
    AEMeasurable (fr γ w D F h) (P.restrict E) ∧
    ∀ A, MeasurableSet[seen 𝒟 D F h] A → ∀ B, MeasurableSet B →
      P (A ∩ E ∩ {ω | fr γ w D F h ω ∈ B}) = P (A ∩ E) * mixField B := by
  have hP := hh.prob
  have hEm : MeasurableSet E := hh.le _ hh.event
  by_cases h0 : P E = 0
  · refine ⟨fun n => ⟨fun _ => 0, @measurable_const _ _ _ (seen 𝒟 D F h) _, ?_⟩, ?_, fun A _ B _ => ?_⟩
    · have : ∀ᵐ ω ∂P, ω ∉ E := measure_eq_zero_iff_ae_notMem.1 h0
      exact this.mono fun ω h1 h2 => absurd h2 h1
    · rw [Measure.restrict_eq_zero.2 h0]; exact aemeasurable_zero_measure
    · rw [measure_mono_null (inter_subset_left.trans inter_subset_right) h0, measure_mono_null inter_subset_right h0, zero_mul]
  have hac : P[|E] ≪ P.restrict E := Measure.smul_absolutelyContinuous
  have hac' : P[|E] ≪ P := hac.trans Measure.absolutelyContinuous_restrict
  have hca : P.restrict E ≪ P[|E] := by
    rw [ProbabilityTheory.cond]
    exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  have hae : ∀ᵐ ω ∂P[|E], ω ∈ E := hac.ae_le (ae_restrict_mem hEm)
  have on : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂P, ω ∈ E → p ω) → ∀ᵐ ω ∂P[|E], p ω := fun hp => by
    filter_upwards [hae, hac'.ae_le hp] with ω h1 h2 using h2 h1
  have off : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂P[|E], p ω) → ∀ᵐ ω ∂P, ω ∈ E → p ω := fun hp =>
    (ae_restrict_iff' hEm).1 (hca.ae_le hp)
  have hh' := free_cond hh h0
  have hF' : ∀ z ∈ points quantumStrip, KnownBy 𝒟 (P[|E]) fun ω => F ω z := fun z hz => by
    obtain ⟨g, hg, e⟩ := hF z hz
    refine ⟨g, hg, ?_⟩
    filter_upwards [hae, hac'.ae_le e] with ω h1 h2
    rwa [indicator_of_mem h1] at h2
  have hpin' : ∀ A, MeasurableSet[seen 𝒟 D F h] A → Known (P[|E]) (seenMod 𝒟 D F h) A := fun A hA => by
    obtain ⟨B, hB, e⟩ := hpin A hA
    refine ⟨B, hB, ?_⟩
    filter_upwards [hae, hac'.ae_le e] with ω h1 h2
    exact ⟨fun h => h2.1 ⟨h, h1⟩, fun h => (h2.2 h).1⟩
  obtain ⟨h1, h2⟩ := fresh_law hh' hF' (on hE) (on hH) hγ hpin'
  refine ⟨fun n => ?_, h1.mono_ac hca, fun A hA B hB => ?_⟩
  · obtain ⟨a, ha, e⟩ := coef_known hF' (on hE) (on hH) n
    exact ⟨a, ha, off e⟩
  · have e := h2 A hA B hB
    rw [cond_apply hEm, cond_apply hEm] at e
    have ht : (P E)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
    have hz : (P E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
    rw [mul_assoc] at e
    have e' := (ENNReal.mul_right_inj hz ht).1 e
    rw [show A ∩ E ∩ {ω | fr γ w D F h ω ∈ B} = E ∩ (A ∩ {ω | fr γ w D F h ω ∈ B}) by
      ext; simp only [mem_inter_iff]; tauto, e', inter_comm E A]

end MoT.S06O4
