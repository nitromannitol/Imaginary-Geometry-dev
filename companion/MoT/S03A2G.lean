import MoT.S03A2F
import MoT.S03A1B
import MoT.S03S2B

/-!
# A2, part G: from the model fields to the class

`dom_event`: a property of a field which holds almost surely for the model field `E(Z)` and is kept by continuous additions holds for
almost every field of a law which is dominated by the law of `E(Z) + u`, `u` random, with any dependence on `Z`. The property need not
be measurable: `{(z, z + u)}` is a Borel set by Lusin and Souslin (`meas_shifts`), and `S03F2.ae_law` passes to the image law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A2

open MoT.Anc MoT.S03A1B MoT.S03S2

variable {D B : Window} {A : Set ℂ}

theorem reg_inj {f g : ℂ → ℝ} (hf : ContinuousOn f (points B)) (hg : ContinuousOn g (points B)) (h : regular B f = regular B g) :
    EqOn f g (points B) := by
  have hae : ∀ᵐ x : ℂ, x ∈ points B → f x - g x = 0 := by
    refine B.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (loc_cont (hf.sub hg)) fun ψ h1 h2 h3 => ?_
    let φ : Test B := ⟨ψ, h1, h2, h3⟩
    have e := congrArg (fun T : Fld B => T φ) h
    simp only [S03S2.reg_apply (loc_cont hf), S03S2.reg_apply (loc_cont hg)] at e
    have i1 := int_test (loc_cont hf) φ
    have i2 := int_test (loc_cont hg) φ
    have e2 : ∀ x, ψ x • (f x - g x) = f x * φ x - g x * φ x := fun x => by
      show ψ x * (f x - g x) = f x * ψ x - g x * ψ x
      ring
    simp only [e2]
    rw [integral_sub i1 i2, e, sub_self]
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ B.isOpen hf hg
  exact (ae_restrict_iff' B.isOpen.measurableSet).2 (hae.mono fun x hx hxB => sub_eq_zero.1 (hx hxB))

/-- The pairs `(y, y + u)`, `u` continuous on `A`, are a Borel set. -/
theorem meas_shifts [LocallyCompactSpace A] (hA : MeasurableSet A) (hBA : points B ⊆ A) (hAB : A ⊆ closure (points B)) :
    MeasurableSet (range fun p : Fld B × C(A, ℝ) => (p.1, p.1 + regular B (fromC p.2))) := by
  have : PolishSpace C(A, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have hm : Measurable fun p : Fld B × C(A, ℝ) => (p.1, p.1 + regular B (fromC p.2)) :=
    measurable_fst.prodMk (meas_add measurable_fst ((meas_reg_fromC hA hBA).comp measurable_snd))
  rw [← image_univ]
  refine MeasurableSet.univ.image_of_measurable_injOn hm fun p _ q _ hpq => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
  simp only at h1 h2
  rw [h1] at h2
  have h3 := reg_inj ((fromC_cont p.2).mono hBA) ((fromC_cont q.2).mono hBA) (add_left_cancel h2)
  refine Prod.ext h1 (ContinuousMap.ext fun a => ?_)
  have h4 : EqOn (fromC p.2) (fromC q.2) A :=
    h3.of_subset_closure (fromC_cont _) (fromC_cont _) hBA hAB
  have h5 := h4 a.2
  simpa [fromC] using h5

theorem dom_event [LocallyCompactSpace A] (hA : MeasurableSet A) (hBA : points B ⊆ A) (hAB : A ⊆ closure (points B))
    {E : Fld D → Fld B} (hE : Measurable E) {Good : Fld B → Prop}
    (hadd : ∀ (h : Fld B) (u : ℂ → ℝ), ContinuousOn u A → Good h → Good (h + regular B u))
    (hZ : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld D), GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, Good (E (Z ω)))
    {μ : Measure (Fld B)} (H : Dom D B E A μ) : ∀ᵐ h ∂μ, Good h := by
  obtain ⟨Ω, _, P, Z, u, hG, hu, hF, hac⟩ := H
  refine hac.ae_le ?_
  obtain ⟨hP, hz⟩ := gff_iff_zb.1 hG
  have hZm := hz.measurable
  have hp : AEMeasurable (fun ω => (Z ω, E (Z ω) + regular B (u ω))) P := hZm.aemeasurable.prodMk hF
  set PP := P.map fun ω => (Z ω, E (Z ω) + regular B (u ω)) with hPP
  have : IsProbabilityMeasure PP := ⟨by rw [Measure.map_apply_of_aemeasurable hp MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have e1 : PP.map Prod.fst = P.map Z := by
    rw [hPP, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hp]; rfl
  have e2 : PP.map Prod.snd = P.map fun ω => E (Z ω) + regular B (u ω) := by
    rw [hPP, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hp]; rfl
  have h1 : ∀ᵐ p ∂PP, Good (E p.1) := by
    have hG' : GFF (P.map Z) (id : Fld D → Fld D) fun _ => 0 :=
      gff_iff_zb.2 ⟨⟨by rw [Measure.map_apply hZm MeasurableSet.univ, preimage_univ, measure_univ]⟩, S03F2.zb_of_map_eq hz measurable_id Measure.map_id⟩
    have h2 := hZ _ _ _ _ hG'
    rw [← e1] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  have h2 : ∀ᵐ p ∂PP, (E p.1, p.2) ∈ range fun p : Fld B × C(A, ℝ) => (p.1, p.1 + regular B (fromC p.2)) := by
    refine (ae_map_iff hp (((hE.comp measurable_fst).prodMk measurable_snd) (meas_shifts hA hBA hAB))).2 (ae_of_all _ fun ω => ?_)
    refine ⟨(E (Z ω), toC (u ω) (hu ω)), Prod.ext rfl ?_⟩
    show E (Z ω) + regular B (fromC (toC (u ω) (hu ω))) = E (Z ω) + regular B (u ω)
    rw [reg_congr ((fromC_toC (hu ω)).mono hBA)]
  have h3 : ∀ᵐ p ∂PP, Good p.2 := by
    filter_upwards [h1, h2] with p hp1 ⟨q, hq⟩
    obtain ⟨q1, q2⟩ := Prod.ext_iff.1 hq
    simp only at q1 q2
    rw [← q2, q1]
    exact hadd _ _ (fromC_cont _) hp1
  have h4 := S03F2.ae_law measurable_snd h3
  rwa [e2] at h4

/-! ## The two cells -/

theorem _root_.MoT.S03A1B.AreaEvent.good {γ : ℝ} {U : Window} {h : Fld U} (H : AreaEvent γ h) : AreaGood γ h := by
  refine ⟨H.lim, H.bands, fun K hK hKU => ?_, H.dyadic⟩
  filter_upwards [fit hK hKU] with k hk
  filter_upwards [H.circle k] with z hz hzK
  exact hz ((Metric.closedBall_subset_closedBall (by linarith [rad_pos k] : rad k ≤ 2 * rad k)).trans (hk z hzK))

theorem dom_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {z : ℂ} {r : ℝ} {μ : Measure (Fld (ballW z r))} (H : DomGFF (ballW z r) μ) :
    ∀ᵐ h ∂μ, AreaGood γ h := by
  have : LocallyCompactSpace (points (ballW z r)) := (ballW z r).isOpen.locallyCompactSpace
  refine dom_event (A := points (ballW z r)) (E := id) (Good := fun h => AreaGood γ h) (ballW z r).isOpen.measurableSet subset_rfl subset_closure measurable_id
    (fun h u hu hh => (area_weyl hh hu).1) (fun Ω _ P Z hZ => ?_) (domGFF_iff.1 H)
  exact ((fields_area hγ).1 z r Z (gff_iff_zb.1 hZ).2).mono fun ω hω => hω.good

theorem flat_half (x r : ℝ) : FlatEdge (halfBallW x r) (Ioo (x - r) (x + r)) := by
  refine ⟨isOpen_Ioo, fun t ht => ?_⟩
  have h0 : |t - x| < r := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨r - |t - x|, by linarith, ?_⟩
  have hs : Metric.ball (t : ℂ) (r - |t - x|) ⊆ Metric.ball (x : ℂ) r := Metric.ball_subset_ball' (by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith)
  ext w
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs h.1, h.2⟩, h.1⟩⟩

/-- The half-disk with its diameter. -/
def halfA (x r : ℝ) : Set ℂ := Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im}

theorem halfA_closure (x r : ℝ) : halfA x r ⊆ closure (points (halfBallW x r)) := by
  intro z hz
  have hc : Continuous fun t : ℝ => z + t * Complex.I := by fun_prop
  have h1 : Tendsto (fun t : ℝ => z + t * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1 (Metric.isOpen_ball.mem_nhds hz.1), self_mem_nhdsWithin] with t ht ht0
  refine ⟨ht, ?_⟩
  show 0 < (z + t * Complex.I).im
  have h2 : 0 ≤ z.im := hz.2
  have h3 : 0 < t := ht0
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
  linarith

theorem dom_edge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {x r : ℝ} {μ : Measure (Fld (halfBallW x r))} (H : DomMixed x r μ) :
    ∀ᵐ h ∂μ, EdgeEvent γ (Ioo (x - r) (x + r)) h := by
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have : LocallyCompactSpace (halfA x r) := (Metric.isOpen_ball.isLocallyClosed.inter hcl.isLocallyClosed).locallyCompactSpace
  have hB : points (halfBallW x r) ⊆ halfA x r := fun z hz => ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩
  have hle : halfBallW x r ≤ ballW x r := fun z hz => hz.1
  have hs : MapsTo star (points (ballW x r)) (points (ballW x r)) := fun z hz => by
    have h1 : ‖z - x‖ < r := mem_ball_iff_norm.1 hz
    refine mem_ball_iff_norm.2 ?_
    rwa [← norm_star, star_sub, star_star, show star (x : ℂ) = x from Complex.conj_ofReal x]
  have hE := S03F1.measurable_evenFld hs hle
  have hA : points (halfBallW x r) ∪ onLine (Ioo (x - r) (x + r)) ⊆ halfA x r := by
    refine union_subset hB ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨mem_ball_iff_norm.2 ?_, by simp⟩
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine dom_event (A := halfA x r) (Good := fun h => EdgeEvent γ (Ioo (x - r) (x + r)) h) (Metric.isOpen_ball.measurableSet.inter hcl.measurableSet) hB (halfA_closure x r) hE
    (fun h u hu hh => (edge_weyl (flat_half x r) hh (hu.mono hA)).1) (fun Ω _ P Z hZ => ?_) (domMixed_iff.1 H)
  have hz := (gff_iff_zb.1 hZ).2
  exact ((fields_edge hγ).2.1 x r (fun ω => S03F1.evenFld (halfBallW x r) (Z ω))
    ⟨hE.comp hz.measurable, Ω, _, P, Z, hz, rfl⟩).1

end MoT.S03A2
