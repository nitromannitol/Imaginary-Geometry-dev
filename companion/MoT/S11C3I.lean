import IGBlueprint.Lib.N19_4FinRim
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N64_7FinBdy
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N80_4FinChn
import MoT.S11P
import MoT.S11C1D
import MoT.S11C3C

/-!
# 11.C3, part I: what converges at the random height

The pair of the zooms at the two roots (11.P2, averaged over the height), the zoom of `J` with the chord (11.T), and the event that the tip of the
slit is near the root in the zoom, whose probability tends to `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical NNReal ENNReal

namespace MoT.S11C3

open Anc Sk11

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

/-! ## Readings through a map -/

section Read

variable {Z E F : Type} [MeasurableSpace Z] [MeasurableSpace E] [MeasurableSpace F] [StandardBorelSpace E] [StandardBorelSpace F]
  {Q : ℝ → Measure Z} {Y : Z → E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → F}
  (hf : Measurable f) (hQ : ∀ᶠ N in atTop, IsProbabilityMeasure (Q N)) (hY : ∀ N, AEMeasurable Y (Q N))
  (h : Tendsto (fun N => tvDist ((Q N).map fun q => f (Y q)) (μ.map f)) atTop (𝓝 0))
include hf hQ hY h

theorem read_real {v : E → ℝ} (hv : Measurable v) (h1 : ∀ p, |v p| ≤ 1) (hl : ∀ x x', f x = f x' → v x = v x') :
    Tendsto (fun N => ∫ q, v (Y q) ∂Q N) atTop (𝓝 (∫ p, v p ∂μ)) := by
  obtain ⟨K, hK, e⟩ : ∃ K : F → ℝ, Measurable K ∧ v = K ∘ f := Measurable.exists_eq_measurable_comp fun S hS =>
    S11ZA.saturated hf (hv hS) fun x x' hx h1 => by rw [mem_preimage, ← hl x x' hx]; exact h1
  let K' : F → ℝ := fun x => max (-1) (min 1 (K x))
  have hK' : Measurable K' := measurable_const.max (measurable_const.min hK)
  have hb : ∀ x, |K' x| ≤ 1 := fun x => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have e' : ∀ p, v p = K' (f p) := fun p => by
    have h2 : v p = K (f p) := congrFun e p
    have h3 := abs_le.1 (h1 p)
    show v p = max (-1) (min 1 (K (f p)))
    rw [← h2, min_eq_right h3.2, max_eq_right h3.1]
  have hμ : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have h4 : Tendsto (fun N => 2 * (tvDist ((Q N).map fun q => f (Y q)) (μ.map f)).toReal) atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul 2
    simpa using this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h4)
  filter_upwards [hQ] with N hN
  have hYn : AEMeasurable (fun q => f (Y q)) (Q N) := hf.comp_aemeasurable (hY N)
  have : IsProbabilityMeasure ((Q N).map fun q => f (Y q)) := (Measure.isProbabilityMeasure_map_iff hYn).2 inferInstance
  have h5 := abs_integral_sub_le (μ := (Q N).map fun q => f (Y q)) (ν := μ.map f) hK' hb
  rw [integral_map hYn hK'.aestronglyMeasurable, integral_map hf.aemeasurable hK'.aestronglyMeasurable] at h5
  rw [Real.dist_eq]
  simpa only [e'] using h5

theorem read_tendsto {v : E → ℂ} (hv : Measurable v) (h1 : ∀ p, ‖v p‖ ≤ 1) (hl : ∀ x x', f x = f x' → v x = v x') :
    Tendsto (fun N => ∫ q, v (Y q) ∂Q N) atTop (𝓝 (∫ p, v p ∂μ)) := by
  have a1 := read_real hf hQ hY h (Complex.measurable_re.comp hv) (fun p => (Complex.abs_re_le_norm _).trans (h1 p))
    fun x x' hx => congrArg Complex.re (hl x x' hx)
  have a2 := read_real hf hQ hY h (Complex.measurable_im.comp hv) (fun p => (Complex.abs_im_le_norm _).trans (h1 p))
    fun x x' hx => congrArg Complex.im (hl x x' hx)
  have e : ∀ {X : Type} [MeasurableSpace X] {κ : Measure X} {f : X → ℂ}, Integrable f κ →
      ((∫ x, (f x).re ∂κ : ℝ) : ℂ) + ((∫ x, (f x).im ∂κ : ℝ) : ℂ) * Complex.I = ∫ x, f x ∂κ := fun hf => integral_re_add_im hf
  have a3 := ((Complex.continuous_ofReal.tendsto _).comp a1).add (((Complex.continuous_ofReal.tendsto _).comp a2).mul_const Complex.I)
  simp only [Function.comp] at a3
  rw [e (Integrable.of_bound hv.aestronglyMeasurable 1 (ae_of_all _ h1))] at a3
  refine a3.congr' ?_
  filter_upwards [hQ] with N hN
  exact e (Integrable.of_bound (hv.comp_aemeasurable (hY N)).aestronglyMeasurable 1 (ae_of_all _ fun q => h1 _))

theorem read_set {A : Set E} (hA : MeasurableSet A) (hl : ∀ x x', f x = f x' → x ∈ A → x' ∈ A) :
    Tendsto (fun N => Q N (Y ⁻¹' A)) atTop (𝓝 (μ A)) := by
  have h2 := read_real hf hQ hY h (v := A.indicator 1) (measurable_one.indicator hA)
    (fun p => by by_cases hp : p ∈ A <;> simp [hp]) fun x x' hx => by
      by_cases hp : x ∈ A
      · rw [indicator_of_mem hp, indicator_of_mem (hl x x' hx hp)]; rfl
      · rw [indicator_of_notMem hp, indicator_of_notMem fun h' => hp (hl x' x hx.symm h')]
  rw [integral_indicator_one hA] at h2
  have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h3
  refine h3.congr' ?_
  filter_upwards [hQ] with N hN
  have e : (fun q => A.indicator (1 : E → ℝ) (Y q)) = (Y ⁻¹' A).indicator 1 := by
    funext q; by_cases hp : Y q ∈ A <;> simp [hp, indicator]
  show ENNReal.ofReal (∫ q, A.indicator 1 (Y q) ∂Q N) = _
  rw [e, integral_indicator₀ ((hY N).nullMeasurableSet_preimage hA)]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end Read

/-! ## The sample -/

section Sample

variable {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} {y : Ω → ℝ}

/-- The zooms at the two roots `-1` and `y`. -/
def roots (γ w : ℝ) (σ : Test hWin) (S : Ω → Stage) (G : Ω → HField) (y : Ω → ℝ) (q : Ω × ℝ) : HField × HField :=
  (zoomL γ w σ (S q.1) (G q.1) q.2, zoomR γ w σ (y q.1) (S q.1) (G q.1) q.2)

/-- Their limit law. -/
def wedges (γ w : ℝ) : Measure (HField × HField) := (unitWedge γ w (.len .left)).prod (unitWedge γ 2 (.len .right))

instance prob_unit (γ W : ℝ) (g : Anc.Gauge) : IsProbabilityMeasure (unitWedge γ W g) := by unfold unitWedge; infer_instance

instance (γ w : ℝ) : IsProbabilityMeasure (wedges γ w) := by unfold wedges; infer_instance

theorem root_facts (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω)) : ∀ᵐ ω ∂P, 0 < y ω ∧ bdry (slitMap (S ω)) (y ω) = 0 :=
  hy.mono fun _ h => ⟨h.y_pos, S11C1.root_right h⟩

theorem aem_roots (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω)) :
    AEMeasurable (roots γ w σ S G y) (P.prod volume) := by
  have hm := (S11S1.prezip_law hγ hw hS).2.2.1
  have hym := (S11M2.law_access hγ hw hS (root_facts hy)).1
  have key : ∀ (s : Side) {r x : Ω → ℝ}, AEMeasurable r P → AEMeasurable x P →
      AEMeasurable (fun q : Ω × ℝ => zoom γ (.len s) (r q.1) q.2 (atRoot γ (x q.1) (fieldS γ w σ (S q.1) (G q.1)))) (P.prod volume) := by
    intro s r x hr hx
    have h1 : AEMeasurable (fun q : Ω × ℝ => atRoot γ (x q.1) (fieldS γ w σ (S q.1) (G q.1))) (P.prod volume) :=
      Measurable.comp_aemeasurable (g := fun q : ℝ × HField => atRoot γ q.1 q.2) (f := fun q : Ω × ℝ => (x q.1, fieldS γ w σ (S q.1) (G q.1)))
        (S11ZA.zoom_borel hγ .left).2.2 ((aem_fst hx).prodMk (aem_fst hm))
    exact Measurable.comp_aemeasurable (g := fun q : ℝ × ℝ × HField => zoom γ (.len s) q.1 q.2.1 q.2.2)
      (f := fun q : Ω × ℝ => (r q.1, q.2, atRoot γ (x q.1) (fieldS γ w σ (S q.1) (G q.1)))) (S11ZA.zoom_borel hγ s).2.1
      ((aem_fst hr).prodMk (measurable_snd.aemeasurable.prodMk h1))
  exact (key .left (r := fun _ => 1) (x := fun _ => -1) aemeasurable_const aemeasurable_const).prodMk (key .right hym hym)

/-- **11.P2 at the random height.** -/
theorem roots_tendsto (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω)) {R : ℝ}
    (hR : 0 < R) : Tendsto (fun N : ℝ => tvDist ((P.prod (heightLaw N)).map fun q => Prod.map (near R) (near R) (roots γ w σ S G y q))
      ((wedges γ w).map (Prod.map (near R) (near R)))) atTop (𝓝 0) := by
  have := hS.field.prob
  have hn := S11ZG.measurable_near (U := hWin) R
  have e : (wedges γ w).map (Prod.map (near R) (near R)) =
      ((unitWedge γ w (.len .left)).map (near R)).prod ((unitWedge γ 2 (.len .right)).map (near R)) := (Measure.map_prod_map _ _ hn hn).symm
  have : IsProbabilityMeasure ((wedges γ w).map (Prod.map (near R) (near R))) :=
    (Measure.isProbabilityMeasure_map_iff (hn.prodMap hn).aemeasurable).2 inferInstance
  refine avg_tendsto' (F := fun q => Prod.map (near R) (near R) (roots γ w σ S G y q))
    ((hn.prodMap hn).comp_aemeasurable (aem_roots hγ hw hS hy)) ?_
  rw [e]
  exact S11P.pair_zoom hγ hw hS (root_facts hy) R hR

theorem prob_Q (hS : SlitSample γ w P S G σ) : ∀ᶠ N in atTop, IsProbabilityMeasure (P.prod (heightLaw N)) := by
  have := hS.field.prob
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := heightLaw_prob hN
  infer_instance

/-! ## The tip -/

/-- The tip of the slit. -/
def tipOf (S : Ω → Stage) (ω : Ω) : ℂ := etaLine (S ω) (lastVisit (S ω))

theorem aem_tip (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) : AEMeasurable (tipOf S) P := by
  have h1 : AEMeasurable (fun a : Stage => S11T.trace (lastVisit a, a)) (stageLaw (γ ^ 2) (.adjacent (w - 2) 0)) :=
    S11T.measurable_trace.comp_aemeasurable ((S11T.aem_lastVisit hγ hw).prodMk aemeasurable_id)
  rw [← hS.chord.2] at h1
  refine (h1.comp_aemeasurable hS.chord.1).congr ?_
  filter_upwards [S11T.ae_simple hγ hw hS] with ω h
  show S11T.trace (lastVisit (S ω), S ω) = etaLine (S ω) (lastVisit (S ω))
  simp [S11T.trace, h.1, etaLine]

/-- **The tip is far away in the zoom.** -/
theorem tip_late (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun N : ℝ => (P.prod (heightLaw N)) {q | ‖tipOf S q.1‖ ≤ R * scaleJ γ w σ (S q.1) (G q.1) q.2}) atTop (𝓝 0) := by
  have := hS.field.prob
  have hpos : ∀ᵐ ω ∂P, 0 < ‖tipOf S ω‖ := by
    filter_upwards [ae_geom hγ hw hS] with ω ⟨y, h⟩
    refine norm_pos_iff.2 fun h0 => ?_
    have h1 : 0 < (etaLine (S ω) (lastVisit (S ω))).im := h.chord.2.2.2.1 _ (NNReal.coe_pos.2 h.pos)
    have h2 : etaLine (S ω) (lastVisit (S ω)) = 0 := h0
    rw [h2] at h1; simp at h1
  have hm := (aem_tip hγ hw hS).norm
  -- the tip is not near the root
  have h1 : Tendsto (fun n : ℕ => P {ω | ‖tipOf S ω‖ ≤ 1 / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ => {ω | ‖tipOf S ω‖ ≤ 1 / ((n : ℝ) + 1)})
      (fun n => nullMeasurableSet_le hm aemeasurable_const) (fun m n hmn ω (h : ‖tipOf S ω‖ ≤ 1 / ((n : ℝ) + 1)) => (h.trans (Nat.one_div_le_one_div hmn) : ‖tipOf S ω‖ ≤ 1 / ((m : ℝ) + 1)))
      ⟨0, measure_ne_top _ _⟩
    refine h2.trans_eq ?_
    congr 1
    refine measure_eq_zero_iff_ae_notMem.2 (hpos.mono fun ω h0 hω => ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
    exact absurd (mem_iInter.1 hω n) (not_le.2 hn)
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  have he2 : 0 < e / 2 := ENNReal.div_pos he.ne' (by simp)
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h1 _ he2).exists
  have hδ : 0 < 1 / ((n : ℝ) + 1) / R := by positivity
  filter_upwards [ENNReal.tendsto_nhds_zero.1 ((S11T.terminal_zoom hγ hw hS).2.1 _ hδ) _ he2, eventually_gt_atTop 0] with N hN hN0
  have := heightLaw_prob hN0
  have hsub : {q : Ω × ℝ | ‖tipOf S q.1‖ ≤ R * scaleJ γ w σ (S q.1) (G q.1) q.2} ⊆
      {ω | ‖tipOf S ω‖ ≤ 1 / ((n : ℝ) + 1)} ×ˢ univ ∪ {q | 1 / ((n : ℝ) + 1) / R ≤ scaleJ γ w σ (S q.1) (G q.1) q.2} := fun q hq => by
    rcases le_or_gt (‖tipOf S q.1‖) (1 / ((n : ℝ) + 1)) with h2 | h2
    · exact Or.inl ⟨h2, trivial⟩
    · refine Or.inr ?_
      show _ / R ≤ _
      rw [div_le_iff₀ hR, mul_comm _ R]
      exact h2.le.trans hq
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, measure_univ, mul_one]
  exact (add_le_add hn hN).trans_eq (ENNReal.add_halves e)

end Sample

end MoT.S11C3
