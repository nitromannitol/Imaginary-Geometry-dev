import IGBlueprint.Lib.N78_2WordCore
import IGBlueprint.Lib.N78_2WordTurn
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N17_1FinScale
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N1_1DilStage
import IGBlueprint.Lib.N9_4Mirror
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N14_1Cum

/-! # Two charts of one chamber and the two terminal words

The two charts differ by a Möbius map of the half plane fixing the origin. After a dilation,
and a mirror when the map turns the other way, their words are `Turned`. -/

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.QAbs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.N6_3Nest

/-- Direction of the outer edge seen from the chamber, at the boundary point `x`. -/
noncomputable def τ (x : ℝ) : ℝ := if 0 < x then π / 2 else -(3 * π / 2)

theorem pt_value {q : Sph} (h : q ≠ pole) : pt (value q) = q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_inj {a b : ℂ} (h : pt a = pt b) : a = b := OnePoint.coe_injective h

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem pt_mem {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have h : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
  have hz' : z ∈ closure QuantumZipper.H := by rw [h]; exact hz
  exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem _ hz')

theorem realPt_mem (x : ℝ) : realPt x ∈ closure half := pt_mem (by simp)

theorem pole_mem : pole ∈ closure half := by
  have h : Tendsto (fun x : ℝ => realPt x) atTop (𝓝 pole) := by
    have h1 : Tendsto (Complex.ofReal) atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact]
      exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left
        atTop_le_cocompact
    exact OnePoint.tendsto_coe_infty.comp h1
  exact isClosed_closure.mem_of_tendsto h (Eventually.of_forall realPt_mem)

theorem tendsto_realPt_atTop : Tendsto (fun x : ℝ => realPt x) atTop (𝓝[closure half] pole) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall realPt_mem⟩
  have h1 : Tendsto (Complex.ofReal) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact]
    exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left atTop_le_cocompact
  exact OnePoint.tendsto_coe_infty.comp h1

/-! ## The maps of the sphere used to normalise -/

theorem dil_inv {a : ℝ} (ha : a ≠ 0) (q : Sph) : dilation a (dilation a⁻¹ q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 ha)]

theorem dil_inj {a : ℝ} (ha : a ≠ 0) : Function.Injective (dilation a) := by
  refine Function.LeftInverse.injective (g := dilation a⁻¹) fun q => ?_
  have h := dil_inv (inv_ne_zero ha) q
  rwa [inv_inv] at h

theorem dil_mapsTo {a : ℝ} (ha : 0 < a) : MapsTo (dilation a) (closure half) (closure half) := by
  refine MapsTo.closure ?_ (N1_1.continuous_dilation' ha.ne')
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(a : ℂ) * z, ?_, rfl⟩
  show 0 < ((a : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos ha hz

theorem dil_realPt (a x : ℝ) : dilation a (realPt x) = realPt (a * x) := by
  show pt ((a : ℂ) * (x : ℂ)) = pt ((a * x : ℝ) : ℂ)
  rw [Complex.ofReal_mul]

theorem mirror_realPt (x : ℝ) : mirror (realPt x) = realPt (-x) := by
  show pt (-(star (x : ℂ))) = pt ((-x : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg]

theorem mirror_inj : Function.Injective mirror :=
  Function.LeftInverse.injective (g := mirror) N1_1.mirror_mirror

/-! ## Stopped laws -/

theorem curve_map_eqOn {c : Curve} {f g : SphereMap} (h : EqOn f g c.trace) : c.map f = c.map g :=
  N17_2Chart.ofFun_congr fun u => h (mem_image_of_mem _ u.2)

theorem ae_map_curve {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {χ : SphereMap}
    (hχ : ContinuousOn χ (closure half)) :
    AEMeasurable (fun c : Curve => c.map χ) (chordal k w) :=
  N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hχ
    (N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ hw)

theorem prob_chordal {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    IsProbabilityMeasure (chordal k w) := by
  obtain ⟨hm, hl⟩ := N9_4Fin.field_chord (w := w) hk.1 hw.1
  have := N15_8Fin.isProb_field k w
  rw [← hl]
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- A chart precomposed with a symmetry, and the word of the transported chord. -/
theorem inChart_comp {k : ℝ} (hk : flowing k) {w u : Word} (hw : w.ready) (hu : u.ready)
    {ψ σ σ' : SphereMap} (hψ : ContinuousOn ψ (closure half)) (hσ : Continuous σ)
    (hσ' : Continuous σ') (hm : MapsTo σ (closure half) (closure half))
    (hm' : MapsTo σ' (closure half) (closure half)) (hinv : ∀ q, σ (σ' q) = q)
    (hlaw : chordal k u = (chordal k w).map fun c => c.map σ') :
    inChart (ψ ∘ σ) (chordal k u) = inChart ψ (chordal k w) := by
  have h1 := ae_map_curve hk hw hσ'.continuousOn
  have h2 := ae_map_curve hk hu (hψ.comp hσ.continuousOn hm)
  unfold inChart
  rw [hlaw] at h2 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h2 h1]
  refine Measure.map_congr ?_
  filter_upwards [N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ hw] with c hc
  show (c.map σ').map (ψ ∘ σ) = c.map ψ
  have hc' : σ' '' c.trace ⊆ closure half := by
    rintro _ ⟨q, hq, rfl⟩
    exact hm' (hc hq)
  rw [N60_4Fin.map_comp hσ'.continuousOn ((hψ.comp hσ.continuousOn hm).mono hc')]
  refine curve_map_eqOn fun q _ => ?_
  show ψ (σ (σ' q)) = ψ q
  rw [hinv]

theorem through_pole {B : Curve} (h : pole ∉ B.trace) (E : Set Sph) :
    B.through (E ∪ {pole}) = B.through E := by
  have e : {t ∈ unitInterval | B.run t ∈ E ∪ {pole}} = {t ∈ unitInterval | B.run t ∈ E} := by
    ext t
    refine and_congr_right fun ht => ⟨fun h' => ?_, Or.inl⟩
    exact h'.resolve_right fun e => h ⟨t, ht, e⟩
  rw [Curve.through, Curve.through, Curve.firstTime, Curve.firstTime, e]

theorem stop_law {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {ψ : SphereMap}
    (hψ : ContinuousOn ψ (closure half)) (hψp : ∀ q ∈ closure half, ψ q ≠ pole) (E : Set Sph) :
    (inChart ψ (chordal k w)).map (fun c => c.through E)
      = (inChart ψ (chordal k w)).map (fun c => c.through (E ∪ {pole})) := by
  refine Measure.map_congr ?_
  have h : ∀ᵐ B ∂inChart ψ (chordal k w), pole ∉ B.trace := by
    unfold inChart
    refine (ae_map_iff (ae_map_curve hk hw hψ)
      (N15_3.measurableSet_mem_trace' pole).compl).2 ?_
    filter_upwards [N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ hw] with c hc
    have hm : MapsTo c.run unitInterval (closure half) := fun t ht => hc (mem_image_of_mem _ ht)
    show pole ∉ (Curve.ofFun (ψ ∘ c.run)).trace
    rw [N30_2Trace.trace_ofFun (hψ.comp (run_cont c) hm)]
    rintro ⟨t, ht, e⟩
    exact hψp _ (hm ht) e
  filter_upwards [h] with B hB
  exact (through_pole hB E).symm

/-- A chart whose origin lies in the closed target gives the constant stopped curve. -/
theorem stop_const {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {χ : SphereMap}
    (hχ : ContinuousOn χ (closure half)) (hχp : ∀ q ∈ closure half, χ q ≠ pole)
    {A : Set Sph} (hA : IsClosed A) (h0 : χ (pt 0) ∈ A) :
    (inChart χ (chordal k w)).map (fun c => c.through A)
      = Measure.dirac (Curve.ofFun fun _ => χ (pt 0)) := by
  have hm := ae_map_curve hk hw hχ
  have hT : Measurable fun c : Curve => c.through A := N37_3.measurable_through hA
  have := prob_chordal hk hw
  unfold inChart
  rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hm]
  have he : (fun c : Curve => c.through A) ∘ (fun c : Curve => c.map χ)
      =ᵐ[chordal k w] fun _ => Curve.ofFun fun _ => χ (pt 0) := by
    filter_upwards [N15_1.ae_start_ready hk.1 hw,
      N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ hw] with c hs hc
    have hmt : MapsTo c.run unitInterval (closure half) := fun t ht => hc (mem_image_of_mem _ ht)
    have hF : ContinuousOn (χ ∘ c.run) unitInterval := hχ.comp (run_cont c) hmt
    have hrun : c.run 0 = pt 0 := hs
    obtain ⟨t, htI, htb, -, hte⟩ := N11_1FinFin.through_spec (A := A) hF hA
    have ht0 : t = 0 := le_antisymm (not_lt.1 fun h => htb 0 ⟨le_rfl, zero_le_one⟩ h
      (show χ (c.run 0) ∈ A by rw [hrun]; exact h0)) htI.1
    show (Curve.ofFun (χ ∘ c.run)).through A = _
    rw [hte, ht0]
    refine N17_2Chart.ofFun_congr fun u => ?_
    show χ (c.run (0 * u)) = χ (pt 0)
    rw [zero_mul, hrun]
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

/-! ## The Möbius map between two charts -/

theorem mob_im (α β : ℝ) (ζ : ℂ) :
    ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1)).im = α * ζ.im / Complex.normSq ((β : ℂ) * ζ + 1) := by
  rw [Complex.div_im]
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

theorem chart_mobius {ψ ψ' : SphereMap} {V : Set ℂ} {x y y' : Sph}
    (h : StripChart ψ (pt '' V) x y) (h' : StripChart ψ' (pt '' V) x y')
    (hp : pole ∉ closure (pt '' V)) :
    ∃ α β : ℝ, 0 < α ∧
      (∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 →
        ψ' (pt ζ) = ψ (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1)))) ∧
      (β ≠ 0 → ψ' pole = ψ (realPt (α / β))) := by
  have h0 := h
  obtain ⟨⟨⟨⟨-, -, hfb, -, -⟩, hfc⟩, hf0, hfp⟩, hinj⟩ := h
  obtain ⟨⟨⟨⟨-, -, hgb', -, hgd'⟩, hgc⟩, hg0, -⟩, hinj'⟩ := h'
  have hne : ∀ χ : SphereMap, BijOn χ half (pt '' V) → ContinuousOn χ (closure half) →
      ∀ q ∈ closure half, χ q ≠ pole := fun χ hb hc q hq e =>
    hp (e ▸ hb.mapsTo.closure_of_continuousOn hc hq)
  have hne' := hne ψ' hgb' hgc
  have hm : ∀ z ∈ QuantumZipper.H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  set g : ℂ → ℂ := localCoord ψ' with hg
  have hval : ∀ z : ℂ, 0 ≤ z.im → ψ' (pt z) = pt (g z) := fun z hz =>
    (pt_value (hne' _ (pt_mem hz))).symm
  have hgd : DifferentiableOn ℂ g QuantumZipper.H := fun z hz =>
    (hgd' z (hm z hz) (hne' _ (subset_closure (hm z hz)))).differentiableWithinAt
  have hgb : BijOn g QuantumZipper.H V := by
    refine ⟨fun z hz => ?_, fun a ha b hb e => ?_, fun v hv => ?_⟩
    · obtain ⟨v, hv, e⟩ := hgb'.mapsTo (hm z hz)
      rw [hval z (le_of_lt hz)] at e
      exact pt_inj e ▸ hv
    · refine pt_inj (hinj' (subset_closure (hm a ha)) (subset_closure (hm b hb)) ?_)
      rw [hval a (le_of_lt ha), hval b (le_of_lt hb), e]
    · obtain ⟨q, ⟨z, hz, rfl⟩, e⟩ := hgb'.surjOn (mem_image_of_mem pt hv)
      rw [hval z (le_of_lt hz)] at e
      exact ⟨z, hz, pt_inj e⟩
  obtain ⟨a, b, c, d, hdet, hM⟩ := N17_1Fin.exists_mobius h0 hgd hgb
  have hH : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
  have hwithin : ∀ (χ : SphereMap), ContinuousOn χ (closure half) → ∀ ζ : ℂ, 0 ≤ ζ.im →
      Tendsto (fun z => χ (pt z)) (𝓝[QuantumZipper.H] ζ) (𝓝 (χ (pt ζ))) := fun χ hc ζ hζ =>
    ((hc (pt ζ) (pt_mem hζ)).comp continuous_pt.continuousWithinAt
      fun z hz => subset_closure (hm z hz))
  have hg0t : Tendsto g (𝓝[QuantumZipper.H] ((0 : ℝ) : ℂ)) (𝓝 (g 0)) := by
    rw [Complex.ofReal_zero]
    refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 ?_
    have h1 := hwithin ψ' hgc 0 (by simp)
    rw [hval 0 (by simp)] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hval z (le_of_lt hz)
  have hx : pt (g 0) = x := (hval 0 (by simp)).symm.trans hg0
  have hd : d ≠ 0 := by
    intro hd
    subst hd
    rw [Complex.ofReal_zero] at hg0t
    have e := N17_1Fin.mobius_pole hfc hdet hM hg0t
    rw [hx, ← hf0] at e
    exact OnePoint.coe_ne_infty 0 (hinj (pt_mem (by simp)) pole_mem e)
  have hb : b = 0 := by
    have e := N17_1Fin.mobius_value hfc hdet hM (t := 0) (by simpa using hd) hg0t
    rw [hx, ← hf0] at e
    have e' := pt_inj (hinj (pt_mem (by simp)) (realPt_mem _) e)
    have e'' : (a * 0 + b) / (c * 0 + d) = 0 := by exact_mod_cast e'.symm
    rw [mul_zero, mul_zero, zero_add, zero_add, div_eq_zero_iff] at e''
    exact e''.resolve_right hd
  subst hb
  set α := a / d with hα
  set β := c / d with hβ
  have hα0 : 0 < α := by
    have h1 : 0 < a * d := by simpa using hdet
    have h2 : a / d = a * d / d ^ 2 := by field_simp
    rw [hα, h2]
    exact div_pos h1 (by positivity)
  have hmob : ∀ z : ℂ, QuantumZipper.CA.realMobius a 0 c d z
      = (α : ℂ) * z / ((β : ℂ) * z + 1) := by
    intro z
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
    have e : (β : ℂ) * z + 1 = ((c : ℂ) * z + d) / d := by
      rw [hβ, Complex.ofReal_div]; field_simp
    show ((a : ℂ) * z + ((0 : ℝ) : ℂ)) / ((c : ℂ) * z + d) = _
    rw [e, hα, Complex.ofReal_div, Complex.ofReal_zero, add_zero]
    field_simp
  have hden : ∀ z ∈ QuantumZipper.H, (β : ℂ) * z + 1 ≠ 0 := by
    intro z hz e
    by_cases hb0 : β = 0
    · rw [hb0] at e; simp at e
    have e' := congrArg Complex.im e
    simp at e'
    exact e'.elim hb0 (ne_of_gt hz)
  have hcont : ∀ ζ : ℂ, (β : ℂ) * ζ + 1 ≠ 0 →
      ContinuousAt (fun z : ℂ => (α : ℂ) * z / ((β : ℂ) * z + 1)) ζ := fun ζ hζ =>
    (continuousAt_const.mul continuousAt_id).div
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hζ
  have him : ∀ ζ : ℂ, 0 ≤ ζ.im → 0 ≤ ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1)).im := fun ζ hζ => by
    rw [mob_im]
    exact div_nonneg (mul_nonneg hα0.le hζ) (Complex.normSq_nonneg _)
  have hG : ∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 →
      ψ' (pt ζ) = ψ (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1))) := by
    intro ζ hζ hζ1
    have : (𝓝[QuantumZipper.H] ζ).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [hH]; exact hζ)
    have h1 := hwithin ψ' hgc ζ hζ
    have h2 : Tendsto (fun z : ℂ => ψ (pt ((α : ℂ) * z / ((β : ℂ) * z + 1))))
        (𝓝[QuantumZipper.H] ζ) (𝓝 (ψ (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1))))) := by
      refine (hfc _ (pt_mem (him ζ hζ))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (continuous_pt.continuousAt.comp (hcont ζ hζ1)).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact pt_mem (him z (le_of_lt hz))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hval z (le_of_lt hz), hM z hz, hmob]
  refine ⟨α, β, hα0, hG, fun hb0 => ?_⟩
  have h1 : Tendsto (fun t : ℝ => ψ' (realPt t)) atTop (𝓝 (ψ' pole)) :=
    (hgc pole pole_mem).tendsto.comp tendsto_realPt_atTop
  have hmt : Tendsto (fun t : ℝ => α * t / (β * t + 1)) atTop (𝓝 (α / β)) := by
    have h3 : Tendsto (fun t : ℝ => α / (β + t⁻¹)) atTop (𝓝 (α / (β + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_inv_atTop_zero) (by simpa using hb0)
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have e : β + t⁻¹ = (β * t + 1) / t := by field_simp
    rw [e, div_div_eq_mul_div]
  have h2 : Tendsto (fun t : ℝ => ψ (realPt (α * t / (β * t + 1)))) atTop
      (𝓝 (ψ (realPt (α / β)))) := by
    refine (hfc _ (realPt_mem _)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall fun t => realPt_mem _⟩)
    exact ((continuous_pt.comp Complex.continuous_ofReal).tendsto _).comp hmt
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  have hne0 : ∀ᶠ t : ℝ in atTop, β * t + 1 ≠ 0 := by
    have h4 : ∀ᶠ t : ℝ in atTop, t ≠ -1 / β := eventually_ne_atTop _
    filter_upwards [h4] with t ht e
    exact ht (by field_simp; linarith)
  filter_upwards [hne0] with t ht
  have e := hG (t : ℂ) (by simp) (by exact_mod_cast ht)
  have e' : (α : ℂ) * t / ((β : ℂ) * t + 1) = ((α * t / (β * t + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [e'] at e
  exact e.symm

/-! ## Words under a dilation and under the mirror -/

theorem heights_wdil {c : ℝ} (hc : 0 < c) (w : Word) (k y : ℝ) :
    (N61_1.wdil c w).heights k y = w.heights k (y / c) := by
  have e1 : y / c < 0 ↔ y < 0 := by rw [div_lt_iff₀ hc, zero_mul]
  have e2 : (w.left.map fun p => if y < c * p.1 then p.2 else 0)
      = w.left.map fun p => if y / c < p.1 then p.2 else 0 :=
    List.map_congr_left fun p _ => by simp only [div_lt_iff₀' hc]
  have e3 : (w.right.map fun p => if c * p.1 ≤ y then p.2 else 0)
      = w.right.map fun p => if p.1 ≤ y / c then p.2 else 0 :=
    List.map_congr_left fun p _ => by simp only [le_div_iff₀' hc]
  rw [N7_1H.heights_eq, N7_1H.heights_eq, ← e2, ← e3]
  simp only [N61_1.wdil, List.map_map, e1]
  rfl

theorem cum_wdil_div {c : ℝ} (hc : 0 < c) (w : Word) (s : Side) (r : ℝ) :
    (N61_1.wdil c w).cum s r = w.cum s (r / c) := by
  rw [N61_1.cum_wdil, N61_1.cum_eq]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp only [abs_mul, abs_of_pos hc, le_div_iff₀' hc]

theorem swap_swap (w : Word) : w.swap.swap = w := by
  cases w
  simp [Word.swap, List.map_map, Function.comp_def]

theorem cum_swap (w : Word) (s : Side) (r : ℝ) : w.swap.cum s r = w.cum s.opp r := by
  cases s
  · have h := N15_3.cum_swap_right w.swap r
    rw [swap_swap] at h
    exact h.symm
  · exact N15_3.cum_swap_right w r

theorem ready_wdil {c : ℝ} (hc : 0 < c) {w : Word} (hw : w.ready) : (N61_1.wdil c w).ready :=
  ready_of_cum (N61_1.ordered_wdil hc hw.1) fun s => by
    rw [N61_1.cum_wdil_zero hc]; exact QTurn.cum_zero_of_ready hw s

theorem ready_swap {w : Word} (hw : w.ready) : w.swap.ready :=
  ready_of_cum (N15_3.ordered_swap hw.1) fun s => by
    rw [cum_swap]; exact QTurn.cum_zero_of_ready hw _

theorem heights_swap (w : Word) (k : ℝ) {y : ℝ} (hy : -y ∉ w.marks) :
    w.swap.heights k y = -w.heights k (-y) := by
  have h0 : y ≠ 0 := fun h => hy ((N7_1H.mem_marks w _).2 (Or.inl (by rw [h, neg_zero])))
  have hL : ∀ p ∈ w.left, p.1 ≠ -y := fun p hp e =>
    hy ((N7_1H.mem_marks w _).2 (Or.inr (Or.inl ⟨p, hp, e⟩)))
  have hR : ∀ p ∈ w.right, p.1 ≠ -y := fun p hp e =>
    hy ((N7_1H.mem_marks w _).2 (Or.inr (Or.inr ⟨p, hp, e⟩)))
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  simp only [Word.swap, List.map_map, Function.comp_def]
  rcases lt_or_gt_of_ne h0 with h | h
  · have e : (w.right.map fun p => if y < -p.1 then p.2 else 0)
        = w.right.map fun p => if p.1 ≤ -y then p.2 else 0 :=
      List.map_congr_left fun p hp => by
        have : y < -p.1 ↔ p.1 ≤ -y :=
          ⟨fun h => by linarith, fun h' => by
            have := lt_of_le_of_ne h' (hR p hp); linarith⟩
        simp only [this]
    have h' : ¬ -y < 0 := by linarith
    simp only [if_pos h, if_neg h', e, neg_mul]
  · have e : (w.left.map fun p => if -p.1 ≤ y then p.2 else 0)
        = w.left.map fun p => if -y < p.1 then p.2 else 0 :=
      List.map_congr_left fun p hp => by
        have : -p.1 ≤ y ↔ -y < p.1 :=
          ⟨fun h' => lt_of_le_of_ne (by linarith) (hL p hp).symm, fun h' => by linarith⟩
        simp only [this]
    have h' : ¬ y < 0 := by linarith
    have h'' : -y < 0 := by linarith
    simp only [if_neg h', if_pos h'', e, neg_mul, neg_neg]

theorem chordal_swap_wdil {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {c : ℝ} (hc : 0 < c) :
    chordal k (N61_1.wdil c w).swap
      = (chordal k w).map fun A => A.map (mirror ∘ dilation c) := by
  have h1 := ae_map_curve hk hw (N1_1.continuous_dilation' hc.ne').continuousOn
  have h2 := ae_map_curve hk (ready_wdil hc hw) N9_4Mirror.continuous_mirror.continuousOn
  rw [N15_3.chordal_swap hk.1 (N61_1.ordered_wdil hc hw.1), ← N1_1.map_eq_cmap' N1_1.iso_mirror]
  rw [N61_1.chordal_wdil' hk.1 hw.1 hc] at h2 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h2 h1]
  refine Measure.map_congr (Eventually.of_forall fun A => ?_)
  exact N60_4Fin.map_comp (N1_1.continuous_dilation' hc.ne').continuousOn
    N9_4Mirror.continuous_mirror.continuousOn

/-- Words with the same heights off a countable set have the same cumulative weights. -/
theorem cum_of_heights {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered)
    {B : Set ℝ} (hB : B.Countable) (hd : ∀ x ∉ B, w.heights k x = v.heights k x)
    (s : Side) {r : ℝ} (hr : 0 ≤ r) : w.cum s r = v.cum s r := by
  have near : ∀ u : Word, ∀ᶠ y in 𝓝[>] r, u.cum s y = u.cum s r := by
    intro u
    have h : ∀ᶠ y in 𝓝[>] r, ∀ p ∈ {p | p ∈ u.atSide s}, (|p.1| ≤ y ↔ |p.1| ≤ r) := by
      refine ((u.atSide s).finite_toSet.eventually_all).2 fun p _ => ?_
      rcases le_or_gt |p.1| r with h | h
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact iff_of_true (h.trans (le_of_lt hy)) h
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h)] with y hy
        exact iff_of_false (not_le.2 hy) (not_le.2 h)
    filter_upwards [h] with y hy
    rw [N61_1.cum_eq, N61_1.cum_eq]
    exact congrArg List.sum (List.map_congr_left fun p hp => by simp only [hy p hp])
  have hsign : s.sign ≠ 0 ∧ |s.sign| = 1 := by cases s <;> simp [Side.sign]
  set C : Set ℝ := (fun y => s.sign * y) ⁻¹' (B ∪ (w.marks ∪ v.marks))
  have hC : C.Countable := (hB.union ((N7_1H.finite_marks w).union
    (N7_1H.finite_marks v)).countable).preimage (mul_right_injective₀ hsign.1)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((near w).and (near v))
  obtain ⟨y, hyC, hy⟩ := (hC.dense_compl ℝ).exists_between (show r < u from hu)
  obtain ⟨e1, e2⟩ := hsub hy
  have hy0 : 0 < y := hr.trans_lt hy.1
  have hx : s.sign * y ∉ B ∧ s.sign * y ∉ w.marks ∧ s.sign * y ∉ v.marks := by
    refine ⟨fun h => hyC (Or.inl h), fun h => hyC (Or.inr (Or.inl h)),
      fun h => hyC (Or.inr (Or.inr h))⟩
  have h := hd _ hx.1
  rw [N14_1.heights_of_unmarked_cum hw k hx.2.1, N14_1.heights_of_unmarked_cum hv k hx.2.2] at h
  have habs : |s.sign * y| = y := by rw [abs_mul, hsign.2, one_mul, abs_of_pos hy0]
  have hl : lam k ≠ 0 := (N14_1.lam_pos' hk).ne'
  rw [habs] at h
  rw [← e1, ← e2]
  cases s
  · have hneg : Side.sign .left * y < 0 := by simp [Side.sign, hy0]
    rw [if_pos hneg, if_pos hneg] at h
    exact add_left_cancel (mul_left_cancel₀ (neg_ne_zero.2 hl) h)
  · have hpos : ¬ Side.sign .right * y < 0 := by simp [Side.sign, hy0.le]
    rw [if_neg hpos, if_neg hpos] at h
    exact add_left_cancel (mul_left_cancel₀ hl h)

/-! ## The law -/

theorem koe_target {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (him : 0 ≤ z.im) :
    0 ≤ (koe 1 1 z).im ∧ koe 1 1 z + 1 ≠ 0 ∧ koe (-1) 1 z = koe 1 1 z / (koe 1 1 z + 1) := by
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h1 : (1 : ℂ) - z ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hn; exact lt_irrefl _ hn
  have h2 : (1 : ℂ) + z ≠ 0 := fun h => by
    have e : z = -1 := by linear_combination h
    rw [e, norm_neg, norm_one] at hn; exact lt_irrefl _ hn
  have k1 : koe 1 1 z = 4 * z / (1 - z) ^ 2 := by simp [koe]
  have k2 : koe (-1) 1 z = 4 * z / (1 + z) ^ 2 := by simp [koe]
  have e : koe 1 1 z + 1 = (1 + z) ^ 2 / (1 - z) ^ 2 := by
    rw [k1]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have e' : koe 1 1 z = (4 * z * (starRingEnd ℂ (1 - z)) ^ 2)
        / ((Complex.normSq (1 - z) ^ 2 : ℝ) : ℂ) := by
      have h3 : (starRingEnd ℂ) (1 - z) ≠ 0 := (map_ne_zero _).2 h1
      rw [k1, Complex.ofReal_pow, ← Complex.mul_conj, mul_pow]
      field_simp
    rw [e', Complex.div_ofReal_im]
    refine div_nonneg ?_ (sq_nonneg _)
    have h4 : (4 * z * (starRingEnd ℂ (1 - z)) ^ 2).im = 4 * z.im * (1 - Complex.normSq z) := by
      simp only [pow_two, map_sub, map_one, Complex.mul_im, Complex.mul_re, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply]
      ring
    rw [h4]
    refine mul_nonneg (mul_nonneg (by norm_num) him) (sub_nonneg.2 ?_)
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hn.le
  · rw [e]
    exact div_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h1)
  · rw [e, k1, k2]; field_simp

/-- Two normalised charts, the second at the other target. -/
theorem word_target {k : ℝ} (hk : flowing k) {u v : Word} (hu : u.ready) (hv : v.ready)
    {φ φ' : SphereMap} {E : Set Sph}
    (hφ : ContinuousOn φ (closure half)) (hφi : InjOn φ (closure half))
    (hφp : ∀ q ∈ closure half, φ q ≠ pole) (hE : IsClosed (E ∪ {pole}))
    (h0 : φ (pt 0) ∉ E) (hfar : ∀ t : ℝ, 1 ≤ t → φ (realPt t) ∈ E) (hfarp : φ pole ∈ E)
    (hφ'c : ContinuousOn φ' (closure half)) (hφ'i : InjOn φ' (closure half))
    (hφ'p : ∀ q ∈ closure half, φ' q ≠ pole)
    (hrel : ∀ ξ : ℂ, 0 ≤ ξ.im → ξ + 1 ≠ 0 → φ' (pt ξ) = φ (pt (ξ / (ξ + 1))))
    (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → u.cum s r ≤ -2 → φ (realPt (s.sign * r)) ∈ E)
    {B : Set ℝ} (hB : B.Countable)
    (hd : ∀ x ∉ B, v.heights k x
      = u.heights k (1 - (x + 1)⁻¹) + if x < -1 then 2 * π * chi k else 0) :
    (inChart φ (chordal k u)).map (fun c => c.through (E ∪ {pole}))
      = (inChart φ' (chordal k v)).map (fun c => c.through (E ∪ {pole})) := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hT, hc, hcum⟩ := QTurn.turned_of hu hv hB hd
  obtain ⟨e1, e2⟩ := hc hk.1
  rw [← e1, ← e2]
  refine QWord.law_turned hk hu₁ hv₁ hT hφ hφi hφp hE h0 hfar hfarp hφ'c hφ'i hφ'p
    (fun z hz him => ?_) fun s r hr h => hbad s r hr (hcum s r ▸ h)
  obtain ⟨a, b, c⟩ := koe_target hz him
  rw [c]
  exact hrel _ a b


/-- The hypotheses of `QWord.law_turned` after the two charts are normalised. -/
theorem word_norm {k : ℝ} (hk : flowing k) {w w' : Word} (hw : w.ready) (hw' : w'.ready)
    {ψ ψ' : SphereMap} {E : Set Sph}
    (hψ : ContinuousOn ψ (closure half)) (hψi : InjOn ψ (closure half))
    (hψp : ∀ u ∈ closure half, ψ u ≠ pole) (hE : IsClosed (E ∪ {pole}))
    (h0 : ψ (pt 0) ∉ E)
    (hfar : ∀ x t : ℝ, ψ (realPt x) ∈ E → 1 ≤ t → ψ (realPt (t * x)) ∈ E) (hpole : ψ pole ∈ E)
    (hψ'c : ContinuousOn ψ' (closure half)) (hψ'i : InjOn ψ' (closure half))
    (hψ'p : ∀ u ∈ closure half, ψ' u ≠ pole) (hpole' : ψ' pole ∈ E)
    {α β : ℝ} (hα : 0 < α)
    (hG : ∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 →
      ψ' (pt ζ) = ψ (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1))))
    (hGp : β ≠ 0 → ψ' pole = ψ (realPt (α / β)))
    (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → ψ (realPt (s.sign * r)) ∈ E)
    {B : Set ℝ} (hB : B.Countable)
    (hH : ∀ x ∉ B, β * x + 1 ≠ 0 ∧ w'.heights k x = w.heights k (α * x / (β * x + 1))
      + chi k * (τ (α * x / (β * x + 1)) - τ x)) :
    (inChart ψ (chordal k w)).map (fun c => c.through (E ∪ {pole}))
      = (inChart ψ' (chordal k w')).map (fun c => c.through (E ∪ {pole})) := by
  rcases lt_trichotomy β 0 with hβ | hβ | hβ
  · set b := -β with hb
    have hb0 : 0 < b := by rw [hb]; linarith
    have hbb : β = -b := by rw [hb, neg_neg]
    set a := α / b with ha
    have ha0 : 0 < a := div_pos hα hb0
    have hab : α / β = -a := by rw [hbb, div_neg]
    set u := (N61_1.wdil a⁻¹ w).swap with hu
    set v := (N61_1.wdil b w').swap with hv
    have hur : u.ready := ready_swap (ready_wdil (inv_pos.2 ha0) hw)
    have hvr : v.ready := ready_swap (ready_wdil hb0 hw')
    have hcm : ∀ c : ℝ, 0 < c → Continuous (dilation c) := fun c hc =>
      N1_1.continuous_dilation' hc.ne'
    have hmir := N9_4Mirror.continuous_mirror
    have hmm := N9_4Mirror.mirror_closure_half
    have hσ : ∀ c : ℝ, 0 < c → MapsTo (dilation c ∘ mirror) (closure half) (closure half) :=
      fun c hc => (dil_mapsTo hc).comp hmm
    have hσi : ∀ c : ℝ, 0 < c → InjOn (dilation c ∘ mirror) (closure half) :=
      fun c hc => ((dil_inj hc.ne').comp mirror_inj).injOn
    have key : ∀ (χ : SphereMap), ContinuousOn χ (closure half) → ∀ (z : Word), z.ready →
        ∀ c : ℝ, 0 < c → inChart (χ ∘ (dilation c ∘ mirror))
          (chordal k (N61_1.wdil c⁻¹ z).swap) = inChart χ (chordal k z) := by
      intro χ hχ z hz c hc
      refine inChart_comp (σ' := mirror ∘ dilation c⁻¹) hk hz
        (ready_swap (ready_wdil (inv_pos.2 hc) hz)) hχ ((hcm c hc).comp hmir)
        (hmir.comp (hcm _ (inv_pos.2 hc))) (hσ c hc) (hmm.comp (dil_mapsTo (inv_pos.2 hc)))
        (fun q => ?_) (chordal_swap_wdil hk hz (inv_pos.2 hc))
      show dilation c (mirror (mirror (dilation c⁻¹ q))) = q
      rw [N1_1.mirror_mirror, dil_inv hc.ne']
    have e1 := key ψ hψ w hw a ha0
    have e2 := key ψ' hψ'c w' hw' b⁻¹ (inv_pos.2 hb0)
    rw [inv_inv] at e2
    rw [← e1, ← e2]
    have hreal : ∀ x : ℝ, (ψ ∘ (dilation a ∘ mirror)) (realPt x) = ψ (realPt (α / β * x)) := by
      intro x
      show ψ (dilation a (mirror (realPt x))) = _
      rw [mirror_realPt, dil_realPt, hab, neg_mul, mul_neg]
    refine word_target (B := ((fun x => x / β) ⁻¹' B) ∪ {-1}
        ∪ (Neg.neg ⁻¹' (N61_1.wdil b w').marks)
        ∪ ((fun x : ℝ => -(1 - (x + 1)⁻¹)) ⁻¹' (N61_1.wdil a⁻¹ w).marks))
      hk hur hvr (hψ.comp ((hcm a ha0).comp hmir).continuousOn (hσ a ha0))
      (hψi.comp (hσi a ha0) (hσ a ha0)) (fun q hq => hψp _ (hσ a ha0 hq)) hE ?_ ?_ ?_
      (hψ'c.comp ((hcm _ (inv_pos.2 hb0)).comp hmir).continuousOn (hσ _ (inv_pos.2 hb0)))
      (hψ'i.comp (hσi _ (inv_pos.2 hb0)) (hσ _ (inv_pos.2 hb0)))
      (fun q hq => hψ'p _ (hσ _ (inv_pos.2 hb0) hq)) ?_ ?_ ?_ ?_
    · have h := hreal 0
      rw [mul_zero] at h
      have z : realPt 0 = pt 0 := by simp [realPt]
      rw [z] at h
      rw [h]; exact h0
    · intro t ht
      rw [hreal, mul_comm]
      exact hfar _ t (hGp hβ.ne ▸ hpole') ht
    · exact hpole
    · intro ξ hξ hξ1
      set ζ : ℂ := ((b⁻¹ : ℝ) : ℂ) * (-(star ξ)) with hζ
      have hζim : 0 ≤ ζ.im := by
        rw [hζ, Complex.im_ofReal_mul]
        refine mul_nonneg (inv_nonneg.2 hb0.le) ?_
        simpa using hξ
      have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
      have hden : (β : ℂ) * ζ + 1 = (starRingEnd ℂ) (ξ + 1) := by
        rw [hζ, hbb, Complex.ofReal_neg, Complex.ofReal_inv, map_add, map_one, Complex.star_def]
        field_simp
      have h := hG ζ hζim (by rw [hden]; exact (map_ne_zero _).2 hξ1)
      show ψ' (pt ζ) = ψ (pt ((a : ℂ) * -(star (ξ / (ξ + 1)))))
      rw [h]
      congr 2
      rw [hden, hζ, ha]
      simp only [Complex.star_def, map_div₀, map_add, map_one, Complex.ofReal_div,
        Complex.ofReal_inv]
      ring
    · intro s r hr h
      rw [hu, cum_swap, cum_wdil_div (inv_pos.2 ha0), div_inv_eq_mul] at h
      have h' := hbad s.opp (r * a) (mul_nonneg hr ha0.le) h
      rw [hreal, hab]
      have e : -a * (s.sign * r) = s.opp.sign * (r * a) := by
        cases s <;> simp [Side.sign, Side.opp] <;> ring
      rw [e]; exact h'
    · have hfin : ∀ z : Word, z.marks.Countable := fun z => (N7_1H.finite_marks z).countable
      refine (((hB.preimage ?_).union (countable_singleton _)).union
        ((hfin _).preimage neg_injective)).union ((hfin _).preimage ?_)
      · intro x y h
        exact (div_left_inj' hβ.ne).1 h
      · intro x y h
        have h' : (x + 1)⁻¹ = (y + 1)⁻¹ := by
          have := neg_injective h
          linarith
        exact add_right_cancel (inv_injective h')
    · intro x hx
      simp only [mem_union, mem_preimage, mem_singleton_iff, not_or] at hx
      obtain ⟨⟨⟨hxB, hx1⟩, hxv⟩, hxu⟩ := hx
      have hx1' : x + 1 ≠ 0 := fun h => hx1 (by linarith)
      obtain ⟨-, hh⟩ := hH _ hxB
      have hbx : -x / b = x / β := by rw [hb, neg_div_neg_eq]
      have eg : α * (x / β) / (β * (x / β) + 1) = -(1 - (x + 1)⁻¹) * a := by
        rw [mul_div_cancel₀ _ hβ.ne, ha, hbb]
        field_simp
        ring
      rw [hv, hu, heights_swap _ _ hxv, heights_swap _ _ hxu, heights_wdil hb0,
        heights_wdil (inv_pos.2 ha0), hbx, div_inv_eq_mul, ← eg, hh]
      have et : τ (α * (x / β) / (β * (x / β) + 1)) - τ (x / β)
          = if x < -1 then -(2 * π) else 0 := by
        rw [eg]
        have s1 : 0 < x / β ↔ x < 0 := by
          rw [div_pos_iff]
          constructor
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · linarith
            · exact h
          · exact fun h => Or.inr ⟨h, hβ⟩
        have s2 : 0 < -(1 - (x + 1)⁻¹) * a ↔ -1 < x ∧ x < 0 := by
          have e : 1 - (x + 1)⁻¹ = x / (x + 1) := by field_simp; ring
          rw [mul_pos_iff_of_pos_right ha0, neg_pos, e, div_neg_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · linarith
            · exact ⟨by linarith, h1⟩
          · rintro ⟨h1, h2⟩
            exact Or.inr ⟨h2, by linarith⟩
        unfold τ
        simp only [s1, s2]
        rcases lt_or_gt_of_ne hx1 with h | h
        · have h1 : x < 0 := by linarith
          have h2 : ¬ (-1 < x ∧ x < 0) := fun h' => by linarith [h'.1]
          rw [if_neg h2, if_pos h1, if_pos h]; ring
        · have h2 : (-1 < x ∧ x < 0) ↔ x < 0 := ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
          rw [if_neg (not_lt.2 h.le)]
          simp only [h2, sub_self]
      rw [et]
      split_ifs <;> ring
  · have hcm : ∀ c : ℝ, 0 < c → Continuous (dilation c) := fun c hc =>
      N1_1.continuous_dilation' hc.ne'
    set u := N61_1.wdil α⁻¹ w with hu
    have hur : u.ready := ready_wdil (inv_pos.2 hα) hw
    have hrel : EqOn ψ' (ψ ∘ dilation α) (closure half) := by
      refine EqOn.of_subset_closure (s := half) ?_ hψ'c
        (hψ.comp (hcm α hα).continuousOn (dil_mapsTo hα)) subset_closure Subset.rfl
      rintro _ ⟨z, hz, rfl⟩
      have h := hG z (le_of_lt hz) (by rw [hβ]; simp)
      rw [hβ] at h
      show ψ' (pt z) = ψ (pt ((α : ℂ) * z))
      rw [h]; simp
    have hh : ∀ x ∉ B, w'.heights k x = u.heights k x := by
      intro x hx
      obtain ⟨-, h⟩ := hH x hx
      rw [hβ, zero_mul, zero_add, div_one] at h
      have et : τ (α * x) = τ x := by
        unfold τ
        simp only [mul_pos_iff_of_pos_left hα]
      rw [h, et, sub_self, mul_zero, add_zero, hu, heights_wdil (inv_pos.2 hα), div_inv_eq_mul,
        mul_comm]
    have hch : chordal k w' = chordal k u :=
      N14_1.chordal_eq_of_cum hk.1 hw'.1 hur.1 fun s r hr =>
        cum_of_heights hk.1 hw'.1 hur.1 hB hh s hr
    have e1 : inChart (ψ ∘ dilation α) (chordal k u) = inChart ψ (chordal k w) :=
      inChart_comp (σ' := dilation α⁻¹) hk hw hur hψ (hcm α hα) (hcm _ (inv_pos.2 hα))
        (dil_mapsTo hα) (dil_mapsTo (inv_pos.2 hα)) (fun q => dil_inv hα.ne' q)
        (N61_1.chordal_wdil' hk.1 hw.1 (inv_pos.2 hα))
    have e2 : inChart ψ' (chordal k w') = inChart (ψ ∘ dilation α) (chordal k u) := by
      rw [hch]
      unfold inChart
      refine Measure.map_congr ?_
      filter_upwards [N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ hur] with c hc
      exact curve_map_eqOn (hrel.mono hc)
    rw [e2, e1]
  · set a := α / β with ha
    have ha0 : 0 < a := div_pos hα hβ
    set u := N61_1.wdil a⁻¹ w with hu
    set v := N61_1.wdil β w' with hv
    have hur : u.ready := ready_wdil (inv_pos.2 ha0) hw
    have hvr : v.ready := ready_wdil hβ hw'
    have hcm : ∀ c : ℝ, 0 < c → Continuous (dilation c) := fun c hc =>
      N1_1.continuous_dilation' hc.ne'
    have key : ∀ (χ : SphereMap), ContinuousOn χ (closure half) → ∀ (z : Word), z.ready →
        ∀ c : ℝ, 0 < c → inChart (χ ∘ dilation c) (chordal k (N61_1.wdil c⁻¹ z))
          = inChart χ (chordal k z) := fun χ hχ z hz c hc =>
      inChart_comp (σ' := dilation c⁻¹) hk hz (ready_wdil (inv_pos.2 hc) hz) hχ (hcm c hc)
        (hcm _ (inv_pos.2 hc)) (dil_mapsTo hc) (dil_mapsTo (inv_pos.2 hc))
        (fun q => dil_inv hc.ne' q) (N61_1.chordal_wdil' hk.1 hz.1 (inv_pos.2 hc))
    have e1 := key ψ hψ w hw a ha0
    have e2 := key ψ' hψ'c w' hw' β⁻¹ (inv_pos.2 hβ)
    rw [inv_inv] at e2
    rw [← e1, ← e2]
    have hreal : ∀ x : ℝ, (ψ ∘ dilation a) (realPt x) = ψ (realPt (a * x)) := fun x => by
      show ψ (dilation a (realPt x)) = _
      rw [dil_realPt]
    have hbi := inv_pos.2 hβ
    refine word_target (B := ((fun x => x / β) ⁻¹' B) ∪ {-1}) hk hur hvr
      (hψ.comp (hcm a ha0).continuousOn (dil_mapsTo ha0))
      (hψi.comp (dil_inj ha0.ne').injOn (dil_mapsTo ha0))
      (fun q hq => hψp _ (dil_mapsTo ha0 hq)) hE ?_ ?_ ?_
      (hψ'c.comp (hcm _ hbi).continuousOn (dil_mapsTo hbi))
      (hψ'i.comp (dil_inj hbi.ne').injOn (dil_mapsTo hbi))
      (fun q hq => hψ'p _ (dil_mapsTo hbi hq)) ?_ ?_ ?_ ?_
    · have h := hreal 0
      rw [mul_zero] at h
      have z : realPt 0 = pt 0 := by simp [realPt]
      rw [z] at h
      rw [h]; exact h0
    · intro t ht
      rw [hreal, mul_comm]
      exact hfar _ t (hGp hβ.ne' ▸ hpole') ht
    · exact hpole
    · intro ξ hξ hξ1
      have hbc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
      set ζ : ℂ := ((β⁻¹ : ℝ) : ℂ) * ξ with hζ
      have hζim : 0 ≤ ζ.im := by
        rw [hζ, Complex.im_ofReal_mul]
        exact mul_nonneg hbi.le hξ
      have hden : (β : ℂ) * ζ + 1 = ξ + 1 := by
        rw [hζ, Complex.ofReal_inv, mul_inv_cancel_left₀ hbc]
      have h := hG ζ hζim (by rw [hden]; exact hξ1)
      show ψ' (pt ζ) = ψ (pt ((a : ℂ) * (ξ / (ξ + 1))))
      rw [h]
      congr 2
      rw [hden, hζ, ha, Complex.ofReal_div, Complex.ofReal_inv]
      ring
    · intro s r hr h
      rw [hu, cum_wdil_div (inv_pos.2 ha0), div_inv_eq_mul] at h
      have h' := hbad s (r * a) (mul_nonneg hr ha0.le) h
      rw [hreal]
      have e : a * (s.sign * r) = s.sign * (r * a) := by ring
      rw [e]; exact h'
    · exact (hB.preimage fun x y h => (div_left_inj' hβ.ne').1 h).union (countable_singleton _)
    · intro x hx
      simp only [mem_union, mem_preimage, mem_singleton_iff, not_or] at hx
      obtain ⟨hxB, hx1⟩ := hx
      have hx1' : x + 1 ≠ 0 := fun h => hx1 (by linarith)
      obtain ⟨-, hh⟩ := hH _ hxB
      have eg : α * (x / β) / (β * (x / β) + 1) = (1 - (x + 1)⁻¹) * a := by
        rw [mul_div_cancel₀ _ hβ.ne', ha]
        field_simp
        ring
      rw [hv, hu, heights_wdil hβ, heights_wdil (inv_pos.2 ha0), div_inv_eq_mul, ← eg, hh]
      have et : τ (α * (x / β) / (β * (x / β) + 1)) - τ (x / β)
          = if x < -1 then 2 * π else 0 := by
        rw [eg]
        have s1 : 0 < x / β ↔ 0 < x := div_pos_iff_of_pos_right hβ
        have s2 : 0 < (1 - (x + 1)⁻¹) * a ↔ 0 < x ∨ x < -1 := by
          have e : 1 - (x + 1)⁻¹ = x / (x + 1) := by field_simp; ring
          rw [mul_pos_iff_of_pos_right ha0, e, div_pos_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl h1
            · exact Or.inr (by linarith)
          · rintro (h1 | h1)
            · exact Or.inl ⟨h1, by linarith⟩
            · exact Or.inr ⟨by linarith, by linarith⟩
        unfold τ
        simp only [s1, s2]
        rcases lt_or_gt_of_ne hx1 with h | h
        · have h1 : ¬ 0 < x := by linarith
          rw [if_pos (Or.inr h), if_neg h1, if_pos h]; ring
        · have h2 : (0 < x ∨ x < -1) ↔ 0 < x :=
            ⟨fun h' => h'.resolve_right (by linarith), Or.inl⟩
          rw [if_neg (not_lt.2 h.le)]
          simp only [h2, sub_self]
      rw [et]
      split_ifs <;> ring

/-- **The law up to the closed target**, for two charts differing by a Möbius map. -/
theorem word_abs {k : ℝ} (hk : flowing k) {w w' : Word} (hw : w.ready) (hw' : w'.ready)
    {ψ ψ' : SphereMap} {E : Set Sph}
    (hψ : ContinuousOn ψ (closure half)) (hψi : InjOn ψ (closure half))
    (hψp : ∀ u ∈ closure half, ψ u ≠ pole) (hE : IsClosed (E ∪ {pole}))
    (hfar : ∀ x t : ℝ, ψ (realPt x) ∈ E → 1 ≤ t → ψ (realPt (t * x)) ∈ E) (hpole : ψ pole ∈ E)
    (hψ'c : ContinuousOn ψ' (closure half)) (hψ'i : InjOn ψ' (closure half))
    (hψ'p : ∀ u ∈ closure half, ψ' u ≠ pole) (hpole' : ψ' pole ∈ E)
    {α β : ℝ} (hα : 0 < α)
    (hG : ∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 →
      ψ' (pt ζ) = ψ (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1))))
    (hGp : β ≠ 0 → ψ' pole = ψ (realPt (α / β)))
    (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → ψ (realPt (s.sign * r)) ∈ E)
    {B : Set ℝ} (hB : B.Countable)
    (hH : ψ (pt 0) ∉ E → ∀ x ∉ B, β * x + 1 ≠ 0 ∧ w'.heights k x
      = w.heights k (α * x / (β * x + 1)) + chi k * (τ (α * x / (β * x + 1)) - τ x)) :
    (inChart ψ (chordal k w)).map (fun c => c.through E)
      = (inChart ψ' (chordal k w')).map (fun c => c.through E) := by
  rw [stop_law hk hw hψ hψp, stop_law hk hw' hψ'c hψ'p]
  by_cases h0 : ψ (pt 0) ∈ E
  · have h00 : ψ' (pt 0) = ψ (pt 0) := by
      have h := hG 0 (by simp) (by simp)
      simpa using h
    rw [stop_const hk hw hψ hψp hE (Or.inl h0),
      stop_const hk hw' hψ'c hψ'p hE (Or.inl (h00 ▸ h0)), h00]
  · exact word_norm hk hw hw' hψ hψi hψp hE h0 hfar hpole hψ'c hψ'i hψ'p hpole' hα hG hGp hbad
      hB (hH h0)

end IGBlueprint.QAbs
