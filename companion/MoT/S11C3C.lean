import MoT.S11C3B
import MoT.S11T
import MoT.S12G

/-!
# 11.C3, part C: the rescaled chord as a curve

`terminal_curve`: 11.T (1) with the rescaled chord as a point of the space of curves. `Par η c`: the curve `c` runs through the chord `η`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV
open IGBlueprint.Lib.CurveBorel
open scoped NNReal ENNReal Real Classical

namespace MoT.S11C3

open Anc Sk11

attribute [local instance] sphMetric sph_secondCountable

theorem polish_sph : PolishSpace Sph := vec_isClosedEmbedding.polishSpace
theorem borel_sph : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] polish_sph borel_sph

/-- The time in `[0, ∞]` at the clock `u ∈ [0, 1]`. -/
def lateTime (u : ℝ) : ℝ≥0∞ := if u < 1 then ENNReal.ofReal (u / (1 - u)) else ⊤

/-- **The curve of a continuous function on `[0, ∞]`** is a Borel function of its values. -/
theorem exists_curveOf : ∃ K : (ℝ≥0∞ → Sph) → Curve, Measurable K ∧
    ∀ (f : ℝ≥0∞ → Sph) (p : RawCurve), (∀ u : unitInterval, p u = f (lateTime u)) → K f = Curve.ofRaw p := by
  let D := TopologicalSpace.denseSeq unitInterval
  let E : RawCurve → ℕ → Sph := fun p n => p (D n)
  have hE : Continuous E := continuous_pi fun n => continuous_eval_const _
  have hi : Function.Injective E := fun p q h => by
    refine ContinuousMap.ext fun u => ?_
    have := (TopologicalSpace.denseRange_denseSeq unitInterval).equalizer p.continuous q.continuous (funext fun n => congrFun h n)
    exact congrFun this u
  have emb : MeasurableEmbedding E := hE.measurableEmbedding hi
  obtain ⟨g, hg, e⟩ := emb.exists_measurable_extend Lib.N29_8Plane.measurable_ofRaw fun _ => ⟨default⟩
  refine ⟨fun f => g fun n => f (lateTime (D n)), hg.comp (measurable_pi_iff.2 fun n => measurable_pi_apply _), fun f p h => ?_⟩
  rw [← congrFun e p]
  exact congrArg g (funext fun n => (h (D n)).symm)

/-- The curve of a function on `[0, ∞]`. -/
def curveOf : (ℝ≥0∞ → Sph) → Curve := exists_curveOf.choose

theorem measurable_curveOf : Measurable curveOf := exists_curveOf.choose_spec.1

theorem curveOf_eq {f : ℝ≥0∞ → Sph} {p : RawCurve} (h : ∀ u : unitInterval, p u = f (lateTime u)) : curveOf f = Curve.ofRaw p :=
  exists_curveOf.choose_spec.2 f p h

/-- The curve `c` runs once through the chord `η`, from `0` to `∞`. -/
def Par (η : ℝ → ℂ) (c : Curve) : Prop :=
  ∃ θ : ℝ → ℝ, StrictMonoOn θ (Ici 0) ∧ θ '' Ici 0 = Ico 0 1 ∧ (∀ t, 0 ≤ t → c.run (θ t) = pt (η t)) ∧ c.run 1 = pole

section Chord

variable {a : Stage} {ε : ℝ}

/-- The rescaled chord as a function on `[0, 1]`. -/
def scaled (a : Stage) (ε u : ℝ) : Sph := S11G.zoom a ε (lateTime u)

theorem scaled_lt {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : scaled a ε u = pt (zoomEta a ε (u / (1 - u))) := by
  have h2 : 0 ≤ u / (1 - u) := div_nonneg h0 (by linarith)
  unfold scaled lateTime S11G.zoom
  rw [ite_eq_left h1, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h2]
  rfl

theorem scaled_one {u : ℝ} (h1 : 1 ≤ u) : scaled a ε u = pole := by
  unfold scaled lateTime S11G.zoom
  rw [ite_eq_right (not_lt.2 h1), ite_eq_left rfl]

theorem chord_zoomEta (h : QuantumZipper.IsSimpleChord (etaLine a)) (hε : 0 < ε) : QuantumZipper.IsSimpleChord (zoomEta a ε) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have hε2 : 0 < ε ^ 2 := by positivity
  have hm : MapsTo (fun t => ε ^ 2 * t) (Ici (0 : ℝ)) (Ici 0) := fun t ht => mul_nonneg hε2.le ht
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  refine ⟨?_, ?_, fun t ht t' ht' e => ?_, fun t ht => ?_, ?_⟩
  · simp [zoomEta, h0]
  · exact (h1.comp (continuous_const.mul continuous_id).continuousOn hm).div_const _
  · have e : etaLine a (ε ^ 2 * t) / ε = etaLine a (ε ^ 2 * t') / ε := e
    exact mul_left_cancel₀ hε2.ne' (h2 (hm ht) (hm ht') ((div_left_inj' hεc).1 e))
  · have := h3 (ε ^ 2 * t) (mul_pos hε2 ht)
    have h5 : 0 < (etaLine a (ε ^ 2 * t)).im := this
    show 0 < (etaLine a (ε ^ 2 * t) / (ε : ℂ)).im
    rw [Complex.div_ofReal_im]; positivity
  · have h5 := (h4.comp (tendsto_id.const_mul_atTop hε2)).atTop_div_const hε
    refine h5.congr fun t => ?_
    show ‖etaLine a (ε ^ 2 * t)‖ / ε = ‖etaLine a (ε ^ 2 * t) / (ε : ℂ)‖
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]

theorem continuousOn_chord {η : ℝ → ℂ} (h : QuantumZipper.IsSimpleChord η) {g : ℝ → Sph} (h0 : ∀ u, 0 ≤ u → u < 1 → g u = pt (η (u / (1 - u))))
    (h1 : g 1 = pole) : ContinuousOn g (Icc 0 1) := by
  intro u hu
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · have h2 : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[<] 1) atTop := by
      have a1 : Tendsto (fun u : ℝ => (1 - u)⁻¹) (𝓝[<] 1) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact sub_pos.2 (show u < 1 from hu)
      have a2 : Tendsto (fun u : ℝ => (1 - u)⁻¹ - 1) (𝓝[<] 1) atTop := tendsto_atTop_add_const_right _ _ a1
      refine a2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have : 1 - u ≠ 0 := (sub_pos.2 (show u < 1 from hu)).ne'
      field_simp; ring
    have h3 : Tendsto (fun t => pt (η t)) atTop (𝓝 pole) :=
      OnePoint.tendsto_coe_infty.comp (by
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 h.2.2.2.2)
    have h4 : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := by
      rw [h1]
      refine (h3.comp h2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      exact (h0 u hu.1.le hu.2).symm
    have h5 : ContinuousWithinAt g (insert 1 (Iio 1)) 1 := continuousWithinAt_insert_self.2 h4
    exact h5.mono fun v hv => by rcases eq_or_lt_of_le hv.2 with h | h; exacts [Or.inl h, Or.inr h]
  · have hc : ContinuousOn (fun u : ℝ => pt (η (u / (1 - u)))) (Ico 0 1) := by
      refine OnePoint.continuous_coe.comp_continuousOn (h.2.1.comp (continuousOn_id.div (by fun_prop) fun v hv => (sub_pos.2 hv.2).ne') fun v hv => ?_)
      exact div_nonneg hv.1 (sub_pos.2 hv.2).le
    have h2 : ContinuousWithinAt g (Ico 0 1) u := (hc u ⟨hu.1, hu1⟩).congr (fun v hv => h0 v hv.1 hv.2) (h0 u hu.1 hu1)
    refine h2.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu1)] with v hv hv'
    exact ⟨hv.1, hv'⟩

/-- The curve of a chord in the clock `t / (1 + t)`. -/
theorem par_ofFun {η : ℝ → ℂ} (h : QuantumZipper.IsSimpleChord η) {g : ℝ → Sph} (h0 : ∀ u, 0 ≤ u → u < 1 → g u = pt (η (u / (1 - u))))
    (h1 : g 1 = pole) : Par η (Curve.ofFun g) := by
  have hc := continuousOn_chord h h0 h1
  have hinj : InjOn g (Icc 0 1) := by
    have key : ∀ u ∈ Ico (0 : ℝ) 1, ∀ v ∈ Ico (0 : ℝ) 1, g u = g v → u = v := fun u hu v hv e => by
      rw [h0 u hu.1 hu.2, h0 v hv.1 hv.2] at e
      have h2 : u / (1 - u) = v / (1 - v) := h.2.2.1 (div_nonneg hu.1 (sub_pos.2 hu.2).le) (div_nonneg hv.1 (sub_pos.2 hv.2).le)
        (OnePoint.coe_injective e)
      rw [div_eq_div_iff (sub_pos.2 hu.2).ne' (sub_pos.2 hv.2).ne'] at h2
      linarith
    intro u hu v hv e
    rcases eq_or_lt_of_le hu.2 with rfl | hu1 <;> rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · rfl
    · rw [h1, h0 v hv.1 hv1] at e; exact absurd e (OnePoint.infty_ne_coe _)
    · rw [h1, h0 u hu.1 hu1] at e; exact absurd e (OnePoint.coe_ne_infty _)
    · exact key u ⟨hu.1, hu1⟩ v ⟨hv.1, hv1⟩ e
  obtain ⟨φ, hφ⟩ := Lib.N62_7Fin.exists_clocked hc
  have hs := hφ.strict fun u v hu huv hv => ⟨v, ⟨huv.le, le_rfl⟩, fun e => huv.ne' (hinj ⟨hu.trans huv.le, hv⟩ ⟨hu, huv.le.trans hv⟩ e)⟩
  have m : ∀ t : ℝ, 0 ≤ t → t / (1 + t) ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have inv : ∀ t : ℝ, 0 ≤ t → t / (1 + t) / (1 - t / (1 + t)) = t := fun t ht => by
    have : 1 + t ≠ 0 := by positivity
    field_simp; ring
  refine ⟨fun t => φ (t / (1 + t)), fun t ht t' ht' htt => hs (Ico_subset_Icc_self (m t ht)) (Ico_subset_Icc_self (m t' ht')) ?_, ?_, fun t ht => ?_, ?_⟩
  · have ht : 0 ≤ t := ht
    have ht' : 0 ≤ t' := ht'
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(hφ.maps (Ico_subset_Icc_self (m t ht))).1, ?_⟩
      show φ (t / (1 + t)) < 1
      exact (hs (Ico_subset_Icc_self (m t ht)) ⟨zero_le_one, le_rfl⟩ (m t ht).2).trans_eq hφ.toClk.one
    · intro hu
      obtain ⟨v, hv, e⟩ := hφ.surj (Ico_subset_Icc_self hu)
      have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun h => by rw [h, hφ.toClk.one] at e; exact hu.2.ne e.symm
      have hv2 : 0 < 1 - v := by linarith
      refine ⟨v / (1 - v), div_nonneg hv.1 hv2.le, ?_⟩
      show φ (v / (1 - v) / (1 + v / (1 - v))) = u
      rw [← e]; congr 1; field_simp; ring
  · show (Curve.ofFun g).run (φ (t / (1 + t))) = _
    rw [hφ.run _ (Ico_subset_Icc_self (m t ht)), h0 _ (m t ht).1 (m t ht).2, inv t ht]
  · have := hφ.run 1 ⟨zero_le_one, le_rfl⟩
    rwa [hφ.toClk.one, h1] at this

theorem curveOf_scaled (h : QuantumZipper.IsSimpleChord (etaLine a)) (hε : 0 < ε) : curveOf (S11G.zoom a ε) = Curve.ofFun (scaled a ε) := by
  have hc := continuousOn_chord (chord_zoomEta h hε) (g := scaled a ε) (fun u h0 h1 => scaled_lt h0 h1) (scaled_one le_rfl)
  let p : RawCurve := ⟨fun u => scaled a ε u, continuousOn_iff_continuous_domRestrict.1 hc⟩
  rw [curveOf_eq (p := p) fun u => rfl, Lib.N17_2Chart.ofFun_eq (p := p) fun u => rfl]

/-- The curve of the rescaled chord runs through the rescaled chord. -/
theorem par_scaled (h : QuantumZipper.IsSimpleChord (etaLine a)) (hε : 0 < ε) : Par (zoomEta a ε) (curveOf (S11G.zoom a ε)) := by
  rw [curveOf_scaled h hε]
  exact par_ofFun (chord_zoomEta h hε) (fun u h0 h1 => scaled_lt h0 h1) (scaled_one le_rfl)

/-- A simple curve in the half-plane from `0` to `∞` which does not touch the two rays runs through a simple chord. -/
theorem chord_of_curve {c : Curve} (hs : c.Simple) (hc : halfChord c) (hr : ∀ s : Side, Disjoint c.trace s.physicalRay) :
    ∃ η, QuantumZipper.IsSimpleChord η ∧ Par η c := by
  obtain ⟨c0, c1, ct⟩ := hc
  have c0 : c.run 0 = pt 0 := c0
  have c1 : c.run 1 = pole := c1
  have m : ∀ t : ℝ, 0 ≤ t → t / (1 + t) ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hne : ∀ u ∈ Ico (0 : ℝ) 1, c.run u ≠ pole := fun u hu e =>
    hu.2.ne (hs (Ico_subset_Icc_self hu) ⟨zero_le_one, le_rfl⟩ (e.trans c1.symm))
  have hval : ∀ x : Sph, x ≠ pole → pt (value x) = x := fun x hx => by
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z => rfl
  have hv : ∀ t, 0 ≤ t → pt (value (c.run (t / (1 + t)))) = c.run (t / (1 + t)) := fun t ht => hval _ (hne _ (m t ht))
  have inv : ∀ u : ℝ, 0 ≤ u → u < 1 → u / (1 - u) / (1 + u / (1 - u)) = u := fun u h0 h1 => by
    have : 1 - u ≠ 0 := (sub_pos.2 h1).ne'
    field_simp; ring
  have hη : QuantumZipper.IsSimpleChord fun t => value (c.run (t / (1 + t))) := by
    have hcv : ∀ x : Sph, x ≠ pole → ContinuousAt value x := fun x hx => by
      induction x using OnePoint.rec with
      | infty => exact absurd rfl hx
      | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id
    have hq : ContinuousOn (fun t : ℝ => c.run (t / (1 + t))) (Ici 0) :=
      (Lib.N17_2Window.continuous_run c).continuousOn.comp (continuousOn_id.div (continuousOn_const.add continuousOn_id) fun t (ht : 0 ≤ t) => (by positivity : (1 : ℝ) + t ≠ 0))
        fun t ht => Ico_subset_Icc_self (m t ht)
    have inj : ∀ t : ℝ, 0 ≤ t → ∀ t' : ℝ, 0 ≤ t' → t / (1 + t) = t' / (1 + t') → t = t' := fun t h0 t' h1 e => by
      rw [div_eq_div_iff (by positivity) (by positivity)] at e; linarith
    refine ⟨?_, fun t ht => ?_, fun t ht t' ht' e => ?_, fun t ht => ?_, ?_⟩
    · show value (c.run (0 / (1 + 0))) = 0
      rw [zero_div, c0]; rfl
    · exact ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ => c.run (t / (1 + t))) (hcv _ (hne _ (m t ht))) (hq t ht)
    · refine inj t ht t' ht' (hs (Ico_subset_Icc_self (m t ht)) (Ico_subset_Icc_self (m t' ht')) ?_)
      rw [← hv t ht, ← hv t' ht']; exact congrArg pt e
    · have h1 := hv t ht.le
      have h2 : 0 ≤ (value (c.run (t / (1 + t)))).im :=
        Lib.N6_3Fin.closure_half_coe (show pt (value (c.run (t / (1 + t)))) ∈ closure half by rw [h1]; exact ct (Lib.N9_8.run_mem_trace c _))
      set z := value (c.run (t / (1 + t))) with hz
      have h3 : 0 ≤ z.im := h2
      refine lt_of_le_of_ne h3 fun h4 => ?_
      have h5 : c.run (t / (1 + t)) = realPt z.re := by
        rw [← h1]; exact congrArg pt (Complex.ext rfl h4.symm)
      rcases lt_trichotomy z.re 0 with h6 | h6 | h6
      · exact disjoint_left.1 (hr .left) (Lib.N9_8.run_mem_trace c _) ⟨z.re, show 0 < Side.left.sign * z.re by show 0 < (-1 : ℝ) * z.re; linarith, h5.symm⟩
      · rw [h6] at h5
        have := hs (Ico_subset_Icc_self (m t ht.le)) ⟨le_rfl, zero_le_one⟩ (h5.trans c0.symm)
        have : 0 < t / (1 + t) := div_pos ht (by linarith)
        linarith
      · exact disjoint_left.1 (hr .right) (Lib.N9_8.run_mem_trace c _) ⟨z.re, show 0 < Side.right.sign * z.re by show 0 < (1 : ℝ) * z.re; linarith, h5.symm⟩
    · refine tendsto_atTop.2 fun M => ?_
      have hU : (pt '' Metric.closedBall (0 : ℂ) M)ᶜ ∈ 𝓝 pole :=
        ((isCompact_closedBall (0 : ℂ) M).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e
      have h2 : Tendsto (fun t : ℝ => t / (1 + t)) atTop (𝓝 1) := by
        have h3 : Tendsto (fun t : ℝ => 1 - (1 + t)⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
        rw [sub_zero] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have : 1 + t ≠ 0 := by positivity
        field_simp; ring
      have h3 : Tendsto (fun t : ℝ => c.run (t / (1 + t))) atTop (𝓝 pole) := by
        rw [← c1]
        refine ((Lib.N17_2Window.continuous_run c).continuousOn (s := Icc 0 1) 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩)
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using Ico_subset_Icc_self (m t ht)
      filter_upwards [h3 hU, eventually_ge_atTop (0 : ℝ)] with t h4 ht
      by_contra h5
      exact h4 ⟨value (c.run (t / (1 + t))), _root_.mem_closedBall_zero_iff.2 (not_le.1 h5).le, hv t ht⟩
  refine ⟨_, hη, ?_⟩
  have := par_ofFun hη (g := c.run) (fun u h0 h1 => ?_) c1
  · rwa [Lib.N62_7Fin.ofFun_run] at this
  · show c.run u = pt (value (c.run (u / (1 - u) / (1 + u / (1 - u)))))
    rw [inv u h0 h1, hval _ (hne u ⟨h0, h1⟩)]

end Chord

/-! ## The sample with its height -/

section Sample

variable {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin}

/-- The zoomed `J` with the curve of the rescaled chord. -/
def seen (γ w : ℝ) (σ : Test hWin) (S : Ω → Stage) (G : Ω → HField) (q : Ω × ℝ) : HField × Curve :=
  (zoomJ γ w σ (S q.1) (G q.1) q.2, curveOf (S11G.zoom (S q.1) (scaleJ γ w σ (S q.1) (G q.1) q.2)))

theorem scaleJ_pos (γ w : ℝ) (σ : Test hWin) (a : Stage) (g : HField) (b : ℝ) : 0 < scaleJ γ w σ a g b := S11ZA2.zoomScale_pos _ _ _ _ _

theorem ae_geom (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) : ∀ᵐ ω ∂P, ∃ y, SlitGeom (S ω) y := by
  have h := S11S2.slit_geometry hγ hw
  rw [← hS.chord.2] at h
  exact ae_of_ae_map hS.chord.1 h

theorem aem_fst {X : Type} [MeasurableSpace X] {f : Ω → X} (hf : AEMeasurable f P) : AEMeasurable (fun q : Ω × ℝ => f q.1) (P.prod volume) :=
  hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst

theorem aem_J (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) :
    AEMeasurable (fun q : Ω × ℝ => ((1 : ℝ), q.2, fieldJ γ w σ (S q.1) (G q.1))) (P.prod volume) := by
  have h1 : AEMeasurable (fun ω => fieldJ γ w σ (S ω) (G ω)) P :=
    Lib.N25_2.measurable_shiftMap.comp_aemeasurable ((S11T.aem_K hS).prodMk (S11S1.prezip_law hγ hw hS).1.neg)
  exact aemeasurable_const.prodMk (measurable_snd.aemeasurable.prodMk (aem_fst h1))

theorem aem_scaleJ (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) :
    AEMeasurable (fun q : Ω × ℝ => scaleJ γ w σ (S q.1) (G q.1) q.2) (P.prod volume) :=
  ((S11ZA.zoom_borel hγ .left).1.comp_aemeasurable (aem_J hγ hw hS)).congr (ae_of_all _ fun _ => rfl)

theorem aem_zoom (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) :
    AEMeasurable (fun q : Ω × ℝ => S11G.zoom (S q.1) (scaleJ γ w σ (S q.1) (G q.1) q.2)) (P.prod volume) := by
  have := hS.field.prob
  have h1 := S11T.measurable_chordZoom.comp_aemeasurable ((aem_fst (P := P) hS.chord.1).prodMk (aem_scaleJ hγ hw hS))
  refine h1.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S11T.ae_simple hγ hw hS)] with q hq
  exact S11T.chordZoom_eq hq.1 _

theorem aem_seen (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) : AEMeasurable (seen γ w σ S G) (P.prod volume) := by
  have := hS.field.prob
  refine (((S11ZA.zoom_borel hγ .left).2.1.comp_aemeasurable (aem_J hγ hw hS)).congr (ae_of_all _ fun _ => rfl)).prodMk (measurable_curveOf.comp_aemeasurable (aem_zoom hγ hw hS))

/-- The limit law: the wedge of weight `w + 2` in its unit left chart with an independent chord. -/
def limLaw (γ w : ℝ) : Measure (HField × Curve) := (unitWedge γ (w + 2) (.len .left)).prod (adjLaw (γ ^ 2) (w - 2) 0)

theorem stage_ok (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : IsProbabilityMeasure (stageLaw (γ ^ 2) (.adjacent (w - 2) 0)) :=
  S11T.stage_prob (S11T.ord hγ).1 (S11T.left_ok hw) (by norm_num)

/-- The law of the chord as a curve. -/
theorem adj_eq (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) :
    ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1).map curveOf = adjLaw (γ ^ 2) (w - 2) 0 := by
  rw [Measure.map_map measurable_curveOf (S11T.measurable_zoom 1)]
  unfold adjLaw chordal
  refine Measure.map_congr ?_
  filter_upwards [S11S2.ae_simpleChord hγ hw] with a ha
  obtain ⟨-, -, -, -, -, hl, hy⟩ := ha
  show curveOf (S11G.zoom a 1) = Curve.ofFun a.fromTime
  rw [curveOf_scaled hy one_pos]
  congr 1
  funext u
  unfold scaled lateTime S11G.zoom Stage.fromTime Stage.endPoint
  by_cases h1 : u < 1
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right ENNReal.ofReal_ne_top]
    simp only [one_pow, one_mul, Complex.ofReal_one, div_one]
    show pt (a.η (ENNReal.ofReal (u / (1 - u))).toReal.toNNReal) = pt (a.η (ENNReal.ofReal (u / (1 - u))).toNNReal)
    rw [ENNReal.toReal, Real.toNNReal_coe]
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl, ite_eq_left hl]

theorem prob_adj (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : IsProbabilityMeasure (adjLaw (γ ^ 2) (w - 2) 0) := by
  have := stage_ok hγ hw
  have : IsProbabilityMeasure ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1) :=
    (Measure.isProbabilityMeasure_map_iff (S11T.measurable_zoom 1).aemeasurable).2 inferInstance
  rw [← adj_eq hγ hw]
  exact (Measure.isProbabilityMeasure_map_iff measurable_curveOf.aemeasurable).2 inferInstance

/-- Almost every chord, as a curve, runs through a simple chord. -/
theorem ae_par (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : ∀ᵐ c ∂adjLaw (γ ^ 2) (w - 2) 0, ∃ η, QuantumZipper.IsSimpleChord η ∧ Par η c := by
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hk0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  filter_upwards [(S12G.chord_geometry (k := γ ^ 2) (l := w - 2) (r := 0) ⟨hk0, hk4⟩ (by linarith) (by norm_num)).1] with c hc
  exact chord_of_curve hc.simple hc.chord fun s => (hc.one s (by unfold avoid; cases s; exacts [show _ ≤ w - 2 by linarith, show _ ≤ (0 : ℝ) by linarith])).1

/-- **11.T (1), with the rescaled chord as a curve.** -/
theorem terminal_curve (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun N : ℝ => tvDist ((P.prod (heightLaw N)).map fun q => nearC R (seen γ w σ S G q)) ((limLaw γ w).map (nearC R))) atTop (𝓝 0) := by
  have := hS.field.prob
  have := stage_ok hγ hw
  have : IsProbabilityMeasure ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1) :=
    (Measure.isProbabilityMeasure_map_iff (S11T.measurable_zoom 1).aemeasurable).2 inferInstance
  have h := (S11T.terminal_zoom hγ hw hS).1 R hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have := heightLaw_prob hN
  have hm : Measurable (Prod.map id curveOf : Fld (ballWin hWin R) × (ℝ≥0∞ → Sph) → Fld (ballWin hWin R) × Curve) := measurable_id.prodMap measurable_curveOf
  have e2 : (limLaw γ w).map (nearC R) = (((unitWedge γ (w + 2) (.len .left)).map (near R)).prod
      ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1)).map (Prod.map id curveOf) := by
    have := prob_adj hγ hw
    rw [← Measure.map_prod_map _ _ measurable_id measurable_curveOf, Measure.map_id, adj_eq hγ hw]
    unfold limLaw
    rw [show nearC (C := Curve) R = Prod.map (near R) id from rfl, ← Measure.map_prod_map _ _ (S11ZG.measurable_near R) measurable_id, Measure.map_id]
  have := hS.field.prob
  have hac : P.prod (heightLaw N) ≪ P.prod volume := Measure.AbsolutelyContinuous.rfl.prod (heightLaw_ac N)
  have hz : AEMeasurable (fun q : Ω × ℝ => (near R (zoomJ γ w σ (S q.1) (G q.1) q.2), S11G.zoom (S q.1) (scaleJ γ w σ (S q.1) (G q.1) q.2)))
      (P.prod (heightLaw N)) := by
    refine ((S11ZG.measurable_near R).comp_aemeasurable (measurable_fst.comp_aemeasurable ((aem_seen hγ hw hS).mono_ac hac))).prodMk ?_
    exact (aem_zoom hγ hw hS).mono_ac hac
  have e1 : (P.prod (heightLaw N)).map (fun q => nearC R (seen γ w σ S G q)) = ((P.prod (heightLaw N)).map fun q : Ω × ℝ =>
      (near R (zoomJ γ w σ (S q.1) (G q.1) q.2), S11G.zoom (S q.1) (scaleJ γ w σ (S q.1) (G q.1) q.2))).map (Prod.map id curveOf) :=
    (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hz).symm
  rw [e1, e2]
  exact tvDist_map_le hm

end Sample

end MoT.S11C3
