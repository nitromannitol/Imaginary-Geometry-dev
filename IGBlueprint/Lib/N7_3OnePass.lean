import IGBlueprint.Lib.N7_3Geometry

/-!
# Node 7.3, Module 4: Single-pass induction (`good` and `Pass.fresh`)

Proves:
1. `lintegral_comp_of_given`: general disintegration identity `∫⁻ ω, f (F ω, G ω) ∂P =
   ∫⁻ ω, (∫⁻ y, f (F ω, y) ∂K (F ω)) ∂P` from `Given P F G K` via `Measure.ext_prod` +
   `Measure.lintegral_compProd`.
2. `given_map_deterministic`: pushing `Given` forward under a fiberwise measurable map `T x`.
3. `given_step_active`: pushing `Given` forward across one `Cursor.step` (splitting into the
   `¬ w.ready` connect branch via `hasLawOn_translate_word` and the `w.ready` active branch via
   `active_step_disintegration.1`).
4. `one_pass_good_and_fresh`: simultaneous induction on `n : ℕ` proving `Pass.fresh` at every step,
   `CursorGeom`, deterministic termination within `data.n + 1` steps, `p.good`, the `u ≥ 0 →
   remaining = 0` vanishing property, and the terminal `Pass.fresh.2` via countable partition over
   `p.length = N + 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3OnePass

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3ActiveStep IGBlueprint.Lib.N7_3Geometry

/-! ### 0. Null-measurable indicator integration helpers -/

theorem lintegral_indicator_one_of_nullMeasurableSet {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} (hS : NullMeasurableSet S μ) :
    ∫⁻ ω, S.indicator (1 : Ω → ℝ≥0∞) ω ∂μ = μ S := by
  obtain ⟨T, hTm, hTae⟩ := hS
  rw [measure_congr hTae, ← lintegral_indicator_one hTm]
  exact lintegral_congr_ae (hTae.mono fun ω hω => by
    change S.indicator (1 : Ω → ℝ≥0∞) ω = T.indicator 1 ω
    by_cases h : ω ∈ S
    · have hT : ω ∈ T := by simpa [h] using hω
      simp [h, hT]
    · have hT : ω ∉ T := by simpa [h] using hω
      simp [h, hT])

theorem setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Set Ω} (hS : NullMeasurableSet S μ) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω in S, f ω ∂μ = ∫⁻ ω, S.indicator f ω ∂μ := by
  obtain ⟨T, hTm, hTae⟩ := hS
  rw [setLIntegral_congr hTae, ← lintegral_indicator hTm]
  exact lintegral_congr_ae (hTae.mono fun ω hω => by
    by_cases h : ω ∈ S
    · have hT : ω ∈ T := by simpa [h] using hω
      simp [h, hT]
    · have hT : ω ∉ T := by simpa [h] using hω
      simp [h, hT])

/-! ### 0a. Shared small lemmas -/

theorem indicator_one_congr {α β : Type*} {S : Set α} {T : Set β} {a : α} {b : β} (h : a ∈ S ↔ b ∈ T) :
    S.indicator (1 : α → ℝ≥0∞) a = T.indicator (1 : β → ℝ≥0∞) b := by
  by_cases ha : a ∈ S
  · have hb := h.1 ha
    simp [ha, hb]
  · have hb : b ∉ T := fun hb => ha (h.2 hb)
    simp [ha, hb]

theorem indicator_one_mem {α : Type*} {S : Set α} {a : α} (h : a ∈ S) :
    S.indicator (1 : α → ℝ≥0∞) a = 1 := by simp [h]

theorem indicator_one_notMem {α : Type*} {S : Set α} {a : α} (h : a ∉ S) :
    S.indicator (1 : α → ℝ≥0∞) a = 0 := by simp [h]

theorem set_ae_eq_of_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {S T : Set α}
    (h : ∀ᵐ a ∂μ, a ∈ S ↔ a ∈ T) : S =ᵐ[μ] T := h.mono fun _ h => propext h

/-- An almost-sure property of the sample passes to the image law, for standard Borel spaces and an
arbitrary predicate (`AeFactor.ae_map_of_image`). -/
theorem ae_map_of_ae {Ω C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C]
    [StandardBorelSpace C] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → C} (hf : AEMeasurable f P)
    {p : C → Prop} (h : ∀ᵐ ω ∂P, p (f ω)) : ∀ᵐ x ∂P.map f, p x := by
  have h' : ∀ᵐ ω ∂P, p (hf.mk f ω) := by
    filter_upwards [h, hf.ae_eq_mk] with ω h1 h2
    exact h2 ▸ h1
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h')
  rw [Measure.map_congr hf.ae_eq_mk]
  exact AeFactor.ae_map_of_image hf.measurable_mk hNm.compl (by rw [compl_compl]; exact hN0)
    fun ω hω => by_contra fun hn => hω (hN hn)

/-- The first index of a sequence of measurable events is measurable. -/
theorem measurable_sInf_nat {α : Type*} [MeasurableSpace α] {S : α → ℕ → Prop}
    (h : ∀ m, MeasurableSet {a | S a m}) : Measurable fun a => sInf {m : ℕ | S a m} := by
  refine measurable_to_countable' fun k => ?_
  have heq : (fun a => sInf {m : ℕ | S a m}) ⁻¹' {k} =
      ({a | S a k} ∩ ⋂ j : ℕ, ⋂ _ : j < k, {a | S a j}ᶜ) ∪ ({a | k = 0} ∩ ⋂ m : ℕ, {a | S a m}ᶜ) := by
    ext a
    constructor
    · intro hk
      have hk' : sInf {m : ℕ | S a m} = k := hk
      by_cases hne : {m : ℕ | S a m}.Nonempty
      · have hmem : S a (sInf {m : ℕ | S a m}) := Nat.sInf_mem hne
        rw [hk'] at hmem
        refine Or.inl ⟨hmem, mem_iInter.2 fun j => mem_iInter.2 fun hj hs => ?_⟩
        have hle : sInf {m : ℕ | S a m} ≤ j := Nat.sInf_le (show j ∈ {m : ℕ | S a m} from hs)
        omega
      · have hemp := Set.not_nonempty_iff_eq_empty.1 hne
        refine Or.inr ⟨hk'.symm.trans ((congrArg sInf hemp).trans Nat.sInf_empty), mem_iInter.2 fun m hm => ?_⟩
        exact Set.eq_empty_iff_forall_notMem.1 hemp m hm
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h1' : k ∈ {m : ℕ | S a m} := h1
        have hmem : S a (sInf {m : ℕ | S a m}) := Nat.sInf_mem ⟨k, h1'⟩
        refine le_antisymm (Nat.sInf_le h1') (le_of_not_gt fun hlt => ?_)
        exact mem_iInter.1 (mem_iInter.1 h2 _) hlt hmem
      · have h1' : k = 0 := h1
        have hemp : {m : ℕ | S a m} = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun m hm => mem_iInter.1 h2 m hm
        exact ((congrArg sInf hemp).trans Nat.sInf_empty).trans h1'.symm
  rw [heq]
  exact ((h k).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (h j).compl)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m => (h m).compl))

/-- Borel chart code of a recorded sphere map. -/
theorem exists_chart_code : ∃ F : (Sph → Sph) → C(N42_1ChartRead.K, Sph), Measurable F ∧
    ∀ f : Sph → Sph, ContinuousOn f (closure half) → ∀ z : N42_1ChartRead.K, F f z = f z := by
  letI := CurveBorel.sphMetric
  haveI := CurveBorel.sph_secondCountable
  haveI := PathMeasurable.sph_borel
  haveI : Nonempty N42_1ChartRead.K := ⟨⟨pole, N17_2Chart.pole_mem⟩⟩
  haveI : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  obtain ⟨F, hF, he⟩ := N4_6ChartCode.exists_continuous_code
    (F := fun (f : Sph → Sph) (z : N42_1ChartRead.K) => f z) (fun z => measurable_pi_apply (z : Sph))
  exact ⟨F, hF, fun f hf z => he f (continuousOn_iff_continuous_restrict.1 hf) z⟩

theorem sign_mem_ray (s : Side) : s.sign ∈ s.ray := by
  show 0 < s.sign * s.sign
  rw [N7_2Algebra.Side.sign_sq]; exact one_pos

theorem wallChart_read {c : Curve} {p : Pocket} {s : Side} (h : N9_8.ispec c s.sign p)
    (z : N42_1ChartRead.K) : N7_3Pocket.wallChartAt s s.sign c z = p.chart z := by
  have h1 := (N7_3Pocket.wallChartAt_and_fit (sign_mem_ray s) h).1 z.2
  rwa [N7_3Pocket.fill_at _ z.2] at h1

theorem pocket_chart_pt {c : Curve} {p : Pocket} (hp : p.ofChord c) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    p.chart (pt z) = pt (localCoord p.chart z) :=
  N17_2Chart.chart_pt (fun a => N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp a).1) hp.2.2.2.2.1 hz

theorem pocket_ne_pole {c : Curve} {p : Pocket} (hp : p.ofChord c) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    p.chart (pt z) ≠ pole := by
  rw [pocket_chart_pt hp hz]; exact OnePoint.coe_ne_infty _

theorem pocket_maps {c : Curve} {p : Pocket} (hp : p.ofChord c) {z : Sph} (hz : z ∈ closure half) :
    p.chart z ∈ closure half :=
  closure_mono (fun _ h => (N6_6Region.dom_in hp h).1) (N7_3Pocket.chart_mem_closure hp.2.2.2.2.1 hz)

theorem localCoord_comp {f g : SphereMap} {z : ℂ} (h : g (pt z) ≠ pole) :
    localCoord (f ∘ g) z = localCoord f (localCoord g z) := by
  show value (f (g (pt z))) = value (f (pt (value (g (pt z)))))
  rw [N17_2Chart.pt_value h]

theorem map_ends {c : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hc : c.trace ⊆ closure half) :
    (c.map f).start = f c.start ∧ (c.map f).finish = f c.finish := by
  let q : RawCurve := ⟨fun r : unitInterval => f (c.run r),
    hf.comp_continuous ((N17_2Window.continuous_run c).comp continuous_subtype_val)
      fun r => hc ⟨r, r.2, rfl⟩⟩
  have hd : c.map f = Curve.ofRaw q := by
    unfold Curve.map; exact N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  rw [hd, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw]
  exact ⟨rfl, rfl⟩

/-! Cursor bookkeeping. -/

theorem cursor_stay {p : Pass} {m : ℕ} (hd : (p.cursor m).done = true) {i : ℕ} (hi : m ≤ i) :
    p.cursor i = p.cursor m := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [cursor_succ, ih]; unfold Cursor.step; exact if_pos hd

theorem length_eq_of_step {p : Pass} {N : ℕ} (h0 : (p.cursor N).done = false)
    (h1 : (p.cursor (N + 1)).done = true) : p.length = N + 1 := by
  have hle : p.length ≤ N + 1 := Nat.sInf_le (s := {n | (p.cursor n).done = true}) h1
  have hd : (p.cursor p.length).done = true :=
    Nat.sInf_mem (s := {n | (p.cursor n).done = true}) ⟨N + 1, h1⟩
  by_contra hne
  have hlt : p.length ≤ N := by omega
  exact Bool.noConfusion ((hd.symm.trans (congrArg Cursor.done (cursor_stay hd hlt)).symm).trans h0)

theorem history_chart {p : Pass} {n : ℕ} (z : N42_1ChartRead.K) :
    (p.history n n).2.2.2 z = (p.cursor n).chart z := by
  show (if (z : Sph) ∈ closure half then (p.cursor (min n n)).chart z else pole) = _
  rw [if_pos z.2, min_self]

theorem history_past {p : Pass} {n : ℕ} : (p.history n n).1 = (p.cursor n).past := by
  show (p.cursor (min n n)).past = _
  rw [min_self]

theorem history_chart_continuousOn {p : Pass} {n : ℕ}
    (h : ContinuousOn (p.cursor n).chart (closure half)) :
    ContinuousOn (p.history n n).2.2.2 (closure half) :=
  h.congr fun z hz => history_chart ⟨z, hz⟩

theorem step_empty {k : ℝ} {s : Side} {c : Cursor} (hnd : c.done = false) (hr : ¬ c.w.ready)
    (hE : c.w.sites s ∩ s.ray = ∅) : c.step k s = c.complete (alongRay s) := by
  simp only [Cursor.step, Cursor.connect, hnd, hr, hE, Bool.false_eq_true, ↓reduceIte]

theorem step_top {k : ℝ} {s : Side} {c : Cursor} (hnd : c.done = false) (hr : c.w.ready)
    (ht : (sampleStage (k, c.w, c.h)).life = ⊤) :
    c.step k s = c.complete (sampleStage (k, c.w, c.h)).path := by
  simp only [Cursor.step, Cursor.activeStep, hnd, hr, ht, Bool.false_eq_true, ↓reduceIte]

theorem life_top_of_step_done {k : ℝ} {s : Side} {c : Cursor} (hnd : c.done = false) (hr : c.w.ready)
    (h : (c.step k s).done = true) : (sampleStage (k, c.w, c.h)).life = ⊤ := by
  by_contra hne
  simp only [Cursor.step, Cursor.activeStep, hnd, hr, hne, Bool.false_eq_true, ↓reduceIte] at h

theorem sites_empty_of_step_done {k : ℝ} {s : Side} {c : Cursor} (hnd : c.done = false)
    (hr : ¬ c.w.ready) (h : (c.step k s).done = true) : c.w.sites s ∩ s.ray = ∅ := by
  by_contra hne
  simp only [Cursor.step, Cursor.connect, hnd, hr, hne, Bool.false_eq_true, ↓reduceIte] at h

theorem stepCode_top {k : ℝ} {s : Side} {F : C(N42_1ChartRead.K, Sph)} {w : Word} {q : Curve}
    {h : HField} (hr : w.ready) (ht : (sampleStage (k, w, h)).life = ⊤) :
    stepCode k s ((F, w, false, q), h) =
      ((F, w, true, q.join (N42_1RecordOperations.mapCurve F
        (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h)))))), h) := by
  simp only [stepCode, Bool.false_eq_true, ↓reduceIte, hr, ht]

theorem stepCode_notop {k : ℝ} {s : Side} {F : C(N42_1ChartRead.K, Sph)} {w : Word} {q : Curve}
    {h : HField} (hr : w.ready) (ht : (sampleStage (k, w, h)).life ≠ ⊤) :
    (stepCode k s ((F, w, false, q), h)).1.2.2.1 = false := by
  simp only [stepCode, Bool.false_eq_true, ↓reduceIte, hr, ht]

theorem stepCode_empty {k : ℝ} {s : Side} {F : C(N42_1ChartRead.K, Sph)} {w : Word} {q : Curve}
    {h : HField} (hr : ¬ w.ready) (hE : w.sites s ∩ s.ray = ∅) :
    stepCode k s ((F, w, false, q), h) =
      ((F, w, true, q.join (N42_1RecordOperations.mapCurve F (alongRay s))), h) := by
  simp only [stepCode, Bool.false_eq_true, ↓reduceIte, hr, hE]

theorem stepCode_nonempty {k : ℝ} {s : Side} {F : C(N42_1ChartRead.K, Sph)} {w : Word} {q : Curve}
    {h : HField} (hr : ¬ w.ready) (hE : ¬ w.sites s ∩ s.ray = ∅) :
    (stepCode k s ((F, w, false, q), h)).1.2.2.1 = false := by
  simp only [stepCode, Bool.false_eq_true, ↓reduceIte, hr, hE]

theorem stepCode_next {k : ℝ} {s : Side} {F : C(N42_1ChartRead.K, Sph)} {w : Word} {q : Curve}
    {h : HField} (hr : w.ready) (ht : (sampleStage (k, w, h)).life ≠ ⊤) :
    stepCode k s ((F, w, false, q), h) =
      ((N42_1RecordOperations.compCode (F, N42_1StageChartCode.chartCode (sampleStage (k, w, h))
          (sampleStage (k, w, h)).life.toNNReal),
        N42_1WordReads.rewordC (sampleStage (k, w, h)) w (sampleStage (k, w, h)).life.toNNReal, false,
        q.join (N42_1RecordOperations.mapCurve F
          (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h)))))),
        N62_4.activeCode k (sampleStage (k, w, h)) h (sampleStage (k, w, h)).life.toNNReal) := by
  simp only [stepCode, Bool.false_eq_true, ↓reduceIte, hr, ht]

theorem stepCode_connect {k : ℝ} {s : Side} {F : C(N42_1ChartRead.K, Sph)} {w : Word} {q : Curve}
    {h : HField} (hw : w.ordered) (hr : ¬ w.ready) (hE : ¬ w.sites s ∩ s.ray = ∅) {x : ℝ}
    (hx : x = connectX s w) :
    stepCode k s ((F, w, false, q), h) =
      ((N42_1RecordOperations.compCode (F, N42_1RecordOperations.translateCode x), w.atNewRoot k x, false,
        q.join (N42_1RecordOperations.mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))),
        pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) h) := by
  subst hx
  rw [← N42_1UpdateExact.root_eq hw k (connectX s w)]
  simp only [stepCode, Bool.false_eq_true, ↓reduceIte, hr, hE]

/-! Traces of the downward arc. -/

theorem retained_chart_continuousOn {p : Pass} (h : p.good) :
    ContinuousOn (p.retained.chart ∘ exchange) (closure half) :=
  h.2.2.2.2.1.2.2.2.2.1.1.1.2.comp N17_2Rev.continuous_exchange.continuousOn
    fun _ hz => N7_3Pocket.exchange_mem_closure_half hz

theorem downArc_trace {p : Pass} (h1 : p.good) (h2 : p.down.good) :
    p.downArc.trace = (p.retained.chart ∘ exchange) '' p.down.arc.trace :=
  N7_3Base.curve_trace_map isClosed_closure.isCompact (retained_chart_continuousOn h1) h2.2.1.2.2

theorem downArc_in {p : Pass} (h1 : p.good) (h2 : p.down.good) : p.downArc.trace ⊆ closure half := by
  rw [downArc_trace h1 h2]
  rintro _ ⟨v, hv, rfl⟩
  exact pocket_maps h1.2.2.2.2.1 (N7_3Pocket.exchange_mem_closure_half (h2.2.1.2.2 hv))

/-! Real-affine transport of the field law. -/

theorem aff_mem {l y : ℝ} {z : ℂ} (hl : 0 < l) (hz : z ∈ QuantumZipper.H) :
    (l : ℂ) * z + (y : ℂ) ∈ QuantumZipper.H := by
  show 0 < ((l : ℂ) * z + (y : ℂ)).im
  have h : ((l : ℂ) * z + (y : ℂ)).im = l * z.im := by simp
  rw [h]; exact mul_pos hl hz

theorem hasDerivAt_aff (l y : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => (l : ℂ) * z + (y : ℂ)) (l : ℂ) z := by
  have h := ((hasDerivAt_id' z).const_mul (l : ℂ)).add_const (y : ℂ)
  rw [mul_one] at h
  exact h

theorem aff_inv {l y : ℝ} (hl : 0 < l) (z : ℂ) :
    (l : ℂ) * (((l⁻¹ : ℝ) : ℂ) * z + ((-y / l : ℝ) : ℂ)) + (y : ℂ) = z := by
  have hlc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have h1 : (l : ℂ) * ((l⁻¹ : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_inv]; exact mul_inv_cancel₀ hlc
  have h2 : (l : ℂ) * ((-y / l : ℝ) : ℂ) = -(y : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_neg]; exact mul_div_cancel₀ _ hlc
  linear_combination z * h1 + h2

theorem map_affine {l y : ℝ} (hl : 0 < l) {m₁ m₂ : ℂ → ℝ} (hm₁ : ContinuousOn m₁ (points hWin))
    (hm : ∀ z ∈ QuantumZipper.H, m₁ ((l : ℂ) * z + (y : ℂ)) = m₂ z) :
    (gffLaw hWin m₁).map (pullAdd hWin (fun z => (l : ℂ) * z + (y : ℂ)) (fun _ => 0)) =
      gffLaw hWin m₂ := by
  have hlc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have hinj : ∀ a b : ℂ, (l : ℂ) * a + (y : ℂ) = (l : ℂ) * b + (y : ℂ) → a = b := fun a b h =>
    mul_left_cancel₀ hlc (add_right_cancel h)
  have hlaw := hasLawOn_pullAdd_H (f := fun z : ℂ => (l : ℂ) * z + (y : ℂ))
    (fInv := fun z : ℂ => ((l⁻¹ : ℝ) : ℂ) * z + ((-y / l : ℝ) : ℂ)) (g := fun _ => (0 : ℝ))
    ⟨fun z _ => (hasDerivAt_aff l y z).differentiableAt.differentiableWithinAt,
      fun z hz => aff_mem hl hz, fun a _ b _ h => hinj a b h,
      fun z hz => ⟨_, aff_mem (inv_pos.2 hl) hz, aff_inv hl z⟩⟩
    (fun z _ => by rw [(hasDerivAt_aff l y z).deriv]; exact hlc)
    (fun z hz => aff_mem (inv_pos.2 hl) hz)
    (fun z _ => hinj _ _ (aff_inv hl _))
    (fun z _ => aff_inv hl z)
    (fun z _ => (hasDerivAt_aff l y z).differentiableAt)
    (fun z _ => (hasDerivAt_aff l⁻¹ (-y / l) z).differentiableAt) hm₁ continuousOn_const
  exact hlaw.2.trans (N7_3Pocket.gffLaw_congr fun z hz => (add_zero _).trans (hm z hz))

/-! ### 1. Disintegration utility for `Given` -/

/-- General Fubini/disintegration identity from `Given P F G K`: for any measurable `f : X × Y → ℝ≥0∞`,
`∫⁻ ω, f (F ω, G ω) ∂P = ∫⁻ ω, (∫⁻ y, f (F ω, y) ∂K (F ω)) ∂P`. -/
theorem lintegral_comp_of_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (F ω, G ω) ∂P = ∫⁻ ω, (∫⁻ y, f (F ω, y) ∂K (F ω)) ∂P := by
  by_cases hP0 : P = 0
  · simp [hP0]
  have hF := hG.1
  have hGm := hG.2.1
  have hKm := hG.2.2.1
  have hKprob := hG.2.2.2.1
  have hrect := hG.2.2.2.2
  let F' := hF.mk F
  let G' := hGm.mk G
  have hF'm : Measurable F' := hF.measurable_mk
  have hG'm : Measurable G' := hGm.measurable_mk
  have hF'ae : F =ᵐ[P] F' := hF.ae_eq_mk
  have hG'ae : G =ᵐ[P] G' := hGm.ae_eq_mk
  have hmap_eq : P.map F = P.map F' := Measure.map_congr hF'ae
  have hKm' : AEMeasurable K (P.map F') := hmap_eq ▸ hKm
  let K' := hKm'.mk K
  have hK'm : Measurable K' := hKm'.measurable_mk
  have hK'ae : K =ᵐ[P.map F'] K' := hKm'.ae_eq_mk
  have hK'prob : ∀ᵐ x ∂P.map F', IsProbabilityMeasure (K' x) := by
    filter_upwards [hmap_eq ▸ hKprob, hK'ae] with x h1 h2
    rwa [← h2]
  -- Pick a fallback probability measure `μ₀ : Measure Y` from the non-null measure `P.map F'`!
  have hPF_ne : P.map F' ≠ 0 := by
    intro h0
    have : P univ = 0 := by
      have := congrArg (fun m : Measure X => m univ) h0
      rw [Measure.map_apply hF'm MeasurableSet.univ, preimage_univ] at this
      exact this
    exact hP0 (Measure.measure_univ_eq_zero.1 this)
  have hex_prob : ∃ x₀ : X, IsProbabilityMeasure (K' x₀) := by
    by_contra hnone; push_neg at hnone
    have hnull : (P.map F') univ = 0 := by
      have : ∀ᵐ x ∂P.map F', False := hK'prob.mono fun x hx => hnone x hx
      rw [ae_iff] at this; simpa using this
    exact hPF_ne (Measure.measure_univ_eq_zero.1 hnull)
  obtain ⟨x₀, hx₀⟩ := hex_prob
  -- Define a genuine `IsMarkovKernel` `κ : Kernel X Y` agreeing with `K` a.e. under `P.map F'`!
  let S_prob : Set X := {x | K' x univ = 1}
  have hS_m : MeasurableSet S_prob :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hK'm) measurable_const
  let κ_fn : X → Measure Y := fun x => if x ∈ S_prob then K' x else K' x₀
  have hκ_m : Measurable κ_fn := Measurable.ite hS_m hK'm measurable_const
  let κ : ProbabilityTheory.Kernel X Y := ⟨κ_fn, hκ_m⟩
  haveI : ProbabilityTheory.IsMarkovKernel κ := ⟨fun x => ⟨by
    show κ_fn x univ = 1
    dsimp only [κ_fn]; split_ifs with hx
    · exact hx
    · exact hx₀.measure_univ⟩⟩
  have hκ_ae : ∀ᵐ x ∂P.map F', κ x = K x := by
    filter_upwards [hK'prob, hK'ae] with x h1 h2
    have hxS : x ∈ S_prob := h1.measure_univ
    show κ_fn x = K x
    simp [κ_fn, hxS, h2]
  -- Compare `μ_joint = P.map (fun ω => (F' ω, G' ω))` with `ν_joint = (P.map F').compProd κ`!
  haveI : IsFiniteMeasure (P.map F') := Measure.isFiniteMeasure_map P F'
  haveI : IsFiniteMeasure (P.map (fun ω => (F' ω, G' ω))) :=
    Measure.isFiniteMeasure_map P (fun ω => (F' ω, G' ω))
  have hjoint_eq : P.map (fun ω => (F' ω, G' ω)) = (P.map F').compProd κ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hF'm.prodMk hG'm) (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have hpre_ae : (fun ω => F' ω ∈ A ∧ G' ω ∈ B) =ᵐ[P] (fun ω => F ω ∈ A ∧ G ω ∈ B) := by
      filter_upwards [hF'ae, hG'ae] with ω h1 h2; simp [h1, h2]
    have h1 : P ((fun ω => (F' ω, G' ω)) ⁻¹' (A ×ˢ B)) = P {ω | F ω ∈ A ∧ G ω ∈ B} :=
      measure_congr hpre_ae
    rw [h1, hrect A B hA hB]
    have h2 : ∫⁻ x in A, κ x B ∂P.map F' = ∫⁻ ω in F' ⁻¹' A, κ (F' ω) B ∂P :=
      setLIntegral_map hA ((Measure.measurable_coe hB).comp hκ_m) hF'm
    rw [h2]
    have hset_ae : (F ⁻¹' A : Set Ω) =ᵐ[P] (F' ⁻¹' A : Set Ω) := by
      filter_upwards [hF'ae] with ω h1; show (F ω ∈ A) = (F' ω ∈ A); rw [h1]
    rw [setLIntegral_congr hset_ae]
    refine setLIntegral_congr_fun_ae (hF'm hA) ?_
    have hκ_P : ∀ᵐ ω ∂P, κ (F' ω) = K (F' ω) := ae_of_ae_map hF'm.aemeasurable hκ_ae
    filter_upwards [hκ_P, hF'ae] with ω h1 h2 _
    rw [h1, h2]
  -- Now evaluate both sides via `hjoint_eq` and `Measure.lintegral_compProd`!
  have hLHS : ∫⁻ ω, f (F ω, G ω) ∂P = ∫⁻ p, f p ∂(P.map (fun ω => (F' ω, G' ω))) := by
    rw [lintegral_map hf (hF'm.prodMk hG'm)]
    refine lintegral_congr_ae ?_
    filter_upwards [hF'ae, hG'ae] with ω h1 h2; rw [h1, h2]
  rw [hLHS, hjoint_eq, Measure.lintegral_compProd hf]
  rw [lintegral_map (hf.lintegral_kernel_prod_right') hF'm]
  refine lintegral_congr_ae ?_
  have hκ_P : ∀ᵐ ω ∂P, κ (F' ω) = K (F' ω) := ae_of_ae_map hF'm.aemeasurable hκ_ae
  filter_upwards [hκ_P, hF'ae] with ω h1 h2
  rw [h1, h2]

/-- Pushing `Given` forward through a deterministic fiberwise measurable map `T : X → Y → Z`
whose fiber pushforwards match `K' (φ x)`. -/
theorem given_map_deterministic {Ω X Y X' Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K)
    {φ : X → X'} (hφ : Measurable φ)
    {T : X → Y → Z} (hT : Measurable (Function.uncurry T))
    {K' : X' → Measure Z} (hK'm : AEMeasurable K' (P.map (φ ∘ F)))
    (hK'prob : ∀ᵐ x' ∂P.map (φ ∘ F), IsProbabilityMeasure (K' x'))
    (hlaw : ∀ᵐ ω ∂P, (K (F ω)).map (T (F ω)) = K' (φ (F ω))) :
    Given P (φ ∘ F) (fun ω => T (F ω) (G ω)) K' := by
  have hF' : AEMeasurable (φ ∘ F) P := hφ.comp_aemeasurable hG.1
  have hG' : AEMeasurable (fun ω => T (F ω) (G ω)) P :=
    hT.comp_aemeasurable (hG.1.prodMk hG.2.1)
  refine ⟨hF', hG', hK'm, hK'prob, fun A B hA hB => ?_⟩
  have hset_m : MeasurableSet ((φ ⁻¹' A) ×ˢ univ ∩ (Function.uncurry T ⁻¹' B)) :=
    ((hφ hA).prod MeasurableSet.univ).inter (hT hB)
  have h1 : P {ω | φ (F ω) ∈ A ∧ T (F ω) (G ω) ∈ B} =
      ∫⁻ ω, ((φ ⁻¹' A) ×ˢ univ ∩ (Function.uncurry T ⁻¹' B)).indicator 1 (F ω, G ω) ∂P := by
    have hpre : (fun ω => (F ω, G ω)) ⁻¹' ((φ ⁻¹' A) ×ˢ univ ∩ (Function.uncurry T ⁻¹' B)) =
        {ω | φ (F ω) ∈ A ∧ T (F ω) (G ω) ∈ B} := by ext ω; simp
    rw [← hpre]
    have hind : (fun ω => (((φ ⁻¹' A) ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)).indicator (1 : X × Y → ℝ≥0∞) (F ω, G ω)) =
        ((fun ω => (F ω, G ω)) ⁻¹' (((φ ⁻¹' A) ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B))).indicator 1 :=
      funext fun ω => indicator_one_congr Iff.rfl
    rw [hind, lintegral_indicator_one_of_nullMeasurableSet ((hG.1.prodMk hG.2.1).nullMeasurable hset_m)]
  show P {ω | φ (F ω) ∈ A ∧ T (F ω) (G ω) ∈ B} = _
  have hS1 : Measurable (((φ ⁻¹' A) ×ˢ univ ∩ (Function.uncurry T ⁻¹' B)).indicator (1 : X × Y → ℝ≥0∞)) :=
    measurable_const.indicator hset_m
  rw [h1, lintegral_comp_of_given hG hS1]
  have hae : ∀ᵐ ω ∂P, (K (F ω)).map (T (F ω)) = K' (φ (F ω)) := hlaw
  have heq : (fun ω => ∫⁻ y, ((φ ⁻¹' A) ×ˢ univ ∩ (Function.uncurry T ⁻¹' B)).indicator 1 (F ω, y) ∂K (F ω)) =ᵐ[P]
      ((φ ∘ F) ⁻¹' A).indicator (fun ω => K' (φ (F ω)) B) := by
    filter_upwards [hae] with ω hω
    show ∫⁻ y, (((φ ⁻¹' A) ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)).indicator (1 : X × Y → ℝ≥0∞) (F ω, y) ∂K (F ω) =
      ((φ ∘ F) ⁻¹' A).indicator (fun ω => K' (φ (F ω)) B) ω
    have hTω : Measurable (T (F ω)) := hT.comp measurable_prodMk_left
    by_cases hAω : φ (F ω) ∈ A
    · rw [Set.indicator_of_mem (show ω ∈ (φ ∘ F) ⁻¹' A from hAω)]
      have hpre : (fun y => (((φ ⁻¹' A) ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)).indicator (1 : X × Y → ℝ≥0∞) (F ω, y)) =
          (T (F ω) ⁻¹' B).indicator (1 : Y → ℝ≥0∞) :=
        funext fun y => indicator_one_congr ⟨fun h => h.2, fun h => ⟨⟨hAω, mem_univ _⟩, h⟩⟩
      rw [hpre, lintegral_indicator_one (hTω hB), ← Measure.map_apply hTω hB, hω]
    · rw [Set.indicator_of_notMem (show ω ∉ (φ ∘ F) ⁻¹' A from hAω)]
      have h0 : (fun y => (((φ ⁻¹' A) ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)).indicator (1 : X × Y → ℝ≥0∞) (F ω, y)) =
          fun _ => 0 := funext fun y => Set.indicator_of_notMem (fun h => hAω h.1.1) _
      rw [h0, lintegral_zero]
  exact (lintegral_congr_ae heq).trans (lintegral_indicator₀ (hF'.nullMeasurable hA) _)

/-- Restricting a `Given P F G K` to a measurable event `E` determined by `F` (`E = F ⁻¹' S`)
preserves `Given` on `P.restrict E`. -/
theorem given_restrict_preimage {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {S : Set X} (hS : MeasurableSet S) :
    Given (P.restrict (F ⁻¹' S)) F G K := by
  have hF : AEMeasurable F (P.restrict (F ⁻¹' S)) := hG.1.mono_measure Measure.restrict_le_self
  have hGm : AEMeasurable G (P.restrict (F ⁻¹' S)) := hG.2.1.mono_measure Measure.restrict_le_self
  have hmap_le : (P.restrict (F ⁻¹' S)).map F ≤ P.map F :=
    Measure.le_iff.2 fun T hT => by
      rw [Measure.map_apply_of_aemeasurable hF hT, Measure.map_apply_of_aemeasurable hG.1 hT]
      exact Measure.restrict_le_self _
  refine ⟨hF, hGm, hG.2.2.1.mono_measure hmap_le, hG.2.2.2.1.filter_mono (ae_mono hmap_le),
    fun A B hA hB => ?_⟩
  rw [Measure.restrict_apply₀' (hG.1.nullMeasurable hS)]
  have h1 := hG.2.2.2.2 (A ∩ S) B (hA.inter hS) hB
  have heq_set : {ω | F ω ∈ A ∧ G ω ∈ B} ∩ F ⁻¹' S = {ω | F ω ∈ A ∩ S ∧ G ω ∈ B} := by
    ext ω; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [heq_set, Measure.restrict_restrict₀' (hG.1.nullMeasurable hS)]
  exact h1

/-- Congruence of `Given` under a.e. equality of `F` and `G`. -/
theorem given_congr_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F F' : Ω → X} {G G' : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) (hF : F =ᵐ[P] F') (hGe : G =ᵐ[P] G') :
    Given P F' G' K := by
  have hmap : P.map F' = P.map F := Measure.map_congr hF.symm
  refine ⟨hG.1.congr hF, hG.2.1.congr hGe, hmap ▸ hG.2.2.1, hmap ▸ hG.2.2.2.1, fun A B hA hB => ?_⟩
  have h1 : {ω | F' ω ∈ A ∧ G' ω ∈ B} =ᵐ[P] {ω | F ω ∈ A ∧ G ω ∈ B} := by
    filter_upwards [hF, hGe] with ω h1 h2; exact propext (by simp [h1, h2])
  have h2 : (F' ⁻¹' A : Set Ω) =ᵐ[P] (F ⁻¹' A : Set Ω) := by
    filter_upwards [hF] with ω h1; exact propext (by simp [h1])
  rw [measure_congr h1, hG.2.2.2.2 A B hA hB, setLIntegral_congr h2]
  exact lintegral_congr_ae (ae_restrict_of_ae (hF.mono fun ω h => congrArg (fun x => K x B) h))

/-- Any `E_n = {done_n = false}` carrying a `Given` with `hGn` is `NullMeasurableSet` when `done_n` is
`AEMeasurable` on `P` (via `hcode_ae`). -/
theorem nullMeasurableSet_done_false {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → Pass} {n : ℕ}
    (hdone_ae : AEMeasurable (fun ω => ((F ω).cursor n).done) P) :
    NullMeasurableSet {ω | ((F ω).cursor n).done = false} P :=
  hdone_ae.nullMeasurable (measurableSet_singleton false)

/-- Countable dense enumeration of `ℚ × ℚ₊` in `QuantumZipper.H`. -/
def qH (m : ℕ) : ℂ :=
  ((Encodable.decode (α := ℚ) (Nat.unpair m).1 |>.getD 0 : ℚ) : ℝ) +
  (((posRat (Nat.unpair m).2 : ℝ) : ℂ) * Complex.I)

theorem qH_mem_H (m : ℕ) : qH m ∈ QuantumZipper.H := by
  show 0 < (qH m).im
  simp [qH, posRat_pos]

theorem exists_qH_near {w : ℂ} (hw : w ∈ QuantumZipper.H) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, ‖qH m - w‖ < r := by
  let ε := min (r / 2) (w.im / 2)
  have hε : 0 < ε := lt_min (by positivity) (by have : 0 < w.im := hw; positivity)
  obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show w.re < w.re + ε by linarith)
  obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show w.im < w.im + ε by linarith)
  have hqy_pos : (0 : ℚ) < qy := by
    have : (0 : ℝ) < (qy : ℝ) := by have : 0 < w.im := hw; linarith
    exact_mod_cast this
  let a := qy.num.toNat - 1; let b := qy.den - 1
  have hqy_eq : posRat (Nat.pair a b) = (qy : ℝ) := by
    have hnum : 0 < qy.num := Rat.num_pos.2 hqy_pos
    have hden : 0 < qy.den := qy.pos
    have ha : (a : ℝ) + 1 = (qy.num : ℝ) := by
      dsimp only [a]; have : 1 ≤ qy.num.toNat := by omega
      rw [← Nat.cast_add_one, Nat.sub_add_cancel this, ← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
    have hb : (b : ℝ) + 1 = (qy.den : ℝ) := by
      dsimp only [b]; have : 1 ≤ qy.den := hden
      rw [← Nat.cast_add_one, Nat.sub_add_cancel this]
    unfold posRat; rw [Nat.unpair_pair, ha, hb, ← Rat.cast_def]
  let m := Nat.pair (Encodable.encode qx) (Nat.pair a b)
  refine ⟨m, ?_⟩
  have hqm : qH m = ((qx : ℝ) : ℂ) + ((qy : ℝ) : ℂ) * Complex.I := by
    simp [qH, m, Nat.unpair_pair, Encodable.encodek, hqy_eq]
  rw [hqm]
  have h1 : ‖(((qx : ℝ) : ℂ) + ((qy : ℝ) : ℂ) * Complex.I) - w‖ ≤ |(qx : ℝ) - w.re| + |(qy : ℝ) - w.im| := by
    have heq : (((qx : ℝ) : ℂ) + ((qy : ℝ) : ℂ) * Complex.I) - w =
        (((qx : ℝ) - w.re : ℝ) : ℂ) + (((qy : ℝ) - w.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [heq]
    calc ‖(((qx : ℝ) - w.re : ℝ) : ℂ) + (((qy : ℝ) - w.im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((qx : ℝ) - w.re : ℝ) : ℂ)‖ + ‖(((qy : ℝ) - w.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(qx : ℝ) - w.re| + |(qy : ℝ) - w.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |(qx : ℝ) - w.re| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have h3 : |(qy : ℝ) - w.im| < ε := by rw [abs_of_pos (by linarith)]; linarith
  linarith [min_le_left (r / 2) (w.im / 2)]

/-- Borel measurable extractor `invAtI (g₁, g₂) = (lam_s, y₀)` solving
`g₂ (pt I) = g₁ (pt (y₀ + lam_s * I))` from two chart codes `g₁, g₂ : C(K, Sph)`! -/
def invAtI (p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph)) : ℝ × ℝ :=
  letI := CurveBorel.sphMetric
  let pick : ℕ → ℕ := fun n =>
    sInf {m : ℕ | dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
      (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}
  let w : ℂ := limUnder atTop fun n => qH (pick n)
  (w.im, w.re)

theorem measurable_invAtI : Measurable invAtI := by
  letI := CurveBorel.sphMetric
  haveI := CurveBorel.sph_secondCountable
  haveI := PathMeasurable.sph_borel
  have hpick : ∀ n : ℕ, Measurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
      sInf {m : ℕ | dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
        (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)} := fun n => by
    refine measurable_sInf_nat (S := fun (p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph)) (m : ℕ) =>
      dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
        (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)) fun m => ?_
    have h1 : Measurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
        p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩ :=
      (ContinuousMap.measurable_eval _).comp measurable_fst
    have h2 : Measurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
        p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩ :=
      (ContinuousMap.measurable_eval _).comp measurable_snd
    exact measurableSet_lt (h1.dist h2) measurable_const
  have hq : ∀ n : ℕ, StronglyMeasurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
      qH (sInf {m : ℕ | dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
        (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}) := fun n =>
    ((measurable_of_countable qH).comp (hpick n)).stronglyMeasurable
  have hw_m : Measurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
      limUnder atTop fun n : ℕ => qH (sInf {m : ℕ | dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
        (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}) :=
    (StronglyMeasurable.limUnder (l := (atTop : Filter ℕ)) hq).measurable
  exact (Complex.continuous_im.measurable.comp hw_m).prodMk (Complex.continuous_re.measurable.comp hw_m)

theorem invAtI_eq {g₁ g₂ : C(N42_1ChartRead.K, Sph)} {f₁ f₂ : SphereMap}
    {lam_s y₀ : ℝ} (hlam : 0 < lam_s)
    (hg₁ : ∀ z : N42_1ChartRead.K, g₁ z = f₁ z)
    (hg₂ : ∀ z : N42_1ChartRead.K, g₂ z = f₂ z)
    (hdiff₁ : DifferentiableOn ℂ (localCoord f₁) QuantumZipper.H)
    (hinj₁ : InjOn (localCoord f₁) QuantumZipper.H)
    (hfin₁ : ∀ z ∈ QuantumZipper.H, f₁ (pt z) ≠ pole)
    (hfin₂ : f₂ (pt Complex.I) ≠ pole)
    (hfac : ∀ z ∈ QuantumZipper.H, localCoord f₂ z = localCoord f₁ ((lam_s : ℂ) * z + (y₀ : ℂ))) :
    invAtI (g₁, g₂) = (lam_s, y₀) := by
  letI := CurveBorel.sphMetric
  let w₀ : ℂ := (lam_s : ℂ) * Complex.I + (y₀ : ℂ)
  have hw₀_H : w₀ ∈ QuantumZipper.H := by show 0 < w₀.im; simp [w₀, hlam]
  have hI_H : Complex.I ∈ QuantumZipper.H := by show 0 < Complex.I.im; simp
  have hf_eq : g₂ ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩ = g₁ ⟨pt w₀, N1_1.pt_mem_cl (le_of_lt hw₀_H)⟩ := by
    rw [hg₂, hg₁, (N17_2Chart.pt_value hfin₂).symm, (N17_2Chart.pt_value (hfin₁ w₀ hw₀_H)).symm]
    exact congrArg pt (hfac Complex.I hI_H)
  have hne : ∀ n : ℕ, {m : ℕ | dist (g₁ ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
      (g₂ ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}.Nonempty := fun n => by
    have htend : Tendsto (fun z : ℂ => g₁ ⟨pt (if 0 ≤ z.im then z else w₀),
        N1_1.pt_mem_cl (by split_ifs with h; exact h; exact le_of_lt hw₀_H)⟩) (𝓝 w₀)
        (𝓝 (g₂ ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩)) := by
      rw [hf_eq]
      have hmap : ContinuousAt (fun z : ℂ => (⟨pt (if 0 ≤ z.im then z else w₀),
          N1_1.pt_mem_cl (by split_ifs with h; exact h; exact le_of_lt hw₀_H)⟩ : N42_1ChartRead.K)) w₀ := by
        have hev : (fun z : ℂ => (⟨pt (if 0 ≤ z.im then z else w₀),
            N1_1.pt_mem_cl (by split_ifs with h; exact h; exact le_of_lt hw₀_H)⟩ : N42_1ChartRead.K)) =ᶠ[𝓝 w₀]
            fun z : ℂ => ⟨pt (Complex.mk z.re (max z.im 0)), N1_1.pt_mem_cl (by simp)⟩ := by
          filter_upwards [N1_1.isOpen_H.mem_nhds hw₀_H] with z hz
          have h0 : 0 ≤ z.im := le_of_lt hz
          refine Subtype.ext (congrArg pt ?_)
          rw [if_pos h0]; exact Complex.ext rfl (by simp [max_eq_left h0])
        refine ContinuousAt.congr ?_ hev.symm
        have hc : Continuous fun z : ℂ => Complex.mk z.re (max z.im 0) := by
          have he : (fun z : ℂ => Complex.mk z.re (max z.im 0)) =
              fun z : ℂ => ((z.re : ℝ) : ℂ) + ((max z.im 0 : ℝ) : ℂ) * Complex.I :=
            funext fun z => Complex.ext (by simp) (by simp)
          rw [he]
          exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
            ((Complex.continuous_ofReal.comp (Complex.continuous_im.max continuous_const)).mul continuous_const)
        exact (Continuous.subtype_mk (N1_1.continuous_pt.comp hc) _).continuousAt
      have hv : g₁ ⟨pt (if 0 ≤ w₀.im then w₀ else w₀),
          N1_1.pt_mem_cl (by split_ifs with h; exact h; exact le_of_lt hw₀_H)⟩ =
          g₁ ⟨pt w₀, N1_1.pt_mem_cl (le_of_lt hw₀_H)⟩ :=
        congrArg g₁ (Subtype.ext (congrArg pt (ite_self w₀)))
      rw [← hv]
      exact g₁.continuous.continuousAt.comp hmap
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      (Filter.inter_mem (htend (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))) (N1_1.isOpen_H.mem_nhds hw₀_H))
    obtain ⟨m, hm⟩ := exists_qH_near hw₀_H hr
    refine ⟨m, ?_⟩
    have h1 := (hball (by rwa [dist_eq_norm])).1
    have him : 0 ≤ (qH m).im := le_of_lt (qH_mem_H m)
    simpa [Metric.mem_ball, him] using h1
  let pick : ℕ → ℕ := fun n =>
    sInf {m : ℕ | dist (g₁ ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
      (g₂ ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}
  have hpick_tend_sph : Tendsto (fun n => g₁ ⟨pt (qH (pick n)), N1_1.pt_mem_cl (le_of_lt (qH_mem_H (pick n)))⟩)
      atTop (𝓝 (f₁ (pt w₀))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have hmem : dist (g₁ ⟨pt (qH (pick n)), N1_1.pt_mem_cl (le_of_lt (qH_mem_H (pick n)))⟩)
        (g₂ ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1) := Nat.sInf_mem (hne n)
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have e : g₁ ⟨pt w₀, N1_1.pt_mem_cl (le_of_lt hw₀_H)⟩ = f₁ (pt w₀) := hg₁ _
    rw [hf_eq, e] at hmem
    exact (hmem.trans_le hle).trans hN
  have hpick_tend_val : Tendsto (fun n => localCoord f₁ (qH (pick n))) atTop (𝓝 (localCoord f₁ w₀)) := by
    have hv := (N4_5.continuousAt_value (hfin₁ w₀ hw₀_H)).tendsto.comp hpick_tend_sph
    exact hv.congr fun n => congrArg value (hg₁ _)
  have hbij : SupercriticalConformalCovariance.IsConformalBijection (localCoord f₁) QuantumZipper.H (localCoord f₁ '' QuantumZipper.H) :=
    ⟨hdiff₁, hinj₁.bijOn_image⟩
  have hinv := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hbij
  have hopen_img : IsOpen (localCoord f₁ '' QuantumZipper.H) :=
    SmallGammaGeodesics.CC.isOpen_image_conf N1_1.isOpen_H hdiff₁ hinj₁
  have hpick_tend_w₀ : Tendsto (fun n => qH (pick n)) atTop (𝓝 w₀) := by
    have hinv_at := (hinv.1.continuousOn _ (mem_image_of_mem _ hw₀_H)).continuousAt (hopen_img.mem_nhds (mem_image_of_mem _ hw₀_H))
    have hcomp := hinv_at.tendsto.comp hpick_tend_val
    rw [hinj₁.leftInvOn_invFunOn hw₀_H] at hcomp
    exact hcomp.congr fun n => hinj₁.leftInvOn_invFunOn (qH_mem_H (pick n))
  have hlim : limUnder atTop (fun n => qH (pick n)) = w₀ := hpick_tend_w₀.limUnder_eq
  unfold invAtI; dsimp only; rw [hlim]
  exact Prod.ext (by simp [w₀]) (by simp [w₀])

/-- Borel measurable real-affine field pullback `affPull (h, (a, b))`! -/
def affPull (p : HField × (ℝ × ℝ)) : HField :=
  pullAdd hWin (fun z => ((if 0 < p.2.1 then p.2.1 else 1 : ℝ) : ℂ) * z + (p.2.2 : ℂ)) (fun _ => 0) p.1

theorem measurable_affPull : Measurable affPull := by
  refine N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin)
    (f := fun q : ℝ × ℝ => fun z : ℂ => ((if 0 < q.1 then q.1 else 1 : ℝ) : ℂ) * z + (q.2 : ℂ))
    (g := fun _ _ => (0 : ℝ))
    (fun q => (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _))
    (fun q z₁ _ z₂ _ he => by
      have hpos : (0 : ℝ) < if 0 < q.1 then q.1 else 1 := by split_ifs with h; exact h; exact one_pos
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') (add_right_cancel he))
    (fun q z hz => by
      have hpos : (0 : ℝ) < if 0 < q.1 then q.1 else 1 := by split_ifs with h; exact h; exact one_pos
      show 0 < (((if 0 < q.1 then q.1 else 1 : ℝ) : ℂ) * z + (q.2 : ℂ)).im
      simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
      split_ifs with h
      · exact mul_pos h hz
      · exact hz)
    (fun z _ => ((Complex.continuous_ofReal.measurable.comp
      (Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_fst measurable_const)).mul
      measurable_const).add (Complex.continuous_ofReal.measurable.comp measurable_snd))
    (fun _ => continuousOn_const) (fun _ _ => measurable_const)

theorem affPull_eq {l y : ℝ} (hl : 0 < l) (h : HField) :
    affPull (h, (l, y)) = pullAdd hWin (fun z => (l : ℂ) * z + (y : ℂ)) (fun _ => 0) h := by
  show pullAdd hWin (fun z => ((if 0 < l then l else 1 : ℝ) : ℂ) * z + (y : ℂ)) (fun _ => 0) h = _
  rw [if_pos hl]

/-! ### 1b. Coded observables on one terminal slice -/

attribute [local irreducible] N7_3Geometry.remCode N7_3Pocket.wallChartAt sampleStage N62_4.activeCode
  N42_1WordReads.rewordC N42_1RecordOperations.compCode N42_1RecordOperations.mapCurve
  N42_1StageChartCode.chartCode invAtI affPull

section SliceCodes

variable {X : Type}

/-- Observation of a pass at its `N`-th cursor. -/
def slFN (x : X) (p : Pass) (N : ℕ) : X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word := (x, p.history N, (p.cursor N).w)

def slC (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph)) (N : ℕ) (z : X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) : C(N42_1ChartRead.K, Sph) := T (z.2.1 N).2.2.2

def slSt (k : ℝ) (s : Side) (N : ℕ) (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph))
    (q : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) : CodedCursor × HField :=
  stepCode k s ((slC T N q.1, q.1.2.2, false, (q.1.2.1 N).1), q.2)

def slDone (k : ℝ) (s : Side) (N : ℕ) (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph))
    (q : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) : Bool := (slSt k s N T q).1.2.2.1

def slArc (k : ℝ) (s : Side) (N : ℕ) (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph))
    (q : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) : Curve := (slSt k s N T q).1.2.2.2

def slEnd (k : ℝ) (s : Side) (N : ℕ) (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph))
    (q : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) : ℕ → Curve × Word × Bool × (Sph → Sph) := fun i =>
  if i ≤ N then q.1.2.1 i else recordCode (slSt k s N T q).1

def slRem (k : ℝ) (s : Side) (N : ℕ) (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph)) (u_of : X → Wall)
    (q : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) : Wall := remCode s (u_of q.1.1) (slEnd k s N T q)

def slObs (k : ℝ) (s : Side) (N : ℕ) (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph)) (u_of : X → Wall)
    (q : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) : X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall :=
  (q.1.1, slEnd k s N T q, s, slRem k s N T u_of q)

def slRet (k : ℝ) (s : Side) (N : ℕ) (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph))
    (q : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) : C(N42_1ChartRead.K, Sph) :=
  N7_3Pocket.wallChartAt s.opp s.opp.sign (slArc k s N T q)

def slQ (k : ℝ) (s : Side) (q : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) : C(N42_1ChartRead.K, Sph) :=
  N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, q.1.2.2, q.2))))

def slNoise (k : ℝ) (s : Side) (N : ℕ) (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph)) (E : C(N42_1ChartRead.K, Sph) × HField → HField)
    (q : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) : HField :=
  if q.1.2.2.ready then
    affPull (E (slQ k s q, q.2), invAtI (N42_1RecordOperations.compCode (slC T N q.1, slQ k s q), slRet k s N T q))
  else affPull (q.2, invAtI (slC T N q.1, slRet k s N T q))

def slSL (k : ℝ) (s : Side) (N : ℕ) (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph)) (E : C(N42_1ChartRead.K, Sph) × HField → HField) (u_of : X → Wall)
    (A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall)) (B : Set HField) : Set ((X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) :=
  {q | slDone k s N T q = true ∧ slObs k s N T u_of q ∈ A ∧ slNoise k s N T E q ∈ B}

def slSR (k : ℝ) (s : Side) (N : ℕ) (T : (Sph → Sph) → C(N42_1ChartRead.K, Sph)) (u_of : X → Wall)
    (A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall)) : Set ((X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) :=
  {q | slDone k s N T q = true ∧ slObs k s N T u_of q ∈ A}

variable [MeasurableSpace X] {k : ℝ} {s : Side} {N : ℕ} {T : (Sph → Sph) → C(N42_1ChartRead.K, Sph)}
  {E : C(N42_1ChartRead.K, Sph) × HField → HField} {u_of : X → Wall}

theorem measurable_slC (hT : Measurable T) : Measurable (slC (X := X) T N) :=
  hT.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    ((measurable_pi_apply N).comp (measurable_fst.comp measurable_snd)))))

theorem measurable_slSt (hT : Measurable T) : Measurable (slSt (X := X) k s N T) :=
  (measurable_stepCode k s).comp
    ((((measurable_slC hT).comp measurable_fst).prodMk ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_const.prodMk (measurable_fst.comp ((measurable_pi_apply N).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))))))).prodMk measurable_snd)

theorem measurable_slDone (hT : Measurable T) : Measurable (slDone (X := X) k s N T) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp (measurable_slSt hT))))

theorem measurable_slArc (hT : Measurable T) : Measurable (slArc (X := X) k s N T) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp (measurable_slSt hT))))

theorem measurable_slEnd (hT : Measurable T) : Measurable (slEnd (X := X) k s N T) :=
  measurable_pi_iff.2 fun i => by
    by_cases hi : i ≤ N
    · simp only [slEnd, hi, ↓reduceIte]
      exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    · simp only [slEnd, hi, ↓reduceIte]
      exact measurable_recordCode.comp (measurable_fst.comp (measurable_slSt hT))

theorem measurable_slRem (hT : Measurable T) (hu : Measurable u_of) : Measurable (slRem k s N T u_of) :=
  Measurable.comp (g := fun r : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) => remCode s r.1 r.2)
    (f := fun q : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField => (u_of q.1.1, slEnd k s N T q))
    (measurable_remCode_joint s) ((hu.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_slEnd hT))

theorem measurable_slObs (hT : Measurable T) (hu : Measurable u_of) : Measurable (slObs k s N T u_of) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_slEnd hT).prodMk (measurable_const.prodMk (measurable_slRem hT hu)))

theorem measurable_slRet (hT : Measurable T) : Measurable (slRet (X := X) k s N T) :=
  (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp (measurable_slArc hT)

theorem measurable_slQ : Measurable (slQ (X := X) k s) :=
  (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp (PathMeasurable.measurable_path'.comp
    (sampler_sampleStage.1.comp (measurable_const.prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))))

theorem measurable_slNoise (hT : Measurable T) (hE : Measurable E) : Measurable (slNoise (X := X) k s N T E) :=
  Measurable.ite (N7_3Base.measurableSet_word_ready.preimage (measurable_snd.comp (measurable_snd.comp measurable_fst)))
    (measurable_affPull.comp ((hE.comp (measurable_slQ.prodMk measurable_snd)).prodMk
      (measurable_invAtI.comp ((N42_1RecordOperations.measurable_compCode.comp
        (((measurable_slC hT).comp measurable_fst).prodMk measurable_slQ)).prodMk (measurable_slRet hT)))))
    (measurable_affPull.comp (measurable_snd.prodMk
      (measurable_invAtI.comp (((measurable_slC hT).comp measurable_fst).prodMk (measurable_slRet hT)))))

theorem measurableSet_slSL (hT : Measurable T) (hE : Measurable E) (hu : Measurable u_of)
    {A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall)} {B : Set HField} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (slSL k s N T E u_of A B) :=
  (measurableSet_eq_fun (measurable_slDone hT) measurable_const).inter
    ((measurable_slObs hT hu hA).inter (measurable_slNoise hT hE hB))

theorem measurableSet_slSR (hT : Measurable T) (hu : Measurable u_of)
    {A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall)} (hA : MeasurableSet A) :
    MeasurableSet (slSR k s N T u_of A) :=
  (measurableSet_eq_fun (measurable_slDone hT) measurable_const).inter (measurable_slObs hT hu hA)

end SliceCodes

section SliceSample

variable {X : Type} {k : ℝ} {s : Side} {N : ℕ} {T : (Sph → Sph) → C(N42_1ChartRead.K, Sph)}
  {E : C(N42_1ChartRead.K, Sph) × HField → HField} {u_of : X → Wall} {x : X} {p : Pass}

theorem slC_chart (hT : ∀ f : Sph → Sph, ContinuousOn f (closure half) → ∀ z : N42_1ChartRead.K, T f z = f z)
    (hc : ContinuousOn (p.cursor N).chart (closure half)) (z : N42_1ChartRead.K) :
    slC T N (slFN x p N) z = (p.cursor N).chart z :=
  (hT _ (history_chart_continuousOn hc) z).trans (history_chart z)

/-- The coded step is evaluated at the actual past. -/
theorem slSt_eq (y : HField) : slSt k s N T (slFN x p N, y) =
    stepCode k s ((slC T N (slFN x p N), (p.cursor N).w, false, (p.cursor N).past), y) :=
  congrArg (fun q => stepCode k s ((slC T N (slFN x p N), (p.cursor N).w, false, q), y)) history_past

/-- A terminal step whose coded state is explicit reads the whole end history. -/
theorem slEnd_read {y : HField} {d : Curve} (hcur : p.cursor (N + 1) = (p.cursor N).complete d)
    (hcN : ∀ z : N42_1ChartRead.K, slC T N (slFN x p N) z = (p.cursor N).chart z)
    (hst : slSt k s N T (slFN x p N, y) = ((slC T N (slFN x p N), (p.cursor N).w, true,
      (p.cursor N).past.join (d.map (p.cursor N).chart)), y)) :
    slEnd k s N T (slFN x p N, y) = p.endHistory := by
  have hd1 : (p.cursor (N + 1)).done = true := congrArg Cursor.done hcur
  funext i
  show (if i ≤ N then p.history N i else recordCode (slSt k s N T (slFN x p N, y)).1) = (p.cursor i).record
  by_cases hi : i ≤ N
  · rw [if_pos hi]
    show (p.cursor (min i N)).record = _
    rw [min_eq_left hi]
  · rw [if_neg hi, hst, cursor_stay hd1 (show N + 1 ≤ i by omega), hcur]
    exact recordCode_eq (c := (p.cursor N).complete d) rfl rfl rfl hcN

set_option maxHeartbeats 3200000 in
/-- On the actual sample the coded observables are the pass observables. -/
theorem slice_match (hk : ordinary k)
    (hT : ∀ f : Sph → Sph, ContinuousOn f (closure half) → ∀ z : N42_1ChartRead.K, T f z = f z)
    (hE : ∀ (p : Pocket) (c : Curve) (f : N7_3Pocket.BankMap), p.ofChord c → p.side = s.opp →
      EqOn (N7_3Pocket.fillChart f) p.chart (closure half) → ∀ H, E (f, H) = p.inPocket k H)
    (hpk : p.k = k) (hps : p.side = s) (hdata : p.data = u_of x) (hval : p.data.valid) (htermω : p.terminates)
    (hgN : CursorGeom k s p.data p.field (p.cursor N)) (hndN : (p.cursor N).done = false)
    (hgD : CursorGeom k s p.data p.field (p.cursor (N + 1)))
    (hrN : (p.cursor N).done = false → (p.cursor N).w.ready →
      let a := sampleStage (k, (p.cursor N).w, (p.cursor N).h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole)) :
    (slDone k s N T (slFN x p N, (p.cursor N).h) = true ↔ (p.cursor (N + 1)).done = true) ∧
    ((p.cursor (N + 1)).done = true →
      slEnd k s N T (slFN x p N, (p.cursor N).h) = p.endHistory ∧
      slRem k s N T u_of (slFN x p N, (p.cursor N).h) = p.remaining ∧
      slNoise k s N T E (slFN x p N, (p.cursor N).h) = p.noise) := by
  obtain ⟨_, _, _, hcontN, hmapsN, hdiffN, hinjN, hdomN, hpoleN, _⟩ := hgN.chart_spec hndN
  have hcN := slC_chart (x := x) hT hcontN
  -- Check `slSt k s N T (slFN x p N, cN.h)` matches `p.cursor (N + 1)`!
  have hstep_cur : p.cursor (N + 1) = (p.cursor N).step k s := by
    rw [cursor_succ, hpk, hps]
  have hst_done : slDone k s N T (slFN x p N, (p.cursor N).h) = (p.cursor (N + 1)).done := by
    rw [hstep_cur]
    show (slSt k s N T (slFN x p N, (p.cursor N).h)).1.2.2.1 = _
    rw [slSt_eq]
    by_cases hrdy : (p.cursor N).w.ready
    · by_cases htop : (sampleStage (k, (p.cursor N).w, (p.cursor N).h)).life = ⊤
      · rw [stepCode_top hrdy htop, step_top hndN hrdy htop]; rfl
      · rw [stepCode_notop hrdy htop]
        exact (Bool.eq_false_iff.2 fun h => htop (life_top_of_step_done hndN hrdy h)).symm
    · by_cases hE : (p.cursor N).w.sites s ∩ s.ray = ∅
      · rw [stepCode_empty hrdy hE, step_empty hndN hrdy hE]; rfl
      · rw [stepCode_nonempty hrdy hE]
        exact (Bool.eq_false_iff.2 fun h => hE (sites_empty_of_step_done hndN hrdy h)).symm
  refine ⟨by rw [hst_done], fun hdone1 => ?_⟩
  have hdone1' : ((p.cursor N).step k s).done = true := by rw [← hstep_cur]; exact hdone1
  have hlen : p.length = N + 1 := length_eq_of_step hndN hdone1
  have hgood := (pass_good_of_cursorGeom hk (hpk) hval htermω
    (by rw [hlen, hps]; exact hgD)).1
  -- The terminal piece `d` in either branch.
  obtain ⟨d, hcur, hst⟩ : ∃ d : Curve, p.cursor (N + 1) = (p.cursor N).complete d ∧
      slSt k s N T (slFN x p N, (p.cursor N).h) = ((slC T N (slFN x p N), (p.cursor N).w, true,
        (p.cursor N).past.join (d.map (p.cursor N).chart)), (p.cursor N).h) := by
    by_cases hrdy : (p.cursor N).w.ready
    · obtain ⟨hgen, _⟩ := hrN hndN hrdy
      have ha_top := life_top_of_step_done hndN hrdy hdone1'
      refine ⟨(sampleStage (k, (p.cursor N).w, (p.cursor N).h)).path,
        hstep_cur.trans (step_top hndN hrdy ha_top), ?_⟩
      rw [slSt_eq, stepCode_top hrdy ha_top,
        ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen),
        N42_1RecordOperations.mapCurve_eq hcontN hcN (path_in_closure_half hgen)]
    · have hE := sites_empty_of_step_done hndN hrdy hdone1'
      refine ⟨alongRay s, hstep_cur.trans (step_empty hndN hrdy hE), ?_⟩
      rw [slSt_eq, stepCode_empty hrdy hE,
        N42_1RecordOperations.mapCurve_eq hcontN hcN (N7_3Base.alongRay_trace_subset s)]
  have harc : p.arc = (p.cursor N).past.join (d.map (p.cursor N).chart) :=
    (congrArg (fun n => (p.cursor n).past) hlen).trans (congrArg Cursor.past hcur)
  have harc_st : slArc k s N T (slFN x p N, (p.cursor N).h) = p.arc :=
    (congrArg (fun st : CodedCursor × HField => st.1.2.2.2) hst).trans harc.symm
  have hend_eq : slEnd k s N T (slFN x p N, (p.cursor N).h) = p.endHistory :=
    slEnd_read hcur hcN hst
  have hrem_eq : slRem k s N T u_of (slFN x p N, (p.cursor N).h) = p.remaining := by
    show remCode s (u_of x) (slEnd k s N T (slFN x p N, (p.cursor N).h)) = _
    rw [hend_eq, ← hdata]
    exact remCode_eq_remaining (hps) rfl hgood
  have hspec : N9_8.ispec p.arc s.opp.sign p.retained := by
    rw [← hps]; exact (N7_3Pocket.full_ray_pocket hgood.2.2.1 hgood.2.1 hgood.2.2.2.1).1
  have hret_chart : ∀ z : N42_1ChartRead.K, slRet k s N T (slFN x p N, (p.cursor N).h) z = p.retained.chart z := by
    intro z
    show N7_3Pocket.wallChartAt s.opp s.opp.sign (slArc k s N T (slFN x p N, (p.cursor N).h)) z = _
    rw [harc_st]; exact wallChart_read hspec z
  have hI_H : Complex.I ∈ QuantumZipper.H := by show 0 < Complex.I.im; simp
  have hret_fin_I : p.retained.chart (pt Complex.I) ≠ pole := pocket_ne_pole hspec.1 hI_H
  refine ⟨hend_eq, hrem_eq, ?_⟩
  by_cases hrdy : (p.cursor N).w.ready
  · obtain ⟨hgen, hW, hW0, hasimp, hadisj, htop_fin⟩ := hrN hndN hrdy
    have ha_top := life_top_of_step_done hndN hrdy hdone1'
    have hachord : halfChord (sampleStage (k, (p.cursor N).w, (p.cursor N).h)).path :=
      ⟨N4_3Start.path_start hgen, htop_fin ha_top, path_in_closure_half hgen⟩
    obtain ⟨lam_s, y₀, hlam, hfac, hnoise_eq, _⟩ := terminal_active_affine hk (hpk) hval N hlen
      (by rw [hps]; exact hgN) (by rw [hps]; exact hgD) hndN hrdy
      ⟨hgen, hW, hW0, hasimp, hachord, by rw [hps]; exact hadisj⟩
    rw [hps] at hfac hnoise_eq
    set aN := sampleStage (k, (p.cursor N).w, (p.cursor N).h)
    set qN := incident aN.path s.opp.sign
    have hqfp := N7_3Pocket.full_ray_pocket hasimp hachord hadisj
    have hqof : qN.ofChord aN.path := hqfp.1.1
    have hqpf := N4_5J.pocket_facts hqof
    have hq_spec : N9_8.ispec aN.path s.opp.sign qN := hqfp.1
    have hraw : Curve.ofRaw (PathMeasurable.raw aN) = aN.path :=
      (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)).symm
    have hqcode : slQ k s (slFN x p N, (p.cursor N).h) =
        N7_3Pocket.wallChartAt s.opp s.opp.sign aN.path :=
      congrArg (N7_3Pocket.wallChartAt s.opp s.opp.sign) hraw
    have hq_chart : ∀ z : N42_1ChartRead.K, slQ k s (slFN x p N, (p.cursor N).h) z = qN.chart z := fun z => by
      rw [hqcode]; exact wallChart_read hq_spec z
    have hq_maps : ∀ z : N42_1ChartRead.K, slQ k s (slFN x p N, (p.cursor N).h) z ∈ closure half := fun z => by
      rw [hq_chart z]; exact pocket_maps hqof z.2
    have hcomp_eq : ∀ z : N42_1ChartRead.K,
        N42_1RecordOperations.compCode (slC T N (slFN x p N), slQ k s (slFN x p N, (p.cursor N).h)) z =
        ((p.cursor N).chart ∘ qN.chart) z := fun z => by
      rw [N42_1RecordOperations.compCode_eq hq_maps z, hcN]
      exact congrArg (p.cursor N).chart (hq_chart z)
    have hcomp_lc : ∀ z ∈ QuantumZipper.H, localCoord ((p.cursor N).chart ∘ qN.chart) z =
        localCoord (p.cursor N).chart (localCoord qN.chart z) := fun z hz =>
      localCoord_comp (pocket_ne_pole hqof hz)
    have hinv_eq : invAtI (N42_1RecordOperations.compCode (slC T N (slFN x p N), slQ k s (slFN x p N, (p.cursor N).h)),
        slRet k s N T (slFN x p N, (p.cursor N).h)) = (lam_s, y₀) :=
      invAtI_eq hlam hcomp_eq hret_chart
        ((hdiffN.comp hqpf.1 hqpf.2.1).congr fun z hz => hcomp_lc z hz)
        (fun z₁ h1 z₂ h2 he => by
          rw [hcomp_lc z₁ h1, hcomp_lc z₂ h2] at he
          exact hqpf.2.2.1 h1 h2 (hinjN (hqpf.2.1 h1) (hqpf.2.1 h2) he))
        (fun z hz => by
          show (p.cursor N).chart (qN.chart (pt z)) ≠ pole
          rw [pocket_chart_pt hqof hz]; exact hgN.finite_on_cl hndN _ (le_of_lt (hqpf.2.1 hz)))
        hret_fin_I hfac
    have hpock_eq : E (slQ k s (slFN x p N, (p.cursor N).h), (p.cursor N).h) =
        qN.inPocket k (p.cursor N).h := by
      rw [hqcode]
      exact hE qN aN.path _ hqof hqfp.2.1
        (N7_3Pocket.wallChartAt_spec (sign_mem_ray _) hq_spec) _
    have e1 : slNoise k s N T E (slFN x p N, (p.cursor N).h) =
        affPull (E (slQ k s (slFN x p N, (p.cursor N).h), (p.cursor N).h),
          invAtI (N42_1RecordOperations.compCode (slC T N (slFN x p N), slQ k s (slFN x p N, (p.cursor N).h)),
            slRet k s N T (slFN x p N, (p.cursor N).h))) := if_pos hrdy
    rw [e1, hinv_eq, hpock_eq, affPull_eq hlam]
    exact hnoise_eq.symm
  · obtain ⟨lam_s, y₀, hlam, hfac, hnoise_eq, _⟩ := terminal_connect_affine hk (hpk) hval N hlen
      (by rw [hps]; exact hgN) (by rw [hps]; exact hgD) hndN hrdy
    have hinv_eq : invAtI (slC T N (slFN x p N), slRet k s N T (slFN x p N, (p.cursor N).h)) = (lam_s, y₀) :=
      invAtI_eq hlam hcN hret_chart hdiffN hinjN
        (fun z hz => hgN.finite_on_cl hndN z (le_of_lt hz)) hret_fin_I hfac
    have e1 : slNoise k s N T E (slFN x p N, (p.cursor N).h) =
        affPull ((p.cursor N).h, invAtI (slC T N (slFN x p N), slRet k s N T (slFN x p N, (p.cursor N).h))) :=
      if_neg hrdy
    rw [e1, hinv_eq, affPull_eq hlam]
    exact hnoise_eq.symm

/-! Stage-only observables of the terminal active step. -/

def saArc (C : C(N42_1ChartRead.K, Sph)) (q : Curve) (a : Stage) : Curve :=
  q.join (N42_1RecordOperations.mapCurve C (Curve.ofRaw (PathMeasurable.raw a)))

def saEnd (N : ℕ) (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) (C : C(N42_1ChartRead.K, Sph)) (w : Word) (q : Curve) (a : Stage) : ℕ → Curve × Word × Bool × (Sph → Sph) := fun i =>
  if i ≤ N then hist i else recordCode (C, w, true, saArc C q a)

def saRem (s : Side) (v : Wall) (N : ℕ) (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) (C : C(N42_1ChartRead.K, Sph)) (w : Word) (q : Curve) (a : Stage) : Wall :=
  remCode s v (saEnd N hist C w q a)

def saQ (s : Side) (a : Stage) : C(N42_1ChartRead.K, Sph) :=
  N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw a))

def saAff (s : Side) (C : C(N42_1ChartRead.K, Sph)) (q : Curve) (a : Stage) : ℝ × ℝ :=
  invAtI (N42_1RecordOperations.compCode (C, saQ s a), N7_3Pocket.wallChartAt s.opp s.opp.sign (saArc C q a))

def saMean (k : ℝ) (s : Side) (w : Word) (a : Stage) : ℂ → ℝ :=
  Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension
    ((incident a.path s.opp.sign).pocketHeights w k) ((incident a.path s.opp.sign).changes w))

/-- Borel kernel in the stage which equals the pocket law on every regular terminal sample. -/
def saK (k : ℝ) (s : Side) (v : Wall) (N : ℕ) (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) (C : C(N42_1ChartRead.K, Sph)) (w : Word) (q : Curve) (a : Stage) :
    Measure HField :=
  ((passWord k s (saRem s v N hist C w q a)).field k).map
    (fun h => affPull (h, ((saAff s C q a).1⁻¹, -(saAff s C q a).2 / (saAff s C q a).1)))

theorem measurable_affPull_left (c : ℝ × ℝ) : Measurable fun h : HField => affPull (h, c) :=
  measurable_affPull.comp (measurable_id.prodMk measurable_const)

theorem measurable_saArc (C : C(N42_1ChartRead.K, Sph)) (q : Curve) : Measurable (saArc C q) :=
  CurveMeas.measurable_join.comp (measurable_const.prodMk
    (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk PathMeasurable.measurable_path')))

theorem measurable_saEnd (N : ℕ) (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) (C : C(N42_1ChartRead.K, Sph)) (w : Word) (q : Curve) :
    Measurable (saEnd N hist C w q) := measurable_pi_iff.2 fun i => by
  by_cases hi : i ≤ N
  · simp only [saEnd, hi, ↓reduceIte]; exact measurable_const
  · simp only [saEnd, hi, ↓reduceIte]
    exact measurable_recordCode.comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk (measurable_saArc C q))))

theorem measurable_saRem (s : Side) (v : Wall) (N : ℕ) (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) (C : C(N42_1ChartRead.K, Sph)) (w : Word) (q : Curve) :
    Measurable (saRem s v N hist C w q) :=
  Measurable.comp (g := fun r : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) => remCode s r.1 r.2)
    (f := fun a : Stage => (v, saEnd N hist C w q a))
    (measurable_remCode_joint s) (measurable_const.prodMk (measurable_saEnd N hist C w q))

theorem measurable_saQ (s : Side) : Measurable (saQ s) :=
  (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp PathMeasurable.measurable_path'

theorem measurable_saAff (s : Side) (C : C(N42_1ChartRead.K, Sph)) (q : Curve) : Measurable (saAff s C q) :=
  measurable_invAtI.comp ((N42_1RecordOperations.measurable_compCode.comp
    (measurable_const.prodMk (measurable_saQ s))).prodMk
      ((N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp (measurable_saArc C q)))

theorem saK_prob (hk : 0 < k) (v : Wall) (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) (C : C(N42_1ChartRead.K, Sph)) (w : Word) (q : Curve) (a : Stage) :
    IsProbabilityMeasure (saK k s v N hist C w q a) := by
  haveI := isProbabilityMeasure_word_field hk (passWord k s (saRem s v N hist C w q a))
  exact (Measure.isProbabilityMeasure_map_iff (measurable_affPull_left _).aemeasurable).2 inferInstance

theorem measurable_saK (hk : 0 < k) (v : Wall) (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) (C : C(N42_1ChartRead.K, Sph)) (w : Word) (q : Curve) :
    Measurable (saK k s v N hist C w q) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hker_m : Measurable fun a : Stage => (passWord k s (saRem s v N hist C w q a)).field k :=
    (N7_3Base.measurable_word_field k hk).comp ((measurable_passWord k s).comp (measurable_saRem s v N hist C w q))
  have haff : Measurable fun r : Stage × HField => saAff s C q r.1 := (measurable_saAff s C q).comp measurable_fst
  let Tset : Set (Stage × HField) :=
    {r | affPull (r.2, ((saAff s C q r.1).1⁻¹, -(saAff s C q r.1).2 / (saAff s C q r.1).1)) ∈ S}
  have hTset_m : MeasurableSet Tset :=
    (measurable_affPull.comp (measurable_snd.prodMk ((measurable_fst.comp haff).inv.prodMk
      ((measurable_snd.comp haff).neg.div (measurable_fst.comp haff))))) hS
  have hT1_m : Measurable (Tset.indicator (1 : Stage × HField → ℝ≥0∞)) := measurable_const.indicator hTset_m
  have heval : (fun a : Stage => saK k s v N hist C w q a S) = fun a =>
      ∫⁻ h, Tset.indicator (1 : Stage × HField → ℝ≥0∞) (a, h) ∂(passWord k s (saRem s v N hist C w q a)).field k := by
    funext a
    unfold saK
    rw [Measure.map_apply (measurable_affPull_left _) hS, ← lintegral_indicator_one ((measurable_affPull_left _) hS)]
    exact lintegral_congr fun h => indicator_one_congr Iff.rfl
  show Measurable fun a : Stage => saK k s v N hist C w q a S
  rw [heval]
  let κ : ProbabilityTheory.Kernel Stage HField :=
    ⟨fun a => (passWord k s (saRem s v N hist C w q a)).field k, hker_m⟩
  haveI : ProbabilityTheory.IsMarkovKernel κ := ⟨fun a => isProbabilityMeasure_word_field hk _⟩
  exact Measurable.lintegral_kernel_prod_right' (κ := κ) hT1_m

set_option maxHeartbeats 3200000 in
/-- The stage-only observables at a regular terminal stage. -/
theorem slice_active_sample (hk : ordinary k) {C : C(N42_1ChartRead.K, Sph)}
    (hE : ∀ (p : Pocket) (c : Curve) (f : N7_3Pocket.BankMap), p.ofChord c → p.side = s.opp →
      EqOn (N7_3Pocket.fillChart f) p.chart (closure half) → ∀ H, E (f, H) = p.inPocket k H)
    (hdata : p.data = u_of x) (hval : p.data.valid)
    (hgN : CursorGeom k s p.data p.field (p.cursor N)) (hndN : (p.cursor N).done = false)
    (hcN : ∀ z : N42_1ChartRead.K, C z = (p.cursor N).chart z) (hrdy : (p.cursor N).w.ready)
    {a : Stage} (y : HField) (ha_top : a.life = ⊤)
    (ha : a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole)) :
    E (saQ s a, y) = (incident a.path s.opp.sign).inPocket k y ∧
    (gffLaw hWin (saMean k s (p.cursor N).w a)).map (fun h => affPull (h, saAff s C (p.cursor N).past a)) = (passWord k s (saRem s (u_of x) N (p.history N) C (p.cursor N).w (p.cursor N).past a)).field k ∧
    saK k s (u_of x) N (p.history N) C (p.cursor N).w (p.cursor N).past a = gffLaw hWin (saMean k s (p.cursor N).w a) := by
  obtain ⟨hgen, hW, hW0, hasimp, hadisj, htop_fin⟩ := ha
  obtain ⟨_, _, _, hcontN, hmapsN, hdiffN, hinjN, hdomN, hpoleN, _⟩ := hgN.chart_spec hndN
  set qN := incident a.path s.opp.sign with hqN_def
  have ha_cl := path_in_closure_half hgen
  have hachord : halfChord a.path := ⟨N4_3Start.path_start hgen, htop_fin ha_top, ha_cl⟩
  have hpiece := pieceSpec_terminal_active_of_cursor hk hgN hndN ha_top
    ⟨hgen, hW, hW0, hasimp, hachord, hadisj⟩
  obtain ⟨lam_s, y₀, hlam, hfac, _, hmean⟩ :=
    terminal_active_affine_of_cursor hk hval hgN hndN hrdy ha_top
      ⟨hgen, hW, hW0, hasimp, hachord, hadisj⟩ hpiece
  let ta : TermArc := ⟨k, s, p.data, p.field, (p.cursor N).past.join (a.path.map (p.cursor N).chart)⟩
  have hfin_c : (p.cursor N).past.finish = (p.cursor N).chart (pt 0) := by simpa [hndN] using hgN.finish_eq
  have hends := map_ends hcontN ha_cl
  have hta_fin : ta.arc.finish = pole := by
    show ((p.cursor N).past.join (a.path.map (p.cursor N).chart)).finish = pole
    rw [N7_3Base.curve_finish_join (by rw [hends.1, N4_3Start.path_start hgen]; exact hfin_c),
      hends.2, hachord.2.1]
    exact hpoleN
  have hta_good : ta.good := termArc_good_of_pieceSpec hk hta_fin hpiece
  have hraw : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
    (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)).symm
  have harc_eq : (saArc C (p.cursor N).past a) = ta.arc := by
    show (p.cursor N).past.join (N42_1RecordOperations.mapCurve (C) (Curve.ofRaw (PathMeasurable.raw a))) = _
    rw [hraw]
    exact congrArg ((p.cursor N).past.join ·) (N42_1RecordOperations.mapCurve_eq hcontN hcN ha_cl)
  have hdn_le : ∀ n ≤ N, (saEnd N (p.history N) C (p.cursor N).w (p.cursor N).past a n).2.2.1 = (p.cursor n).done := fun n hn => by
    show (if n ≤ N then p.history N n else (recordCode (C, (p.cursor N).w, true, saArc C (p.cursor N).past a))).2.2.1 = _
    rw [if_pos hn]
    show (p.cursor (min n N)).done = _
    rw [min_eq_left hn]
  have hend_last : saEnd N (p.history N) C (p.cursor N).w (p.cursor N).past a (N + 1) = (recordCode (C, (p.cursor N).w, true, saArc C (p.cursor N).past a)) := if_neg (by omega)
  have hsInf_eq : sInf {n : ℕ | (saEnd N (p.history N) C (p.cursor N).w (p.cursor N).past a n).2.2.1 = true} = N + 1 := by
    have hN1 : N + 1 ∈ {n : ℕ | (saEnd N (p.history N) C (p.cursor N).w (p.cursor N).past a n).2.2.1 = true} := by
      show (saEnd N (p.history N) C (p.cursor N).w (p.cursor N).past a (N + 1)).2.2.1 = true
      rw [hend_last]; rfl
    have hmem : (saEnd N (p.history N) C (p.cursor N).w (p.cursor N).past a (sInf {n : ℕ | (saEnd N (p.history N) C (p.cursor N).w (p.cursor N).past a n).2.2.1 = true})).2.2.1 = true :=
      Nat.sInf_mem ⟨_, hN1⟩
    refine le_antisymm (Nat.sInf_le hN1) ?_
    by_contra hlt
    have hleN : sInf {n : ℕ | (saEnd N (p.history N) C (p.cursor N).w (p.cursor N).past a n).2.2.1 = true} ≤ N := by omega
    rw [hdn_le _ hleN] at hmem
    exact Bool.noConfusion ((hmem.symm.trans (congrArg Cursor.done (cursor_stay hmem hleN)).symm).trans hndN)
  have hrem_eq : (saRem s (u_of x) N (p.history N) C (p.cursor N).w (p.cursor N).past a) = ta.remaining := by
    show remCode s (u_of x) (saEnd N (p.history N) C (p.cursor N).w (p.cursor N).past a) = _
    rw [← hdata]
    refine remCode_eq_termArc (p := ta) rfl rfl hta_good ?_
    rw [hsInf_eq, hend_last]
    exact harc_eq
  have hqfp := N7_3Pocket.full_ray_pocket hasimp hachord hadisj
  have hqof : qN.ofChord a.path := hqfp.1.1
  have hqpf := N4_5J.pocket_facts hqof
  have hq_spec : N9_8.ispec a.path s.opp.sign qN := hqfp.1
  have hqcode : (saQ s a) = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path :=
    congrArg (N7_3Pocket.wallChartAt s.opp s.opp.sign) hraw
  have hpock_eq : E ((saQ s a), y) = qN.inPocket k y := by
    rw [hqcode]
    exact hE qN a.path _ hqof hqfp.2.1
      (N7_3Pocket.wallChartAt_spec (sign_mem_ray _) hq_spec) y
  have hq_chart : ∀ z : N42_1ChartRead.K, (saQ s a) z = qN.chart z := fun z => by
    rw [hqcode]; exact wallChart_read hq_spec z
  have hspec : N9_8.ispec ta.arc s.opp.sign ta.retained :=
    (N7_3Pocket.full_ray_pocket hta_good.2.2.1 hta_good.2.1 hta_good.2.2.2.1).1
  have hret_chart : ∀ z : N42_1ChartRead.K, N7_3Pocket.wallChartAt s.opp s.opp.sign (saArc C (p.cursor N).past a) z = ta.retained.chart z := fun z => by
    show N7_3Pocket.wallChartAt s.opp s.opp.sign ((saArc C (p.cursor N).past a)) z = _
    rw [harc_eq]; exact wallChart_read hspec z
  have hq_maps : ∀ z : N42_1ChartRead.K, (saQ s a) z ∈ closure half := fun z => by
    rw [hq_chart z]; exact pocket_maps hqof z.2
  have hcomp_eq : ∀ z : N42_1ChartRead.K,
      N42_1RecordOperations.compCode (C, (saQ s a)) z = ((p.cursor N).chart ∘ qN.chart) z := fun z => by
    rw [N42_1RecordOperations.compCode_eq hq_maps z, hcN]
    exact congrArg (p.cursor N).chart (hq_chart z)
  have hcomp_lc : ∀ z ∈ QuantumZipper.H, localCoord ((p.cursor N).chart ∘ qN.chart) z =
      localCoord (p.cursor N).chart (localCoord qN.chart z) := fun z hz =>
    localCoord_comp (pocket_ne_pole hqof hz)
  have hI_H : Complex.I ∈ QuantumZipper.H := by show 0 < Complex.I.im; simp
  have hret_fin_I : ta.retained.chart (pt Complex.I) ≠ pole := pocket_ne_pole hspec.1 hI_H
  have haff_eq : (saAff s C (p.cursor N).past a) = (lam_s, y₀) :=
    invAtI_eq hlam hcomp_eq hret_chart
      ((hdiffN.comp hqpf.1 hqpf.2.1).congr fun z hz => hcomp_lc z hz)
      (fun z₁ h1 z₂ h2 he => by
        rw [hcomp_lc z₁ h1, hcomp_lc z₂ h2] at he
        exact hqpf.2.2.1 h1 h2 (hinjN (hqpf.2.1 h1) (hqpf.2.1 h2) he))
      (fun z hz => by
        show (p.cursor N).chart (qN.chart (pt z)) ≠ pole
        rw [pocket_chart_pt hqof hz]; exact hgN.finite_on_cl hndN _ (le_of_lt (hqpf.2.1 hz)))
      hret_fin_I hfac
  have hq_cont : ContinuousOn ((saMean k s (p.cursor N).w a)) (points hWin) :=
    (Classical.epsilon_spec (N7_3Base.exists_pocket_bhe hqof (p.cursor N).w k)).1.continuousOn
  have hfwd : (gffLaw hWin ((saMean k s (p.cursor N).w a))).map (fun h => affPull (h, (saAff s C (p.cursor N).past a))) = (passWord k s ((saRem s (u_of x) N (p.history N) C (p.cursor N).w (p.cursor N).past a))).field k := by
    rw [haff_eq, hrem_eq, show (fun h : HField => affPull (h, (lam_s, y₀))) =
      pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) from funext fun h => affPull_eq hlam h]
    exact map_affine hlam hq_cont hmean
  have hinv_p : ((passWord k s ((saRem s (u_of x) N (p.history N) C (p.cursor N).w (p.cursor N).past a))).field k).map (fun h => affPull (h, (lam_s⁻¹, -y₀ / lam_s))) =
      gffLaw hWin ((saMean k s (p.cursor N).w a)) := by
    have hlam_inv : 0 < lam_s⁻¹ := inv_pos.2 hlam
    rw [hrem_eq, show (fun h : HField => affPull (h, (lam_s⁻¹, -y₀ / lam_s))) =
      pullAdd hWin (fun z => ((lam_s⁻¹ : ℝ) : ℂ) * z + ((-y₀ / lam_s : ℝ) : ℂ)) (fun _ => 0) from
        funext fun h => affPull_eq hlam_inv h]
    refine map_affine hlam_inv (continuousOn_word_mean hk.1 _) fun z hz => ?_
    have h := hmean _ (aff_mem (y := -y₀ / lam_s) hlam_inv hz)
    rw [aff_inv hlam z] at h
    exact h.symm
  refine ⟨hpock_eq, hfwd, ?_⟩
  unfold saK
  rw [haff_eq]
  exact hinv_p

set_option maxHeartbeats 3200000 in
/-- Fiber identity in the active branch. -/
theorem slice_active [MeasurableSpace X] (hk : ordinary k)
    (hT : ∀ f : Sph → Sph, ContinuousOn f (closure half) → ∀ z : N42_1ChartRead.K, T f z = f z)
    (hE : ∀ (p : Pocket) (c : Curve) (f : N7_3Pocket.BankMap), p.ofChord c → p.side = s.opp →
      EqOn (N7_3Pocket.fillChart f) p.chart (closure half) → ∀ H, E (f, H) = p.inPocket k H)
    (hEm : Measurable E) (hdata : p.data = u_of x) (hval : p.data.valid)
    (hgN : CursorGeom k s p.data p.field (p.cursor N)) (hndN : (p.cursor N).done = false)
    (hrdy : (p.cursor N).w.ready) {A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall)} {B : Set HField}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ y, (slSL k s N T E u_of A B).indicator 1 (slFN x p N, y) ∂(p.cursor N).w.field k =
    ∫⁻ y, (slSR k s N T u_of A).indicator (fun q => (passWord k s (slRem k s N T u_of q)).field k B)
      (slFN x p N, y) ∂(p.cursor N).w.field k := by
  have hwok : PassWordOK k s (p.cursor N).w := hgN.word_ok
  obtain ⟨_, _, _, hcontN, _⟩ := hgN.chart_spec hndN
  have hcN := slC_chart (x := x) hT hcontN
  obtain ⟨GoodReg, hGood_m, hGood_sub, hGood_full⟩ := N7_3ActiveStep.exists_measurable_regular_set hk s
  haveI : IsProbabilityMeasure ((p.cursor N).w.field k) := isProbabilityMeasure_word_field hk.1 _
  let aFn : HField → Stage := fun y => sampleStage (k, (p.cursor N).w, y)
  have haFn_m : Measurable aFn :=
    sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let E_top : Set HField := {y | (aFn y).life = ⊤}
  have hEtop_m : MeasurableSet E_top :=
    measurableSet_eq_fun (PathMeasurable.measurable_life.comp haFn_m) measurable_const
  have hgood_y : ∀ y : HField, ((p.cursor N).w, y) ∈ GoodReg → y ∈ E_top →
      E (saQ s (aFn y), y) = (incident (aFn y).path s.opp.sign).inPocket k y ∧
      (gffLaw hWin (saMean k s (p.cursor N).w (aFn y))).map (fun h => affPull (h, saAff s (slC T N (slFN x p N)) (p.cursor N).past (aFn y))) =
        (passWord k s (saRem s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past (aFn y))).field k ∧
      saK k s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past (aFn y) = gffLaw hWin (saMean k s (p.cursor N).w (aFn y)) := fun y hyReg hyTop => by
    have h := hGood_sub hyReg hrdy
    exact slice_active_sample hk hE hdata hval hgN hndN hcN hrdy y hyTop
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hobsA_m : Measurable fun a => (x, saEnd N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past a, s, saRem s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past a) :=
    measurable_const.prodMk ((measurable_saEnd N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past).prodMk
      (measurable_const.prodMk (measurable_saRem s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past)))
  let SA : Set Stage := {a | (x, saEnd N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past a, s, saRem s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past a) ∈ A}
  have hSA_m : MeasurableSet SA := hobsA_m hA
  let SφL : Set (Stage × HField) := {r | r.1 ∈ SA ∧ affPull (r.2, saAff s (slC T N (slFN x p N)) (p.cursor N).past r.1) ∈ B}
  have hSφL_m : MeasurableSet SφL := (measurable_fst hSA_m).inter
    ((measurable_affPull.comp (measurable_snd.prodMk ((measurable_saAff s (slC T N (slFN x p N)) (p.cursor N).past).comp measurable_fst))) hB)
  have hφL_m : Measurable (SφL.indicator (1 : Stage × HField → ℝ≥0∞)) := measurable_const.indicator hSφL_m
  have hae_top_good : ∀ᵐ y ∂((p.cursor N).w.field k).restrict E_top, ((p.cursor N).w, y) ∈ GoodReg ∧ y ∈ E_top :=
    (ae_restrict_of_ae (hGood_full hwok)).and (ae_restrict_mem hEtop_m)
  have hG_top : Given (((p.cursor N).w.field k).restrict E_top) aFn (fun y => E (saQ s (aFn y), y)) (saK k s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past) := by
    refine ⟨haFn_m.aemeasurable, (hEm.comp (((measurable_saQ s).comp haFn_m).prodMk measurable_id)).aemeasurable,
      (measurable_saK hk.1 (u_of x) (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past).aemeasurable, Eventually.of_forall (saK_prob hk.1 (u_of x) (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past), fun A_s B_s hAs hBs => ?_⟩
    have hdis := (active_step_disintegration hk hwok hrdy).2 A_s B_s hAs hBs
    have h1 : (((p.cursor N).w.field k).restrict E_top) {y | aFn y ∈ A_s ∧ E (saQ s (aFn y), y) ∈ B_s} =
        ((p.cursor N).w.field k) {y | aFn y ∈ A_s ∧ (aFn y).life = ⊤ ∧ (incident (aFn y).path s.opp.sign).inPocket k y ∈ B_s} := by
      show (((p.cursor N).w.field k).restrict E_top) _ = _
      rw [Measure.restrict_apply' hEtop_m]
      refine measure_congr (set_ae_eq_of_iff ?_)
      filter_upwards [hGood_full hwok] with y hy
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' : (aFn y ∈ A_s ∧ E (saQ s (aFn y), y) ∈ B_s) ∧ (aFn y).life = ⊤ := h
        exact ⟨h'.1.1, h'.2, Eq.mp (congrArg (· ∈ B_s) (hgood_y y hy h'.2).1) h'.1.2⟩
      · have h' : aFn y ∈ A_s ∧ (aFn y).life = ⊤ ∧
            (incident (aFn y).path s.opp.sign).inPocket k y ∈ B_s := h
        exact ⟨⟨h'.1, Eq.mpr (congrArg (· ∈ B_s) (hgood_y y hy h'.2.1).1) h'.2.2⟩, h'.2.1⟩
    have h2 : ∫⁻ y in aFn ⁻¹' A_s, (saK k s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past) (aFn y) B_s ∂(((p.cursor N).w.field k).restrict E_top) =
        ∫⁻ y in aFn ⁻¹' A_s, gffLaw hWin (saMean k s (p.cursor N).w (aFn y)) B_s ∂(((p.cursor N).w.field k).restrict E_top) :=
      lintegral_congr_ae (ae_restrict_of_ae (hae_top_good.mono fun y hy =>
        congrArg (fun μ : Measure HField => μ B_s) (hgood_y y hy.1 hy.2).2.2))
    have h3 : (((p.cursor N).w.field k).restrict E_top).restrict (aFn ⁻¹' A_s) =
        ((p.cursor N).w.field k).restrict {y | aFn y ∈ A_s ∧ (aFn y).life = ⊤} :=
      Measure.restrict_restrict (haFn_m hAs)
    rw [h1, h2, h3]
    exact hdis
  -- The coded terminal state on every sample with infinite lifetime.
  have hstT : ∀ y, (aFn y).life = ⊤ → slSt k s N T (slFN x p N, y) =
      (((slC T N (slFN x p N)), (p.cursor N).w, true, saArc (slC T N (slFN x p N)) (p.cursor N).past (aFn y)), y) :=
    fun y ht => (slSt_eq y).trans (stepCode_top hrdy ht)
  have hdoneT : ∀ y, (aFn y).life = ⊤ → slDone k s N T (slFN x p N, y) = true := fun y ht =>
    congrArg (fun st : CodedCursor × HField => st.1.2.2.1) (hstT y ht)
  have hdoneF : ∀ y, (aFn y).life ≠ ⊤ → slDone k s N T (slFN x p N, y) = false := fun y ht =>
    (congrArg (fun st : CodedCursor × HField => st.1.2.2.1) (slSt_eq y)).trans (stepCode_notop hrdy ht)
  have hendT : ∀ y, (aFn y).life = ⊤ → slEnd k s N T (slFN x p N, y) = saEnd N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past (aFn y) := fun y ht =>
    funext fun i => congrArg (fun st : CodedCursor × HField =>
      if i ≤ N then p.history N i else recordCode st.1) (hstT y ht)
  have hremT : ∀ y, (aFn y).life = ⊤ → slRem k s N T u_of (slFN x p N, y) = saRem s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past (aFn y) := fun y ht =>
    congrArg (remCode s (u_of x)) (hendT y ht)
  have hobsT : ∀ y, (aFn y).life = ⊤ → slObs k s N T u_of (slFN x p N, y) =
      (x, saEnd N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past (aFn y), s, saRem s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past (aFn y)) := fun y ht => by
    show (x, slEnd k s N T (slFN x p N, y), s, slRem k s N T u_of (slFN x p N, y)) = _
    rw [hendT y ht, hremT y ht]
  have hretT : ∀ y, (aFn y).life = ⊤ → slRet k s N T (slFN x p N, y) =
      N7_3Pocket.wallChartAt s.opp s.opp.sign (saArc (slC T N (slFN x p N)) (p.cursor N).past (aFn y)) := fun y ht =>
    congrArg (fun st : CodedCursor × HField => N7_3Pocket.wallChartAt s.opp s.opp.sign st.1.2.2.2) (hstT y ht)
  have hnoiseT : ∀ y, (aFn y).life = ⊤ → slNoise k s N T E (slFN x p N, y) =
      affPull (E (saQ s (aFn y), y), saAff s (slC T N (slFN x p N)) (p.cursor N).past (aFn y)) := fun y ht =>
    (if_pos hrdy).trans (congrArg (fun r => affPull (E (saQ s (aFn y), y),
      invAtI (N42_1RecordOperations.compCode ((slC T N (slFN x p N)), saQ s (aFn y)), r))) (hretT y ht))
  have hL_top : ∫⁻ y, (slSL k s N T E u_of A B).indicator 1 (slFN x p N, y) ∂(p.cursor N).w.field k =
      ∫⁻ y, SφL.indicator 1 (aFn y, E (saQ s (aFn y), y)) ∂((p.cursor N).w.field k).restrict E_top := by
    refine Eq.trans ?_ (lintegral_indicator hEtop_m (fun y => SφL.indicator (1 : Stage × HField → ℝ≥0∞) (aFn y, E (saQ s (aFn y), y))))
    refine lintegral_congr fun y => ?_
    by_cases htop : y ∈ E_top
    · rw [Set.indicator_of_mem htop]
      refine indicator_one_congr ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨hdoneT y htop, ?_, ?_⟩⟩
      · exact Eq.mp (congrArg (· ∈ A) (hobsT y htop)) h.2.1
      · exact Eq.mp (congrArg (· ∈ B) (hnoiseT y htop)) h.2.2
      · exact Eq.mpr (congrArg (· ∈ A) (hobsT y htop)) h.1
      · exact Eq.mpr (congrArg (· ∈ B) (hnoiseT y htop)) h.2
    · rw [Set.indicator_of_notMem htop]
      exact Set.indicator_of_notMem (fun h => Bool.noConfusion ((hdoneF y htop).symm.trans h.1)) _
  have hR_top : ∫⁻ y, (slSR k s N T u_of A).indicator (fun q => (passWord k s (slRem k s N T u_of q)).field k B)
      (slFN x p N, y) ∂(p.cursor N).w.field k =
      ∫⁻ y, SA.indicator (fun a => (passWord k s (saRem s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past a)).field k B) (aFn y)
        ∂((p.cursor N).w.field k).restrict E_top := by
    refine Eq.trans ?_ (lintegral_indicator hEtop_m
      (fun y => SA.indicator (fun a => (passWord k s (saRem s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past a)).field k B) (aFn y)))
    refine lintegral_congr fun y => ?_
    by_cases htop : y ∈ E_top
    · rw [Set.indicator_of_mem htop]
      by_cases hAm : aFn y ∈ SA
      · have hSR : (slFN x p N, y) ∈ slSR k s N T u_of A :=
          ⟨hdoneT y htop, Eq.mpr (congrArg (· ∈ A) (hobsT y htop)) hAm⟩
        rw [Set.indicator_of_mem hSR, Set.indicator_of_mem hAm, hremT y htop]
      · have hSR : (slFN x p N, y) ∉ slSR k s N T u_of A := fun h =>
          hAm (Eq.mp (congrArg (· ∈ A) (hobsT y htop)) h.2)
        rw [Set.indicator_of_notMem hSR, Set.indicator_of_notMem hAm]
    · rw [Set.indicator_of_notMem htop]
      exact Set.indicator_of_notMem (fun h => Bool.noConfusion ((hdoneF y htop).symm.trans h.1)) _
  rw [hL_top, hR_top, lintegral_comp_of_given hG_top hφL_m]
  refine lintegral_congr_ae (hae_top_good.mono fun y ⟨hy1, hy2⟩ => ?_)
  obtain ⟨_, hfwd, hK⟩ := hgood_y y hy1 hy2
  show ∫⁻ h_p, SφL.indicator (1 : Stage × HField → ℝ≥0∞) (aFn y, h_p) ∂saK k s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past (aFn y) =
    SA.indicator (fun a => (passWord k s (saRem s (u_of x) N (p.history N) (slC T N (slFN x p N)) (p.cursor N).w (p.cursor N).past a)).field k B) (aFn y)
  rw [hK]
  by_cases hA_mem : aFn y ∈ SA
  · rw [Set.indicator_of_mem hA_mem]
    have hind : (fun h_p : HField => SφL.indicator (1 : Stage × HField → ℝ≥0∞) (aFn y, h_p)) =
        ((fun h_p : HField => affPull (h_p, saAff s (slC T N (slFN x p N)) (p.cursor N).past (aFn y))) ⁻¹' B).indicator (1 : HField → ℝ≥0∞) :=
      funext fun h_p => indicator_one_congr ⟨fun h => h.2, fun h => ⟨hA_mem, h⟩⟩
    rw [hind, lintegral_indicator_one ((measurable_affPull_left _) hB), ← Measure.map_apply (measurable_affPull_left _) hB]
    exact congrArg (fun μ : Measure HField => μ B) hfwd
  · rw [Set.indicator_of_notMem hA_mem]
    have h0 : (fun h_p : HField => SφL.indicator (1 : Stage × HField → ℝ≥0∞) (aFn y, h_p)) = fun _ => 0 :=
      funext fun h_p => Set.indicator_of_notMem (fun h => hA_mem h.1) _
    rw [h0, lintegral_zero]

set_option maxHeartbeats 3200000 in
/-- Fiber identity in the connecting branch. -/
theorem slice_connect (hk : ordinary k)
    (hT : ∀ f : Sph → Sph, ContinuousOn f (closure half) → ∀ z : N42_1ChartRead.K, T f z = f z)
    (hpk : p.k = k) (hps : p.side = s) (hdata : p.data = u_of x) (hval : p.data.valid) (htermω : p.terminates)
    (hgN : CursorGeom k s p.data p.field (p.cursor N)) (hndN : (p.cursor N).done = false)
    (hgD : CursorGeom k s p.data p.field (p.cursor (N + 1)))
    (hrdy : ¬ (p.cursor N).w.ready) {A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall)} {B : Set HField}
    (hB : MeasurableSet B) :
    ∫⁻ y, (slSL k s N T E u_of A B).indicator 1 (slFN x p N, y) ∂(p.cursor N).w.field k =
    ∫⁻ y, (slSR k s N T u_of A).indicator (fun q => (passWord k s (slRem k s N T u_of q)).field k B)
      (slFN x p N, y) ∂(p.cursor N).w.field k := by
  haveI : IsProbabilityMeasure ((p.cursor N).w.field k) := isProbabilityMeasure_word_field hk.1 _
  obtain ⟨_, _, _, hcontN, hmapsN, hdiffN, hinjN, hdomN, hpoleN, _⟩ := hgN.chart_spec hndN
  have hcN := slC_chart (x := x) hT hcontN
  by_cases hEm : (p.cursor N).w.sites s ∩ s.ray = ∅
  · -- `done_{N+1} = true` for EVERY `y : HField` (including `y = (p.cursor N).h`, so `ω ∈ E_N` and `length = N + 1`!)
    have hcur : p.cursor (N + 1) = (p.cursor N).complete (alongRay s) := by
      rw [cursor_succ, hpk, hps]
      exact step_empty hndN hrdy hEm
    have hdone1 : (p.cursor (N + 1)).done = true := congrArg Cursor.done hcur
    have hlen : p.length = N + 1 := length_eq_of_step hndN hdone1
    obtain ⟨lam_s, y₀, hlam, hfac, _, hmean⟩ := terminal_connect_affine hk (hpk) hval N hlen
      (by rw [hps]; exact hgN) (by rw [hps]; exact hgD) hndN hrdy
    rw [hps] at hmean
    have hgood := (pass_good_of_cursorGeom hk (hpk) hval htermω
      (by rw [hlen, hps]; exact hgD)).1
    have harc : p.arc = (p.cursor N).past.join ((alongRay s).map (p.cursor N).chart) :=
      (congrArg (fun n => (p.cursor n).past) hlen).trans (congrArg Cursor.past hcur)
    have hspec : N9_8.ispec p.arc s.opp.sign p.retained := by
      rw [← hps]; exact (N7_3Pocket.full_ray_pocket hgood.2.2.1 hgood.2.1 hgood.2.2.2.1).1
    have hI_H : Complex.I ∈ QuantumZipper.H := by show 0 < Complex.I.im; simp
    have hret_fin_I : p.retained.chart (pt Complex.I) ≠ pole := pocket_ne_pole hspec.1 hI_H
    -- Every `y` yields the same coded cursor.
    have hst_y : ∀ y : HField, slSt k s N T (slFN x p N, y) =
        ((slC T N (slFN x p N), (p.cursor N).w, true, (p.cursor N).past.join ((alongRay s).map (p.cursor N).chart)), y) := fun y => by
      rw [slSt_eq y, stepCode_empty hrdy hEm,
        N42_1RecordOperations.mapCurve_eq hcontN hcN (N7_3Base.alongRay_trace_subset s)]
    have hdone_y : ∀ y : HField, slDone k s N T (slFN x p N, y) = true := fun y =>
      congrArg (fun st : CodedCursor × HField => st.1.2.2.1) (hst_y y)
    have hend_y : ∀ y : HField, slEnd k s N T (slFN x p N, y) = p.endHistory := fun y =>
      slEnd_read hcur hcN (hst_y y)
    have hrem_y : ∀ y : HField, slRem k s N T u_of (slFN x p N, y) = p.remaining := fun y => by
      show remCode s (u_of x) (slEnd k s N T (slFN x p N, y)) = _
      rw [hend_y y, ← hdata]; exact remCode_eq_remaining (hps) rfl hgood
    have hobs_y : ∀ y : HField, slObs k s N T u_of (slFN x p N, y) = (x, p.endHistory, s, p.remaining) := fun y => by
      show (x, slEnd k s N T (slFN x p N, y), s, slRem k s N T u_of (slFN x p N, y)) = _
      rw [hend_y y, hrem_y y]
    have hret_y : ∀ (y : HField) (z : N42_1ChartRead.K), slRet k s N T (slFN x p N, y) z = p.retained.chart z := fun y z => by
      have h := congrArg (fun st : CodedCursor × HField =>
        N7_3Pocket.wallChartAt s.opp s.opp.sign st.1.2.2.2) (hst_y y)
      have h' : slRet k s N T (slFN x p N, y) = N7_3Pocket.wallChartAt s.opp s.opp.sign p.arc :=
        h.trans (congrArg (N7_3Pocket.wallChartAt s.opp s.opp.sign) harc.symm)
      rw [h']; exact wallChart_read hspec z
    have hnoise_y : ∀ y : HField, slNoise k s N T E (slFN x p N, y) = affPull (y, (lam_s, y₀)) := fun y =>
      (if_neg hrdy).trans (congrArg (fun q => affPull (y, q))
        (invAtI_eq hlam hcN (hret_y y) hdiffN hinjN
          (fun z hz => hgN.finite_on_cl hndN z (le_of_lt hz)) hret_fin_I hfac))
    by_cases hA_mem : (x, p.endHistory, s, p.remaining) ∈ A
    · have hL : ∫⁻ y, (slSL k s N T E u_of A B).indicator (1 : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞) (slFN x p N, y) ∂(p.cursor N).w.field k = (passWord k s p.remaining).field k B := by
        have hind : (fun y : HField => (slSL k s N T E u_of A B).indicator (1 : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞) (slFN x p N, y)) =
            ((fun y : HField => affPull (y, (lam_s, y₀))) ⁻¹' B).indicator (1 : HField → ℝ≥0∞) :=
          funext fun y => indicator_one_congr (S := slSL k s N T E u_of A B)
            ⟨fun h => Eq.mp (congrArg (· ∈ B) (hnoise_y y)) h.2.2,
              fun h => ⟨hdone_y y, Eq.mpr (congrArg (· ∈ A) (hobs_y y)) hA_mem,
                Eq.mpr (congrArg (· ∈ B) (hnoise_y y)) h⟩⟩
        rw [hind, lintegral_indicator_one ((measurable_affPull_left _) hB), ← Measure.map_apply (measurable_affPull_left _) hB,
          show (fun h : HField => affPull (h, (lam_s, y₀))) =
            pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) from
              funext fun h => affPull_eq hlam h]
        exact congrArg (fun μ : Measure HField => μ B)
          (map_affine hlam (continuousOn_word_mean hk.1 _) hmean)
      have hR : ∫⁻ y, (slSR k s N T u_of A).indicator (fun q => (passWord k s (slRem k s N T u_of q)).field k B) (slFN x p N, y) ∂(p.cursor N).w.field k = (passWord k s p.remaining).field k B := by
        have heq : (fun y : HField => (slSR k s N T u_of A).indicator (fun q => (passWord k s (slRem k s N T u_of q)).field k B) (slFN x p N, y)) = fun _ => (passWord k s p.remaining).field k B := by
          funext y
          have hSR : (slFN x p N, y) ∈ slSR k s N T u_of A := ⟨hdone_y y, Eq.mpr (congrArg (· ∈ A) (hobs_y y)) hA_mem⟩
          rw [Set.indicator_of_mem hSR, hrem_y y]
        rw [heq, lintegral_const, measure_univ, mul_one]
      rw [hL, hR]
    · have hL : (fun y : HField => (slSL k s N T E u_of A B).indicator (1 : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞) (slFN x p N, y)) = fun _ => 0 := funext fun y =>
        Set.indicator_of_notMem (s := slSL k s N T E u_of A B) (fun h => hA_mem (Eq.mp (congrArg (· ∈ A) (hobs_y y)) h.2.1)) _
      have hR : (fun y : HField => (slSR k s N T u_of A).indicator (fun q => (passWord k s (slRem k s N T u_of q)).field k B) (slFN x p N, y)) = fun _ => 0 := funext fun y =>
        Set.indicator_of_notMem (s := slSR k s N T u_of A) (fun h => hA_mem (Eq.mp (congrArg (· ∈ A) (hobs_y y)) h.2)) _
      rw [hL, hR]
  · -- `E ≠ ∅`: `done_{N+1} = false` for EVERY `y : HField`, so `ΨL = 0 = ΨR`!
    have hdf : ∀ y : HField, slDone k s N T (slFN x p N, y) = false := fun y =>
      (congrArg (fun st : CodedCursor × HField => st.1.2.2.1) (slSt_eq y)).trans (stepCode_nonempty hrdy hEm)
    have hL : (fun y : HField => (slSL k s N T E u_of A B).indicator (1 : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞) (slFN x p N, y)) = fun _ => 0 := funext fun y =>
      Set.indicator_of_notMem (s := slSL k s N T E u_of A B) (fun h => Bool.noConfusion ((hdf y).symm.trans h.1)) _
    have hR : (fun y : HField => (slSR k s N T u_of A).indicator (fun q => (passWord k s (slRem k s N T u_of q)).field k B) (slFN x p N, y)) = fun _ => 0 := funext fun y =>
      Set.indicator_of_notMem (s := slSR k s N T u_of A) (fun h => Bool.noConfusion ((hdf y).symm.trans h.1)) _
    rw [hL, hR]

end SliceSample

set_option maxHeartbeats 3200000 in
/-- Slice rectangle identity on `E_N = {done_N = false ∧ done_{N+1} = true}` for `Pass.fresh.2`:
disintegrates `hG N` via `lintegral_comp_of_given` and applies `terminal_connect_affine` +
`hasLawOn_pullAdd_H` on `¬ w_N.ready` and `terminal_active_affine_of_cursor` + `active_step_disintegration.2` +
`hasLawOn_pullAdd_H` on `w_N.ready`. -/
theorem slice_terminal_noise {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} {u_of : X → Wall} (hu_m : Measurable u_of)
    (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hFdata : ∀ᵐ ω ∂P, (F ω).data = u_of (prior ω))
    (hu_valid : ∀ᵐ ω ∂P, (F ω).data.valid) (hterm : ∀ᵐ ω ∂P, (F ω).terminates)
    (N : ℕ)
    (hGN : Given (P.restrict {ω | ((F ω).cursor N).done = false})
      (fun ω => (prior ω, (F ω).history N, ((F ω).cursor N).w))
      (fun ω => ((F ω).cursor N).h) (fun z => z.2.2.field k))
    (hgeomN : ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor N))
    (hgeomDone : ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor (N + 1)))
    (hregN : ∀ᵐ ω ∂P, ((F ω).cursor N).done = false → ((F ω).cursor N).w.ready →
      let a := sampleStage (k, ((F ω).cursor N).w, ((F ω).cursor N).h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole))
    {A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall)} {B : Set HField}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hE0_m : NullMeasurableSet {ω | ((F ω).cursor N).done = false} P)
    (hEN_m : NullMeasurableSet {ω | ((F ω).cursor N).done = false ∧ ((F ω).cursor (N + 1)).done = true} P)
    (hS_m : NullMeasurableSet {ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} P)
    (hA_pre_m : NullMeasurableSet ((fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A) P) :
    let E_N : Set Ω := {ω | ((F ω).cursor N).done = false ∧ ((F ω).cursor (N + 1)).done = true}
    (P.restrict E_N) {ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} =
    ∫⁻ ω in (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A,
      ((passWord k (F ω).side (F ω).remaining).field k) B ∂P.restrict E_N := by
  intro E_N
  set E_0 : Set Ω := {ω | ((F ω).cursor N).done = false}
  obtain ⟨T, hT_m, hT⟩ := exists_chart_code
  obtain ⟨E, hEm, hE⟩ := N7_3Pocket.exists_pocket_field_code k s.opp
  have hΨL_m : Measurable ((slSL k s N T E u_of A B).indicator
      (1 : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_slSL hT_m hEm hu_m hA hB)
  have hΨR_m : Measurable ((slSR k s N T u_of A).indicator
      fun q => (passWord k s (slRem k s N T u_of q)).field k B) :=
    ((N7_3Base.measurable_word_field_apply hk.1 hB).comp
      ((measurable_passWord k s).comp (measurable_slRem hT_m hu_m))).indicator (measurableSet_slSR hT_m hu_m hA)
  have hae_E0 : ∀ᵐ ω ∂P.restrict E_0, ω ∈ E_0 := by
    rw [ae_restrict_iff'₀ hE0_m]; exact Eventually.of_forall fun _ h => h
  have hae_match : ∀ᵐ ω ∂P.restrict E_0,
      (slDone k s N T (slFN (prior ω) (F ω) N, ((F ω).cursor N).h) = true ↔ ω ∈ E_N) ∧
      (ω ∈ E_N → slEnd k s N T (slFN (prior ω) (F ω) N, ((F ω).cursor N).h) = (F ω).endHistory ∧
        slRem k s N T u_of (slFN (prior ω) (F ω) N, ((F ω).cursor N).h) = (F ω).remaining ∧
        slNoise k s N T E (slFN (prior ω) (F ω) N, ((F ω).cursor N).h) = (F ω).noise) := by
    filter_upwards [hae_E0, ae_restrict_of_ae
      (hFdata.and (hu_valid.and (hterm.and (hgeomN.and (hgeomDone.and hregN)))))] with ω h0 ⟨hd, hv, ht, hgN, hgD, hr⟩
    have h := slice_match (x := prior ω) (u_of := u_of) hk hT hE (hFk ω) (hFs ω) hd hv ht hgN h0 hgD hr
    exact ⟨⟨fun hh => ⟨h0, h.1.1 hh⟩, fun hh => h.1.2 hh.2⟩, fun hh => h.2 hh.2⟩
  have hobs_read : ∀ ω, slEnd k s N T (slFN (prior ω) (F ω) N, ((F ω).cursor N).h) = (F ω).endHistory →
      slRem k s N T u_of (slFN (prior ω) (F ω) N, ((F ω).cursor N).h) = (F ω).remaining →
      slObs k s N T u_of (slFN (prior ω) (F ω) N, ((F ω).cursor N).h) = (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) :=
    fun ω h1 h2 => by
      show (prior ω, slEnd k s N T (slFN (prior ω) (F ω) N, ((F ω).cursor N).h), s, slRem k s N T u_of (slFN (prior ω) (F ω) N, ((F ω).cursor N).h)) = _
      rw [h1, h2, hFs ω]
  -- Apply `lintegral_comp_of_given hGN` to `ΨL` and `ΨR` and equate fiber integrals!
  have hsub : E_N ⊆ E_0 := fun _ h => h.1
  have hLHS_eq : (P.restrict E_N) {ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} =
      ∫⁻ ω, (slSL k s N T E u_of A B).indicator (1 : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞) ((prior ω, (F ω).history N, ((F ω).cursor N).w), ((F ω).cursor N).h) ∂P.restrict E_0 := by
    have hm1 : (P.restrict E_N) {ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} =
        (P.restrict E_0) ({ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} ∩ E_N) := by
      rw [Measure.restrict_apply₀' hEN_m, Measure.restrict_apply₀' hE0_m, inter_assoc, inter_eq_left.2 hsub]
    rw [hm1, ← lintegral_indicator_one_of_nullMeasurableSet ((hS_m.inter hEN_m).mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine lintegral_congr_ae (hae_match.mono fun ω ⟨hd_iff, hrest⟩ => ?_)
    refine indicator_one_congr (T := slSL k s N T E u_of A B) (b := (slFN (prior ω) (F ω) N, ((F ω).cursor N).h)) ⟨?_, ?_⟩
    · rintro ⟨⟨ha, hb⟩, hEN⟩
      obtain ⟨h1, h2, h3⟩ := hrest hEN
      exact ⟨hd_iff.2 hEN, Eq.mpr (congrArg (· ∈ A) (hobs_read ω h1 h2)) ha, Eq.mpr (congrArg (· ∈ B) h3) hb⟩
    · rintro ⟨hd, ha, hb⟩
      have hEN := hd_iff.1 hd
      obtain ⟨h1, h2, h3⟩ := hrest hEN
      exact ⟨⟨Eq.mp (congrArg (· ∈ A) (hobs_read ω h1 h2)) ha, Eq.mp (congrArg (· ∈ B) h3) hb⟩, hEN⟩
  have hRHS_eq : ∫⁻ ω in (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A,
      ((passWord k (F ω).side (F ω).remaining).field k) B ∂P.restrict E_N =
      ∫⁻ ω, (slSR k s N T u_of A).indicator (fun q => (passWord k s (slRem k s N T u_of q)).field k B) ((prior ω, (F ω).history N, ((F ω).cursor N).w), ((F ω).cursor N).h) ∂P.restrict E_0 := by
    -- Use `setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet` cleanly:
    have hrest_eq : (P.restrict E_N).restrict ((fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A) =
        (P.restrict E_0).restrict (((fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A) ∩ E_N) := by
      rw [Measure.restrict_restrict₀' hEN_m, Measure.restrict_restrict₀' hE0_m, inter_assoc, inter_eq_left.2 hsub]
    rw [hrest_eq, setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet
      ((hA_pre_m.inter hEN_m).mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine lintegral_congr_ae (hae_match.mono fun ω ⟨hd_iff, hrest⟩ => ?_)
    show _ = (slSR k s N T u_of A).indicator (fun q => (passWord k s (slRem k s N T u_of q)).field k B) (slFN (prior ω) (F ω) N, ((F ω).cursor N).h)
    by_cases hm : ω ∈ ((fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A) ∩ E_N
    · obtain ⟨h1, h2, _⟩ := hrest hm.2
      have hSR : (slFN (prior ω) (F ω) N, ((F ω).cursor N).h) ∈ slSR k s N T u_of A :=
        ⟨hd_iff.2 hm.2, Eq.mpr (congrArg (· ∈ A) (hobs_read ω h1 h2)) hm.1⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hSR, h2, hFs ω]
    · have hSR : (slFN (prior ω) (F ω) N, ((F ω).cursor N).h) ∉ slSR k s N T u_of A := fun h => by
        have hEN := hd_iff.1 h.1
        obtain ⟨h1, h2, _⟩ := hrest hEN
        exact hm ⟨Eq.mp (congrArg (· ∈ A) (hobs_read ω h1 h2)) h.2, hEN⟩
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hSR]
  rw [hLHS_eq, hRHS_eq, lintegral_comp_of_given hGN hΨL_m, lintegral_comp_of_given hGN hΨR_m]
  -- Step 2: Equate the fiberwise integrals under `((F ω).cursor N).w.field k` for a.e. `ω ∈ E_0`!
  refine lintegral_congr_ae ?_
  filter_upwards [hae_E0, ae_restrict_of_ae (hFdata.and (hu_valid.and (hterm.and (hgeomN.and hgeomDone))))] with
    ω h0 ⟨hd, hv, ht, hgN, hgD⟩
  by_cases hrdy : ((F ω).cursor N).w.ready
  · exact slice_active (x := prior ω) (p := F ω) hk hT hE hEm hd hv hgN h0 hrdy hA hB
  · exact slice_connect (x := prior ω) (p := F ω) hk hT (hFk ω) (hFs ω) hd hv ht hgN h0 hgD hrdy hB

/-! ### 2. Single-pass inductive theorem `one_pass_good_and_fresh` -/

/-- Helper: measurable step map from `(prior, history n, w_n)` and `h_n` to the coded next step
`(prior, history (n+1), w_{n+1}, done_{n+1}, h_{n+1})`. -/
def nextObsOfCode {X : Type} (k : ℝ) (s : Side) (n : ℕ)
    (prior_x : X) (hist_n : ℕ → Curve × Word × Bool × (Sph → Sph))
    (cc_n : CodedCursor) (h_n : HField) :
    X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word × Bool × HField :=
  let st := stepCode k s (cc_n, h_n)
  let hist_next : ℕ → Curve × Word × Bool × (Sph → Sph) := fun i =>
    if i ≤ n then hist_n i else recordCode st.1
  (prior_x, hist_next, st.1.2.1, st.1.2.2.1, st.2)

theorem measurable_nextObsOfCode {X : Type} [MeasurableSpace X] (k : ℝ) (s : Side) (n : ℕ) :
    Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × CodedCursor) × HField =>
      nextObsOfCode k s n p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hst : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × CodedCursor) × HField =>
      stepCode k s (p.1.2.2, p.2) :=
    (measurable_stepCode k s).comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  refine (measurable_pi_iff.2 fun i => ?_).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp hst))).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp hst)))).prodMk
        (measurable_snd.comp hst)))
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceIte]
    exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  · simp only [hi, ↓reduceIte]
    exact measurable_recordCode.comp (measurable_fst.comp hst)

def nextL {X : Type} (A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word)) (B : Set HField)
    (o : X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word × Bool × HField) : ℝ≥0∞ :=
  if o.2.2.2.1 = false ∧ (o.1, o.2.1, o.2.2.1) ∈ A ∧ o.2.2.2.2 ∈ B then 1 else 0

def nextR {X : Type} (k : ℝ) (A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word)) (B : Set HField)
    (o : X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word × Bool × HField) : ℝ≥0∞ :=
  if o.2.2.2.1 = false ∧ (o.1, o.2.1, o.2.2.1) ∈ A then (o.2.2.1.field k) B else 0

def mkObs {X : Type} (n : ℕ) (x : X) (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) (st : CodedCursor × HField) :
    X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word × Bool × HField :=
  (x, fun i => if i ≤ n then hist i else recordCode st.1, st.1.2.1, st.1.2.2.1, st.2)

theorem nextObs_eq {X : Type} {k : ℝ} {s : Side} {n : ℕ} {x : X} {hist : ℕ → Curve × Word × Bool × (Sph → Sph)}
    {cc : CodedCursor} {h : HField} :
    nextObsOfCode k s n x hist cc h = mkObs n x hist (stepCode k s (cc, h)) := rfl

set_option maxHeartbeats 3200000 in
/-- Fiber identity across an active step. -/
theorem next_fiber_active {X : Type} [MeasurableSpace X] {k : ℝ} (hk : ordinary k) {s : Side} {n : ℕ} {w : Word}
    (hwok : PassWordOK k s w) (hrdy : w.ready) (x : X) (hist : ℕ → Curve × Word × Bool × (Sph → Sph))
    (C : C(N42_1ChartRead.K, Sph)) (q : Curve) {A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word)} {B : Set HField}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ y, nextL A B (nextObsOfCode k s n x hist (C, w, false, q) y) ∂w.field k =
    ∫⁻ y, nextR k A B (nextObsOfCode k s n x hist (C, w, false, q) y) ∂w.field k := by
  -- On `w.field k`, `a = sampleStage (k, w, h)` determines `obs.1, obs.2.1, obs.2.2.1, obs.2.2.2.1`!
  let A_stage : Set Stage := {a : Stage |
    a.life ≠ ⊤ ∧
    let t := a.life.toNNReal
    let F' := N42_1RecordOperations.compCode (C, N42_1StageChartCode.chartCode a t)
    let past' := q.join (N42_1RecordOperations.mapCurve C (Curve.ofRaw (PathMeasurable.raw a)))
    let w' := N42_1WordReads.rewordC a w t
    let hist' : ℕ → Curve × Word × Bool × (Sph → Sph) := fun i =>
      if i ≤ n then hist i else recordCode (F', w', false, past')
    (x, hist', w') ∈ A}
  have hAs_m : MeasurableSet A_stage := by
    have htop_m : MeasurableSet {a : Stage | a.life ≠ ⊤} :=
      (measurableSet_eq_fun PathMeasurable.measurable_life measurable_const).compl
    have ht_m : Measurable fun a : Stage => a.life.toNNReal :=
      ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
    have hF'_m : Measurable fun a : Stage =>
        N42_1RecordOperations.compCode (C, N42_1StageChartCode.chartCode a a.life.toNNReal) :=
      N42_1RecordOperations.measurable_compCode.comp
        (measurable_const.prodMk (N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht_m)))
    have hpast'_m : Measurable fun a : Stage =>
        q.join (N42_1RecordOperations.mapCurve C (Curve.ofRaw (PathMeasurable.raw a))) :=
      CurveMeas.measurable_join.comp (measurable_const.prodMk
        (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk PathMeasurable.measurable_path')))
    have hw'_m : Measurable fun a : Stage => N42_1WordReads.rewordC a w a.life.toNNReal :=
      N7_3Base.measurable_reword_stage.comp ((measurable_id.prodMk measurable_const).prodMk ht_m)
    have hhist'_m : Measurable fun a : Stage =>
        (fun i : ℕ => if i ≤ n then hist i else recordCode (N42_1RecordOperations.compCode (C, N42_1StageChartCode.chartCode a a.life.toNNReal),
          N42_1WordReads.rewordC a w a.life.toNNReal, false,
          q.join (N42_1RecordOperations.mapCurve C (Curve.ofRaw (PathMeasurable.raw a))))) := by
      refine measurable_pi_iff.2 fun i => ?_
      by_cases hi : i ≤ n
      · simp only [hi, ↓reduceIte]; exact measurable_const
      · simp only [hi, ↓reduceIte]
        exact measurable_recordCode.comp (hF'_m.prodMk (hw'_m.prodMk (measurable_const.prodMk hpast'_m)))
    exact htop_m.inter ((measurable_const.prodMk (hhist'_m.prodMk hw'_m)) hA)
  have hdis := (active_step_disintegration hk hwok hrdy).1 A_stage B hAs_m hB
  -- Match `∫⁻ h, ΦL ... ∂w.field k` with `(w.field k) {h | sampleStage ∈ A_stage ∧ a.life < ⊤ ∧ a.active ∈ B}`
  -- and `∫⁻ h, ΦR ... ∂w.field k` with `∫⁻ h in {sampleStage ∈ A_stage ∧ a.life < ⊤}, (a.reword w t).field k B ∂w.field k`!
  obtain ⟨GoodReg, _, hGood_sub, hGood_full⟩ := N7_3ActiveStep.exists_measurable_regular_set hk s
  have hreg_ae : ∀ᵐ y ∂w.field k, (sampleStage (k, w, y)).generated ∧
      Continuous (sampleStage (k, w, y)).W ∧ (sampleStage (k, w, y)).W 0 = 0 ∧
      (sampleStage (k, w, y)).toDrive.frozen w :=
    (hGood_full hwok).mono fun y hy => by
      have h := hGood_sub hy hrdy
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2⟩
  have hL_eq : ∫⁻ y, nextL A B (nextObsOfCode k s n x hist (C, w, false, q) y) ∂w.field k =
      (w.field k) {h | sampleStage (k, w, h) ∈ A_stage ∧
        (sampleStage (k, w, h)).life < ⊤ ∧
        (sampleStage (k, w, h)).active k h (sampleStage (k, w, h)).life.toNNReal ∈ B} := by
    have hae : (fun y => nextL A B (nextObsOfCode k s n x hist (C, w, false, q) y)) =ᵐ[w.field k]
        ({h | sampleStage (k, w, h) ∈ A_stage ∧ (sampleStage (k, w, h)).life < ⊤ ∧
          (sampleStage (k, w, h)).active k h (sampleStage (k, w, h)).life.toNNReal ∈ B}).indicator 1 := by
      filter_upwards [hreg_ae] with y hy
      have hact_eq := N62_4.activeCode_eq (k := k) (h := y) (t := (sampleStage (k, w, y)).life.toNNReal) hy.2.1 hy.2.2.1
      rw [nextObs_eq]
      by_cases htop : (sampleStage (k, w, y)).life = ⊤
      · rw [stepCode_top hrdy htop]
        exact (if_neg fun h => Bool.noConfusion (show true = false from h.1)).trans
          (indicator_one_notMem (fun h => h.1.1 htop)).symm
      · rw [stepCode_next hrdy htop]
        by_cases hs : y ∈ {h | sampleStage (k, w, h) ∈ A_stage ∧ (sampleStage (k, w, h)).life < ⊤ ∧
            (sampleStage (k, w, h)).active k h (sampleStage (k, w, h)).life.toNNReal ∈ B}
        · exact (if_pos ⟨rfl, hs.1.2, Eq.mpr (congrArg (· ∈ B) hact_eq) hs.2.2⟩).trans
            (indicator_one_mem hs).symm
        · exact (if_neg fun h => hs ⟨⟨htop, h.2.1⟩, lt_top_iff_ne_top.2 htop,
            Eq.mp (congrArg (· ∈ B) hact_eq) h.2.2⟩).trans (indicator_one_notMem hs).symm
    rw [lintegral_congr_ae hae]
    have ha_m : Measurable fun y : HField => sampleStage (k, w, y) :=
      sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hlife_m : Measurable fun y : HField => (sampleStage (k, w, y)).life :=
      PathMeasurable.measurable_life.comp ha_m
    have hact_m : Measurable fun y : HField =>
        N62_4.activeCode k (sampleStage (k, w, y)) y (sampleStage (k, w, y)).life.toNNReal :=
      (N62_4.measurable_activeCode k).comp
        ((ha_m.prodMk (ENNReal.measurable_toNNReal.comp hlife_m)).prodMk measurable_id)
    have hm0 : MeasurableSet {y : HField | sampleStage (k, w, y) ∈ A_stage ∧ (sampleStage (k, w, y)).life < ⊤ ∧
        N62_4.activeCode k (sampleStage (k, w, y)) y (sampleStage (k, w, y)).life.toNNReal ∈ B} :=
      (hAs_m.preimage ha_m).inter ((measurableSet_lt hlife_m measurable_const).inter (hact_m hB))
    refine lintegral_indicator_one_of_nullMeasurableSet (hm0.nullMeasurableSet.congr (set_ae_eq_of_iff ?_))
    filter_upwards [hreg_ae] with y hy
    have hact_eq := N62_4.activeCode_eq (k := k) (h := y) (t := (sampleStage (k, w, y)).life.toNNReal) hy.2.1 hy.2.2.1
    exact ⟨fun h => ⟨h.1, h.2.1, Eq.mp (congrArg (· ∈ B) hact_eq) h.2.2⟩,
      fun h => ⟨h.1, h.2.1, Eq.mpr (congrArg (· ∈ B) hact_eq) h.2.2⟩⟩
  have hR_eq : ∫⁻ y, nextR k A B (nextObsOfCode k s n x hist (C, w, false, q) y) ∂w.field k =
      ∫⁻ h in {h | sampleStage (k, w, h) ∈ A_stage ∧ (sampleStage (k, w, h)).life < ⊤},
        ((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal).field k B ∂w.field k := by
    have ha_m : Measurable fun y : HField => sampleStage (k, w, y) :=
      sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hset_m : MeasurableSet {h | sampleStage (k, w, h) ∈ A_stage ∧ (sampleStage (k, w, h)).life < ⊤} :=
      (hAs_m.preimage ha_m).inter (measurableSet_lt (PathMeasurable.measurable_life.comp ha_m) measurable_const)
    rw [← lintegral_indicator hset_m]
    refine lintegral_congr_ae (hreg_ae.mono fun y hy => ?_)
    have hrw := N42_1WordReads.rewordC_eq hy.2.2.2 (sampleStage (k, w, y)).life.toNNReal
    show nextR k A B (nextObsOfCode k s n x hist (C, w, false, q) y) = _
    rw [nextObs_eq]
    by_cases htop : (sampleStage (k, w, y)).life = ⊤
    · rw [stepCode_top hrdy htop]
      exact (if_neg fun h => Bool.noConfusion (show true = false from h.1)).trans
        (Set.indicator_of_notMem (fun h => h.1.1 htop) _).symm
    · rw [stepCode_next hrdy htop]
      by_cases hs : y ∈ {h | sampleStage (k, w, h) ∈ A_stage ∧ (sampleStage (k, w, h)).life < ⊤}
      · exact (if_pos ⟨rfl, hs.1.2⟩).trans ((congrArg (fun w' : Word => w'.field k B) hrw).trans
          (Set.indicator_of_mem hs (fun h : HField =>
            ((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal).field k B)).symm)
      · exact (if_neg fun h => hs ⟨⟨htop, h.2⟩, lt_top_iff_ne_top.2 htop⟩).trans
          (Set.indicator_of_notMem hs _).symm
  rw [hL_eq, hR_eq]; exact hdis

set_option maxHeartbeats 3200000 in
/-- Fiber identity across a connecting step. -/
theorem next_fiber_connect {X : Type} [MeasurableSpace X] {k : ℝ} (hk : ordinary k) {s : Side} {n : ℕ} {w : Word}
    (hwok : PassWordOK k s w) (hrdy : ¬ w.ready) (x₀ : X) (hist : ℕ → Curve × Word × Bool × (Sph → Sph))
    (C : C(N42_1ChartRead.K, Sph)) (q : Curve) {A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word)} {B : Set HField}
    (hB : MeasurableSet B) :
    ∫⁻ y, nextL A B (nextObsOfCode k s n x₀ hist (C, w, false, q) y) ∂w.field k =
    ∫⁻ y, nextR k A B (nextObsOfCode k s n x₀ hist (C, w, false, q) y) ∂w.field k := by
  by_cases hE : w.sites s ∩ s.ray = ∅
  · -- `done_{n+1} = true`: both `ΦL` and `ΦR` are identically `0`!
    have hL : (fun y => nextL A B (nextObsOfCode k s n x₀ hist (C, w, false, q) y)) = fun _ => 0 := by
      funext y; rw [nextObs_eq, stepCode_empty hrdy hE]; exact if_neg fun h => Bool.noConfusion (show true = false from h.1)
    have hR : (fun y => nextR k A B (nextObsOfCode k s n x₀ hist (C, w, false, q) y)) = fun _ => 0 := by
      funext y; rw [nextObs_eq, stepCode_empty hrdy hE]; exact if_neg fun h => Bool.noConfusion (show true = false from h.1)
    rw [hL, hR]
  · -- `E ≠ ∅`: `h_{n+1} = pullAdd (z ↦ z + x) 0 y` has pushforward law `(w.atNewRoot k x).field k`!
    obtain ⟨x, hx⟩ : ∃ x, x = connectX s w := ⟨_, rfl⟩
    have hlaw := hasLawOn_translate_word hk.1 w x
    have hprob_w : IsProbabilityMeasure (w.field k) := isProbabilityMeasure_word_field hk.1 w
    have htrans_m : Measurable fun y : HField => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) y :=
      N7_3Base.measurable_translate_field.comp (measurable_const.prodMk measurable_id)
    by_cases hmemA : (x₀,
        (fun i => if i ≤ n then hist i else recordCode (N42_1RecordOperations.compCode (C, N42_1RecordOperations.translateCode x),
          w.atNewRoot k x, false, q.join (N42_1RecordOperations.mapCurve C (Curve.ofRaw (N42_1RecordOperations.rawLine x))))),
        w.atNewRoot k x) ∈ A
    · have hL : (fun y => nextL A B (nextObsOfCode k s n x₀ hist (C, w, false, q) y)) =
          ((fun y : HField => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) y) ⁻¹' B).indicator (1 : HField → ℝ≥0∞) := by
        funext y
        rw [nextObs_eq, stepCode_connect hwok.1 hrdy hE hx]
        by_cases hy : y ∈ (fun y : HField => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) y) ⁻¹' B
        · exact (if_pos ⟨rfl, hmemA, hy⟩).trans (indicator_one_mem hy).symm
        · exact (if_neg fun h => hy h.2.2).trans (indicator_one_notMem hy).symm
      have hR : (fun y => nextR k A B (nextObsOfCode k s n x₀ hist (C, w, false, q) y)) = fun _ => (w.atNewRoot k x).field k B := by
        funext y
        rw [nextObs_eq, stepCode_connect hwok.1 hrdy hE hx]
        exact if_pos ⟨rfl, hmemA⟩
      rw [hL, hR, lintegral_const, measure_univ, mul_one, lintegral_indicator_one (htrans_m hB),
        ← Measure.map_apply htrans_m hB]
      exact congrArg (fun μ : Measure HField => μ B) hlaw.2
    · have hL : (fun y => nextL A B (nextObsOfCode k s n x₀ hist (C, w, false, q) y)) = fun _ => 0 := by
        funext y
        rw [nextObs_eq, stepCode_connect hwok.1 hrdy hE hx]
        exact if_neg fun h => hmemA h.2.1
      have hR : (fun y => nextR k A B (nextObsOfCode k s n x₀ hist (C, w, false, q) y)) = fun _ => 0 := by
        funext y
        rw [nextObs_eq, stepCode_connect hwok.1 hrdy hE hx]
        exact if_neg fun h => hmemA h.2
      rw [hL, hR]

set_option maxHeartbeats 3200000 in
/-- One-step induction of `Given` across `Cursor.step` (combining connect and active branches). -/
theorem given_next_step {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (n : ℕ)
    (hGn : Given (P.restrict {ω | ((F ω).cursor n).done = false})
      (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k))
    (hF_ae : AEMeasurable (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w))
      (P.restrict {ω | ((F ω).cursor (n + 1)).done = false}))
    (hH_ae : AEMeasurable (fun ω => ((F ω).cursor (n + 1)).h)
      (P.restrict {ω | ((F ω).cursor (n + 1)).done = false}))
    (hgeom_n : ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n))
    (hgeom_next : ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor (n + 1)))
    (hcode_next : ∀ᵐ ω ∂P, ∀ j ≤ n + 1,
      let st := (stepCode k s)^[j] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field)
      recordCode st.1 = ((F ω).cursor j).record ∧ st.1.2.1 = ((F ω).cursor j).w ∧
      st.1.2.2.1 = ((F ω).cursor j).done ∧ st.1.2.2.2 = ((F ω).cursor j).past ∧ st.2 = ((F ω).cursor j).h ∧
      (((F ω).cursor j).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = ((F ω).cursor j).chart z))
    (hEn_m : NullMeasurableSet {ω | ((F ω).cursor n).done = false} P)
    (hEnext_m : NullMeasurableSet {ω | ((F ω).cursor (n + 1)).done = false} P) :
    Given (P.restrict {ω | ((F ω).cursor (n + 1)).done = false})
      (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w))
      (fun ω => ((F ω).cursor (n + 1)).h) (fun z => z.2.2.field k) := by
  set E_n : Set Ω := {ω | ((F ω).cursor n).done = false}
  set E_next : Set Ω := {ω | ((F ω).cursor (n + 1)).done = false}
  have hsub : E_next ⊆ E_n := by
    intro ω hω
    by_contra hdone
    have ht : ((F ω).cursor n).done = true := Bool.eq_true_of_not_eq_false hdone
    have hstep : (F ω).cursor (n + 1) = (F ω).cursor n := by
      rw [cursor_succ]
      unfold Cursor.step; rw [if_pos ht]
    have hω' : ((F ω).cursor (n + 1)).done = false := hω
    rw [hstep] at hω'
    exact Bool.noConfusion (ht.symm.trans hω')
  -- Measurability & probability-measure properties of the target kernel `z ↦ z.2.2.field k`!
  have hKm : AEMeasurable (fun z : X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word => z.2.2.field k)
      ((P.restrict E_next).map (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w))) :=
    N7_3Base.aemeasurable_word_field_proj hk.1
  have hKprob : ∀ᵐ z ∂(P.restrict E_next).map (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w)),
      IsProbabilityMeasure (z.2.2.field k) :=
    Eventually.of_forall fun _ => isProbabilityMeasure_word_field hk.1 _
  refine ⟨hF_ae, hH_ae, hKm, hKprob, fun A B hA hB => ?_⟩
  -- Disintegrate BOTH sides under `P.restrict E_n` using `lintegral_comp_of_given hGn`!
  -- On every fiber `(x, hist, w)` with `PassWordOK k s w`, we evaluate the fiber integral over `h ~ w.field k`:
  --   * If `¬ w.ready` and `w.sites s ∩ s.ray = ∅`: `done_{n+1} = true`, so both fiber integrals are `0`.
  --   * If `¬ w.ready` and `w.sites s ∩ s.ray ≠ ∅`: `next` observation is deterministic in `(x, hist, w)` and
  --     `h_{n+1} = pullAdd (z ↦ z + x_s) 0 h`, whose pushforward under `w.field k` is `(w.atNewRoot k x_s).field k`
  --     by `hasLawOn_translate_word hk.1 hw.1 x_s`!
  --   * If `w.ready`: `a = sampleStage (k, w, h)` has law `stageLaw k w`, and by `active_step_disintegration.1 hk hw hrdy`,
  --     conditional on `a`, on `{a.life < ⊤}`, `h_{n+1} = a.active k h t` has law `(a.reword w t).field k`!
  -- Obtain the Borel-measurable `toCode` from `N4_6ChartCode.exists_continuous_code`
  -- so both `ΦL` and `ΦR` are genuine Borel measurable functions!
  obtain ⟨toCode, htoCode_m, htoCode_eq⟩ := exists_chart_code
  let ΦL : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞ := fun p =>
    nextL A B (nextObsOfCode k s n p.1.1 p.1.2.1 (toCode (p.1.2.1 n).2.2.2, p.1.2.2, false, (p.1.2.1 n).1) p.2)
  let ΦR : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞ := fun p =>
    nextR k A B (nextObsOfCode k s n p.1.1 p.1.2.1 (toCode (p.1.2.1 n).2.2.2, p.1.2.2, false, (p.1.2.1 n).1) p.2)
  have hobs_m : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
      nextObsOfCode k s n p.1.1 p.1.2.1 (toCode (p.1.2.1 n).2.2.2, p.1.2.2, false, (p.1.2.1 n).1) p.2 := by
    have hrec_n : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
        p.1.2.1 n := (measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hcc : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
        (toCode (p.1.2.1 n).2.2.2, p.1.2.2, false, (p.1.2.1 n).1) :=
      (htoCode_m.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hrec_n)))).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_const.prodMk (measurable_fst.comp hrec_n)))
    exact (measurable_nextObsOfCode k s n).comp
      (((measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk hcc)).prodMk measurable_snd)
  have hΦL_m : Measurable ΦL := by
    show Measurable fun p => nextL A B _
    unfold nextL
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hobs_m)))) measurable_const).inter
      ((((measurable_fst.comp hobs_m).prodMk ((measurable_fst.comp (measurable_snd.comp hobs_m)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hobs_m))))) hA).inter
        ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hobs_m)))) hB))
  have hΦR_m : Measurable ΦR := by
    show Measurable fun p => nextR k A B _
    unfold nextR
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hobs_m)))) measurable_const).inter
        (((measurable_fst.comp hobs_m).prodMk ((measurable_fst.comp (measurable_snd.comp hobs_m)).prodMk
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hobs_m))))) hA)
    · exact ((Measure.measurable_coe hB).comp (N7_3Base.measurable_word_field k hk.1)).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hobs_m)))
  -- On `E_n`, `nextObsOfCode` matches `(prior, history (n+1), w_{n+1}, done_{n+1}, h_{n+1})` almost everywhere!
  have hae_obs : ∀ᵐ ω ∂P.restrict E_n,
      let obs := nextObsOfCode k s n (prior ω) ((F ω).history n)
        (toCode (((F ω).history n n).2.2.2), ((F ω).cursor n).w, false, ((F ω).history n n).1)
        ((F ω).cursor n).h
      obs = (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w,
        ((F ω).cursor (n + 1)).done, ((F ω).cursor (n + 1)).h) := by
    have hae_En : ∀ᵐ ω ∂P.restrict E_n, ω ∈ E_n := by
      rw [ae_restrict_iff'₀ hEn_m]; exact Eventually.of_forall fun _ h => h
    filter_upwards [hae_En, ae_restrict_of_ae (hcode_next.and hgeom_n)] with ω hndn ⟨hc, hgn⟩
    obtain ⟨_, hw_n, hdone_n, hpast_n, hh_n, hchart_n⟩ := hc n (Nat.le_succ n)
    obtain ⟨hrec_1, hw_1, hdone_1, _, hh_1, _⟩ := hc (n + 1) le_rfl
    obtain ⟨_, _, _, hcont_n, _⟩ := hgn.chart_spec hndn
    have hto_eq : toCode (((F ω).history n n).2.2.2) =
        ((stepCode k s)^[n] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field)).1.1 := by
      ext z
      exact ((htoCode_eq _ (history_chart_continuousOn hcont_n) z).trans (history_chart z)).trans (hchart_n hndn z).symm
    have hst_eq : stepCode k s ((toCode (((F ω).history n n).2.2.2), ((F ω).cursor n).w, false, ((F ω).history n n).1),
        ((F ω).cursor n).h) =
        (stepCode k s)^[n + 1] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field) := by
      rw [Function.iterate_succ_apply']; congr 1
      refine Prod.ext (Prod.ext hto_eq (Prod.ext hw_n.symm (Prod.ext (hdone_n.trans hndn).symm ?_))) hh_n.symm
      simpa [Pass.history, Cursor.record] using hpast_n.symm
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · show (if i ≤ n then (F ω).history n i else recordCode (stepCode k s ((toCode (((F ω).history n n).2.2.2),
        ((F ω).cursor n).w, false, ((F ω).history n n).1), ((F ω).cursor n).h)).1) =
          ((F ω).cursor (min i (n + 1))).record
      by_cases hi : i ≤ n
      · rw [if_pos hi, min_eq_left (hi.trans (Nat.le_succ n))]
        show ((F ω).cursor (min i n)).record = _
        rw [min_eq_left hi]
      · rw [if_neg hi, hst_eq, min_eq_right (show n + 1 ≤ i by omega)]
        exact hrec_1
    · exact (congrArg (fun st : CodedCursor × HField => st.1.2.1) hst_eq).trans hw_1
    · exact (congrArg (fun st : CodedCursor × HField => st.1.2.2.1) hst_eq).trans hdone_1
    · exact (congrArg (fun st : CodedCursor × HField => st.2) hst_eq).trans hh_1
  have hLHS : (P.restrict E_next) {ω | (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w) ∈ A ∧
      ((F ω).cursor (n + 1)).h ∈ B} =
      ∫⁻ ω, ΦL ((prior ω, (F ω).history n, ((F ω).cursor n).w), ((F ω).cursor n).h) ∂P.restrict E_n := by
    have hset : NullMeasurableSet {ω | (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w) ∈ A ∧
        ((F ω).cursor (n + 1)).h ∈ B} (P.restrict E_next) :=
      (hF_ae.nullMeasurable hA).inter (hH_ae.nullMeasurable hB)
    rw [← lintegral_indicator_one_of_nullMeasurableSet hset,
      ← Measure.restrict_restrict_of_subset hsub (μ := P),
      setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet (hEnext_m.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine lintegral_congr_ae (hae_obs.mono fun ω hobs => ?_)
    simp only [ΦL, hobs, nextL, E_next, Set.indicator_apply, mem_setOf_eq, Pi.one_apply]
    by_cases hd : ((F ω).cursor (n + 1)).done = false <;> simp [hd]
  have hRHS : ∫⁻ ω in (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w)) ⁻¹' A,
      (((F ω).cursor (n + 1)).w.field k) B ∂P.restrict E_next =
      ∫⁻ ω, ΦR ((prior ω, (F ω).history n, ((F ω).cursor n).w), ((F ω).cursor n).h) ∂P.restrict E_n := by
    rw [setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet (hF_ae.nullMeasurable hA),
      ← Measure.restrict_restrict_of_subset hsub (μ := P),
      setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet (hEnext_m.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine lintegral_congr_ae (hae_obs.mono fun ω hobs => ?_)
    simp only [ΦR, hobs, nextR, E_next, Set.indicator_apply, mem_setOf_eq, mem_preimage]
    by_cases hd : ((F ω).cursor (n + 1)).done = false <;> simp [hd]
  rw [hLHS, hRHS, lintegral_comp_of_given hGn hΦL_m, lintegral_comp_of_given hGn hΦR_m]
  -- Now compare fiberwise under `w_n.field k` for a.e. `ω ∈ E_n` (where `PassWordOK k s w_n` holds)!
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hgeom_n] with ω hg
  by_cases hrdy : ((F ω).cursor n).w.ready
  · exact next_fiber_active (n := n) (A := A) hk hg.word_ok hrdy (prior ω) ((F ω).history n)
      (toCode ((F ω).history n n).2.2.2) ((F ω).history n n).1 hA hB
  · exact next_fiber_connect (n := n) (A := A) hk hg.word_ok hrdy (prior ω) ((F ω).history n)
      (toCode ((F ω).history n n).2.2.2) ((F ω).history n n).1 hB

set_option maxHeartbeats 3200000 in
/-- One-step induction of `CursorGeom`, strict `sepSiteCount` decrease, and Borel code matching! -/
theorem ae_step_geom_and_count {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (n : ℕ)
    (hGn : Given (P.restrict {ω | ((F ω).cursor n).done = false})
      (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k))
    (hgeom_n : ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n))
    (hcnt_n : ∀ᵐ ω ∂P, ((F ω).cursor n).done = false →
      sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length)
    (hdone_ae : AEMeasurable (fun ω => ((F ω).cursor n).done) P) :
    ∀ᵐ ω ∂P,
      CursorGeom k s (F ω).data (F ω).field ((F ω).cursor (n + 1)) ∧
      (((F ω).cursor (n + 1)).done = false →
        sepSiteCount s ((F ω).cursor (n + 1)).w + (n + 1) ≤ (F ω).data.steps.length) ∧
      (((F ω).cursor n).done = false → ((F ω).cursor n).w.ready →
        let a := sampleStage (k, ((F ω).cursor n).w, ((F ω).cursor n).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole) ∧
        (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
          MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
          (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
          a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
          a.zipChart a.life.toNNReal pole = pole) ∧
        a.toDrive.frozen ((F ω).cursor n).w) := by
  -- Disintegrate the bad active-stage event on `E_n = {done_n = false}` via `lintegral_comp_of_given hGn`!
  -- For EVERY fiber with `PassWordOK k s w` and `w.ready`, `ae_stage_regular_of_passWordOK` gives measure `0` for the bad event!
  set E_n : Set Ω := {ω | ((F ω).cursor n).done = false}
  let RegSet : Set (Word × HField) := {p | p.1.ready →
    let a := sampleStage (k, p.1, p.2)
    a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
    Disjoint a.path.trace s.opp.physicalRay ∧
    (a.life = ⊤ → a.path.finish = pole) ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) = a.life →
      PassWordOK k s (a.reword p.1 t) ∧ sepSiteCount s (a.reword p.1 t) < sepSiteCount s p.1 ∧
      ¬ (a.reword p.1 t).ready ∧
      (∀ i : Fin p.1.left.length, a.toDrive.left p.1 i t =
        -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-p.1.xL i) t) ∧
      (∀ j : Fin p.1.right.length, a.toDrive.right p.1 j t =
        MartChar.RealFlow.rightImg a.toDrive.realDriver (p.1.xR j) t)) ∧
    (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
      MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
      (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
      a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
      a.zipChart a.life.toNNReal pole = pole) ∧
    a.toDrive.frozen p.1}
  -- Using a Borel measurable subset `GoodReg ⊆ RegSet` with `(w.field k) {h | (w, h) ∉ GoodReg} = 0` for all `PassWordOK k s w`:
  have hae_reg : ∀ᵐ ω ∂P.restrict E_n, (((F ω).cursor n).w, ((F ω).cursor n).h) ∈ RegSet := by
    obtain ⟨GoodReg, hGood_m, hGood_sub, hGood_full⟩ := N7_3ActiveStep.exists_measurable_regular_set hk s
    have hzero : ∫⁻ ω, (GoodRegᶜ).indicator (1 : Word × HField → ℝ≥0∞) (((F ω).cursor n).w, ((F ω).cursor n).h) ∂P.restrict E_n = 0 := by
      have hm : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
          (GoodRegᶜ).indicator (1 : Word × HField → ℝ≥0∞) (p.1.2.2, p.2) :=
        (measurable_const.indicator hGood_m.compl).comp
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      rw [lintegral_comp_of_given hGn hm]
      refine (lintegral_congr_ae (ae_restrict_of_ae (hgeom_n.mono fun ω hg => ?_))).trans lintegral_zero
      have hfull := hGood_full hg.word_ok
      have hnull : ((((F ω).cursor n).w).field k) {y | (((F ω).cursor n).w, y) ∉ GoodReg} = 0 := by
        exact ae_iff.1 hfull
      have hind : (fun y : HField => (GoodRegᶜ).indicator (1 : Word × HField → ℝ≥0∞) (((F ω).cursor n).w, y)) =
          ({y | (((F ω).cursor n).w, y) ∉ GoodReg}).indicator 1 := by
        ext y; by_cases h : (((F ω).cursor n).w, y) ∈ GoodReg <;> simp [h]
      have hm' : MeasurableSet {y : HField | (((F ω).cursor n).w, y) ∉ GoodReg} :=
        (measurable_const.prodMk measurable_id) hGood_m.compl
      rw [hind]; exact (lintegral_indicator_one hm').trans hnull
    have hae_g : ∀ᵐ ω ∂P.restrict E_n, (((F ω).cursor n).w, ((F ω).cursor n).h) ∈ GoodReg := by
      have hpair : AEMeasurable (fun ω => (((F ω).cursor n).w, ((F ω).cursor n).h)) (P.restrict E_n) :=
        ((measurable_snd.comp measurable_snd).comp_aemeasurable hGn.1).prodMk hGn.2.1
      rw [ae_iff]
      have hpre : {ω | (((F ω).cursor n).w, ((F ω).cursor n).h) ∉ GoodReg} =
          (fun ω => (((F ω).cursor n).w, ((F ω).cursor n).h)) ⁻¹' GoodRegᶜ := rfl
      rw [hpre, ← lintegral_indicator_one_of_nullMeasurableSet
        (hpair.nullMeasurable hGood_m.compl)]
      exact hzero
    exact hae_g.mono fun ω h => hGood_sub h
  -- Combine `hae_reg` on `E_n` with `done_n = true` on `E_nᶜ`!
  have hae_all : ∀ᵐ ω ∂P, ((F ω).cursor n).done = false → (((F ω).cursor n).w, ((F ω).cursor n).h) ∈ RegSet := by
    rw [ae_restrict_iff'₀ (nullMeasurableSet_done_false hdone_ae)] at hae_reg
    exact hae_reg
  filter_upwards [hgeom_n, hcnt_n, hae_all] with ω hgn hcn hreg
  have hstep : (F ω).cursor (n + 1) = ((F ω).cursor n).step k s := by
    rw [cursor_succ, hFk ω, hFs ω]
  rw [hstep]
  by_cases hdone : ((F ω).cursor n).done = true
  · simp only [Cursor.step, hdone, ↓reduceIte]
    exact ⟨hgn, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · have hnd : ((F ω).cursor n).done = false := Bool.eq_false_iff.2 hdone
    by_cases hrdy : ((F ω).cursor n).w.ready
    · simp only [Cursor.step, hnd, Bool.false_eq_true, ↓reduceIte, hrdy]
      have hr := hreg hnd hrdy
      obtain ⟨hg', hlt⟩ := cursorGeom_activeStep hk hgn hnd hrdy ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1⟩
      refine ⟨hg', fun hnd' => ?_, fun _ _ => ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩⟩
      have h1 := hlt hnd'
      have h2 := hcn hnd
      omega
    · have hst : ((F ω).cursor n).step k s = ((F ω).cursor n).connect k s := by
        simp only [Cursor.step, hnd, Bool.false_eq_true, ↓reduceIte, hrdy]
      rw [hst]
      refine ⟨cursorGeom_connect hk hgn hnd hrdy, fun hnd' => ?_, fun _ hr => (hrdy hr).elim⟩
      -- If `((F ω).cursor n).connect k s` still has `done = false`, then `E ≠ ∅`, so `connect_ok` gives strict decrease!
      have hE : ¬ ((F ω).cursor n).w.sites s ∩ s.ray = ∅ := fun hE => by
        have h := congrArg Cursor.done (step_empty (k := k) hnd hrdy hE)
        rw [hst] at h
        exact Bool.noConfusion (hnd'.symm.trans h)
      have hw : (((F ω).cursor n).connect k s).w =
          ((F ω).cursor n).w.atNewRoot k (s.sign * sInf (abs '' (((F ω).cursor n).w.sites s ∩ s.ray))) := by
        simp only [Cursor.connect, hE, ↓reduceIte]
      have h1 := (connect_ok hk hgn.word_ok hrdy (Set.nonempty_iff_ne_empty.2 hE)).2
      have h2 := hcn hnd
      rw [hw]
      omega

set_option maxHeartbeats 3200000 in
/-- Terminal noise conditional law `(Pass.fresh).2`: partition `Ω` over `{length = N + 1}` and
apply `terminal_connect_affine` + `hasLawOn_pullAdd_H` (connect terminal) and
`terminal_active_affine` + `active_step_disintegration.2` + `hasLawOn_pullAdd_H` (active terminal)! -/
theorem given_terminal_noise_of_steps {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} {u_of : X → Wall} (hu_m : Measurable u_of)
    (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hFdata : ∀ᵐ ω ∂P, (F ω).data = u_of (prior ω))
    (hu_valid : ∀ᵐ ω ∂P, (F ω).data.valid)
    (hterm : ∀ᵐ ω ∂P, (F ω).terminates)
    (hG : ∀ n, Given (P.restrict {ω | ((F ω).cursor n).done = false})
      (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k))
    (hgeom : ∀ n, ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n))
    (hreg : ∀ n, ∀ᵐ ω ∂P, ((F ω).cursor n).done = false → ((F ω).cursor n).w.ready →
      let a := sampleStage (k, ((F ω).cursor n).w, ((F ω).cursor n).h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole))
    (hrem_ae : AEMeasurable (fun ω => (F ω).remaining) P)
    (hend_ae : AEMeasurable (fun ω => (F ω).endHistory) P)
    (hnoise_ae : AEMeasurable (fun ω => (F ω).noise) P) :
    Given P (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining))
      (fun ω => (F ω).noise) (fun z => (passWord k z.2.2.1 z.2.2.2).field k) := by
  have hprior_ae : AEMeasurable prior P := by
    have h0 := (hG 0).1
    have hd0 : {ω | ((F ω).cursor 0).done = false} = univ := by ext ω; simp [Pass.cursor, Cursor.beginPass]
    rw [hd0, Measure.restrict_univ] at h0
    exact measurable_fst.comp_aemeasurable h0
  have hF_ae : AEMeasurable (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) P :=
    hprior_ae.prodMk (hend_ae.prodMk ((aemeasurable_const.congr (Eventually.of_forall fun ω => (hFs ω).symm)).prodMk hrem_ae))
  have hKm : AEMeasurable (fun z : X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall =>
      (passWord k z.2.2.1 z.2.2.2).field k)
      (P.map (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining))) :=
    (N7_3Base.measurable_word_field k hk.1).comp_aemeasurable
      ((N7_3Base.measurable_passWord_joint k).comp_aemeasurable (measurable_snd.comp measurable_snd).aemeasurable)
  have hgood_all : ∀ᵐ ω ∂P, (F ω).good := by
    filter_upwards [hterm, hu_valid, ae_all_iff.2 hgeom] with ω ht hv hg
    exact (pass_good_of_cursorGeom hk (hFk ω) hv ht (by rw [hFs ω]; exact hg (F ω).length)).1
  have hKprob : ∀ᵐ z ∂P.map (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)),
      IsProbabilityMeasure ((passWord k z.2.2.1 z.2.2.2).field k) :=
    Eventually.of_forall fun _ => isProbabilityMeasure_word_field hk.1 _
  refine ⟨hF_ae, hnoise_ae, hKm, hKprob, fun A B hA hB => ?_⟩
  -- Partition `Ω` into the countable disjoint events `E_N := {ω | (F ω).length = N + 1}` (since `done_0 = false` → `length ≥ 1` on `terminates`)!
  let E : ℕ → Set Ω := fun N => {ω | ((F ω).cursor N).done = false ∧ ((F ω).cursor (N + 1)).done = true}
  have hdisj : Pairwise (Function.onFun Disjoint E) := fun N₁ N₂ hne => by
    show Disjoint (E N₁) (E N₂)
    rw [Set.disjoint_left]
    rintro ω ⟨h1f, h1t⟩ ⟨h2f, h2t⟩
    -- Monotonicity of `done`: once `done = true`, all later cursors stay `done = true`!
    have hmono : ∀ a b, a ≤ b → ((F ω).cursor a).done = true → ((F ω).cursor b).done = true := by
      intro a b hab
      induction hab with
      | refl => exact id
      | step _ ih =>
        intro ht
        rw [cursor_succ]; unfold Cursor.step; rw [if_pos (ih ht)]; exact ih ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hmono (N₁ + 1) N₂ hlt h1t] at h2f; exact Bool.noConfusion h2f
    · rw [hmono (N₂ + 1) N₁ hgt h2t] at h1f; exact Bool.noConfusion h1f
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ N, E N := by
    filter_upwards [hterm] with ω ht
    have hpos : 0 < (F ω).length := by
      by_contra h0; have h0' : (F ω).length = 0 := Nat.eq_zero_of_not_pos h0
      have hdone0 : ((F ω).cursor 0).done = true := h0' ▸ Nat.sInf_mem ht
      simp [Pass.cursor, Cursor.beginPass] at hdone0
    refine mem_iUnion.2 ⟨(F ω).length - 1, ?_, ?_⟩
    · exact Bool.eq_false_iff.2 fun ht' => by
        have h : (F ω).length ≤ (F ω).length - 1 :=
          Nat.sInf_le (s := {n | ((F ω).cursor n).done = true}) ht'
        omega
    · have : (F ω).length - 1 + 1 = (F ω).length := Nat.sub_add_cancel hpos
      rw [this]; exact Nat.sInf_mem ht
  have hlen_eq : ∀ N ω, ω ∈ E N → (F ω).length = N + 1 := fun N ω h => length_eq_of_step h.1 h.2
  have hEm : ∀ N, NullMeasurableSet (E N) P := fun N => by
    -- `E N = {ω | (endHistory N).2.2.1 = false ∧ (endHistory (N + 1)).2.2.1 = true}`!
    have heq : E N = (fun ω => (F ω).endHistory) ⁻¹' {hist | (hist N).2.2.1 = false ∧ (hist (N + 1)).2.2.1 = true} := by
      ext ω; simp [E, Pass.endHistory, Cursor.record]
    rw [heq]
    exact hend_ae.nullMeasurable
      ((measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply N)))) measurable_const).inter
       (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (N + 1))))) measurable_const))
  have hE0m : ∀ N, NullMeasurableSet {ω | ((F ω).cursor N).done = false} P := fun N => by
    have heq : {ω | ((F ω).cursor N).done = false} =
        (fun ω => (F ω).endHistory) ⁻¹' {hist | (hist N).2.2.1 = false} := by
      ext ω; simp [Pass.endHistory, Cursor.record]
    rw [heq]
    exact hend_ae.nullMeasurable
      (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply N)))) measurable_const)
  -- Check the rectangle identity on EACH slice `E N` by disintegrating `hG N` (splitting `¬ w_N.ready` vs `w_N.ready`)!
  have hslice : ∀ N : ℕ,
      (P.restrict (E N)) {ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} =
      ∫⁻ ω in (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A,
        ((passWord k (F ω).side (F ω).remaining).field k) B ∂P.restrict (E N) := by
    intro N
    exact N7_3OnePass.slice_terminal_noise hk s hu_m F hFk hFs hFdata hu_valid hterm N
      (hG N) (hgeom N) (hgeom (N + 1)) (hreg N) hA hB (hE0m N) (hEm N)
      ((hF_ae.nullMeasurable hA).inter (hnoise_ae.nullMeasurable hB)) (hF_ae.nullMeasurable hA)
  -- Sum `hslice N` over `N : ℕ` using countable additivity (`measure_iUnion` + `lintegral_iUnion`)!
  have hP_eq : P = Measure.sum fun N => P.restrict (E N) := by
    ext S hS
    rw [Measure.sum_apply _ hS]
    have h1 : P S = P (S ∩ ⋃ N, E N) :=
      measure_congr (hcover.mono fun ω hω => propext ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩)
    rw [h1, inter_iUnion, measure_iUnion₀
      (fun i j hij => ((hdisj hij).mono inter_subset_right inter_subset_right).aedisjoint)
      (fun N => hS.nullMeasurableSet.inter (hEm N))]
    refine tsum_congr fun N => ?_
    rw [Measure.restrict_apply₀' (hEm N)]
  conv_lhs => rw [hP_eq]
  rw [Measure.sum_apply_of_countable]
  conv_rhs => rw [hP_eq]
  rw [Measure.restrict_sum_of_countable, lintegral_sum_measure]
  exact tsum_congr hslice

set_option maxHeartbeats 3200000 in
/-- **Main single-pass theorem**: for any probability measure `P` carrying a pass `F : Ω → Pass`
with fixed `(k, s)` (`ordinary k`), `prior`-measurable valid wall `(F ω).data`, and initial field
law `(passWord k s (F ω).data).field k` given `prior`:
1. `∀ᵐ ω ∂P, (F ω).good`;
2. if `∀ᵐ ω ∂P, ∀ x ≥ 0, 0 ≤ (F ω).data.val x`, then `∀ᵐ ω ∂P, ∀ x ≥ 0, (F ω).remaining.val x = 0`;
3. `Pass.fresh P k prior F`. -/
theorem one_pass_good_and_fresh {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} {u_of : X → Wall} (hu_m : Measurable u_of)
    (F : Ω → Pass)
    (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hFdata : ∀ᵐ ω ∂P, (F ω).data = u_of (prior ω))
    (hu_valid : ∀ᵐ ω ∂P, (u_of (prior ω)).valid)
    (hinit : Given P prior (fun ω => (F ω).field) (fun x => (passWord k s (u_of x)).field k)) :
    (∀ᵐ ω ∂P, (F ω).good) ∧
    ((∀ᵐ ω ∂P, ∀ x : ℝ, 0 ≤ x → 0 ≤ (F ω).data.val x) →
      ∀ᵐ ω ∂P, ∀ x : ℝ, 0 ≤ x → (F ω).remaining.val x = 0) ∧
    Pass.fresh P k prior F := by
  have hu_valid_F : ∀ᵐ ω ∂P, (F ω).data.valid :=
    hFdata.and hu_valid |>.mono fun ω ⟨hd, hv⟩ => hd.symm ▸ hv
  -- Borel coded state `(stepCode k s)^[n]` is `AEMeasurable` on `Ω` for EVERY `n : ℕ`!
  have hcode_ae : ∀ n : ℕ, AEMeasurable (fun ω =>
      (stepCode k s)^[n] ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)) P := by
    intro n
    have h0 : AEMeasurable (fun ω =>
        ((((idCode, passWord k s (u_of (prior ω)), false, Curve.const (pt 0)) : CodedCursor), (F ω).field) : CodedCursor × HField)) P :=
      (aemeasurable_const.prodMk (((measurable_passWord k s).comp hu_m |>.comp_aemeasurable hinit.1).prodMk
        (aemeasurable_const.prodMk aemeasurable_const))).prodMk hinit.2.1
    exact ((measurable_stepCode k s).iterate n).comp_aemeasurable h0
  -- Simultaneous induction on `n : ℕ`:
  have hInd : ∀ n : ℕ,
      Given (P.restrict {ω | ((F ω).cursor n).done = false})
        (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
        (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k) ∧
      (∀ᵐ ω ∂P, ∀ j ≤ n, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor j)) ∧
      (∀ᵐ ω ∂P, ((F ω).cursor n).done = false →
        sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length) ∧
      (∀ᵐ ω ∂P, ∀ j ≤ n,
        let st := (stepCode k s)^[j] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field)
        recordCode st.1 = ((F ω).cursor j).record ∧ st.1.2.1 = ((F ω).cursor j).w ∧
        st.1.2.2.1 = ((F ω).cursor j).done ∧ st.1.2.2.2 = ((F ω).cursor j).past ∧ st.2 = ((F ω).cursor j).h ∧
        (((F ω).cursor j).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = ((F ω).cursor j).chart z)) ∧
      (∀ᵐ ω ∂P, ∀ j < n, ((F ω).cursor j).done = false → ((F ω).cursor j).w.ready →
        let a := sampleStage (k, ((F ω).cursor j).w, ((F ω).cursor j).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole) ∧
        (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
          MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
          (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
          a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
          a.zipChart a.life.toNNReal pole = pole) ∧
        a.toDrive.frozen ((F ω).cursor j).w) := by
    intro n
    induction n with
    | zero =>
      have hdone0 : {ω | ((F ω).cursor 0).done = false} = univ := by
        ext ω; simp [Pass.cursor, Cursor.beginPass]
      refine ⟨?_, ?_, ?_, ?_, Eventually.of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
      · rw [hdone0, Measure.restrict_univ]
        let φ₀ : X → X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word := fun x =>
          (x, fun _ => (Curve.const (pt 0), passWord k s (u_of x), false, fun z => if z ∈ closure half then z else pole),
            passWord k s (u_of x))
        have hφ₀_ae : (fun ω => (prior ω, (F ω).history 0, ((F ω).cursor 0).w)) =ᵐ[P] φ₀ ∘ prior :=
          hFdata.mono fun ω hd => by
            have hc0 : (F ω).cursor 0 = Cursor.beginPass k s (u_of (prior ω)) (F ω).field := by
              rw [← hd]; simp [Pass.cursor, hFk ω, hFs ω]
            refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
            · exact (congrArg (fun m => ((F ω).cursor m).record) (Nat.min_zero i)).trans
                ((congrArg Cursor.record hc0).trans rfl)
            · exact (congrArg Cursor.w hc0).trans rfl
        have hG0 := given_map_deterministic hinit (N7_3Geometry.measurable_init_obs hk s hu_m)
          (T := fun _ y => y) measurable_snd (N7_3Base.aemeasurable_word_field_proj hk.1)
          (Eventually.of_forall fun _ => isProbabilityMeasure_word_field hk.1 _)
          (Eventually.of_forall fun x => Measure.map_id)
        exact N7_3OnePass.given_congr_ae hG0 hφ₀_ae.symm (Eventually.of_forall fun _ => rfl)
      · filter_upwards [hu_valid_F] with ω hω j hj
        rw [Nat.eq_zero_of_le_zero hj]
        have hc0 : (F ω).cursor 0 = Cursor.beginPass k s (F ω).data (F ω).field := by
          simp [Pass.cursor, hFk ω, hFs ω]
        rw [hc0]; exact cursorGeom_beginPass hk s hω (F ω).field
      · filter_upwards [hu_valid_F] with ω _ _
        simp only [Pass.cursor, Function.iterate_zero, id_eq, Cursor.beginPass, hFk ω, hFs ω, add_zero]
        exact sepSiteCount_passWord_le k s (F ω).data
      · filter_upwards [hu_valid_F] with ω hω j hj
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0
        have hcm := stepCode_matches_cursor hk (hFk ω) 0
          (fun _ h0 => by
            rw [Nat.eq_zero_of_le_zero h0]
            have hc0 : (F ω).cursor 0 = Cursor.beginPass k s (F ω).data (F ω).field := by
              simp [Pass.cursor, hFk ω, hFs ω]
            rw [hFs ω, hc0]; exact cursorGeom_beginPass hk s hω (F ω).field)
          (fun _ h0 => (Nat.not_lt_zero _ h0).elim)
        simpa [hFs ω] using hcm
    | succ n ih =>
      obtain ⟨hGn, hgeom_n, hcnt_n, hcode_n, hreg_n⟩ := ih
      have hdone_ae_n : AEMeasurable (fun ω => ((F ω).cursor n).done) P :=
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp_aemeasurable (hcode_ae n)).congr
          (hFdata.and hcode_n |>.mono fun ω ⟨hd, hc⟩ => by
            have h := hc n le_rfl
            rw [hd] at h
            exact h.2.2.1)
      have hstep_ae := ae_step_geom_and_count hk s F hFk hFs n hGn (hgeom_n.mono fun _ h => h n le_rfl) hcnt_n hdone_ae_n
      have hgeom_next : ∀ᵐ ω ∂P, ∀ j ≤ n + 1, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor j) := by
        filter_upwards [hgeom_n, hstep_ae] with ω hg hs j hj
        rcases Nat.le_succ_iff.1 hj with hle | rfl
        · exact hg j hle
        · exact hs.1
      have hcnt_next : ∀ᵐ ω ∂P, ((F ω).cursor (n + 1)).done = false →
          sepSiteCount s ((F ω).cursor (n + 1)).w + (n + 1) ≤ (F ω).data.steps.length :=
        hstep_ae.mono fun _ h => h.2.1
      have hreg_next : ∀ᵐ ω ∂P, ∀ j < n + 1, ((F ω).cursor j).done = false → ((F ω).cursor j).w.ready →
          let a := sampleStage (k, ((F ω).cursor j).w, ((F ω).cursor j).h)
          a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
          Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole) ∧
          (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
            MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
            (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
            a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
            a.zipChart a.life.toNNReal pole = pole) ∧
          a.toDrive.frozen ((F ω).cursor j).w := by
        filter_upwards [hreg_n, hstep_ae] with ω hr hs j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · exact hr j hlt
        · exact hs.2.2
      have hcode_next : ∀ᵐ ω ∂P, ∀ j ≤ n + 1,
          let st := (stepCode k s)^[j] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field)
          recordCode st.1 = ((F ω).cursor j).record ∧ st.1.2.1 = ((F ω).cursor j).w ∧
          st.1.2.2.1 = ((F ω).cursor j).done ∧ st.1.2.2.2 = ((F ω).cursor j).past ∧ st.2 = ((F ω).cursor j).h ∧
          (((F ω).cursor j).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = ((F ω).cursor j).chart z) := by
        filter_upwards [hcode_n, hgeom_next, hreg_next] with ω hc hg' hr j hj
        rcases Nat.le_succ_iff.1 hj with hle | rfl
        · exact hc j hle
        · have hcm := stepCode_matches_cursor hk (hFk ω) (n + 1)
            (fun i hi => by simpa [hFs ω] using hg' i hi)
            (fun i hi hd hrdy => by
              have h := hr i hi hd hrdy
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩)
          simpa [hFs ω] using hcm
      have hdone_ae_next : AEMeasurable (fun ω => ((F ω).cursor (n + 1)).done) P :=
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp_aemeasurable (hcode_ae (n + 1))).congr
          (hFdata.and hcode_next |>.mono fun ω ⟨hd, hc⟩ => by
            have h := hc (n + 1) le_rfl
            rw [hd] at h
            exact h.2.2.1)
      -- `AEMeasurable` of `(prior, history (n+1), w_{n+1})` and `h_{n+1}` directly from `hcode_ae` + `hcode_next`!
      have hF_ae : AEMeasurable (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w))
          (P.restrict {ω | ((F ω).cursor (n + 1)).done = false}) := by
        have hm_all : AEMeasurable (fun ω => (prior ω,
            (fun i : ℕ => recordCode ((stepCode k s)^[min i (n + 1)]
              ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)).1),
            ((stepCode k s)^[n + 1]
              ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)).1.2.1)) P :=
          hinit.1.prodMk ((aemeasurable_pi_iff.2 fun i =>
            measurable_recordCode.comp_aemeasurable (measurable_fst.comp_aemeasurable (hcode_ae (min i (n + 1))))).prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).comp_aemeasurable (hcode_ae (n + 1))))
        refine (hm_all.mono_measure Measure.restrict_le_self).congr (ae_restrict_of_ae ?_)
        filter_upwards [hFdata, hcode_next] with ω hd hc
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · funext i; have h := hc (min i (n + 1)) (Nat.min_le_right _ _); rw [hd] at h; exact h.1
        · have h := hc (n + 1) le_rfl; rw [hd] at h; exact h.2.1
      have hH_ae : AEMeasurable (fun ω => ((F ω).cursor (n + 1)).h)
          (P.restrict {ω | ((F ω).cursor (n + 1)).done = false}) := by
        refine ((measurable_snd.comp_aemeasurable (hcode_ae (n + 1))).mono_measure Measure.restrict_le_self).congr
          (ae_restrict_of_ae ?_)
        filter_upwards [hFdata, hcode_next] with ω hd hc
        have h := hc (n + 1) le_rfl; rw [hd] at h; exact h.2.2.2.2.1
      have hGnext := given_next_step hk s F hFk hFs n hGn hF_ae hH_ae
        (hgeom_n.mono fun _ h => h n le_rfl) (hgeom_next.mono fun _ h => h (n + 1) le_rfl)
        hcode_next (nullMeasurableSet_done_false hdone_ae_n) (nullMeasurableSet_done_false hdone_ae_next)
      exact ⟨hGnext, hgeom_next, hcnt_next, hcode_next, hreg_next⟩
  -- 1. Almost-sure termination & `good`!
  have hterm : ∀ᵐ ω ∂P, (F ω).terminates := by
    filter_upwards [ae_all_iff.2 fun n => (hInd n).2.2.1] with ω hcnt
    refine ⟨(F ω).data.steps.length + 1, ?_⟩
    by_contra hnot
    have hfalse : ((F ω).cursor ((F ω).data.steps.length + 1)).done = false := Bool.eq_false_iff.2 hnot
    have hle := hcnt ((F ω).data.steps.length + 1) hfalse
    omega
  have hgood_and_zero : ∀ᵐ ω ∂P, (F ω).good ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ (F ω).data.val x) → ∀ x : ℝ, 0 ≤ x → (F ω).remaining.val x = 0) := by
    filter_upwards [hterm, hu_valid_F, ae_all_iff.2 fun n => (hInd n).2.1] with ω ht hv hg
    exact pass_good_of_cursorGeom hk (hFk ω) hv ht (by rw [hFs ω]; exact hg (F ω).length (F ω).length le_rfl)
  -- `AEMeasurable` of `endHistory`, `remaining`, and `noise` directly from `hcode_ae` + `remCode` + `aemeasurable_incident_inPocket`!
  have hend_ae : AEMeasurable (fun ω => (F ω).endHistory) P := by
    have hm : AEMeasurable (fun ω => fun i : ℕ => recordCode ((stepCode k s)^[i]
        ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)).1) P :=
      aemeasurable_pi_iff.2 fun i =>
        measurable_recordCode.comp_aemeasurable (measurable_fst.comp_aemeasurable (hcode_ae i))
    refine hm.congr ?_
    filter_upwards [hFdata, ae_all_iff.2 fun i => (hInd i).2.2.2.1] with ω hd hc
    funext i; have h := hc i i le_rfl; rw [hd] at h; exact h.1
  have hrem_ae : AEMeasurable (fun ω => (F ω).remaining) P := by
    -- `remCode_joint s (u_of (prior ω)) ((F ω).endHistory) = (F ω).remaining` on every `good` pass!
    exact ((N7_3Geometry.measurable_remCode_joint s).comp_aemeasurable
      ((hu_m.comp_aemeasurable hinit.1).prodMk hend_ae)).congr (by
        filter_upwards [hFdata, hgood_and_zero] with ω hd ⟨hg, _⟩
        exact N7_3Geometry.remCode_eq_remaining (hFs ω) hd hg)
  have hnoise_ae : AEMeasurable (fun ω => (F ω).noise) P := by
    obtain ⟨E_pock, hE_pock_m, hE_pock_eq⟩ := N7_3Pocket.exists_pocket_field_code k s.opp
    have harc_ae : AEMeasurable (fun ω => (F ω).arc) P :=
      (N7_3Geometry.measurable_arcOf).comp_aemeasurable hend_ae |>.congr (Eventually.of_forall fun _ => rfl)
    refine (hE_pock_m.comp_aemeasurable
      (((N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp_aemeasurable harc_ae).prodMk hinit.2.1)).congr ?_
    filter_upwards [hgood_and_zero] with ω ⟨hg, _⟩
    have hfp_p := N7_3Pocket.full_ray_pocket hg.2.2.1 hg.2.1 hg.2.2.2.1
    have hspec : N9_8.ispec (F ω).arc s.opp.sign (F ω).retained := by
      rw [← hFs ω]; exact hfp_p.1
    have hside : (F ω).retained.side = s.opp := by rw [← hFs ω]; exact hfp_p.2.1
    have hnoise : (F ω).noise = (F ω).retained.inPocket k (F ω).field := by
      unfold Pass.noise; rw [hFk ω]
    exact (hE_pock_eq (F ω).retained (F ω).arc (N7_3Pocket.wallChartAt s.opp s.opp.sign (F ω).arc)
      hg.2.2.2.2.1 hside (N7_3Pocket.wallChartAt_spec (sign_mem_ray _) hspec) (F ω).field).trans hnoise.symm
  -- 2. Terminal noise conditional law `(Pass.fresh).2`!
  have hfresh2 : Given P (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining))
      (fun ω => (F ω).noise) (fun z => (passWord k z.2.2.1 z.2.2.2).field k) :=
    given_terminal_noise_of_steps hk s hu_m F hFk hFs hFdata hu_valid_F hterm
      (fun n => (hInd n).1) (fun n => (hInd n).2.1.mono fun _ h => h n le_rfl)
      (fun n => (hInd (n + 1)).2.2.2.2.mono fun ω h hd hrdy =>
        let r := h n (Nat.lt_succ_self n) hd hrdy
        ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1⟩)
      hrem_ae hend_ae hnoise_ae
  exact ⟨hgood_and_zero.mono fun _ h => h.1,
    fun hge => hgood_and_zero.and hge |>.mono fun _ ⟨hg, h0⟩ => hg.2 h0,
    ⟨fun n => (hInd n).1, hfresh2⟩⟩

/-! ### 3. `AEMeasurable` of `bothPasses` and its physical-chart pushforward -/

set_option maxHeartbeats 3200000 in
/-- `AEMeasurable` of `bothPasses k s u : HField → Curve × Curve` under `(passWord k s u).field k`. -/
theorem aemeasurable_bothPasses {k : ℝ} {s : Side} {u : Wall} (hk : ordinary k) (hu : u.valid) :
    AEMeasurable (bothPasses k s u) ((passWord k s u).field k) := by
  set P := (passWord k s u).field k
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_word_field hk.1 _
  set A := upPass k s u
  -- Upward pass `arc` and `endHistory` are `AEMeasurable` via `one_pass_good_and_fresh`!
  have hcode_up : ∀ n : ℕ, Measurable fun h : HField =>
      (stepCode k s)^[n] ((idCode, passWord k s u, false, .const (pt 0)), h) := fun n =>
    ((measurable_stepCode k s).iterate n).comp (measurable_const.prodMk measurable_id)
  have hinit_up : Given P (fun _ : HField => ()) (fun h => (A h).field) (fun _ => P) :=
    ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const, Eventually.of_forall fun _ => inferInstance,
      fun A' B' _ _ => by
        by_cases h0 : () ∈ A'
        · simp [h0, show (fun _ : HField => ()) ⁻¹' A' = univ by ext; simp [h0]] <;> rfl
        · simp [h0, show (fun _ : HField => ()) ⁻¹' A' = ∅ by ext; simp [h0]]⟩
  obtain ⟨hgood_up, _, hfresh_up⟩ := one_pass_good_and_fresh hk s
    (u_of := fun _ : Unit => u) measurable_const A (fun _ => rfl) (fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => hu) hinit_up
  -- From `hfresh_up.2`, `(A h).endHistory` and `(A h).noise` are `AEMeasurable`!
  have hend_up : AEMeasurable (fun h => (A h).endHistory) P :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh_up.2.1
  have harc_up : AEMeasurable (fun h => (A h).arc) P :=
    N7_3Geometry.measurable_arcOf.comp_aemeasurable hend_up
  -- Downward pass `endHistory`, `arc`, and `downArc = down.arc.map (retained.chart ∘ exchange)` are `AEMeasurable`!
  have hrem_up : AEMeasurable (fun h => (A h).remaining) P :=
    (N7_3Geometry.measurable_remCode s u).comp_aemeasurable hend_up |>.congr
      (hgood_up.mono fun h hg => N7_3Geometry.remCode_eq_remaining rfl rfl hg)
  have hturn_ae : AEMeasurable (fun h => (A h).turnedField) P :=
    (N7_3Base.measurable_turnedField hk.1 s).comp_aemeasurable hfresh_up.2.2.1
  -- Apply `one_pass_good_and_fresh` to `A.down` to obtain `hgood_dn` and `hend_dn : AEMeasurable`!
  have hinit_dn : Given P (fun h => (A h).endHistory) (fun h => (A h).down.field)
      (fun hist => (passWord k s.opp (remCode s u hist).flip).field k) :=
    given_map_deterministic hfresh_up.2 (measurable_fst.comp measurable_snd)
      (T := fun _ y => turnedField k s y) ((N7_3Base.measurable_turnedField hk.1 s).comp measurable_snd)
      (N7_3Base.aemeasurable_turned_word_field hk s (remCode s u) (N7_3Geometry.measurable_remCode s u))
      (Eventually.of_forall fun _ => isProbabilityMeasure_word_field hk.1 _)
      (hgood_up.mono fun h hg => by
        have e : remCode s u (A h).endHistory = (A h).remaining := N7_3Geometry.remCode_eq_remaining rfl rfl hg
        show ((passWord k s (A h).remaining).field k).map (turnedField k s) =
          (passWord k s.opp (remCode s u (A h).endHistory).flip).field k
        rw [e]
        exact (hasLawOn_turnedField hk.1 s hg.2.2.2.2.2.2.1.1).2)
  obtain ⟨hgood_dn, _, hfresh_dn⟩ := one_pass_good_and_fresh hk s.opp
    (u_of := fun hist => (remCode s u hist).flip)
    (N7_3Base.measurable_wall_flip.comp (N7_3Geometry.measurable_remCode s u))
    (fun h => (A h).down) (fun _ => rfl) (fun _ => rfl)
    (hgood_up.mono fun h hg =>
      congrArg Wall.flip (N7_3Geometry.remCode_eq_remaining (p := (A h)) rfl rfl hg).symm)
    (hgood_up.mono fun h hg => N7_2Algebra.Wall.valid_flip (by
      rw [show remCode s u (A h).endHistory = (A h).remaining from N7_3Geometry.remCode_eq_remaining rfl rfl hg]
      exact hg.2.2.2.2.2.2.1.1))
    hinit_dn
  have harc_dn : AEMeasurable (fun h => (A h).down.arc) P :=
    N7_3Geometry.measurable_arcOf.comp_aemeasurable
      ((measurable_fst.comp measurable_snd).comp_aemeasurable hfresh_dn.2.1)
  -- `A.downArc = mapCurve (compCode (wallChartAt s.opp s.opp.sign A.arc, exchangeCode)) A.down.arc` on `hgood_up ∧ hgood_dn`!
  let exCode : C(N42_1ChartRead.K, Sph) :=
    ⟨fun z => exchange z, N17_2Rev.continuous_exchange.continuousOn.restrict⟩
  have hdownArc_ae : AEMeasurable (fun h => (A h).downArc) P := by
    have hm_map : AEMeasurable (fun h =>
        N42_1RecordOperations.mapCurve
          (N42_1RecordOperations.compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign (A h).arc, exCode))
          (A h).down.arc) P :=
      N42_1RecordOperations.measurable_mapCurve.comp_aemeasurable
        ((N42_1RecordOperations.measurable_compCode.comp_aemeasurable
          (((N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp_aemeasurable harc_up).prodMk aemeasurable_const)).prodMk harc_dn)
    refine hm_map.congr ?_
    filter_upwards [hgood_up, hgood_dn] with h h1 h2
    have hfp_a := N7_3Pocket.full_ray_pocket h1.2.2.1 h1.2.1 h1.2.2.2.1
    have hspec : N9_8.ispec (A h).arc s.opp.sign (A h).retained := hfp_a.1
    have hfit := (N7_3Pocket.wallChartAt_and_fit (s := s.opp) (x := s.opp.sign)
      (sign_mem_ray _) hspec).1
    exact N42_1RecordOperations.mapCurve_eq
      (h1.2.2.2.2.1.2.2.2.2.1.1.1.2.comp N17_2Rev.continuous_exchange.continuousOn fun _ hz => N7_3Pocket.exchange_mem_closure_half hz)
      (fun z => by
        rw [N42_1RecordOperations.compCode_eq (fun w => N7_3Pocket.exchange_mem_closure_half w.2) z]
        have h1' := hfit (N7_3Pocket.exchange_mem_closure_half z.2)
        rwa [N7_3Pocket.fill_at _ (N7_3Pocket.exchange_mem_closure_half z.2)] at h1')
      h2.2.1.2.2
  exact harc_up.prodMk hdownArc_ae

/-- Mapping a pair of curves in `closure half` through a fixed pocket chart `p.chart` is `AEMeasurable`! -/
theorem aemeasurable_pair_map_chart {μ : Measure (Curve × Curve)} {p : Pocket} {M : Curve}
    (hp : p.ofChord M) (hcl : ∀ᵐ W ∂μ, W.1.trace ⊆ closure half ∧ W.2.trace ⊆ closure half) :
    AEMeasurable (fun W : Curve × Curve => (W.1.map p.chart, W.2.map p.chart)) μ := by
  let F_p : C(N42_1ChartRead.K, Sph) := ⟨fun z => p.chart z, hp.2.2.2.2.1.1.1.2.restrict⟩
  have hm : Measurable fun W : Curve × Curve =>
      (N42_1RecordOperations.mapCurve F_p W.1, N42_1RecordOperations.mapCurve F_p W.2) :=
    (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_fst)).prodMk
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_snd))
  refine hm.aemeasurable.congr (hcl.mono fun W ⟨h1, h2⟩ => Prod.ext
    (N42_1RecordOperations.mapCurve_eq hp.2.2.2.2.1.1.1.2 (fun _ => rfl) h1)
    (N42_1RecordOperations.mapCurve_eq hp.2.2.2.2.1.1.1.2 (fun _ => rfl) h2))

set_option maxHeartbeats 3200000 in
/-- `AEMeasurable` of the physical-chart composition `h ↦ ((bothPasses h).1.map p.chart, (bothPasses h).2.map p.chart)`. -/
theorem aemeasurable_bothPasses_map {k : ℝ} {s : Side} {u : Wall} {p : Pocket} {M : Curve}
    (hk : ordinary k) (hu : u.valid) (hp : p.ofChord M) :
    AEMeasurable (fun h : HField =>
      ((bothPasses k s u h).1.map p.chart, (bothPasses k s u h).2.map p.chart))
      ((passWord k s u).field k) := by
  have hb := aemeasurable_bothPasses (s := s) hk hu
  haveI : IsProbabilityMeasure ((passWord k s u).field k) :=
    isProbabilityMeasure_word_field hk.1 _
  -- Both components of `bothPasses` lie in `closure half` a.s. (from `one_pass_good_and_fresh`)!
  let F_p : C(N42_1ChartRead.K, Sph) := ⟨fun z => p.chart z, hp.2.2.2.2.1.1.1.2.restrict⟩
  have hm : AEMeasurable (fun h : HField =>
      (N42_1RecordOperations.mapCurve F_p (bothPasses k s u h).1,
       N42_1RecordOperations.mapCurve F_p (bothPasses k s u h).2)) ((passWord k s u).field k) :=
    ((N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_fst)).prodMk
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_snd))).comp_aemeasurable hb
  -- Match a.e. using `hgood_up` and `hgood_dn`!
  have hinit_up : Given ((passWord k s u).field k) (fun _ : HField => ()) (fun h => (upPass k s u h).field)
      (fun _ => (passWord k s u).field k) :=
    ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const, Eventually.of_forall fun _ => inferInstance,
      fun A' B' _ _ => by
        by_cases h0 : () ∈ A'
        · simp [h0, show (fun _ : HField => ()) ⁻¹' A' = univ by ext; simp [h0]] <;> rfl
        · simp [h0, show (fun _ : HField => ()) ⁻¹' A' = ∅ by ext; simp [h0]]⟩
  obtain ⟨hgood_up, _, hfresh_up⟩ := one_pass_good_and_fresh hk s
    (u_of := fun _ : Unit => u) measurable_const (upPass k s u) (fun _ => rfl) (fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => hu) hinit_up
  have hend_up : AEMeasurable (fun h => (upPass k s u h).endHistory) ((passWord k s u).field k) :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh_up.2.1
  have hinit_dn : Given ((passWord k s u).field k) (fun h => (upPass k s u h).endHistory)
      (fun h => (upPass k s u h).down.field)
      (fun hist => (passWord k s.opp (remCode s u hist).flip).field k) :=
    given_map_deterministic hfresh_up.2 (measurable_fst.comp measurable_snd)
      (T := fun _ y => turnedField k s y) ((N7_3Base.measurable_turnedField hk.1 s).comp measurable_snd)
      (N7_3Base.aemeasurable_turned_word_field hk s (remCode s u) (N7_3Geometry.measurable_remCode s u))
      (Eventually.of_forall fun _ => isProbabilityMeasure_word_field hk.1 _)
      (hgood_up.mono fun h hg => by
        have e : remCode s u (upPass k s u h).endHistory = (upPass k s u h).remaining := N7_3Geometry.remCode_eq_remaining rfl rfl hg
        show ((passWord k s (upPass k s u h).remaining).field k).map (turnedField k s) =
          (passWord k s.opp (remCode s u (upPass k s u h).endHistory).flip).field k
        rw [e]
        exact (hasLawOn_turnedField hk.1 s hg.2.2.2.2.2.2.1.1).2)
  obtain ⟨hgood_dn, _, _⟩ := one_pass_good_and_fresh hk s.opp
    (u_of := fun hist => (remCode s u hist).flip)
    (N7_3Base.measurable_wall_flip.comp (N7_3Geometry.measurable_remCode s u))
    (fun h => (upPass k s u h).down) (fun _ => rfl) (fun _ => rfl)
    (hgood_up.mono fun h hg =>
      congrArg Wall.flip (N7_3Geometry.remCode_eq_remaining (p := (upPass k s u h)) rfl rfl hg).symm)
    (hgood_up.mono fun h hg => N7_2Algebra.Wall.valid_flip (by
      rw [show remCode s u (upPass k s u h).endHistory = (upPass k s u h).remaining from N7_3Geometry.remCode_eq_remaining rfl rfl hg]
      exact hg.2.2.2.2.2.2.1.1))
    hinit_dn
  refine hm.congr ?_
  filter_upwards [hgood_up, hgood_dn] with h h1 h2
  have hdown_in : (upPass k s u h).downArc.trace ⊆ closure half := downArc_in h1 h2
  exact Prod.ext
    (N42_1RecordOperations.mapCurve_eq hp.2.2.2.2.1.1.1.2 (fun _ => rfl) h1.2.1.2.2)
    (N42_1RecordOperations.mapCurve_eq hp.2.2.2.2.1.1.1.2 (fun _ => rfl) hdown_in)

end IGBlueprint.Lib.N7_3OnePass
