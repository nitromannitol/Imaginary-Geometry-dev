import IGBlueprint.Lib.PrintedP5B9Lines
import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N25_3FinFwdA
import IGBlueprint.Lib.N30_2FinFine
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N21_2

/-!
# Line 2 whole and line 1 at a stopping time: the common form of the readout

A mean which splits the field off line 2 and off line 1 up to the size `T`, under the law conditioned on the
event `q ≤ T`, is replaced by a measurable function of the record. In a proper domain the pinned mean is the mean
itself; in the plane the pinned mean differs from the mean by a multiple of the period, which changes neither the
values on the lines nor the characters which are allowed. The conditional law given the record under the law
itself agrees on the event with the conditional law under the conditioned law, since the event is read from the
record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

namespace PrintedP5B9Read

/-- A property which holds almost surely under the law conditioned on `E` holds almost surely on `E`. -/
theorem ae_on_of_ae_cond {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    (hE : MeasurableSet E) (hfin : P E ≠ ⊤) {p : Ω → Prop} (h : ∀ᵐ x ∂(ProbabilityTheory.cond P E), p x) :
    ∀ᵐ x ∂P, x ∈ E → p x :=
  (ae_restrict_iff' hE).1 ((Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 hfin)).ae_le h)

/-- On an event of the σ-algebra, the conditional expectation under the law agrees with the conditional
expectation under the law conditioned on the event. -/
theorem condExp_cond_eq {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (hG : G ≤ mΩ) {E : Set Ω} (hEG : MeasurableSet[G] E) (hE0 : P E ≠ 0)
    {Y : Ω → ℂ} (hY : Integrable Y P) :
    ∀ᵐ x ∂P, x ∈ E → condExp G P Y x = condExp G (ProbabilityTheory.cond P E) Y x := by
  classical
  have : IsProbabilityMeasure (ProbabilityTheory.cond P E) := cond_isProbabilityMeasure hE0
  have hE : MeasurableSet E := hG E hEG
  have hc0 : (P E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top P E)
  have hct : (P E)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hE0
  have hYQ : Integrable Y (ProbabilityTheory.cond P E) :=
    show Integrable Y ((P E)⁻¹ • P.restrict E) from (hY.restrict (s := E)).smul_measure hct
  let g₀ : Ω → ℂ := condExp G (ProbabilityTheory.cond P E) Y
  let g : Ω → ℂ := E.piecewise g₀ (condExp G P Y)
  have hgm : StronglyMeasurable[G] g :=
    StronglyMeasurable.piecewise hEG stronglyMeasurable_condExp stronglyMeasurable_condExp
  have hgP : Integrable g P :=
    Integrable.piecewise hE ((integrable_smul_measure hc0 hct).1 integrable_condExp)
      integrable_condExp.integrableOn
  have key : g =ᵐ[P] condExp G P Y := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG hY (fun s _ _ => hgP.integrableOn)
      (fun s hs _ => ?_) hgm.aestronglyMeasurable
    have hsm : MeasurableSet s := hG s hs
    rw [← integral_inter_add_sdiff hE hgP.integrableOn, ← integral_inter_add_sdiff hE hY.integrableOn]
    congr 1
    · have h1 : ∫ x in s, g₀ x ∂(ProbabilityTheory.cond P E) = ∫ x in s, Y x ∂(ProbabilityTheory.cond P E) :=
        setIntegral_condExp hG hYQ hs
      have h2 : ∀ F : Ω → ℂ, ∫ x in s, F x ∂(ProbabilityTheory.cond P E)
          = ((P E)⁻¹).toReal • ∫ x in s ∩ E, F x ∂P := fun F => by
        show ∫ x, F x ∂(((P E)⁻¹ • P.restrict E).restrict s) = _
        rw [Measure.restrict_smul, Measure.restrict_restrict hsm, integral_smul_measure]
      rw [h2, h2] at h1
      have eg : ∫ x in s ∩ E, g x ∂P = ∫ x in s ∩ E, g₀ x ∂P :=
        setIntegral_congr_fun (hsm.inter hE) fun x hx => E.piecewise_eq_of_mem _ _ hx.2
      rw [eg]
      exact (smul_right_inj (ENNReal.toReal_ne_zero.2 ⟨hc0, hct⟩)).1 h1
    · have eg : ∫ x in s \ E, g x ∂P = ∫ x in s \ E, condExp G P Y x ∂P :=
        setIntegral_congr_fun (hsm.diff hE) fun x hx => E.piecewise_eq_of_notMem _ _ hx.2
      rw [eg]
      exact setIntegral_condExp hG hY (hs.diff hEG)
  filter_upwards [key] with x hx hxE
  rw [← hx]
  exact E.piecewise_eq_of_mem _ _ hxE

/-- A factor which is known to the σ-algebra and bounded comes out of the conditional expectation. -/
theorem condExp_mul_bdd {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    (hG : G ≤ mΩ) {f c : Ω → ℂ} (hf : Integrable f Q) (hc : StronglyMeasurable[G] c)
    (hc1 : ∀ x, ‖c x‖ ≤ 1) :
    condExp G Q (fun x => f x * c x) =ᵐ[Q] fun x => condExp G Q f x * c x := by
  have hfg : Integrable (fun ω => ContinuousLinearMap.mul ℝ ℂ (f ω) (c ω)) Q := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      hf.mul_bdd (hc.mono hG).aestronglyMeasurable (ae_of_all _ hc1)
  have h := condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
    hc.aestronglyMeasurable hfg hf
  simpa only [ContinuousLinearMap.mul_apply'] using h

theorem charGaussian_zero_mul (m v : ℝ) : charGaussian 0 v * cis m = charGaussian m v := by
  unfold charGaussian IGBlueprint.cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A function which is known to the record under the conditioned law is, on the event, a measurable function
of the record. -/
theorem known_mean {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {R : Ω → X} {N : Ω → Z}
    (h : ∀ B, MeasurableSet B → Known (ProbabilityTheory.cond P E) (readSigma P R) (N ⁻¹' B)) :
    ∃ g : X → Z, Measurable g ∧ ∀ᵐ x ∂P, x ∈ E → N x = g (R x) := by
  obtain ⟨g, hgm, hg⟩ := Lib.N22_1Fin.known_factor (P := ProbabilityTheory.cond P E) (F := R) (M := N)
    fun B hB => by
      obtain ⟨B', hB', hBB'⟩ := h B hB
      obtain ⟨-, C, hC, hC'⟩ := Lib.N22_1Fin.mem_readSigma.1 hB'
      refine ⟨C, hC, ?_⟩
      filter_upwards [hBB', (cond_absolutelyContinuous (μ := P) (s := E)).ae_le hC'] with x h1 h2
      exact h1.trans h2
  exact ⟨g, hgm, ae_on_of_ae_cond hE (measure_ne_top P E) hg⟩

/-- The event `q ≤ T` is read from the record, since the clock of the stopped line is `T`. -/
theorem measurableSet_event {b : Background} {p : Seed} {u : ℂ} {v : ℝ} {F₁ F₂ : Fld b.U → OffRay}
    (hF₁ : OffGraph b p u v F₁) {T : Fld b.U → ℝ} (hTm : Measurable T)
    (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f) (J : Fld b.U → ℤ × ℤ) (q : ℝ) :
    MeasurableSet[readSigma b.law (stoppedRecord b F₁ F₂ T J)] {f | q ≤ T f} := by
  refine Lib.N22_1Fin.mem_readSigma.2 ⟨measurableSet_le measurable_const hTm,
    {r : ((ℚ → Option Curve) × Curve) × ℤ × ℤ | q ≤ Curve.clock r.1.2.rep 1}, ?_, ?_⟩
  · exact measurableSet_le measurable_const
      (((Lib.CurveRepMeasurable.measurable_clock 1).comp Lib.CurveRepMeasurable.measurable_rep).comp
        (measurable_snd.comp measurable_fst))
  · filter_upwards [hF₁.2, hTr] with f hf ht
    show q ≤ T f ↔ q ≤ Curve.clock (offStopped (F₁ f) (T f)).rep 1
    rw [clock_offStopped (Lib.N46_2Fin.arcy_of_cont hf.1) ht]

/-- The pinned mean in the plane is the mean shifted by a multiple of the period. -/
theorem pin_plane {r : ℝ} (hr : 0 < r) (h : Fld ⊤) : ∃ k : ℤ, (Gauge.turns r).pin h = shift h (k * r) :=
  ⟨-⌊h (unitTest ⊤) / r⌋, Lib.N21_2.rep_reduce hr h⟩

/-- Shifting the mean by a multiple of the period keeps the flow line values, with another integer. -/
theorem offLine_shift_field {U : Window} {p : Seed} {a : OffRay} {J : Set ℝ} {v c : ℝ} {K : Set ℂ}
    {M : Fld U} (hK : IsClosed K) (hM : HarmonicDist M (points U \ K)) (h : offLine p a J v c K M) (k : ℤ) :
    offLine p a J v c K (shift M (k * period p.q)) := by
  intro s r hs hJ hi
  obtain ⟨E, T, n, h1, h2, h3, h4⟩ := h s r hs hJ hi
  refine ⟨E, T, n + k, h1, h2, h3, ?_⟩
  intro f G R hR hc hinj hd hmaps hG hexp hline ρ hρ
  obtain ⟨u, hu, heq, hodd⟩ := h4 f G R hR hc hinj hd hmaps hG hexp hline ρ hρ
  refine ⟨u, hu, fun z hz => ?_, hodd⟩
  have hzR : z ∈ halfDisk R := ⟨hz.1, Metric.ball_subset_ball hρ.2.le hz.2⟩
  have e1 : u z = hvalue M (f z) - (E.mean (Seed.flow p.q 0 0) T (f z - a.pos s) + p.A * (G z).im +
      p.b * (G z).re + (c + n * period p.q - v)) := heq hz
  have e2 := Lib.N30_2Fin.HD.value_shift (A := points U \ K) (U.isOpen.sdiff hK) sdiff_subset hM
    ((k : ℝ) * period p.q) (hmaps hzR)
  show u z = hvalue (shift M ((k : ℝ) * period p.q)) (f z) - (E.mean (Seed.flow p.q 0 0) T (f z - a.pos s) +
      p.A * (G z).im + p.b * (G z).re + (c + ((n + k : ℤ) : ℝ) * period p.q - v))
  rw [e1, e2]
  push_cast
  ring

/-- In the plane, shifting the mean keeps the outer data. -/
theorem offOuter_shift {U : Window} {m : ℂ → ℝ} {K : Set ℂ} {M : Fld U} (hU : U = ⊤) (h : offOuter U m K M)
    (c : ℝ) : offOuter U m K (shift M c) :=
  ⟨Lib.N30_2Ker.harmonicDist_shift h.1 c, fun h' => absurd hU h'⟩

/-- The outer data and the values on the lines pass from the mean to the pinned mean. -/
theorem lines_pin {b : Background} {p : Seed} (hb : offCoreFits b p) (hr : 0 < period p.q) {K : Set ℂ}
    (hK : IsClosed K) {a₁ a₂ : OffRay} {J₁ J₂ : Set ℝ} {v₁ v₂ : ℝ} {M : Fld b.U}
    (h : offOuter b.U b.m K M ∧ offLine p a₁ J₁ v₁ 0 K M ∧ offLine p a₂ J₂ v₂ 0 K M) :
    offOuter b.U b.m K (b.gauge.pin M) ∧ offLine p a₁ J₁ v₁ 0 K (b.gauge.pin M) ∧
      offLine p a₂ J₂ v₂ 0 K (b.gauge.pin M) := by
  rcases hb with ⟨⟨hv, -, -⟩, hU⟩ | rfl
  · rcases hv with ⟨-, -, -, hg⟩ | ⟨hU', -⟩
    · rw [hg]
      exact h
    · exact absurd hU' hU
  · obtain ⟨k, hk'⟩ := pin_plane hr M
    have e : (Background.plane (period p.q)).gauge.pin M = shift M ((k : ℝ) * period p.q) := hk'
    rw [e]
    exact ⟨offOuter_shift rfl h.1 _, offLine_shift_field hK h.1.1 h.2.1 k, offLine_shift_field hK h.1.1 h.2.2 k⟩

/-- **The characters.** If, under the law conditioned on `E`, the field minus `M` is centred normal given `G`, and
`N` is known to `G` and has the same allowed character as `M`, then on `E` the field given `G` under the law
itself is normal with mean `N`. -/
theorem condExp_split_read {U : Window} {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hG : G ≤ mΩ) {E : Set Ω}
    (hEG : MeasurableSet[G] E) (hE0 : P E ≠ 0) {h M N : Ω → Fld U} (hh : Measurable h) {V : Ω → ℝ}
    {φ : Test U} (hMm : AEMeasurable M (ProbabilityTheory.cond P E))
    (hN : ∃ N' : Ω → Fld U, Measurable[G] N' ∧ ∀ᵐ x ∂(ProbabilityTheory.cond P E), N x = N' x)
    (hcis : ∀ x, cis (N x φ) = cis (M x φ))
    (hce : condExp G (ProbabilityTheory.cond P E) (fun x => cis ((h x - M x) φ)) =ᵐ[ProbabilityTheory.cond P E]
      fun x => charGaussian 0 (V x)) :
    ∀ᵐ x ∂P, x ∈ E → condExp G P (fun x => cis (h x φ)) x = charGaussian (N x φ) (V x) := by
  classical
  have : IsProbabilityMeasure (ProbabilityTheory.cond P E) := cond_isProbabilityMeasure hE0
  obtain ⟨N', hN'm, hN'⟩ := hN
  have hsub : ∀ x y : Fld U, (x - y) φ = x φ - y φ := fun x y => by rfl
  have hev : Measurable fun x : Fld U => x φ := LQGMetric.measurable_distOn_apply φ
  have hcm : StronglyMeasurable[G] fun x => cis (N' x φ) :=
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp (hev.comp hN'm)).mul_const Complex.I)).stronglyMeasurable
  have hc1 : ∀ x, ‖cis (N' x φ)‖ ≤ 1 := fun x => le_of_eq (Complex.norm_exp_ofReal_mul_I _)
  have hfa : AEMeasurable (fun x => (h x - M x) φ) (ProbabilityTheory.cond P E) := by
    have e : (fun x => (h x - M x) φ) = fun x => h x φ - M x φ := funext fun x => hsub (h x) (M x)
    rw [e]
    exact (hev.comp hh).aemeasurable.sub (hev.comp_aemeasurable hMm)
  have hfQ : Integrable (fun x => cis ((h x - M x) φ)) (ProbabilityTheory.cond P E) :=
    Integrable.of_bound (Complex.continuous_exp.measurable.comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable hfa).mul_const Complex.I)).aestronglyMeasurable 1
      (ae_of_all _ fun x => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have hYP : Integrable (fun x => cis (h x φ)) P :=
    Integrable.of_bound (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp (hev.comp hh)).mul_const Complex.I)).aestronglyMeasurable 1
      (ae_of_all _ fun x => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have hsplit : (fun x => cis (h x φ)) =ᵐ[ProbabilityTheory.cond P E]
      fun x => cis ((h x - M x) φ) * cis (N' x φ) := by
    filter_upwards [hN'] with x hx
    rw [← hx, hcis x]
    unfold IGBlueprint.cis
    rw [← Complex.exp_add, hsub (h x) (M x)]
    congr 1
    push_cast
    ring
  have hQ : condExp G (ProbabilityTheory.cond P E) (fun x => cis (h x φ)) =ᵐ[ProbabilityTheory.cond P E]
      fun x => charGaussian (N x φ) (V x) := by
    refine (condExp_congr_ae hsplit).trans ((condExp_mul_bdd hG hfQ hcm hc1).trans ?_)
    filter_upwards [hce, hN'] with x h1 h2
    show condExp G (ProbabilityTheory.cond P E) (fun x => cis ((h x - M x) φ)) x * cis (N' x φ) = _
    rw [h1, ← h2, charGaussian_zero_mul]
  filter_upwards [condExp_cond_eq hG hEG hE0 hYP,
    ae_on_of_ae_cond (hG E hEG) (measure_ne_top P E) hQ] with x a b hx
  rw [a hx]
  exact b hx

end PrintedP5B9Read

/-- **The common form on the event `q ≤ T`.** If a mean splits the field off the two lines under the law conditioned
on the event whenever the event is not null, then one measurable function of the record has the outer data and the
values on both lines there, and every allowed test given the record is normal there with this mean. -/
theorem read_stopped_of_split {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (hTm : Measurable T)
    (hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (hq : 0 < q)
    (_h8 : NorStopped b p F₁ F₂ T N₁ N₂ q)
    (hs : b.law {f | q ≤ T f} ≠ 0 → ∃ M : Fld b.U → Fld b.U, SplitStopped b F₁ F₂ T N₁ N₂ q M) :
    ReadOn b p v₁ v₂ F₁ F₂ T {f | q ≤ T f} (stoppedHeights b F₁ F₂ N₁ N₂ q) := by
  classical
  have : IsProbabilityMeasure b.law := Bgd.isProb (hb.imp (fun h => h.1) id) hp ⟨hp.1, hk⟩
  have hE : MeasurableSet {f : Fld b.U | q ≤ T f} := measurableSet_le measurable_const hTm
  by_cases hE0 : b.law {f | q ≤ T f} = 0
  · refine ⟨fun _ => 0, measurable_const, ?_, fun φ _ => ?_⟩
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with f hf h
      exact absurd h hf
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with f hf h
      exact absurd h hf
  obtain ⟨M, hM⟩ := hs hE0
  have hlines := lines_stopped hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hTm hT hTr hq M hM
  obtain ⟨-, hMm, hRM, -, hGG⟩ := hM
  obtain ⟨-, -, hGce⟩ := hGG
  have hr : 0 < period p.q := Lib.N26_1.period_pos ⟨hp.1, hk⟩
  have hv : b.valid := by
    rcases hb with hb | rfl
    · exact hb.1.1
    · exact Or.inr ⟨rfl, rfl, hr⟩
  have hfr : ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) → b.gauge.frequencies φ := by
    intro φ hφ
    rcases hb with ⟨⟨hv', -, -⟩, hU⟩ | rfl
    · rcases hv' with ⟨-, -, -, hg⟩ | ⟨h, -⟩
      · rw [hg]
        trivial
      · exact absurd h hU
    · exact hφ rfl
  have hpts : ∀ᵐ f ∂b.law, points (win (points b.U \ offBoth (stoppedLines b F₁ F₂ T f))) =
      points b.U \ offBoth (stoppedLines b F₁ F₂ T f) := by
    filter_upwards [hF₁.2] with f hf
    exact (b.U.isOpen.sdiff (PrintedP5B9Lines.isClosed_offBoth (F₂ := F₂) (T := T) hf.1.1.1)).interior_eq
  have : Nonempty (Fld b.U) := ⟨0⟩
  have : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn b.U
  have hGle : readSigma b.law (stoppedRecord b F₁ F₂ T (stoppedHeights b F₁ F₂ N₁ N₂ q)) ≤
      (inferInstance : MeasurableSpace (Fld b.U)) :=
    MeasurableSpace.generateFrom_le fun _ h => h.1
  have hEG := PrintedP5B9Read.measurableSet_event (F₂ := F₂) hF₁ hTm hTr (stoppedHeights b F₁ F₂ N₁ N₂ q) q
  obtain ⟨g, hgm, hg⟩ := PrintedP5B9Read.known_mean hE
    (R := stoppedRecord b F₁ F₂ T (stoppedHeights b F₁ F₂ N₁ N₂ q)) (N := fun f => b.gauge.pin (M f)) hRM.2
  obtain ⟨N', hN'm, hN'⟩ := @Lib.N22_1Fin.known_factor (Fld b.U) (Fld b.U) _
    (readSigma b.law (stoppedRecord b F₁ F₂ T (stoppedHeights b F₁ F₂ N₁ N₂ q)))
    (ProbabilityTheory.cond b.law {f | q ≤ T f}) (Fld b.U) _ _ _ id (fun f => b.gauge.pin (M f)) hRM.2
  refine ⟨g, hgm, ?_, fun φ hφ => ?_⟩
  · filter_upwards [hlines, hg, hF₁.2] with f h1 h2 hf hfE
    have key := PrintedP5B9Read.lines_pin hb hr
      (PrintedP5B9Lines.isClosed_offBoth (F₂ := F₂) (T := T) hf.1.1.1) (h1 hfE)
    rw [h2 hfE] at key
    exact key
  · have hc := PrintedP5B9Read.condExp_split_read
      (G := readSigma b.law (stoppedRecord b F₁ F₂ T (stoppedHeights b F₁ F₂ N₁ N₂ q)))
      hGle hEG hE0 (h := id) (M := M) (N := fun f => b.gauge.pin (M f)) measurable_id
      (V := fun f => greenCov (points (win (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)))) φ φ)
      hMm ⟨N', hN'm, hN'⟩ (fun x => Lib.N25_3Fin.pin_fr hv (hfr φ hφ) (M x)) (hGce φ)
    filter_upwards [hc, hg, hpts] with f a c d hfE
    refine (a hfE).trans ?_
    show charGaussian (b.gauge.pin (M f) φ)
      (greenCov (points (win (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)))) φ φ) = _
    rw [c hfE, d]

end IGBlueprint.PrintedP5
