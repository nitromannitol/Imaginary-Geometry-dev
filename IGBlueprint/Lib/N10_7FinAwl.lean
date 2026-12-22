import IGBlueprint.Lib.N10_7FinAwy

/-!
# Node 10.7: the coupling of the first piece away from the tested end

`away_leg`: when the bank is high from the first mark on, the first piece is coupled with a sample of the
chordal law with one force on each side at the origin, given the past, such that both have the same part up
to the first exit from a ball and do not come low after it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht Near' near_iff measurableSet_near)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (bk fill_bk)
open IGBlueprint.Lib.N8_2Fin (outB isClosed_outB)
open IGBlueprint.Lib.N8_4Fin (pw_side pw_cum pw_ready)
open IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N6_1 (massTot absMass)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The level of the first piece. -/
def lvl (L r : ℝ) : ℝ := Real.exp (-L) * (Real.exp (-1) * (Real.exp (-dep L) * r))

theorem v0_side (k : ℝ) (s : Side) (β : ℝ) :
    (v0 k s β).atSide s = [(0, -2 + β)] ∧ (v0 k s β).atSide s.opp = [(0, avoid k)] :=
  pw_side s (const_valid β)

theorem v0_cum (k : ℝ) (s : Side) (β : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (v0 k s β).cum s r = -2 + β ∧ (v0 k s β).cum s.opp r = avoid k := by
  obtain ⟨h1, h2⟩ := v0_side k s β
  constructor <;> rw [N14_1.cum_list'] <;> simp [h1, h2, hr]

theorem small_mass {M k : ℝ} (hk : 0 < k) : ∃ L₀ : ℝ, ∀ L, L₀ ≤ L →
    2 * (M * Real.exp (-L) / 40) ^ 2 ≤ k := by
  have h : Tendsto (fun L : ℝ => 2 * (M * Real.exp (-L) / 40) ^ 2) atTop (𝓝 (2 * (M * 0 / 40) ^ 2)) :=
    (((tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero)).div_const _).pow 2).const_mul 2
  have h0 : 2 * (M * 0 / 40) ^ 2 < k := by simpa using hk
  exact eventually_atTop.1 (h.eventually (Iic_mem_nhds h0))

/-- Chords are simple paths in the closed half-plane. -/
theorem ae_simple_sub {k : ℝ} (hk : ordinary k) {w : Word} {s : Side} (hw : w.ready)
    (hopp : ∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ c.trace ⊆ closure half := by
  obtain ⟨g1, g2, -, -⟩ := N8_1Fin.rdr_spec hk hw
  have back : ∀ {p : Stage → Prop}, (∀ᵐ a ∂stageLaw k w, p a) →
      ∀ᵐ c ∂chordal k w, p (N8_1Fin.rdr k w c) := fun h => by
    rw [← g2] at h; exact ae_of_ae_map g1.aemeasurable h
  filter_upwards [back (N8_1Fin.aeFit hk s w hw hopp), (N8_1Fin.rdr_spec hk hw).2.2.1,
    back (N6_2Assembly.ae_life_pos hk hw)] with c h5 h6 h7
  have h8 := h5.walk.sub
  have h9 := h5.simple
  rw [h6.1] at h8 h9
  exact ⟨h9, h8⟩

variable {X₀ Z : Type} [MeasurableSpace X₀] [MeasurableSpace Z]

/-- The observations of the past and curves that come low after the ball of the selected scale. -/
def LateLow (A : Set (Ob X₀)) (sel : Ob X₀ → ℕ) (e : X₀ → Z) (φ : Z → BankMap) (b : ℝ) :
    Set (Ob X₀ × Curve) :=
  {q | q.1 ∈ A ∧ (q.2.run 1 ∉ outB (bs (sel q.1)) ∨
    Near' (φ (e q.1.1)) (bk id) (lowC b) (aft (bs (sel q.1)) q.2))}

theorem measurable_lateLow {A : Set (Ob X₀)} (hA : MeasurableSet A) {sel : Ob X₀ → ℕ} (hsel : Measurable sel)
    {e : X₀ → Z} (he : Measurable e) {φ : Z → BankMap} (hφ : Measurable φ) (b : ℝ) :
    MeasurableSet (LateLow A sel e φ b) := by
  have h1 : MeasurableSet {q : Ob X₀ × Curve | q.2.run 1 ∈ outB (bs (sel q.1))} := by
    have : {q : Ob X₀ × Curve | q.2.run 1 ∈ outB (bs (sel q.1))} =
        ⋃ n, {q | sel q.1 = n} ∩ {q | q.2.run 1 ∈ outB (bs n)} := by
      ext q
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_eq_left']
    rw [this]
    exact MeasurableSet.iUnion fun n => ((hsel.comp measurable_fst) (measurableSet_singleton n)).inter
      (((N1_1.measurable_run 1).comp measurable_snd) (isClosed_outB _).measurableSet)
  have h2 : MeasurableSet {q : Ob X₀ × Curve | Near' (φ (e q.1.1)) (bk id) (lowC b)
      (aft (bs (sel q.1)) q.2)} :=
    measurableSet_near (hφ.comp (he.comp (measurable_fst.comp measurable_fst))) measurable_const
      (measurable_sel (f := fun n (c : Curve) => aft (bs n) c) (fun n => measurable_aft _) hsel)
      (isCompact_lowC b)
  exact (measurable_fst hA).inter (h1.compl.union h2)

omit [MeasurableSpace X₀] [MeasurableSpace Z] in
theorem mem_lateLow {A : Set (Ob X₀)} {sel : Ob X₀ → ℕ} {e : X₀ → Z} {φ : Z → BankMap} {b : ℝ}
    {o : Ob X₀} (ho : o ∈ A) {c : Curve} (hc : c.trace ⊆ closure half) :
    (o, c) ∈ LateLow A sel e φ b ↔ c ∈ Esc (fillChart (φ (e o.1))) (bs (sel o)) b :=
  (and_iff_right ho).trans (esc_iff hc).symm

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {k : ℝ} {s : Side} {B : ℝ}
  {G : Set (List ℝ)} {N₀ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {prior : Ω → X₀} {F : Ω → Pass}
  {e : X₀ → Z} {φ : Z → BankMap}

/-- Facts of the pieces of a family. -/
theorem Fam.ae_act (hk : ordinary k) (h : Fam k s B G N₀ P prior F e φ) (m : ℕ) :
    ∀ᵐ ω ∂P.restrict {ω | Act (F ω) m}, Act (F ω) m ∧ Regular (F ω) ∧ (F ω).data.valid ∧
      Cht (fillChart (φ (e (prior ω)))) ∧ PM (stg (F ω) m) = pth (F ω) m ∧ stg (F ω) m ∈ Gd ∧
      (m ≤ N₀ → ∀ σ, wts ((F ω).cursor m).w σ ∈ G) := by
  have hGd : ∀ᵐ ω ∂P, Act (F ω) m → stg (F ω) m ∈ Gd := by
    have h3 : P {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ {z : Ob X₀ × Stage | z.2 ∉ Gd}} ≤ 0 :=
      stage_le hk h.fresh h.hk h.hs m (measurable_snd measurableSet_Gd.compl)
        (Eventually.of_forall fun ω hA' => le_of_eq (ae_iff.1 (ae_Gd hk.1 hA'.2.1)))
    refine ae_iff.2 (le_antisymm (le_trans (measure_mono fun ω hω => ?_) h3) bot_le)
    simpa only [mem_ofPred_eq, Classical.not_imp] using hω
  refine (ae_restrict_iff'₀ (null_act hk h.fresh h.hk h.hs m)).2 ?_
  filter_upwards [h.good, hGd] with ω ⟨a1, a2, a3, a4, a5⟩ a7 hact
  exact ⟨hact, a1, a2, a4, (Gd.path (a7 hact)).symm, a7 hact, fun hm => a5 m hm hact.1⟩

/-- Two curves that leave the selected ball in different ways. -/
def DiffThr (A : Set (Ob X₀)) (sel : Ob X₀ → ℕ) : Set ((Ob X₀ × Stage) × Curve) :=
  {q | q.1.1 ∈ A ∧ thr A sel (q.1.1, q.2) ≠ thr A sel (q.1.1, PM q.1.2)}

theorem measurable_diffThr {A : Set (Ob X₀)} (hA : MeasurableSet A) {sel : Ob X₀ → ℕ}
    (hsel : Measurable sel) : MeasurableSet (DiffThr A sel) := by
  have h1 := measurable_thr hA hsel
  have h2 : Measurable fun q : (Ob X₀ × Stage) × Curve => thr A sel (q.1.1, q.2) :=
    h1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h3 : Measurable fun q : (Ob X₀ × Stage) × Curve => thr A sel (q.1.1, PM q.1.2) :=
    h1.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_PM.comp (measurable_snd.comp measurable_fst)))
  exact (measurable_fst (measurable_fst hA)).inter (measurableSet_eq_fun h2 h3).compl

omit [MeasurableSpace X₀] in
theorem mem_diffThr {A : Set (Ob X₀)} {sel : Ob X₀ → ℕ} {o : Ob X₀} {a : Stage} {c : Curve} :
    ((o, a), c) ∈ DiffThr A sel ↔
      o ∈ A ∧ c.through (outB (bs (sel o))) ≠ (PM a).through (outB (bs (sel o))) := by
  refine and_congr_right fun ho => ?_
  show thr A sel (o, c) ≠ thr A sel (o, PM a) ↔ _
  rw [thr, thr, ite_eq_left ho, ite_eq_left ho]

/-- The sample leaves the ball elsewhere than the piece. -/
theorem thr_joint (hk : ordinary k) (h : Fam k s B G N₀ P prior F e φ) {sel : Ob X₀ → ℕ}
    (hsel : Measurable sel) {A : Set (Ob X₀)} (hA : MeasurableSet A) {θ : Kernel Ω Curve}
    [IsMarkovKernel θ] (m : ℕ) {ε : ℝ≥0∞} (hthr : ∫⁻ ω, θ ω {c | ob prior F m ω ∈ A ∧
      c.through (outB (bs (sel (ob prior F m ω)))) ≠ (pth (F ω) m).through
        (outB (bs (sel (ob prior F m ω))))} ∂P.restrict {ω | Act (F ω) m} ≤ ε) :
    (P.restrict {ω | Act (F ω) m} ⊗ₘ θ) {z | ((ob prior F m z.1, stg (F z.1) m), z.2) ∈ DiffThr A sel} ≤ ε := by
  have h1 := joint_apply (θ := θ) (F := fun ω => (ob prior F m ω, stg (F ω) m)) (ae_ob_act h.fresh h.hk m)
    (measurable_diffThr hA hsel)
  refine h1.trans_le (le_trans (le_of_eq (lintegral_congr_ae ?_)) hthr)
  filter_upwards [h.ae_act hk m] with ω hω
  congr 1
  ext c
  refine mem_diffThr.trans ?_
  rw [hω.2.2.2.2.1]
  rfl

/-- The piece comes low after it leaves the ball. -/
theorem late_path (hk : ordinary k) (h : Fam k s B G N₀ P prior F e φ) {sel : Ob X₀ → ℕ}
    (hsel : Measurable sel) {A : Set (Ob X₀)} (hA : MeasurableSet A) (b : ℝ) (m : ℕ) {ε : ℝ≥0∞}
    (he : ∀ᵐ ω ∂P, Act (F ω) m → ob prior F m ω ∈ A → chordal k ((F ω).cursor m).w
      (Esc (fillChart (φ (e (prior ω)))) (bs (sel (ob prior F m ω))) b) ≤ ε) :
    P.restrict {ω | Act (F ω) m} {ω | (ob prior F m ω, PM (stg (F ω) m)) ∈ LateLow A sel e φ b} ≤ ε := by
  have hVm := measurable_lateLow hA hsel h.he h.hφ b
  have hUm : MeasurableSet {q : Ob X₀ × Stage | (q.1, PM q.2) ∈ LateLow A sel e φ b} :=
    (measurable_fst.prodMk (measurable_PM.comp measurable_snd)) hVm
  have e1 : P.restrict {ω | Act (F ω) m} {ω | (ob prior F m ω, PM (stg (F ω) m)) ∈ LateLow A sel e φ b} =
      P {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈
        {q : Ob X₀ × Stage | (q.1, PM q.2) ∈ LateLow A sel e φ b}} := by
    rw [Measure.restrict_apply₀' (null_act hk h.fresh h.hk h.hs m)]
    congr 1; ext ω; exact and_comm
  rw [e1]
  refine stage_le hk h.fresh h.hk h.hs m hUm ?_
  filter_upwards [h.good, he] with ω ⟨a1, a2, a3, a4, a5⟩ a6 hact
  have hsec : MeasurableSet {c | (ob prior F m ω, c) ∈ LateLow A sel e φ b} := measurable_prodMk_left hVm
  have e2 : stageLaw k ((F ω).cursor m).w
      {a | (ob prior F m ω, a) ∈ {q : Ob X₀ × Stage | (q.1, PM q.2) ∈ LateLow A sel e φ b}} =
      chordal k ((F ω).cursor m).w {c | (ob prior F m ω, c) ∈ LateLow A sel e φ b} := by
    rw [← chordal_PM hk.1 hact.2.1, Measure.map_apply measurable_PM hsec]; rfl
  refine (le_of_eq e2).trans ?_
  by_cases hz : ob prior F m ω ∈ A
  · refine le_trans (measure_mono_ae ?_) (a6 hact hz)
    have hc := N9_3Fin.cursor_facts (by rw [h.hk]; exact hk) a2 a1 (le_max_right B 0)
      (fun t ht => (a3 t ht).trans (le_max_left _ _)) hact.1
    have hc2 := hc.2.1
    rw [h.hs, h.hk] at hc2
    filter_upwards [ae_simple_sub hk (s := s) hact.2 hc2] with c hc h
    exact (mem_lateLow hz hc.2).1 h
  · rw [show {c | (ob prior F m ω, c) ∈ LateLow A sel e φ b} = ∅ from
      eq_empty_of_forall_notMem fun c hc => hz hc.1, measure_empty]
    exact bot_le

/-- The sample comes low after it leaves the ball. -/
theorem late_sample (hk : ordinary k) (h : Fam k s B G N₀ P prior F e φ) {sel : Ob X₀ → ℕ}
    (hsel : Measurable sel) {A : Set (Ob X₀)} (hA : MeasurableSet A) (b : ℝ) (m : ℕ) {ε : ℝ≥0∞}
    {θ : Kernel Ω Curve} [IsMarkovKernel θ] {v : Word} (hv : v.ready)
    (hvs : ∀ᵐ c ∂chordal k v, c.Simple ∧ c.trace ⊆ closure half)
    (hrec : ∀ (A' : Set (Ob X₀)) (D : Set Curve), MeasurableSet A' → MeasurableSet D →
      ∫⁻ ω in ob prior F m ⁻¹' A', θ ω D ∂P.restrict {ω | Act (F ω) m} =
        ∫⁻ _ in ob prior F m ⁻¹' A', chordal k v D ∂P.restrict {ω | Act (F ω) m})
    (he : ∀ᵐ ω ∂P, Act (F ω) m → ob prior F m ω ∈ A →
      chordal k v (Esc (fillChart (φ (e (prior ω)))) (bs (sel (ob prior F m ω))) b) ≤ ε) :
    (P.restrict {ω | Act (F ω) m} ⊗ₘ θ) {z | (ob prior F m z.1, z.2) ∈ LateLow A sel e φ b} ≤ ε := by
  have hvP : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  have hVm := measurable_lateLow hA hsel h.he h.hφ b
  have hob : AEMeasurable (ob prior F m) (P.restrict {ω | Act (F ω) m}) :=
    measurable_fst.comp_aemeasurable (ae_ob_act h.fresh h.hk m)
  rw [joint_apply hob hVm]
  have h3 := ker_joint hob (θ := θ) (κ := Kernel.const _ (chordal k v)) hrec hVm
  refine (le_of_eq h3).trans ?_
  have h4 : ∀ᵐ ω ∂P.restrict {ω | Act (F ω) m},
      chordal k v {c | (ob prior F m ω, c) ∈ LateLow A sel e φ b} ≤ ε := by
    refine (ae_restrict_iff'₀ (null_act hk h.fresh h.hk h.hs m)).2 ?_
    filter_upwards [he] with ω a6 hact
    by_cases hz : ob prior F m ω ∈ A
    · refine le_trans (measure_mono_ae ?_) (a6 hact hz)
      filter_upwards [hvs] with c hc h
      exact (mem_lateLow hz hc.2).1 h
    · rw [show {c | (ob prior F m ω, c) ∈ LateLow A sel e φ b} = ∅ from
        eq_empty_of_forall_notMem fun c hc => hz hc.1, measure_empty]
      exact bot_le
  refine (lintegral_mono_ae h4).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact (mul_le_mul_right prob_le_one _).trans (mul_one _).le

/-- **The first piece away from the tested end.** -/
theorem away_leg {k : ℝ} (hk : ordinary k) {β : ℝ} (hβ : 0 < β) {G : Set (List ℝ)} (hG : G.Finite) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
      [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {s : Side} {B : ℝ} {N₀ : ℕ}
      {prior : Ω → X₀} {F : Ω → Pass} {e : X₀ → Z} {φ : Z → BankMap}, Fam k s B G N₀ P prior F e φ →
      ∀ {r L : ℝ}, 0 < r → 0 ≤ L → (∀ᵐ ω ∂P, (F ω).data.bottom = β) →
      ∃ θ : Kernel Ω Curve, IsMarkovKernel θ ∧
        (∀ (A' : Set (Ob X₀)) (D : Set Curve), MeasurableSet A' → MeasurableSet D →
          ∫⁻ ω in ob prior F 0 ⁻¹' A', θ ω D ∂P.restrict {ω | Act (F ω) 0} =
            ∫⁻ _ in ob prior F 0 ⁻¹' A', chordal k (v0 k s β) D ∂P.restrict {ω | Act (F ω) 0}) ∧
        (P.restrict {ω | Act (F ω) 0} ⊗ₘ θ) {z | FarHigh (F z.1) (fillChart (φ (e (prior z.1)))) r ∧
          BankMono s (fillChart (φ (e (prior z.1)))) r ∧
          ¬ OutGood (F z.1) (fillChart (φ (e (prior z.1)))) (lvl L r) z.2} ≤
            ENNReal.ofReal (K * Real.exp (-c * L)) := by
  obtain ⟨M, hM0, hM⟩ := sum_bound hG
  set M₀ : ℝ := |-2 + β| + |avoid k| with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  obtain ⟨L₀, hL₀⟩ := small_mass (M := 2 * M + M₀) hk.1
  obtain ⟨K₂, c₂, hK₂, hc₂, h2⟩ := agate_esc hk hβ (BB := M + M₀) (by positivity)
  have hsk : 0 < √k := Real.sqrt_pos.2 hk.1
  set c := min 1 c₂ with hc
  have hc0 : 0 < c := lt_min one_pos hc₂
  set K₁ : ℝ := 2 * ((2 * M + M₀) / 40) / √k with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨Real.exp (c * L₀) + K₁ + 2 * K₂, c, by positivity, hc0, ?_⟩
  intro Ω X₀ Z _ _ _ _ P _ s B N₀ prior F e φ hFam r L hr hL hbot
  have hv0r : (v0 k s β).ready := (pw_ready hk s (const_valid β)).2 hβ
  have hvP : IsProbabilityMeasure (chordal k (v0 k s β)) := StageLaw.isProbabilityMeasure_chordal hk.1 hv0r.1
  rcases le_or_gt L L₀ with hLL | hLL
  · refine ⟨Kernel.const Ω (chordal k (v0 k s β)), inferInstance, fun A' D _ _ => rfl, ?_⟩
    calc _ ≤ (P.restrict {ω | Act (F ω) 0} ⊗ₘ Kernel.const Ω (chordal k (v0 k s β))) univ :=
          measure_mono (subset_univ _)
      _ = P.restrict {ω | Act (F ω) 0} univ := by rw [Measure.compProd_apply_univ]
      _ ≤ 1 := by rw [Measure.restrict_apply_univ]; exact prob_le_one
      _ ≤ _ := by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ((const_exp hc0 hLL).trans ?_)
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  -- the scale
  set r₂ := Real.exp (-dep L) * r with hr₂
  have hr20 : 0 < r₂ := by positivity
  obtain ⟨sel, hsel, hAm, hsp⟩ := exists_sel (fun n =>
    measurable_agate (X₀ := X₀) hFam.he hFam.hφ s L r₂ (bs n))
  set A : Set (Ob X₀) := {z | ∃ n, AGate s L r₂ (fillChart (φ (e z.1))) z.2.2 (bs n)} with hA
  have hw : ∀ ω, (F ω).data.valid → ((F ω).cursor 0).w = passWord k s (F ω).data := fun ω _ => by
    show passWord (F ω).k (F ω).side (F ω).data = _
    rw [hFam.hk, hFam.hs]
  set δ : ℝ := (2 * M + M₀) * Real.exp (-L) / 40 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hwt : ∀ ω, (∀ σ, wts ((F ω).cursor 0).w σ ∈ G) → ∀ σ, absMass (((F ω).cursor 0).w.atSide σ) ≤ M :=
    fun ω h σ => by rw [absMass_wts]; exact hM _ (h σ)
  have hae : ∀ᵐ ω ∂P, Act (F ω) 0 → ob prior F 0 ω ∈ A → ∃ X, 10 * bs (sel (ob prior F 0 ω)) ≤ X ∧
      |massTot ((F ω).cursor 0).w (v0 k s β) * bs (sel (ob prior F 0 ω)) / X| ≤ δ ∧
      ∀ s' r, 0 ≤ r → r < X → ((F ω).cursor 0).w.cum s' r = (v0 k s β).cum s' r := by
    filter_upwards [hFam.good, hbot] with ω ⟨a1, a2, a3, a4, a5⟩ a6 hact hz
    have hg := (hsp _ hz).1
    set b := bs (sel (ob prior F 0 ω)) with hb
    have hb0 : 0 < b := bs_pos _
    have h1L := Real.one_le_exp hL
    refine ⟨40 * Real.exp L * b, by nlinarith, ?_, fun s' z hz0 hzX => ?_⟩
    · have hm : 0 ≤ massTot ((F ω).cursor 0).w (v0 k s β) ∧
          massTot ((F ω).cursor 0).w (v0 k s β) ≤ 2 * M + M₀ := by
        rw [massTot_sides _ _ s, (v0_side k s β).1, (v0_side k s β).2]
        have g1 := hwt ω (a5 0 (Nat.zero_le _) hact.1) s
        have g2 := hwt ω (a5 0 (Nat.zero_le _) hact.1) s.opp
        have g3 := N6_1.absMass_nonneg (((F ω).cursor 0).w.atSide s)
        have g4 := N6_1.absMass_nonneg (((F ω).cursor 0).w.atSide s.opp)
        have g5 : absMass [((0 : ℝ), -2 + β)] + absMass [((0 : ℝ), avoid k)] = M₀ := by
          simp [absMass, hM₀]
        rw [g5]
        constructor <;> linarith
      rw [abs_of_nonneg (by have := hm.1; positivity), show massTot ((F ω).cursor 0).w (v0 k s β) * b /
        (40 * Real.exp L * b) = massTot ((F ω).cursor 0).w (v0 k s β) * Real.exp (-L) / 40 by
          rw [Real.exp_neg]; field_simp, hδ]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm.2 (Real.exp_pos _).le) (by norm_num)
    · have h3 := zero_cum (p := F ω) a2 hz0 hzX (by rw [hFam.hs]; exact hg.1)
      rw [hFam.hs, hFam.hk, a6] at h3
      have h4 := v0_cum k s β hz0
      rcases side_cases s' s with rfl | rfl
      · rw [h3.1, h4.1]
      · rw [h3.2, h4.2]
  obtain ⟨θ, hθ, hrec, hthr⟩ := far_ker hk hFam.fresh hFam.hk hFam.hs 0 hv0r hδ0 (hL₀ L hLL.le) hsel hAm hae
  refine ⟨θ, hθ, hrec, ?_⟩
  set μ := P.restrict {ω | Act (F ω) 0} with hμ
  set lv := lvl L r with hlv
  -- the bound of the first word
  have hescw : ∀ ω, (F ω).data.valid → (F ω).data.bottom = β → (∀ σ, wts ((F ω).cursor 0).w σ ∈ G) →
      Act (F ω) 0 → Cht (fillChart (φ (e (prior ω)))) → ob prior F 0 ω ∈ A →
      chordal k ((F ω).cursor 0).w (Esc (fillChart (φ (e (prior ω)))) (bs (sel (ob prior F 0 ω))) lv) ≤
        ENNReal.ofReal (K₂ * Real.exp (-c₂ * L)) := by
    intro ω a2 a6 a5 hact a4 hz
    have hg := (hsp _ hz).1
    have h3 : ∀ z, 0 ≤ z → z < 40 * Real.exp L * bs (sel (ob prior F 0 ω)) →
        ((F ω).cursor 0).w.cum s z = -2 + β := fun z hz0 hzX => by
      have := (zero_cum (p := F ω) a2 hz0 hzX (by rw [hFam.hs]; exact hg.1)).1
      rwa [hFam.hs, a6] at this
    refine h2 hact.2 (fun z hz0 => ?_) (fun σ z _ => ?_) h3 hg.1 (bs_pos _) a4 hr20 hL hg.2
    · rw [hw ω a2]; exact (pw_cum s a2 hz0).2
    · exact (cum_abs _ _ _).trans ((hM _ (a5 σ)).trans (by linarith))
  have hescv : ∀ ω, Cht (fillChart (φ (e (prior ω)))) → ob prior F 0 ω ∈ A →
      chordal k (v0 k s β) (Esc (fillChart (φ (e (prior ω)))) (bs (sel (ob prior F 0 ω))) lv) ≤
        ENNReal.ofReal (K₂ * Real.exp (-c₂ * L)) := by
    intro ω a4 hz
    have hg := (hsp _ hz).1
    refine h2 hv0r (fun z hz0 => (v0_cum k s β hz0).2) (fun σ z hz0 => ?_)
      (fun z hz0 _ => (v0_cum k s β hz0).1) (fun m hm hm0 => ?_) (bs_pos _) a4 hr20 hL hg.2
    · have h4 := v0_cum k s β hz0
      rcases side_cases σ s with rfl | rfl
      · rw [h4.1, hM₀]; have := abs_nonneg (avoid k); linarith
      · rw [h4.2, hM₀]; have := abs_nonneg (-2 + β); linarith
    · obtain ⟨b, hb⟩ := hm
      rw [(v0_side k s β).1, List.mem_singleton] at hb
      rw [(Prod.mk.inj hb).1, mul_zero] at hm0
      exact absurd hm0 (lt_irrefl _)
  -- three bad events
  have hT1 := thr_joint hk hFam hsel hAm 0 hthr
  have hT2 := (joint_fst (θ := θ) _).trans (late_path hk hFam hsel hAm lv 0 (by
    filter_upwards [hFam.good, hbot] with ω ⟨a1, a2, a3, a4, a5⟩ a6 hact hz
    exact hescw ω a2 a6 (a5 0 (Nat.zero_le _) hact.1) hact a4 hz))
  have hvs := ae_simple_sub hk (s := s) hv0r fun z hz0 => (v0_cum k s β hz0).2.ge
  have hT3 := late_sample hk hFam hsel hAm lv 0 hv0r hvs hrec (by
    filter_upwards [hFam.good] with ω ⟨a1, a2, a3, a4, a5⟩ _ hz
    exact hescv ω a4 hz)
  have hT4 : ∀ᵐ z ∂(μ ⊗ₘ θ), z.2.Simple ∧ z.2.trace ⊆ closure half :=
    joint_null (κ := fun _ => chordal k (v0 k s β))
      (p := fun c : Curve => c.Simple ∧ c.trace ⊆ closure half) hrec
      (measurableSet_toMeasurable (chordal k (v0 k s β)) {c | ¬ (c.Simple ∧ c.trace ⊆ closure half)})
      (fun c hc => subset_toMeasurable _ _ hc)
      (Eventually.of_forall fun ω => (measure_toMeasurable _).trans (ae_iff.1 hvs))
  have hev' := ae_iff.2 (le_antisymm ((joint_fst (θ := θ) _).trans (ae_iff.1 (hFam.ae_act hk 0)).le) bot_le)
  refine (measure_mono_ae (t := ({z | ((ob prior F 0 z.1, stg (F z.1) 0), z.2) ∈ DiffThr A sel} ∪
      {z | z.1 ∈ {ω | (ob prior F 0 ω, PM (stg (F ω) 0)) ∈ LateLow A sel e φ lv}}) ∪
      {z | (ob prior F 0 z.1, z.2) ∈ LateLow A sel e φ lv}) ?_).trans ?_
  · filter_upwards [hT4, hev'] with z ⟨b1, b2⟩ ⟨hact, a1, a2, a4, a7, _, _⟩ ⟨h3, h4, h5⟩
    by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨⟨n1, n2⟩, n3⟩ := hn
    have hz : ob prior F 0 z.1 ∈ A := by
      have := agate_pass a2 a4 hr hL h3 (by rw [hFam.hs]; exact h4)
      rw [hFam.hs] at this
      exact this
    refine h5 ⟨b1, b2, bs (sel (ob prior F 0 z.1)), bs_pos _, ?_, ?_, ?_⟩
    · by_contra h6
      exact n1 (mem_diffThr.2 ⟨hz, fun h7 => h6 (by rw [← a7]; exact h7.symm)⟩)
    · intro h6
      refine n2 ((mem_lateLow hz ?_).2 (by rw [a7]; exact h6))
      rw [a7]; exact (a1 0 hact.1 hact.2).walk.sub
    · exact fun h6 => n3 ((mem_lateLow hz b2).2 h6)
  · refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add hT1 hT2)) hT3).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have g1 : Real.exp (-L) ≤ Real.exp (-c * L) := Real.exp_le_exp.2 (by
      have := min_le_left 1 c₂; nlinarith)
    have g2 : Real.exp (-c₂ * L) ≤ Real.exp (-c * L) := Real.exp_le_exp.2 (by
      have := min_le_right 1 c₂; nlinarith)
    have g3 : 2 * δ / √k = K₁ * Real.exp (-L) := by rw [hδ, hK₁]; ring
    rw [g3]
    have g4 := mul_le_mul_of_nonneg_left g1 hK₁0
    have g5 := mul_le_mul_of_nonneg_left g2 hK₂.le
    have g6 : 0 ≤ Real.exp (c * L₀) * Real.exp (-c * L) := by positivity
    linarith

end IGBlueprint.Lib.N10_7Fin
