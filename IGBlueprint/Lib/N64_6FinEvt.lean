import IGBlueprint.Lib.N64_6FinDsk
import IGBlueprint.Lib.N61_2FinAsm
import IGBlueprint.Lib.N47_2FinWalWrd

/-!
# Node 64.6: a countable family of events for the cells of a comparison

`fam_fib`: for countably many null-measurable events, almost surely an event occurs if it has full measure under the conditional law of the sample.
`Evt n m i`: each normalized code of the class `(n, m, i)` whose field has the law of its word under the conditional law draws the piece of the path.
`um_evt`: this event is universally measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin.Wal (UM norms measurableSet_norms)
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)
open IGBlueprint.Lib.N29_8Plane (Hs meas_ex)

section Fam

variable {Ω X ι : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Countable ι] [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X}
  {κ : X → Measure Ω}

/-- **Countably many events under the conditional laws.** -/
theorem fam_fib (h : Given P F id κ) {T : ι → Set Ω} (hT : ∀ i, NullMeasurableSet (T i) P) :
    ∀ᵐ ω ∂P, ∀ i, (∀ᵐ y ∂κ (F ω), y ∈ T i) → ω ∈ T i := by
  obtain ⟨L, hL, hKL, -⟩ := N1_1.map_pair_eq_compProd h
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨B, hs, hm, he⟩ := (hT i).compl.exists_measurable_superset_ae_eq
  have h1 : ∀ᵐ ω ∂P, ω ∈ B → ω ∉ T i := he.mono fun ω e hω => e.mp hω
  have h2 := N61_2Fin.ae_fib h h1
  have hE : MeasurableSet {q : X × Ω | L q.1 B = 0 → q.2 ∉ B} := by
    have a1 : MeasurableSet {q : X × Ω | L q.1 B = 0} := ((L.measurable_coe hm).comp measurable_fst) (measurableSet_singleton 0)
    have e : {q : X × Ω | L q.1 B = 0 → q.2 ∉ B} = {q : X × Ω | L q.1 B = 0}ᶜ ∪ (Prod.snd ⁻¹' B)ᶜ := by ext q; exact imp_iff_not_or
    rw [e]; exact a1.compl.union (measurable_snd hm).compl
  have h3 : ∀ᵐ ω ∂P, (F ω, ω) ∈ {q : X × Ω | L q.1 B = 0 → q.2 ∉ B} := by
    refine N1_1.ae_of_given h hE ?_
    filter_upwards [hKL] with x hx
    by_cases h0 : L x B = 0
    · rw [hx] at h0
      exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun y hy _ => hy
    · exact ae_of_all _ fun y h => absurd h h0
  filter_upwards [h3, ae_of_ae_map h.1 h2, ae_of_ae_map h.1 hKL] with ω a1 a2 a3 a4
  by_contra hω
  refine a1 ?_ (hs hω)
  show L (F ω) B = 0
  rw [a3]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [a2, a4] with y b1 b2 hy using b1 hy b2

end Fam

variable {K : ℝ} {u : ℂ} {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {c : Ω → Cod}

/-- A point is taken on the unit circle. -/
def Hit (q : ℂ) (c : Cod) : Prop := ∃ z ∈ H, ‖z‖ = 1 ∧ c.f z = q

theorem meas_hitq (q : ℂ) : MeasurableSet {c : Cod | Hit q c} := by
  have hc : Continuous fun q : C(Ch, ℂ) × Hs => q.1 (⟨q.2.1, subset_closure q.2.2⟩ : Ch) :=
    ContinuousEval.continuous_eval.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hn : Continuous fun q : C(Ch, ℂ) × Hs => ‖(q.2.1 : ℂ)‖ := (continuous_subtype_val.comp continuous_snd).norm
  have h := (measurableSet_setOfPred.2 (meas_ex (S := {p : C(Ch, ℂ) × Hs | ‖(p.2.1 : ℂ)‖ = 1 ∧ p.1 (⟨p.2.1, subset_closure p.2.2⟩ : Ch) = q})
    ((isClosed_eq hn continuous_const).inter (isClosed_eq hc continuous_const)))).preimage (measurable_id (α := Cod)).fst.snd
  convert h using 1
  ext c
  have e : ∀ z (hz : z ∈ H), c.f z = c.1.2 (⟨z, subset_closure hz⟩ : Ch) := fun z hz => dite_eq_left (subset_closure hz)
  constructor
  · rintro ⟨z, hz, h0, h1⟩; exact ⟨⟨z, hz⟩, h0, (e z hz).symm.trans h1⟩
  · rintro ⟨⟨z, hz⟩, h0, h1⟩; exact ⟨z, hz, h0, (e z hz).trans h1⟩

/-- The field of a code. -/
def Afl (K : ℝ) (c : Cod) (g : HField) : HField := c.act K (centeredOut (dual K) g)

theorem meas_afl (hc : Measurable c) {L R : Ω → Curve} (h : ∀ ω, ChtRel (L ω) (R ω) n (c ω)) : Measurable fun z : Ω × HField => Afl K (c z.1) z.2 := by
  have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Ω) (U := hWin) (V := hWin) (fun ω => (c ω).f) (fun ω z => -chi (dual K) * (c ω).ar z)
    (fun ω => (h ω).hol) (fun ω => (cht_geom (h ω)).ginj.mono subset_closure) (fun ω => (h ω).up) (fun z hz => meas_cf hc (subset_closure hz))
    (fun ω => continuousOn_const.mul (c ω).ar_cont) fun z hz => (meas_car hc hz).const_mul _
  have h2 : Measurable fun z : Ω × HField => (centeredOut (dual K) z.2, z.1) := ((meas_ctr _).comp measurable_snd).prodMk measurable_fst
  exact (meas_signed _).comp (h1.comp h2)

/-- The piece of the path `X` is drawn from the field of the code by its word. -/
def Pce (K : ℝ) (X : HField → Curve) (g : HField) (c : Cod) : Prop :=
  c.cham.piece (X g) = mapOn (c.sp ∘ exchange) (closure half) (jointGraph ((K, c.v), Afl K c g)) ∧
    (jointGraph ((K, c.v), Afl K c g)).trace ⊆ closure half

/-- The class of a code. -/
structure Cls (K : ℝ) (u : ℂ) (Z : BankPair) (n m : ℕ) (i : ℤ) (c : Cod) : Prop where
  rel : ChtRel (Z .left) (Z .right) n c
  hit : Hit (nrmPt u m) c
  word : c.v ∈ norms K
  arg : c.ar Complex.I ∈ Ico (i * fullTurn) ((i + 1) * fullTurn)

/-- **The event**: each code of the class whose field has the law of its word draws the piece. -/
def Evt {I : Type} (K : ℝ) (u : ℂ) (L : I × BankPair → Measure HField) (F : HField → I × BankPair) (X : HField → Curve) (q : ℕ × ℕ × ℤ) :
    Set HField :=
  {g | ∀ c, Cls K u (outB u (F g).2) q.1 q.2.1 q.2.2 c → (L (F g)).map (Afl K c) = c.v.field K → Pce K X g c}

theorem I_mem : Complex.I ∈ H := show (0:ℝ) < Complex.I.im by simp

theorem meas_cls {I : Type} [MeasurableSpace I] (hu : u ∈ H) {F : HField → I × BankPair} (hF : Measurable F) (n m : ℕ) (i : ℤ) :
    MeasurableSet {q : HField × Cod | Cls K u (outB u (F q.1).2) n m i q.2} := by
  have hZ : ∀ s, Measurable fun g => outB u (F g).2 s := fun s => (N61_1.measurable_cmap (out_cont hu)).comp ((measurable_pi_apply s).comp (measurable_snd.comp hF))
  have h1 : MeasurableSet {q : HField × Cod | ChtRel (outB u (F q.1).2 .left) (outB u (F q.1).2 .right) n q.2} :=
    (chtStep n).preimage ((((hZ _).comp measurable_fst).prodMk ((hZ _).comp measurable_fst)).prodMk measurable_snd)
  have h2 : MeasurableSet {q : HField × Cod | Hit (nrmPt u m) q.2} := (meas_hitq _).preimage measurable_snd
  have h3 : MeasurableSet {q : HField × Cod | q.2.v ∈ norms K} := measurable_snd.snd.snd.fst measurableSet_norms
  have h4 : MeasurableSet {q : HField × Cod | q.2.ar Complex.I ∈ Ico (i * fullTurn) ((i + 1) * fullTurn)} :=
    (meas_car measurable_snd I_mem) measurableSet_Ico
  convert h1.inter (h2.inter (h3.inter h4)) using 1
  ext q
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- The field of a code as a function of the parameter. -/
def aflOf (K : ℝ) (c : Ω → Cod) (ω : Ω) (g : HField) : HField := Afl K (c ω) g

theorem meas_lw (hc : Measurable c) {L R : Ω → Curve} (h : ∀ ω, ChtRel (L ω) (R ω) n (c ω)) (κ : Kernel Ω HField) [IsMarkovKernel κ] :
    MeasurableSet {ω | (κ ω).map (Afl K (c ω)) = (c ω).v.field K} := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 : Measurable fun z : Ω × HField => aflOf K c z.1 z.2 := meas_afl (K := K) hc h
  have h2 := meas_law κ (A := aflOf K c) h1 (ν := fun ω => (c ω).v.field K) ((N42_1Fin.measurable_wfield K).comp hc.snd.snd.fst)
  exact h2

theorem meas_pce (hc : Measurable c) {L R : Ω → Curve} (h : ∀ ω, ChtRel (L ω) (R ω) n (c ω)) {G : Ω → HField} (hG : Measurable G) {X : HField → Curve}
    (hX : Measurable X) : MeasurableSet {ω | Pce K X (G ω) (c ω)} := by
  have h1 : Measurable fun z : Ω × HField => aflOf K c z.1 z.2 := meas_afl (K := K) hc h
  have h2 : Measurable fun ω => aflOf K c ω (G ω) := meas_at (A := aflOf K c) h1 hG
  have h3 : Measurable fun ω => jointGraph ((K, (c ω).v), aflOf K c ω (G ω)) :=
    N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk hc.snd.snd.fst).prodMk h2)
  exact (measurableSet_eq_fun (meas_piece hc (hX.comp hG)) (meas_mapF hc h3)).inter (N12_1Fin.measurableSet_sub.preimage h3)

theorem meas_imp (hc : Measurable c) {L R : Ω → Curve} (h : ∀ ω, ChtRel (L ω) (R ω) n (c ω)) {G : Ω → HField} (hG : Measurable G) {X : HField → Curve}
    (hX : Measurable X) (κ : Kernel Ω HField) [IsMarkovKernel κ] :
    MeasurableSet {ω | (κ ω).map (Afl K (c ω)) = (c ω).v.field K → Pce K X (G ω) (c ω)} := by
  have h2 := (meas_lw (K := K) hc h κ).compl.union (meas_pce (K := K) hc h hG hX)
  convert h2 using 1
  ext ω
  exact imp_iff_not_or

/-- **The events are universally measurable.** -/
theorem um_evt {I : Type} [MeasurableSpace I] (hu : u ∈ H) {F : HField → I × BankPair} {X : HField → Curve} (hF : Measurable F) (hX : Measurable X)
    (κ : Kernel (I × BankPair) HField) [IsMarkovKernel κ] (q : ℕ × ℕ × ℤ) : UM (Evt K u κ F X q) := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨n, m, i⟩ := q
  refine um_forall (meas_cls hu hF n m i) (Q := fun q => (κ (F q.1)).map (Afl K q.2) = q.2.v.field K → Pce K X q.1 q.2) ?_
  have hcm : Measurable fun q : {q : HField × Cod | Cls K u (outB u (F q.1).2) n m i q.2} => q.1.2 := measurable_snd.comp measurable_subtype_coe
  have hgm : Measurable fun q : {q : HField × Cod | Cls K u (outB u (F q.1).2) n m i q.2} => q.1.1 := measurable_fst.comp measurable_subtype_coe
  exact meas_imp hcm (fun q => q.2.rel) hgm hX (κ.comap _ (hF.comp hgm))

end IGBlueprint.Lib.N64_6Fin
