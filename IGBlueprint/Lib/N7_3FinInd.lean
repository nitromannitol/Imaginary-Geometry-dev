import IGBlueprint.Lib.N7_3FinLaws

/-!
# Node 7.3: the fields of the cursors are fresh

`ind_all`: for random data `(Y, U)` and a field with the law of the word of the pass along `U` given
the data, the field of every cursor has the law of its word given the data and the states so far.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin (bk st)

/-! ### Almost sure statements and conditional laws -/

section AE

variable {Ω X C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C] {P : Measure Ω}
  {F : Ω → X} {G : Ω → C} {K : Kernel X C} [IsMarkovKernel K]

theorem CL.ae_iff (h : CL P F G K) {N : Set (X × C)} (hN : MeasurableSet N) :
    (∀ᵐ ω ∂P, (F ω, G ω) ∈ N) ↔ ∀ᵐ ω ∂P, ∀ᵐ c ∂K (F ω), (F ω, c) ∈ N := by
  have h1 := h.test (Nᶜ.indicator 1) (measurable_one.indicator hN.compl)
  have hm : AEMeasurable (fun ω => Nᶜ.indicator (1 : X × C → ℝ≥0∞) (F ω, G ω)) P :=
    (measurable_one.indicator hN.compl).comp_aemeasurable (h.mF.prodMk h.mG)
  have hm2 : AEMeasurable (fun ω => ∫⁻ c, Nᶜ.indicator (1 : X × C → ℝ≥0∞) (F ω, c) ∂K (F ω)) P :=
    (Measurable.lintegral_kernel_prod_right' (κ := K) (measurable_one.indicator hN.compl)).comp_aemeasurable h.mF
  have hz : ∀ p : X × C, Nᶜ.indicator (1 : X × C → ℝ≥0∞) p = 0 ↔ p ∈ N := fun p => by
    by_cases hp : p ∈ N
    · simp [hp]
    · simp [hp]
  have e1 : (∀ᵐ ω ∂P, (F ω, G ω) ∈ N) ↔ ∫⁻ ω, Nᶜ.indicator (1 : X × C → ℝ≥0∞) (F ω, G ω) ∂P = 0 := by
    rw [lintegral_eq_zero_iff' hm]
    exact eventually_congr (Eventually.of_forall fun ω => (hz _).symm)
  have e2 : (∀ᵐ ω ∂P, ∀ᵐ c ∂K (F ω), (F ω, c) ∈ N) ↔
      ∫⁻ ω, ∫⁻ c, Nᶜ.indicator (1 : X × C → ℝ≥0∞) (F ω, c) ∂K (F ω) ∂P = 0 := by
    rw [lintegral_eq_zero_iff' hm2]
    refine eventually_congr (Eventually.of_forall fun ω => ?_)
    show _ ↔ ∫⁻ c, Nᶜ.indicator (1 : X × C → ℝ≥0∞) (F ω, c) ∂K (F ω) = 0
    have h3 : Measurable fun c => Nᶜ.indicator (1 : X × C → ℝ≥0∞) (F ω, c) :=
      (measurable_one.indicator hN.compl).comp measurable_prodMk_left
    rw [lintegral_eq_zero_iff h3]
    exact eventually_congr (Eventually.of_forall fun c => (hz _).symm)
  rw [e1, e2, h1]

end AE

theorem ae_field_fit {k : ℝ} {s : Side} (hk : ordinary k) {w : Word} (hw : w.ready) (hc : Cls k s w) :
    ∀ᵐ h ∂w.field k, (w, smp k (w, h)) ∈ fitSet s := by
  have hm : Measurable fun h : HField => smp k (w, h) :=
    (measurable_smp k).comp (measurable_const.prodMk measurable_id)
  have h1 : (w.field k).map (fun h => smp k (w, h)) = stageLaw k w := by
    have hm2 : Measurable fun h : HField => (smp k (w, h), h) := hm.prodMk measurable_id
    rw [← N15_6.coupled_fst hk.1 hw.1, ← smp_law hk hw, Measure.map_map measurable_fst hm2]
    rfl
  have h2 := ae_smp_fit hk hw hc
  rw [← h1] at h2
  exact ae_of_ae_map hm.aemeasurable h2

/-! ### The states of a random pass -/

section Pass

variable {Ω 𝒴 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒴]

/-- The cursors of the pass with random data. -/
def cur (k : ℝ) (s : Side) (U : Ω → Wall) (H : Ω → HField) (n : ℕ) (ω : Ω) : Cursor :=
  (⟨k, s, U ω, H ω⟩ : Pass).cursor n

/-- The observations up to the cursor `n`. -/
abbrev Obs (𝒴 : Type) := (𝒴 × Wall) × (ℕ → Cst)

def obs (k : ℝ) (s : Side) (Y : Ω → 𝒴) (U : Ω → Wall) (H : Ω → HField) (n : ℕ) (ω : Ω) : Obs 𝒴 :=
  ((Y ω, U ω), fun i => st (cur k s U H (min i n) ω))

theorem measurable_at (n : ℕ) : Measurable fun z : Obs 𝒴 => z.2 n :=
  (measurable_pi_apply n).comp measurable_snd

theorem measurable_wat (n : ℕ) : Measurable fun z : Obs 𝒴 => (z.2 n).2.1 :=
  measurable_fst.comp (measurable_snd.comp (measurable_at n))

/-- The law of the field of the cursor `n` given the observations. -/
def kap (𝒴 : Type) [MeasurableSpace 𝒴] (k : ℝ) (n : ℕ) : Kernel (Obs 𝒴) HField :=
  (WK k).comap (fun z => (z.2 n).2.1) (measurable_wat n)

instance (k : ℝ) (n : ℕ) : IsMarkovKernel (kap 𝒴 k n) := by unfold kap; infer_instance

def alive (k : ℝ) (s : Side) (U : Ω → Wall) (H : Ω → HField) (n : ℕ) : Set Ω :=
  {ω | (cur k s U H n ω).done = false}

structure Ind (P : Measure Ω) (k : ℝ) (s : Side) (Y : Ω → 𝒴) (U : Ω → Wall) (H : Ω → HField) (n : ℕ) :
    Prop where
  inv : ∀ᵐ ω ∂P, (cur k s U H n ω).done = false → St k s (U ω) (H ω) (cur k s U H n ω)
  nul : NullMeasurableSet (alive k s U H n) P
  law : CL (P.restrict (alive k s U H n)) (obs k s Y U H n) (fun ω => (cur k s U H n ω).h) (kap 𝒴 k n)

/-- The kernel of the first field. -/
def kap0 (𝒴 : Type) [MeasurableSpace 𝒴] (k : ℝ) (s : Side) : Kernel (𝒴 × Wall) HField :=
  (WK k).comap (fun z => passWord k s z.2) ((measurable_passWord k s).comp measurable_snd)

instance (k : ℝ) (s : Side) : IsMarkovKernel (kap0 𝒴 k s) := by unfold kap0; infer_instance

variable {P : Measure Ω} [IsFiniteMeasure P] {k : ℝ} {s : Side} {Y : Ω → 𝒴} {U : Ω → Wall} {H : Ω → HField}

omit [MeasurableSpace Ω] [MeasurableSpace 𝒴] in
theorem obs_self (n : ℕ) (ω : Ω) : (obs k s Y U H n ω).2 n = st (cur k s U H n ω) := by
  show st (cur k s U H (min n n) ω) = _
  rw [min_self]

omit [IsFiniteMeasure P] in
theorem ind_zero (hU : ∀ᵐ ω ∂P, (U ω).valid) (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) :
    Ind P k s Y U H 0 := by
  have ha : alive k s U H 0 = univ := eq_univ_of_forall fun ω => rfl
  refine ⟨hU.mono fun ω h _ => st_begin h, ha ▸ MeasurableSet.univ.nullMeasurableSet, ?_⟩
  rw [ha, Measure.restrict_univ]
  let g : 𝒴 × Wall → Obs 𝒴 := fun z => (z, fun _ => (.const (pt 0), passWord k s z.2, bk id))
  have hg : Measurable g := measurable_id.prodMk (Measurable.of_eval fun _ =>
    measurable_const.prodMk (((measurable_passWord k s).comp measurable_snd).prodMk measurable_const))
  refine (hC.coarsen (K' := kap 𝒴 k 0) hg (Eventually.of_forall fun ω => rfl)).congr ?_ ?_
  · refine Eventually.of_forall fun ω => ?_
    show ((Y ω, U ω), _) = ((Y ω, U ω), _)
    refine congrArg (Prod.mk _) (funext fun i => ?_)
    rw [Nat.min_zero]
    rfl
  · exact Eventually.of_forall fun ω => rfl

omit [IsFiniteMeasure P] in
/-- The sampled stages fit. -/
theorem Ind.fit (hk : ordinary k) {n : ℕ} (I : Ind P k s Y U H n) :
    ∀ᵐ ω ∂P, (cur k s U H n ω).done = false → (cur k s U H n ω).w.ready →
      ((cur k s U H n ω).w, smp k ((cur k s U H n ω).w, (cur k s U H n ω).h)) ∈ fitSet s := by
  let N : Set (Obs 𝒴 × HField) := {q | (q.1.2 n).2.1.ready →
    ((q.1.2 n).2.1, smp k ((q.1.2 n).2.1, q.2)) ∈ fitSet s}
  have hw : Measurable fun q : Obs 𝒴 × HField => (q.1.2 n).2.1 := (measurable_wat n).comp measurable_fst
  have hN : MeasurableSet N := by
    have h1 : MeasurableSet {q : Obs 𝒴 × HField | (q.1.2 n).2.1.ready} := hw measurableSet_rdy
    have h2 : MeasurableSet {q : Obs 𝒴 × HField |
        ((q.1.2 n).2.1, smp k ((q.1.2 n).2.1, q.2)) ∈ fitSet s} :=
      (hw.prodMk ((measurable_smp k).comp (hw.prodMk measurable_snd))) (measurableSet_fitSet s)
    exact h1.imp h2
  have h1 : ∀ᵐ ω ∂P.restrict (alive k s U H n), (obs k s Y U H n ω, (cur k s U H n ω).h) ∈ N := by
    refine (I.law.ae_iff hN).2 ?_
    refine (ae_restrict_iff'₀ I.nul).2 (I.inv.mono fun ω hS ha => ?_)
    have hS := hS ha
    have e : ((obs k s Y U H n ω).2 n).2.1 = (cur k s U H n ω).w := by
      rw [obs_self]
      rfl
    have e1 : kap 𝒴 k n (obs k s Y U H n ω) = (cur k s U H n ω).w.field k := by
      show WK k ((obs k s Y U H n ω).2 n).2.1 = _
      rw [e, WK_eq hk hS.ord]
    rw [e1]
    by_cases hr : (cur k s U H n ω).w.ready
    · filter_upwards [ae_field_fit (s := s) hk hr ⟨hS.ord, fun r hr' => hS.hgt.cum_opp hk hS.ord hr'⟩]
        with h hh
      show ((obs k s Y U H n ω).2 n).2.1.ready → (((obs k s Y U H n ω).2 n).2.1,
        smp k (((obs k s Y U H n ω).2 n).2.1, h)) ∈ fitSet s
      rw [e]
      exact fun _ => hh
    · refine Eventually.of_forall fun h hh => absurd ?_ hr
      have hh' : ((obs k s Y U H n ω).2 n).2.1.ready := hh
      rwa [e] at hh'
  filter_upwards [(ae_restrict_iff'₀ I.nul).1 h1] with ω h2 ha hr
  have h3 : ((obs k s Y U H n ω).2 n).2.1.ready → (((obs k s Y U H n ω).2 n).2.1,
    smp k (((obs k s Y U H n ω).2 n).2.1, (cur k s U H n ω).h)) ∈ fitSet s := h2 ha
  have e : ((obs k s Y U H n ω).2 n).2.1 = (cur k s U H n ω).w := by
    rw [obs_self]
    rfl
  rw [e] at h3
  exact h3 hr

/-- The stage launched at the cursor `n`. -/
def lau (k : ℝ) (s : Side) (U : Ω → Wall) (H : Ω → HField) (n : ℕ) (ω : Ω) : Stage :=
  smp k ((cur k s U H n ω).w, (cur k s U H n ω).h)

/-- The updated observations. -/
def upd (𝒴 : Type) (k : ℝ) (s : Side) (n : ℕ) (q : Obs 𝒴 × Stage) : Obs 𝒴 :=
  (q.1.1, fun i => if i ≤ n then q.1.2 i else nst k s (q.1.2 n, q.2))

theorem measurable_upd (n : ℕ) : Measurable (upd 𝒴 k s n) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i => ?_)
  by_cases hi : i ≤ n
  · simp only [hi, ite_true]
    exact (measurable_at i).comp measurable_fst
  · simp only [hi, ite_false]
    exact (measurable_nst k s).comp (((measurable_at n).comp measurable_fst).prodMk measurable_snd)

omit [IsFiniteMeasure P] in
/-- What happens at the cursor `n`, almost surely. -/
theorem Ind.next (hk : ordinary k) {n : ℕ} (I : Ind P k s Y U H n) :
    ∀ᵐ ω ∂P, (cur k s U H n ω).done = false →
      ((cur k s U H (n + 1) ω).done = false ↔ (st (cur k s U H n ω), lau k s U H n ω) ∉ lst s) ∧
      ((cur k s U H (n + 1) ω).done = false →
        St k s (U ω) (H ω) (cur k s U H (n + 1) ω) ∧
        obs k s Y U H (n + 1) ω = upd 𝒴 k s n (obs k s Y U H n ω, lau k s U H n ω) ∧
        (cur k s U H (n + 1) ω).h = nfd k s ((st (cur k s U H n ω), lau k s U H n ω), (cur k s U H n ω).h)) := by
  filter_upwards [I.inv, I.fit hk] with ω hS hF ha
  have hS := hS ha
  have hF := hF ha
  have hsuc : cur k s U H (n + 1) ω = (cur k s U H n ω).step k s := cursor_succ _ n
  have hfit : (cur k s U H n ω).w.ready →
      Fit s (cur k s U H n ω).w (sampleStage (k, (cur k s U H n ω).w, (cur k s U H n ω).h)) := fun hr => by
    have h1 := (hF hr).2
    rwa [show smp k ((cur k s U H n ω).w, (cur k s U H n ω).h) =
      sampleStage (k, (cur k s U H n ω).w, (cur k s U H n ω).h) from ite_eq_left hr] at h1
  have hiff : (cur k s U H (n + 1) ω).done = false ↔
      (st (cur k s U H n ω), lau k s U H n ω) ∉ lst s := by
    constructor
    · intro h1 h2
      exact not_last (p := ⟨k, s, U ω, H ω⟩) h1 (isLast_iff.2 h2)
    · intro h1
      rw [hsuc]
      exact (st_step hk hS hfit fun h2 => h1 (isLast_iff.1 h2)).1.run
  refine ⟨hiff, fun h1 => ?_⟩
  have h2 := hiff.1 h1
  obtain ⟨h3, h4⟩ := step_eq hk hS hF h2
  rw [← hsuc] at h3 h4
  refine ⟨?_, ?_, h4⟩
  · rw [hsuc]
    exact (st_step hk hS hfit fun h2' => h2 (isLast_iff.1 h2')).1
  · show ((Y ω, U ω), _) = ((Y ω, U ω), _)
    refine congrArg (Prod.mk _) (funext fun i => ?_)
    show st (cur k s U H (min i (n + 1)) ω) = if i ≤ n then st (cur k s U H (min i n) ω) else
      nst k s ((obs k s Y U H n ω).2 n, lau k s U H n ω)
    by_cases hi : i ≤ n
    · rw [ite_eq_left hi, min_eq_left hi, min_eq_left (hi.trans (Nat.le_succ n))]
    · rw [ite_eq_right hi, min_eq_right (Nat.succ_le_of_lt (not_le.1 hi)), obs_self, h3]
      rfl

/-- The pairs of observation and stage at which the pass goes on. -/
def goes (𝒴 : Type) (s : Side) (n : ℕ) : Set (Obs 𝒴 × Stage) := {q | (q.1.2 n, q.2) ∉ lst s}

theorem measurableSet_goes (n : ℕ) : MeasurableSet (goes 𝒴 s n) :=
  ((((measurable_at n).comp measurable_fst).prodMk measurable_snd) (measurableSet_lst s)).compl

theorem measurable_ats (n : ℕ) : Measurable fun q : Obs 𝒴 × Stage => (q.1.2 n, q.2) :=
  ((measurable_at n).comp measurable_fst).prodMk measurable_snd

/-- The sampled stage, read from the observation and the field. -/
def smo (𝒴 : Type) (k : ℝ) (n : ℕ) (q : Obs 𝒴 × HField) : Stage := smp k ((q.1.2 n).2.1, q.2)

theorem measurable_smo (n : ℕ) : Measurable (smo 𝒴 k n) :=
  (measurable_smp k).comp (((measurable_wat n).comp measurable_fst).prodMk measurable_snd)

theorem smo_eq (n : ℕ) (ω : Ω) : smo 𝒴 k n (obs k s Y U H n ω, (cur k s U H n ω).h) = lau k s U H n ω := by
  unfold smo
  rw [obs_self]
  rfl

/-- **One step of the induction.** -/
theorem Ind.succ (hk : ordinary k) {n : ℕ} (I : Ind P k s Y U H n) : Ind P k s Y U H (n + 1) := by
  have hnext := I.next hk
  have hFG := I.law.mF.prodMk I.law.mG
  have hset : (alive k s U H (n + 1) : Set Ω) =ᵐ[P] ({ω | (obs k s Y U H n ω, lau k s U H n ω) ∈ goes 𝒴 s n} ∩
      alive k s U H n : Set Ω) := by
    filter_upwards [hnext] with ω h1
    refine propext ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have h3 : (cur k s U H n ω).done = false := not_done_of_succ (p := ⟨k, s, U ω, H ω⟩) h2
      refine ⟨?_, h3⟩
      show ((obs k s Y U H n ω).2 n, _) ∉ lst s
      rw [obs_self]
      exact (h1 h3).1.1 h2
    · obtain ⟨h3, h4⟩ := h2
      refine (h1 h4).1.2 ?_
      have h5 : ((obs k s Y U H n ω).2 n, lau k s U H n ω) ∉ lst s := h3
      rwa [obs_self] at h5
  have hB : NullMeasurableSet {ω | (obs k s Y U H n ω, lau k s U H n ω) ∈ goes 𝒴 s n}
      (P.restrict (alive k s U H n)) := by
    have h1 : AEMeasurable (fun ω => (obs k s Y U H n ω, lau k s U H n ω)) (P.restrict (alive k s U H n)) := by
      refine I.law.mF.prodMk (((measurable_smo (k := k) n).comp_aemeasurable hFG).congr
        (Eventually.of_forall fun ω => smo_eq n ω))
    exact h1.nullMeasurableSet_preimage (measurableSet_goes n)
  have hrest : (P.restrict (alive k s U H n)).restrict
      {ω | (obs k s Y U H n ω, lau k s U H n ω) ∈ goes 𝒴 s n} = P.restrict (alive k s U H (n + 1)) := by
    rw [Measure.restrict_restrict₀ hB]
    exact (Measure.restrict_congr_set hset).symm
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hnext] with ω h1 h2
    exact ((h1 (not_done_of_succ (p := ⟨k, s, U ω, H ω⟩) h2)).2 h2).1
  · refine NullMeasurableSet.congr ?_ hset.symm
    have h1 := (nullMeasurableSet_restrict I.nul).1 hB
    exact h1
  · let Λ : Kernel (Obs 𝒴 × Stage) HField := (WK k).comap (fun q => nwd k s (q.1.2 n, q.2))
      ((measurable_nwd k s).comp (measurable_ats n))
    have hΛ : IsMarkovKernel Λ := by infer_instance
    have hT : Measurable fun q : Obs 𝒴 × (Stage × HField) => nfd k s ((q.1.2 n, q.2.1), q.2.2) :=
      (measurable_nfd k s).comp ((((measurable_at n).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
    have h1 := I.law.step (measurable_smo (k := k) n) hT (Λ := Λ) (measurableSet_goes (s := s) n) ?_
    · have h2 := h1.coarsen (measurable_upd (𝒴 := 𝒴) (k := k) (s := s) n) (K' := kap 𝒴 k (n + 1))
        (Eventually.of_forall fun ω => ?_)
      · simp only [smo_eq] at h2
        rw [hrest] at h2
        have h3 : ∀ᵐ ω ∂P.restrict (alive k s U H (n + 1)),
            obs k s Y U H (n + 1) ω = upd 𝒴 k s n (obs k s Y U H n ω, lau k s U H n ω) ∧
            (cur k s U H (n + 1) ω).h =
              nfd k s ((st (cur k s U H n ω), lau k s U H n ω), (cur k s U H n ω).h) := by
          have hn1 : NullMeasurableSet (alive k s U H (n + 1)) P :=
            NullMeasurableSet.congr ((nullMeasurableSet_restrict I.nul).1 hB) hset.symm
          refine (ae_restrict_iff'₀ hn1).2 ?_
          filter_upwards [hnext] with ω h4 h5
          exact ((h4 (not_done_of_succ (p := ⟨k, s, U ω, H ω⟩) h5)).2 h5).2
        refine h2.congr (h3.mono fun ω h4 => h4.1.symm) (h3.mono fun ω h4 => ?_)
        show nfd k s (((obs k s Y U H n ω).2 n, lau k s U H n ω), (cur k s U H n ω).h) =
          (cur k s U H (n + 1) ω).h
        rw [h4.2, obs_self]
      · show WK k _ = WK k _
        congr 1
        show _ = ((if n + 1 ≤ n then _ else nst k s _ : Cst)).2.1
        rw [ite_eq_right (Nat.not_succ_le_self n)]
        rfl
    · refine (ae_restrict_iff'₀ I.nul).2 (I.inv.mono fun ω hS ha => ?_)
      have hS := hS ha
      have e : (obs k s Y U H n ω).2 n = st (cur k s U H n ω) := obs_self n ω
      have hcls : Cls k s ((obs k s Y U H n ω).2 n).2.1 := by
        rw [e]
        exact ⟨hS.ord, fun r hr' => hS.hgt.cum_opp hk hS.ord hr'⟩
      have h2 := fib_step (x := (obs k s Y U H n ω).2 n) hk hcls
      have h3 := h2.coarsen (g := fun q : Cst × Stage => (obs k s Y U H n ω, q.2)) (K' := Λ)
        (measurable_const.prodMk measurable_snd) (Eventually.of_forall fun p => rfl)
      have e1 : kap 𝒴 k n (obs k s Y U H n ω) = ((obs k s Y U H n ω).2 n).2.1.field k := WK_eq hk hcls.1
      rw [e1]
      exact h3

/-- **The fields of the cursors are fresh.** -/
theorem ind_all (hk : ordinary k) (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) (n : ℕ) : Ind P k s Y U H n := by
  induction n with
  | zero => exact ind_zero hU hC
  | succ n ih => exact ih.succ hk

end Pass

end IGBlueprint.Lib.N7_3Fin
