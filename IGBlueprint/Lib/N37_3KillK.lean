import IGBlueprint.Lib.N37_3KillG
import IGBlueprint.Lib.N37_3AwayK
import InteractingSLE.Spec.Supplement.SB2PqPull
import QuantumZipper.Proofs.Thm11.CharFunRhs

/-!
# Node 37.3: the kernel clause for the killed graph

* The full stage graph has the kernel clause for `u₀` (`kernel_full`). The trace clause for the
  root data with `I = ℝ` holds for it, because killing at the exit from `H ∪ ℝ` changes nothing
  (`kill_univ`). The kernel clause does not see `I`.
* A record stop of the killed law, composed with the killing, is a record stop of the full law
  (`recordStop_kill`). The history of the killed stage is a measurable function of the history of
  the stage (`histKill`, `histKill_eq`).
* At such a stop, the killed and full stopped stages and active fields agree (`kill_stopped`,
  `active_kill`). The event `{S < life}` of the killed graph is the event of the full graph cut by
  an event of its stopped stage (the stopped trace never leaves `H ∪ I`). `Given` restricts to
  such events (`given_restrictK`), which gives the kernel clause for the killed graph
  (`kernel_kill`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Kl

open IGBlueprint IGBlueprint.RootData
open scoped Classical

/-! ### Killing at the exit from `H ∪ ℝ` changes nothing -/

theorem kill_univ (a : Stage) : killK univ a = a := by
  have : exitK univ a = ⊤ := by
    unfold exitK
    rw [if_neg]
    rintro ⟨t, x, hx, -⟩
    exact hx trivial
  unfold killK
  rw [this, if_neg (not_lt.2 le_top)]

/-- The root data with the whole real line. -/
def full (d : RootData) : RootData := ⟨d.k, d.l, d.r, univ⟩

/-- **The full stage graph has the kernel clause for `u₀`.** -/
theorem kernel_full {d : RootData} (hk : 0 < d.k) (hdl : -2 < d.l) (hdr : -2 < d.r)
    {G : HField → Stage} (hGm : Measurable G) (hc : ∀ g, AllCont (G g))
    (hW0 : ∀ g, (G g).W 0 = 0) (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1) :
    d.kernel (d.word.mean d.k) G := by
  have htr : ∀ᵐ g ∂gffLaw hWin ((full d).word.mean (full d).k), (full d).trace (G g) := by
    have h := ae_trace_kill' (d := full d) hk hdl hdr isOpen_univ trivial hGm hGX
    filter_upwards [h] with g hg
    rwa [show (full d).I = univ from rfl, kill_univ] at hg
  exact N37_3A.kernel_mean (d := full d) hk (N37_3.adjacent_ready hdl hdr)
    hGm (fun g => (hc g).1.1) (fun g e i => (hc g).1.2 e i) hW0 hGX htr

/-! ### A measurable killing -/

/-- The stage itself when its coordinates are continuous, else the zero stage. -/
def contify (a : Stage) : Stage := if AllCont a then a else N37_3K0.zStage

theorem measurableSet_allCont : MeasurableSet {a : Stage | AllCont a} := by
  obtain ⟨-, -, -, -, mb, mηb⟩ := N1_1.stage_meas
  have e : {a : Stage | AllCont a} =
      {a | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true} ∩
        {a | decide (Continuous a.η) = true} := by
    ext a
    simp only [mem_setOf_eq, mem_inter_iff, decide_eq_true_eq, AllCont, N37_3Stage.DriveCont]
  rw [e]
  exact (mb (measurableSet_singleton true)).inter (mηb (measurableSet_singleton true))

theorem measurable_contify : Measurable contify :=
  Measurable.ite measurableSet_allCont measurable_id measurable_const

theorem allCont_contify (a : Stage) : AllCont (contify a) := by
  unfold contify
  split_ifs with h
  · exact h
  · exact ⟨⟨continuous_const, fun _ _ => continuous_const⟩, continuous_const⟩

theorem contify_eq {a : Stage} (h : AllCont a) : contify a = a := if_pos h

/-- The killing, made measurable. -/
def killM (I : Set ℝ) (a : Stage) : Stage := killK I (contify a)

theorem measurable_killM {I : Set ℝ} (hI : IsOpen I) : Measurable (killM I) :=
  measurable_kill hI measurable_contify allCont_contify

theorem killM_eq (I : Set ℝ) {a : Stage} (h : AllCont a) : killM I a = killK I a := by
  unfold killM
  rw [contify_eq h]

/-! ### `Given` restricted to an event of the conditioning variable -/

theorem map_le_of_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ ν : Measure Ω}
    {f : Ω → X} (h : μ ≤ ν) (hf : AEMeasurable f ν) : μ.map f ≤ ν.map f := by
  have hμ : f =ᵐ[μ] hf.mk f := Measure.AbsolutelyContinuous.ae_le
    (Measure.absolutelyContinuous_of_le h) hf.ae_eq_mk
  rw [Measure.map_congr hμ, Measure.map_congr hf.ae_eq_mk]
  exact Measure.map_mono h hf.measurable_mk

theorem given_restrictK {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure Ω} {Z : Ω → X} {F : Ω → Y} {K : X → Measure Y} (h : Given Q Z F K)
    {A₀ : Set X} (hA₀ : MeasurableSet A₀) {E : Set Ω} (hE : NullMeasurableSet E Q)
    (hEZ : ∀ᵐ ω ∂Q, ω ∈ E ↔ Z ω ∈ A₀) : Given (Q.restrict E) Z F K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hle : (Q.restrict E).map Z ≤ Q.map Z := map_le_of_le Measure.restrict_le_self h1
  have hac := Measure.absolutelyContinuous_of_le hle
  refine ⟨h1.restrict, h2.restrict, h3.mono_ac hac, hac.ae_le h4, fun A B hA hB => ?_⟩
  have hZA : NullMeasurableSet (Z ⁻¹' A) (Q.restrict E) :=
    (h1.restrict.nullMeasurable hA)
  rw [Measure.restrict_apply₀' hE, Measure.restrict_restrict₀ hZA]
  have e1 : Q ({ω | Z ω ∈ A ∧ F ω ∈ B} ∩ E) = Q {ω | Z ω ∈ A ∩ A₀ ∧ F ω ∈ B} := by
    refine measure_congr ?_
    filter_upwards [hEZ] with ω hω
    simp only [eq_iff_iff]
    show (Z ω ∈ A ∧ F ω ∈ B) ∧ ω ∈ E ↔ Z ω ∈ A ∩ A₀ ∧ F ω ∈ B
    rw [hω, mem_inter_iff]
    tauto
  have e2 : (Z ⁻¹' A ∩ E : Set Ω) =ᵐ[Q] (Z ⁻¹' (A ∩ A₀) : Set Ω) := by
    filter_upwards [hEZ] with ω hω
    simp only [eq_iff_iff]
    show Z ω ∈ A ∧ ω ∈ E ↔ Z ω ∈ A ∩ A₀
    rw [hω, mem_inter_iff]
  rw [e1, h5 _ B (hA.inter hA₀) hB, Measure.restrict_congr_set e2]

/-! ### The active field of the killed stage -/

theorem active_kill (I : Set ℝ) {a : Stage} (hc : AllCont a) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (killK I a).life) (q : ℝ) (h : HField) :
    (killK I a).active q h t = a.active q h t := by
  have hc1 : Continuous (killK I a).toDrive.realDriver :=
    (allCont_kill I hc).1.1.comp continuous_real_toNNReal
  have hc2 : Continuous a.toDrive.realDriver := hc.1.1.comp continuous_real_toNNReal
  have hEq : ∀ r ∈ Icc (0 : ℝ) t, (killK I a).toDrive.realDriver r = a.toDrive.realDriver r :=
    fun r hr => (kill_eq_at I a (lt_of_le_of_lt
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)) ht)).1
  have e1 : QuantumZipper.fwdMapInv (killK I a).toDrive.realDriver t =
      QuantumZipper.fwdMapInv a.toDrive.realDriver t :=
    InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc hc1 hc2 t.2 hEq
  have e2 : QuantumZipper.logDerivFwd (killK I a).toDrive.realDriver t =
      QuantumZipper.logDerivFwd a.toDrive.realDriver t :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn t.2 hEq
  simp only [Stage.active, Stage.unzip, e1, e2]

/-! ### The history of the killed stage -/

/-- The stage with trace `p` (the drive plays no role in the exit time). -/
def pS (p : ℝ≥0 → ℂ) : Stage := ⟨default, p⟩

/-- The history of the killed stage, read off the history of a stage that lives forever. -/
def histKill (I : Set ℝ) (t : ℝ≥0) (x : (ℝ≥0 → ℂ) × ℝ≥0∞) : (ℝ≥0 → ℂ) × ℝ≥0∞ :=
  (fun u => StageLaw.creg x.1
      (if exitK I (pS (StageLaw.creg x.1)) = ⊤ then u
        else min (exitK I (pS (StageLaw.creg x.1))).toNNReal u),
    if exitK I (pS (StageLaw.creg x.1)) ≤ t then exitK I (pS (StageLaw.creg x.1)) else ⊤)

theorem eq_of_forall_le_coe_iff {x y : ℝ≥0∞} (h : ∀ s : ℝ≥0, x ≤ s ↔ y ≤ s) : x = y := by
  refine le_antisymm ?_ ?_
  · by_cases hy : y = ⊤
    · rw [hy]; exact le_top
    · have := (h y.toNNReal).2 (by rw [ENNReal.coe_toNNReal hy])
      rwa [ENNReal.coe_toNNReal hy] at this
  · by_cases hx : x = ⊤
    · rw [hx]; exact le_top
    · have := (h x.toNNReal).1 (by rw [ENNReal.coe_toNNReal hx])
      rwa [ENNReal.coe_toNNReal hx] at this

theorem exitT_stopPath {I : Set ℝ} (hI : IsOpen I) {a : Stage} (hc : Continuous a.η) (t : ℝ≥0) :
    exitK I (pS (a.η ∘ min t)) = if exitK I a ≤ t then exitK I a else ⊤ := by
  have hcp : Continuous (pS (a.η ∘ min t)).η := hc.comp (continuous_const.min continuous_id)
  split_ifs with hT
  · refine eq_of_forall_le_coe_iff fun s => ?_
    rw [exitK_le_iff hI hcp, exitK_le_iff hI hc]
    constructor
    · rintro ⟨u, hus, hu⟩
      exact ⟨min t u, (min_le_right t u).trans hus, hu⟩
    · rintro ⟨u, hus, hu⟩
      have hne : exitK I a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hT
      have hτt : (exitK I a).toNNReal ≤ t := by
        have := (ENNReal.toNNReal_le_toNNReal hne ENNReal.coe_ne_top).2 hT
        rwa [ENNReal.toNNReal_coe] at this
      have hτu : (exitK I a).toNNReal ≤ u := by
        have h1 := (exitK_le_iff hI hc u).2 ⟨u, le_rfl, hu⟩
        have := (ENNReal.toNNReal_le_toNNReal hne ENNReal.coe_ne_top).2 h1
        rwa [ENNReal.toNNReal_coe] at this
      refine ⟨(exitK I a).toNNReal, hτu.trans hus, ?_⟩
      show a.η (min t (exitK I a).toNNReal) ∈ cset I
      rw [min_eq_right hτt]
      exact exitK_mem hI hc hne
  · unfold exitK
    rw [if_neg]
    rintro ⟨u, hu⟩
    refine not_mem_of_lt_exitT (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left t u)) ?_) hu
    exact lt_of_not_ge fun h => hT (by exact_mod_cast h)

theorem histKill_eq {I : Set ℝ} (hI : IsOpen I) {a : Stage} (hc : Continuous a.η)
    (hl : a.life = ⊤) (t : ℝ≥0) : histKill I t (history a t) = history (killK I a) t := by
  have hcr : StageLaw.creg (history a t).1 = a.η ∘ min t :=
    StageLaw.creg_eq (hc.comp (continuous_const.min continuous_id))
  have hlife : (killK I a).life = exitK I a := by rw [life_kill, hl, min_top_right]
  have hcr' : StageLaw.creg (a.η ∘ min t) = a.η ∘ min t := hcr
  simp only [histKill, history, hcr, hcr', exitT_stopPath hI hc t]
  by_cases hT : exitK I a ≤ t
  · have hne : exitK I a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hT
    have hτt : (exitK I a).toNNReal ≤ t := by
      have := (ENNReal.toNNReal_le_toNNReal hne ENNReal.coe_ne_top).2 hT
      rwa [ENNReal.toNNReal_coe] at this
    have hk : killK I a = stopped a (exitK I a).toNNReal := by
      unfold killK
      rw [if_pos (by rw [hl]; exact lt_top_iff_ne_top.2 hne)]
    simp only [if_pos hT, if_neg hne, hlife]
    refine Prod.ext (funext fun u => ?_) rfl
    rw [hk]
    show a.η (min t (min (exitK I a).toNNReal u)) = a.η (min (exitK I a).toNNReal (min t u))
    have e1 : min t (min (exitK I a).toNNReal u) = min (exitK I a).toNNReal u :=
      min_eq_right ((min_le_left _ _).trans hτt)
    have e2 : min (exitK I a).toNNReal (min t u) = min (exitK I a).toNNReal u := by
      rw [min_left_comm, e1]
    rw [e1, e2]
  · simp only [if_neg hT, hlife, if_true]
    refine Prod.ext (funext fun u => ?_) rfl
    show a.η (min t u) = (killK I a).η (min t u)
    have hlt : ((min t u : ℝ≥0) : ℝ≥0∞) < (killK I a).life := by
      rw [hlife]
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left t u)) (lt_of_not_ge hT)
    rw [(kill_eq_at I a hlt).2.2]

theorem measurable_histKill {I : Set ℝ} (hI : IsOpen I) (t : ℝ≥0) :
    Measurable (histKill I t) := by
  have hc : Measurable fun x : (ℝ≥0 → ℂ) × ℝ≥0∞ => StageLaw.creg x.1 :=
    StageLaw.measurable_creg (X := fun u (x : (ℝ≥0 → ℂ) × ℝ≥0∞) => x.1 u)
      fun u => (measurable_pi_apply u).comp measurable_fst
  have hcc : ∀ x : (ℝ≥0 → ℂ) × ℝ≥0∞, Continuous (StageLaw.creg x.1) :=
    fun x => StageLaw.continuous_creg _
  have hS : Measurable fun x : (ℝ≥0 → ℂ) × ℝ≥0∞ => pS (StageLaw.creg x.1) := by
    have hdec : Measurable fun x : (ℝ≥0 → ℂ) × ℝ≥0∞ =>
        decide (Continuous (pS (StageLaw.creg x.1)).η) := by
      have e : (fun x : (ℝ≥0 → ℂ) × ℝ≥0∞ => decide (Continuous (pS (StageLaw.creg x.1)).η)) =
          fun _ => true := funext fun x => decide_eq_true (hcc x)
      rw [e]
      exact measurable_const
    exact StageLaw.measurable_of_comap (measurable_const.prodMk (hc.prodMk hdec))
  have hT : Measurable fun x : (ℝ≥0 → ℂ) × ℝ≥0∞ => exitK I (pS (StageLaw.creg x.1)) :=
    measurable_exitT hI hS fun x => hcc x
  have hσ : ∀ u : ℝ≥0, Measurable fun x : (ℝ≥0 → ℂ) × ℝ≥0∞ =>
      if exitK I (pS (StageLaw.creg x.1)) = ⊤ then u
        else min (exitK I (pS (StageLaw.creg x.1))).toNNReal u := fun u =>
    Measurable.ite (hT (measurableSet_singleton ⊤)) measurable_const
      (hT.ennreal_toNNReal.min measurable_const)
  have hj : Measurable (Function.uncurry fun (r : ℝ≥0) (x : (ℝ≥0 → ℂ) × ℝ≥0∞) =>
      StageLaw.creg x.1 r) :=
    measurable_uncurry_of_continuous_of_measurable hcc fun r => (measurable_pi_apply r).comp hc
  refine Measurable.prodMk (measurable_pi_iff.2 fun u => hj.comp ((hσ u).prodMk measurable_id)) ?_
  exact Measurable.ite (measurableSet_le hT measurable_const) hT measurable_const

/-! ### Record stops of the killed law -/

theorem ae_pull {I : Set ℝ} (hI : IsOpen I) {P : Measure HField} {G : HField → Stage}
    (hGm : Measurable G) (hc : ∀ g, AllCont (G g)) {p : Stage → Prop}
    (h : ∀ᵐ b ∂P.map fun g => killK I (G g), p b) : ∀ᵐ a ∂P.map G, p (killK I a) := by
  have hG'm : Measurable fun g => killK I (G g) := measurable_kill hI hGm hc
  rw [ae_iff] at h ⊢
  obtain ⟨M, hNM, hM, hM0⟩ := exists_measurable_superset_of_null h
  have hsub : {a | ¬ p (killK I a)} ⊆ killM I ⁻¹' M ∪ {a | ¬ AllCont a} := by
    intro a ha
    by_cases hca : AllCont a
    · left
      show killM I a ∈ M
      rw [killM_eq I hca]
      exact hNM ha
    · right
      exact hca
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.map_apply hGm (measurable_killM hI hM)]
    have e : G ⁻¹' (killM I ⁻¹' M) = (fun g => killK I (G g)) ⁻¹' M := by
      ext g
      simp only [mem_preimage, killM_eq I (hc g)]
    rw [e, ← Measure.map_apply hG'm hM]
    exact hM0
  · rw [show {a : Stage | ¬ AllCont a} = {a | AllCont a}ᶜ from rfl,
      Measure.map_apply hGm measurableSet_allCont.compl]
    have e : G ⁻¹' {a | AllCont a}ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.2 fun g hg => hg (hc g)
    rw [e, measure_empty]

/-- **A record stop of the killed law, composed with the killing, is a record stop of the full
law.** -/
theorem recordStop_kill {I : Set ℝ} (hI : IsOpen I) {P : Measure HField} {G : HField → Stage}
    (hGm : Measurable G) (hc : ∀ g, AllCont (G g)) (hl : ∀ᵐ g ∂P, (G g).life = ⊤)
    {S : Stage → ℝ≥0} (hS : RecordStop (P.map fun g => killK I (G g)) history S) :
    RecordStop (P.map G) history fun a => S (killK I a) := by
  have hcont : ∀ᵐ a ∂P.map G, AllCont a :=
    (ae_map_iff hGm.aemeasurable measurableSet_allCont).2 (Eventually.of_forall hc)
  have hlife : ∀ᵐ a ∂P.map G, a.life = ⊤ :=
    (ae_map_iff hGm.aemeasurable (measurableSet_eq_fun measurable_lifeK measurable_const)).2 hl
  refine ⟨⟨fun a => hS.1.mk S (killM I a), hS.1.measurable_mk.comp (measurable_killM hI), ?_⟩,
    fun t => ?_⟩
  · filter_upwards [ae_pull hI hGm hc hS.1.ae_eq_mk, hcont] with a h1 h2
    rw [killM_eq I h2]
    exact h1
  · obtain ⟨B, hB, hSB⟩ := hS.2 t
    obtain ⟨C, hC, rfl⟩ := hB
    refine ⟨(fun a => history a t) ⁻¹' (histKill I t ⁻¹' C),
      ⟨histKill I t ⁻¹' C, measurable_histKill hI t hC, rfl⟩, ?_⟩
    filter_upwards [ae_pull hI hGm hc hSB, hcont, hlife] with a h1 h2 h3
    show S (killK I a) ≤ t ↔ histKill I t (history a t) ∈ C
    rw [histKill_eq hI h2.2 h3]
    exact h1

/-! ### The kernel clause for the killed graph -/

/-- The reference conditional law on the live part of each stopped experiment. -/
def RefLaw (d : RootData) (G : HField → Stage) : Prop :=
  ∀ S, RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
    Given ((gffLaw hWin (d.word.mean d.k)).restrict {h | (S (G h) : ℝ≥0∞) < (G h).life})
      (fun h => stopped (G h) (S (G h))) (fun h => (G h).active d.k h (S (G h)))
      fun a => gffLaw hWin (N37_3K0.meanK d.k d.word a)

private theorem pair_record_stops {A : Type} {P U V : A → Prop}
    (h : ∀ a, P a → U a ∧ V a) : (∀ a, P a → U a) ∧ (∀ a, P a → V a) :=
  ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩

/-- Simultaneously retain the explicit conditional mean after stopping at the exit. -/
theorem kernel_kill_ref {d : RootData} (hk : 0 < d.k) (hdl : -2 < d.l) (hdr : -2 < d.r)
    (hI : IsOpen d.I) (h0 : (0 : ℝ) ∈ d.I) {G : HField → Stage} (hGm : Measurable G)
    (hc : ∀ g, AllCont (G g)) (hW0 : ∀ g, (G g).W 0 = 0)
    (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1) :
    (d.kernel (d.word.mean d.k) fun g => killK d.I (G g)) ∧ RefLaw d (fun g => killK d.I (G g)) := by
  set P := gffLaw hWin (d.word.mean d.k) with hP
  have hG'm : Measurable fun g => killK d.I (G g) := measurable_kill hI hGm hc
  have hK := kernel_full hk hdl hdr hGm hc hW0 hGX
  have hlife : ∀ᵐ g ∂P, (G g).life = ⊤ := by
    filter_upwards [ae_goodK hk hdl hdr hGm hGX] with g hg
    exact (props_of_mem (l := d.l) (r := d.r) hg).2.2.2.2
  have htr' := ae_trace_kill' hk hdl hdr hI h0 hGm hGX
  have htr : ∀ᵐ g ∂gffLaw hWin ((full d).word.mean (full d).k), (full d).trace (G g) := by
    have h := ae_trace_kill' (d := full d) hk hdl hdr isOpen_univ trivial hGm hGX
    filter_upwards [h] with g hg
    rwa [show (full d).I = univ from rfl, kill_univ] at hg
  unfold RootData.kernel RefLaw
  refine pair_record_stops ?_
  intro S hS
  have hbase := N37_3K0.given_u0 hk (N37_3.adjacent_ready hdl hdr)
    hGm (fun g => (hc g).1.1) (fun g => (hc g).1.2) hW0 hGX htr
    (recordStop_kill hI hGm hc hlife hS)
  obtain ⟨-, M, hM, hgiv⟩ := hK _ (recordStop_kill hI hGm hc hlife hS)
  set s : HField → ℝ≥0 := fun g => S (killK d.I (G g)) with hs
  set E := {g | (s g : ℝ≥0∞) < (killK d.I (G g)).life} with hE
  set E' := {g | (s g : ℝ≥0∞) < (G g).life} with hE'
  have hsm : AEMeasurable s P := hS.1.comp_measurable hG'm
  have hEn : NullMeasurableSet E P :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hsm)
      (measurable_lifeK.comp hG'm).aemeasurable
  have hE'n : NullMeasurableSet E' P :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hsm)
      (measurable_lifeK.comp hGm).aemeasurable
  have hsub : E ⊆ E' := fun g hg => lt_of_lt_of_le hg (life_kill_le _ _)
  have hQ : P.restrict E = (P.restrict E').restrict E :=
    (Measure.restrict_restrict_of_subset hsub).symm
  have hEm : ∀ᵐ g ∂P.restrict E, g ∈ E := ae_restrict_mem₀ hEn
  have hZ : (fun g => stopped (killK d.I (G g)) (s g)) =ᵐ[P.restrict E]
      fun g => stopped (G g) (s g) := by
    filter_upwards [hEm] with g hg
    exact kill_stopped d.I (G g) hg
  have hY : (fun g => (killK d.I (G g)).active d.k g (s g)) =ᵐ[P.restrict E]
      fun g => (G g).active d.k g (s g) := by
    filter_upwards [hEm] with g hg
    exact active_kill d.I (hc g) hg d.k g
  have hZm : AEMeasurable (fun g => stopped (G g) (s g)) (P.restrict E') := hgiv.1
  have move : ∀ K : Stage → Measure HField,
      Given (P.restrict E') (fun g => stopped (G g) (s g))
        (fun g => (G g).active d.k g (s g)) K →
      Given (P.restrict E) (fun g => stopped (killK d.I (G g)) (s g))
        (fun g => (killK d.I (G g)).active d.k g (s g)) K := by
    intro K hfull
    set A₀ := {a : Stage | exitK d.I (contify a) = ⊤} with hA₀
    have hA₀m : MeasurableSet A₀ :=
      measurable_exitT hI measurable_contify (fun a => (allCont_contify a).2)
        (measurableSet_singleton ⊤)
    have hEZ : ∀ᵐ g ∂P.restrict E', g ∈ E ↔ stopped (G g) (s g) ∈ A₀ := by
      filter_upwards [ae_restrict_mem₀ hE'n, ae_restrict_of_ae hlife] with g hg hl
      have h1 : (killK d.I (G g)).life = exitK d.I (G g) := by rw [life_kill, hl, min_top_right]
      have h2 : exitK d.I (contify (stopped (G g) (s g))) =
          if exitK d.I (G g) ≤ s g then exitK d.I (G g) else ⊤ := by
        rw [contify_eq (allCont_stopped (hc g) _)]
        exact exitT_stopPath hI (hc g).2 (s g)
      show (s g : ℝ≥0∞) < (killK d.I (G g)).life ↔ exitK d.I (contify (stopped (G g) (s g))) = ⊤
      rw [h1, h2]
      constructor
      · intro hlt
        rw [if_neg (not_le.2 hlt)]
      · intro heq
        by_contra hge
        rw [if_pos (not_lt.1 hge)] at heq
        exact absurd (heq ▸ not_lt.1 hge) (by simp)
    have hgiv' := given_restrictK hfull hA₀m
      (hEn.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)) hEZ
    rw [← hQ] at hgiv'
    exact N37_3K0.given_congrK0 hZ hY hgiv'
  refine ⟨?_, move _ hbase⟩
  refine ⟨N37_3Rec.recovers_stopped hG'm htr' hS.1, M, ?_, move _ hgiv⟩
  · have hle : (P.restrict E).map (fun g => stopped (G g) (s g)) ≤
        (P.restrict E').map fun g => stopped (G g) (s g) := by
      rw [hQ]
      exact map_le_of_le Measure.restrict_le_self hZm
    show ∀ᵐ a ∂(P.restrict E).map (fun g => stopped (killK d.I (G g)) (s g)),
      d.carried (d.word.mean d.k) a a.life.toNNReal (M a)
    rw [Measure.map_congr hZ]
    exact (Measure.absolutelyContinuous_of_le hle).ae_le hM

theorem kernel_kill {d : RootData} (hk : 0 < d.k) (hdl : -2 < d.l) (hdr : -2 < d.r)
    (hI : IsOpen d.I) (h0 : (0 : ℝ) ∈ d.I) {G : HField → Stage} (hGm : Measurable G)
    (hc : ∀ g, AllCont (G g)) (hW0 : ∀ g, (G g).W 0 = 0)
    (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1) :
    d.kernel (d.word.mean d.k) fun g => killK d.I (G g) :=
  (kernel_kill_ref hk hdl hdr hI h0 hGm hc hW0 hGX).1

/-- **The first three clauses of the graph for the mean `u₀`**: the killed stage graph is
measurable, has the trace clause almost surely and the kernel clause. -/
theorem exists_graph_u0 {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) :
    ∃ G : HField → Stage, Measurable G ∧
      (∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h)) ∧ d.kernel (d.word.mean d.k) G := by
  obtain ⟨G, hGm, hc, hW0, hGX⟩ := exists_graph1 hd.1.1 (N37_3.word_ready hd).1
  exact ⟨fun g => killK d.I (G g), measurable_kill hd.2.1 hGm hc, ae_trace_kill hd hGm hGX,
    kernel_kill hd.1.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.1 hd.2.2.2.1 hGm hc hW0 hGX⟩

end IGBlueprint.Lib.N37_3Kl
