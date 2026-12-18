import IGBlueprint.Lib.N37_3Kill
import IGBlueprint.Lib.N37_3Kern0G
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N2_1

/-!
# Node 37.3: the killed graph is measurable

For a measurable graph whose stages have continuous drivers, marks and traces for every field,
the exit time from `H ∪ I` is measurable (`measurable_exitT`: it is at most `s` exactly when the
distance of the trace to the real points off `I` has infimum `0` over the rational times up to
`s`), the stopped stages at a measurable time are measurable (`measurable_stopped_at`), and so is
the killed graph (`measurable_kill`). IG I's coupled law has such a graph (`exists_graph1`).

On the experiment of IG I's coupling, the killed graph has the trace clause almost surely
(`ae_exp_trace_kill`): the stage lives forever (no threshold, the weights exceed `-2`), is
generated and frozen, transports the root marks and has driver from `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Kl

open IGBlueprint IGBlueprint.RootData
open scoped Classical

theorem measurable_etaK (t : ℝ≥0) : Measurable fun a : Stage => a.η t := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp hS))

theorem measurable_lifeK : Measurable fun a : Stage => a.life :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp N37_3Stage.measurable_dobs))

/-- Continuous driver, marks and trace. -/
def AllCont (a : Stage) : Prop := N37_3Stage.DriveCont a ∧ Continuous a.η

theorem allCont_stopped {a : Stage} (h : AllCont a) (s : ℝ≥0) : AllCont (stopped a s) := by
  have hm : Continuous fun u : ℝ≥0 => min s u := continuous_const.min continuous_id
  exact ⟨⟨h.1.1.comp hm, fun e i => (h.1.2 e i).comp hm⟩, h.2.comp hm⟩

theorem allCont_kill (I : Set ℝ) {a : Stage} (h : AllCont a) : AllCont (killK I a) := by
  unfold killK
  split_ifs
  · exact allCont_stopped h _
  · exact h

/-! ### The exit time is measurable -/

theorem exitK_le_iff {I : Set ℝ} (hI : IsOpen I) {a : Stage} (hc : Continuous a.η) (s : ℝ≥0) :
    exitK I a ≤ s ↔ ∃ t ≤ s, a.η t ∈ cset I := by
  constructor
  · intro h
    have hne : exitK I a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    refine ⟨(exitK I a).toNNReal, ?_, exitK_mem hI hc hne⟩
    have := (ENNReal.toNNReal_le_toNNReal hne ENNReal.coe_ne_top).2 h
    rwa [ENNReal.toNNReal_coe] at this
  · rintro ⟨t, hts, htC⟩
    unfold exitK
    rw [if_pos ⟨t, htC⟩]
    exact ENNReal.coe_le_coe.2
      ((csInf_le (OrderBot.bddBelow {t : ℝ≥0 | a.η t ∈ cset I})
        (show t ∈ {t : ℝ≥0 | a.η t ∈ cset I} from htC)).trans hts)

theorem exists_iff_approx {I : Set ℝ} (hI : IsOpen I) (hne : (cset I).Nonempty) {η : ℝ≥0 → ℂ}
    (hc : Continuous η) (s : ℝ≥0) :
    (∃ t ≤ s, η t ∈ cset I) ↔
      ∀ n : ℕ, ∃ q : ℚ, Metric.infDist (η (min (Real.toNNReal q) s)) (cset I) < 1 / (n + 1) := by
  constructor
  · rintro ⟨t, hts, htC⟩ n
    have hε : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨δ, hδ, hcδ⟩ := Metric.continuous_iff.1 hc t _ hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < t + δ by linarith)
    refine ⟨q, ?_⟩
    have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
    set u := min (Real.toNNReal q) s with hu
    have hu1 : t ≤ u := by
      refine le_min ?_ hts
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
      exact hq1.le
    have hu2 : (u : ℝ) ≤ q := by
      have := min_le_left (Real.toNNReal q) s
      rw [← hu, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0] at this
      exact this
    have hd : dist u t < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hu1))]
      linarith
    calc Metric.infDist (η u) (cset I) ≤ Metric.infDist (η t) (cset I) + dist (η u) (η t) :=
          Metric.infDist_le_infDist_add_dist
      _ = dist (η u) (η t) := by rw [Metric.infDist_zero_of_mem htC, zero_add]
      _ < 1 / (n + 1) := hcδ u hd
  · intro h
    by_contra hno
    push_neg at hno
    have hf : Continuous fun u => Metric.infDist (η u) (cset I) :=
      (Metric.continuous_infDist_pt _).comp hc
    obtain ⟨t, ht, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMinOn
      (nonempty_Icc.2 (by positivity)) hf.continuousOn
    have hpos : 0 < Metric.infDist (η t) (cset I) :=
      ((isClosed_cset hI).notMem_iff_infDist_pos hne).1 (hno t ht.2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    obtain ⟨q, hq⟩ := h n
    have := hmin (show min (Real.toNNReal q) s ∈ Icc 0 s from ⟨by positivity, min_le_right _ _⟩)
    exact absurd (lt_of_le_of_lt this hq) (not_lt.2 hn.le)

theorem measurable_exitT {α : Type*} [MeasurableSpace α] {I : Set ℝ} (hI : IsOpen I)
    {G : α → Stage} (hG : Measurable G)
    (hc : ∀ g, Continuous (G g).η) : Measurable fun g => exitK I (G g) := by
  by_cases hne : (cset I).Nonempty
  · refine measurable_of_Iic fun x => ?_
    induction x using ENNReal.recTopCoe with
    | top =>
      have : (fun g => exitK I (G g)) ⁻¹' Iic ⊤ = univ := by
        ext g
        simp
      rw [this]
      exact MeasurableSet.univ
    | coe s =>
      have : (fun g => exitK I (G g)) ⁻¹' Iic (s : ℝ≥0∞) = ⋂ n : ℕ, ⋃ q : ℚ,
          {g | Metric.infDist ((G g).η (min (Real.toNNReal q) s)) (cset I) < 1 / (n + 1)} := by
        ext g
        simp only [mem_preimage, mem_Iic, mem_iInter, mem_iUnion, mem_setOf_eq]
        rw [exitK_le_iff hI (hc g), exists_iff_approx hI hne (hc g)]
      rw [this]
      refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
      exact measurableSet_lt
        ((Metric.continuous_infDist_pt _).measurable.comp ((measurable_etaK _).comp hG))
        measurable_const
  · have : (fun g => exitK I (G g)) = fun _ => ⊤ := by
      funext g
      unfold exitK
      rw [if_neg]
      rintro ⟨t, ht⟩
      exact hne ⟨_, ht⟩
    rw [this]
    exact measurable_const

/-! ### The killed graph is measurable -/

theorem measurable_stopped_at {α : Type*} [MeasurableSpace α] {G : α → Stage}
    (hG : Measurable G) (hc : ∀ g, AllCont (G g)) {S : α → ℝ≥0} (hS : Measurable S) : Measurable fun g => stopped (G g) (S g) := by
  have hmin : ∀ u : ℝ≥0, Measurable fun g => (min (S g) u, g) := fun u =>
    (hS.min measurable_const).prodMk measurable_id
  have hWj : Measurable (Function.uncurry fun (r : ℝ≥0) (g : α) => (G g).W r) :=
    measurable_uncurry_of_continuous_of_measurable (fun g => (hc g).1.1)
      (fun r => (N37_3Stage.measurable_W_at r).comp hG)
  have hηj : Measurable (Function.uncurry fun (r : ℝ≥0) (g : α) => (G g).η r) :=
    measurable_uncurry_of_continuous_of_measurable (fun g => (hc g).2)
      (fun r => (measurable_etaK r).comp hG)
  have hW : Measurable fun g => (stopped (G g) (S g)).W :=
    measurable_pi_iff.2 fun u => hWj.comp (hmin u)
  have hV : Measurable fun g => (stopped (G g) (S g)).V := by
    refine measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun u => ?_
    have hVj : Measurable (Function.uncurry fun (r : ℝ≥0) (g : α) => (G g).V e i r) :=
      measurable_uncurry_of_continuous_of_measurable (fun g => (hc g).1.2 e i)
        (fun r => (N37_3Stage.measurable_V_at e i r).comp hG)
    exact hVj.comp (hmin u)
  have hη : Measurable fun g => (stopped (G g) (S g)).η :=
    measurable_pi_iff.2 fun u => hηj.comp (hmin u)
  have hζ : Measurable fun g => (stopped (G g) (S g)).life := measurable_coe_nnreal_ennreal.comp hS
  have hdec : Measurable fun g => decide (Continuous (stopped (G g) (S g)).W ∧
      ∀ s i, Continuous ((stopped (G g) (S g)).V s i)) := by
    have e : (fun g => decide (Continuous (stopped (G g) (S g)).W ∧
        ∀ s i, Continuous ((stopped (G g) (S g)).V s i))) = fun _ => true :=
      funext fun g => decide_eq_true (allCont_stopped (hc g) (S g)).1
    rw [e]
    exact measurable_const
  have hD : Measurable fun g => (stopped (G g) (S g)).toDrive :=
    StageLaw.measurable_of_comap (hW.prodMk (hV.prodMk (hζ.prodMk hdec)))
  have hfl : Measurable fun g => decide (Continuous (stopped (G g) (S g)).η) := by
    have e : (fun g => decide (Continuous (stopped (G g) (S g)).η)) = fun _ => true :=
      funext fun g => decide_eq_true (allCont_stopped (hc g) (S g)).2
    rw [e]
    exact measurable_const
  exact StageLaw.measurable_of_comap (hD.prodMk (hη.prodMk hfl))

/-- **The killed graph is measurable.** -/
theorem measurable_kill {α : Type*} [MeasurableSpace α] {I : Set ℝ} (hI : IsOpen I)
    {G : α → Stage} (hG : Measurable G)
    (hc : ∀ g, AllCont (G g)) : Measurable fun g => killK I (G g) := by
  have hE := measurable_exitT hI hG fun g => (hc g).2
  have hs : MeasurableSet {g | exitK I (G g) < (G g).life} :=
    measurableSet_lt hE (measurable_lifeK.comp hG)
  unfold killK
  exact Measurable.ite hs (measurable_stopped_at hG hc hE.ennreal_toNNReal) hG

/-! ### A graph with continuous traces -/

theorem allCont_fix0 {G : HField → Stage} (hc : ∀ g, AllCont (G g)) (g : HField) :
    AllCont (N37_3K0.fix0 G g) := by
  unfold N37_3K0.fix0
  split_ifs
  · exact hc g
  · exact ⟨⟨continuous_const, fun _ _ => continuous_const⟩, continuous_const⟩

/-- **IG I's coupled law has a measurable stage graph with continuous drivers, marks and traces
for every field and drivers from `0`.** -/
theorem exists_graph1 {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ G : HField → Stage, Measurable G ∧ (∀ g, AllCont (G g)) ∧ (∀ g, (G g).W 0 = 0) ∧
      ∀ᵐ a ∂coupled k w, G a.2 = a.1 := by
  obtain ⟨e, X, h, ⟨-, ⟨F, B, hP, hC, -⟩, hae⟩, hXh, hlaw⟩ := N37_3.coupled_spec hk hw
  have := hP
  obtain ⟨Φ, hΦm, hΦ⟩ :=
    InteractingSLE.Seal.Final.exists_measurable_lifetime_trace_eq_comp_field hk hw hC
  obtain ⟨Ψ, S, ηf, hΨm, hS, hΨ, hSg⟩ :=
    InteractingSLE.Exist.exists_fieldDetermination N37_3Stage.theorem12 N37_3Stage.theorem13
      hk hw hC
  have hpath := hC.1.2.2.2.2
  have hω : ∀ᵐ ω ∂e.law, N37_3Stage.stageOf w Ψ Φ (h ω) = X ω := by
    filter_upwards [hae, hΦ, hΨ, hpath] with ω hA hB hD hE
    exact N37_3Stage.stageOf_eq hA.1 hA.2 hE.1 hE.2.1 hE.2.2.1
      (fun t => hB.2 (X ω).η hA.2.1 t) ⟨hD.2.1, hD.2.2⟩
  have hG : Measurable (N37_3Stage.stageOf w Ψ Φ) := N37_3Stage.measurable_stageOf hΨm hΦm
  have hc : ∀ g, AllCont (N37_3Stage.stageOf w Ψ Φ g) := fun g => N37_3Stage.stageOf_cont Ψ Φ g
  have hGX : ∀ᵐ a ∂coupled k w, N37_3Stage.stageOf w Ψ Φ a.2 = a.1 := by
    rw [← hlaw]
    have hT : ∀ᵐ a ∂e.law.map fun ω => (X ω, h ω),
        a ∈ N37_3Stage.Agree (N37_3Stage.stageOf w Ψ Φ) := by
      refine (ae_map_iff hXh (N37_3Stage.measurableSet_agree hG)).2 ?_
      filter_upwards [hω] with ω hω
      rw [← hω]
      exact N37_3Stage.mem_agree_self (N37_3Stage.stageOf_cont Ψ Φ) (h ω)
    exact hT.mono fun a ha => N37_3Stage.eq_of_mem_agree (N37_3Stage.stageOf_cont Ψ Φ) ha
  refine ⟨N37_3K0.fix0 _, N37_3K0.measurable_fix0 hG, allCont_fix0 hc, N37_3K0.fix0_W0 _, ?_⟩
  filter_upwards [hGX, N37_3K0.ae_W0 hk hw] with a h1 h2
  rw [N37_3K0.fix0_eq (by rw [h1]; exact h2), h1]

/-! ### The trace clause on the experiment of IG I's coupling -/

/-- **The killed graph has the trace clause almost surely on the experiment of IG I's coupling**,
whose field has the Gaussian law of mean `u₀`. -/
theorem ae_exp_trace_kill {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {G : HField → Stage}
    (hG : Measurable G) (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1) :
    ∃ (e : Experiment) (h : e.space → HField), Measurable h ∧
      e.law.map h = gffLaw hWin (d.word.mean d.k) ∧
      ∀ᵐ ω ∂e.law, d.trace (killK d.I (G (h ω))) := by
  have hk : 0 < d.k := hd.1.1
  have hw : d.word.ordered := (N37_3.word_ready hd).1
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, -⟩, hae⟩, -, hlaw⟩ := N37_3.coupled_spec hk hw
  haveI := hP
  have hhm : Measurable h := hC.2.1
  have hPh : e.law.map h = gffLaw hWin (d.word.mean d.k) := by
    have h1 := N37_3.coupled_snd hk hw
    rw [← hlaw, Measure.map_map measurable_snd (hXm.prodMk hhm)] at h1
    exact h1
  have hAX : ∀ᵐ ω ∂e.law, G (h ω) = X ω := by
    rw [← hlaw] at hGX
    exact ae_of_ae_map (hXm.prodMk hhm).aemeasurable hGX
  have hE : Evolves d.k d.word e.law F (Stage.toDrive ∘ X) B := ⟨hP, hC.1⟩
  have hR : Runs d.k d.word e.law X := ⟨hXm, ⟨F, B, hE⟩, hae⟩
  have hL : -2 < ∑ i, min (d.word.ρL i) 0 := by
    show -2 < ∑ i : Fin 1, min ([(0, d.l)].get i).2 0
    simpa using hd.2.2.2.2.1
  have hRt : -2 < ∑ i, min (d.word.ρR i) 0 := by
    show -2 < ∑ i : Fin 1, min ([(0, d.r)].get i).2 0
    simpa using hd.2.2.2.2.2.1
  have hlife := N15_2.life_eq_top_of_neg hL hRt hR
  have htr := N2_1.ae_reciprocal_transports hE
  have hpath := hC.1.2.2.2.2
  refine ⟨e, h, hhm, hPh, ?_⟩
  filter_upwards [hAX, hae, hlife, htr, hpath] with ω hω hfg hl ht hp
  rw [hω]
  exact trace_kill d hd.2.1 hd.2.2.2.1 hfg.2 hfg.1 ht.2 hp.1 hl

end IGBlueprint.Lib.N37_3Kl
