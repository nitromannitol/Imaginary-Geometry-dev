import MoT.S04L1A
import MoT.LevDriftDef
import MoT.S04B1E

/-!
# B1, part I: the law of the first-hit chart after the first hit of a low level

Let `X` be the first-hit chart, `X(-t) = -R_t`, `X(t) = √v B_t + d t`, and `T` the last visit of `R` to `m > 0`, so that `-T` is the first
hit of `-m` by `X`. Lemma 4.1 (`LastPassage`) and the gluing of an independent motion at a stopping time give: `X(-T + s)` is Brownian motion
of variance rate `v` and drift `d` from `-m` (`isPreBrownianReal_shift`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper.Williams (GoodBM dpath pastFilt)

namespace MoT.S04B1

/-- The statement of Lemma 4.1, first part (`Lev.lemma_4_1_last`, `S04L2.last_passage`), at the level `m`. -/
def LastPassage (v d m : ℝ) : Prop :=
  (∀ᵐ x ∂Lev.condPosLaw v d, {t | x t = m}.Nonempty ∧ BddAbove {t | x t = m}) ∧
    (Lev.condPosLaw v d).map (fun x : C(ℝ≥0, ℝ) =>
        ((Lev.lastVisit x m, Lev.toC fun u => x (Lev.lastVisit x m - u)), Lev.toC fun u => x (Lev.lastVisit x m + u) - m)) =
      (Lev.stoppedLaw v d m).prod (Lev.condPosLaw v d)

/-! ### Laws of paths -/

/-- The path of `condPos`. -/
def rPath (v d : ℝ) (b : Fin 3 → HalfPath) : HalfPath := ⟨condPos v d b, continuous_condPos v d b⟩

theorem measurable_rPath (v d : ℝ) : Measurable (rPath v d) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (measurable_condPos v d).comp (measurable_id.prodMk measurable_const)

theorem map_rPath (v d : ℝ) : (Measure.pi fun _ : Fin 3 => wiener).map (rPath v d) = Lev.condPosLaw v d := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => wiener) 0
  have h2 := measurePreserving_piFinTwo (fun _ : Fin 2 => wiener)
  have h3 : MeasurePreserving (fun b : Fin 3 → HalfPath => (b 0, (b 1, b 2))) (Measure.pi fun _ : Fin 3 => wiener)
      (wiener.prod (wiener.prod wiener)) := ((MeasurePreserving.id wiener).prod h2).comp h1
  have hm : Measurable fun w : HalfPath × HalfPath × HalfPath =>
      (⟨fun t => √((√v * w.1 t + d * t) ^ 2 + v * w.2.1 t ^ 2 + v * w.2.2 t ^ 2), by fun_prop⟩ : HalfPath) :=
    ContinuousMap.measurable_iff_eval.2 fun t => by
      have e1 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.1 t := (S04L1.measurable_eval t).comp measurable_fst
      have e2 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.2.1 t := (S04L1.measurable_eval t).comp measurable_snd.fst
      have e3 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.2.2 t := (S04L1.measurable_eval t).comp measurable_snd.snd
      exact ((((e1.const_mul _).add_const _).pow_const 2).add ((e2.pow_const 2).const_mul v)).add ((e3.pow_const 2).const_mul v) |>.sqrt
  rw [Lev.condPosLaw, ← S04L1.wiener_eq', ← h3.map_eq]
  have e : (fun w : HalfPath × HalfPath × HalfPath => Lev.toC fun t : ℝ≥0 => √((√v * w.1 t + d * t) ^ 2 + v * w.2.1 t ^ 2 + v * w.2.2 t ^ 2)) =
      fun w => (⟨fun t => √((√v * w.1 t + d * t) ^ 2 + v * w.2.1 t ^ 2 + v * w.2.2 t ^ 2), by fun_prop⟩ : HalfPath) := by
    funext w; ext t; rw [S04L1.toC_apply (by fun_prop)]; rfl
  rw [e, Measure.map_map hm h3.measurable]
  rfl

theorem isProbabilityMeasure_condPosLaw (v d : ℝ) : IsProbabilityMeasure (Lev.condPosLaw v d) := by
  rw [← map_rPath]; infer_instance

/-- A process with the law of a Brownian motion is a Brownian motion. -/
theorem isPreBrownianReal_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ} (hX : AEMeasurable (fun ω t => X t ω) P) (hY : IsPreBrownianReal Y Q) (hYm : ∀ t, Measurable (Y t))
    (h : P.map (fun ω t => X t ω) = Q.map fun ω t => Y t ω) : IsPreBrownianReal X P := by
  refine ⟨fun I => ⟨(Finset.measurable_restrict I).comp_aemeasurable hX, ?_⟩⟩
  have h1 := AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict (X := fun _ : ℝ≥0 => ℝ) I).aemeasurable hX
  have h2 := Measure.map_map (μ := Q) (Finset.measurable_restrict (X := fun _ : ℝ≥0 => ℝ) I) (measurable_pi_iff.2 hYm)
  rw [h, h2] at h1
  exact h1.symm.trans (hY.hasLaw I).map_eq

/-! ### The motion from `m` with drift `-d`, stopped on first hitting zero -/

variable {v d m : ℝ}

/-- `m + √v w - d t`. -/
def dn (v d m : ℝ) (w : HalfPath) : HalfPath := ⟨fun t => m + √v * w t + (-d) * t, by fun_prop⟩

/-- First zero and stopped path. -/
def stopMap (x : HalfPath) : ℝ≥0 × HalfPath := (Lev.hitZero x, ⟨fun u => x (min u (Lev.hitZero x)), by fun_prop⟩)

theorem measurable_dn (v d m : ℝ) : Measurable (dn v d m) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (((S04L1.measurable_eval t).const_mul _).const_add _).add_const _

theorem measurable_hitZero : Measurable fun x : HalfPath => Lev.hitZero x := by
  refine measurable_of_Iic fun t => ?_
  have hc : ∀ x : HalfPath, Continuous fun s => x (min s t) := fun x => by fun_prop
  have e : (fun x : HalfPath => Lev.hitZero x) ⁻¹' Iic t =
      (fun (x : HalfPath) s => x (min s t)) ⁻¹' QuantumZipper.Williams.zeroSet ∪
        ((fun (x : HalfPath) s => x s) ⁻¹' QuantumZipper.Williams.zeroSet)ᶜ := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff]
    rw [QuantumZipper.Williams.mem_zeroSet_iff (hc x), QuantumZipper.Williams.mem_zeroSet_iff x.continuous]
    constructor
    · intro h
      by_cases hx : ∃ s, x s = 0
      · refine Or.inl ⟨Lev.hitZero x, ?_⟩
        have : x (Lev.hitZero x) = 0 := (isClosed_eq x.continuous continuous_const).csInf_mem hx (OrderBot.bddBelow _)
        rw [min_eq_left h, this]
      · exact Or.inr hx
    · rintro (⟨s, hs⟩ | h)
      · exact (csInf_le (OrderBot.bddBelow _) (show min s t ∈ {s | x s = 0} from hs)).trans (min_le_right _ _)
      · have : {s | x s = 0} = ∅ := eq_empty_of_forall_notMem fun s hs => h ⟨s, hs⟩
        rw [Lev.hitZero, this]; simp
  rw [e]
  exact ((measurable_pi_iff.2 fun s => S04L1.measurable_eval _) QuantumZipper.Williams.measurableSet_zeroSet).union
    ((measurable_pi_iff.2 fun s => S04L1.measurable_eval _) QuantumZipper.Williams.measurableSet_zeroSet).compl

theorem measurable_stopMap : Measurable stopMap :=
  measurable_hitZero.prodMk (ContinuousMap.measurable_iff_eval.2 fun _ =>
    measurable_eval_path.comp (measurable_id.prodMk (measurable_const.min measurable_hitZero)))

theorem stoppedLaw_eq (v d m : ℝ) : Lev.stoppedLaw v d m = wiener.map fun w => stopMap (dn v d m w) := by
  have e1 : (fun w : C(ℝ≥0, ℝ) => Lev.toC fun t => m + √v * w t + (-d) * t) = dn v d m := by
    funext w; ext t; rw [S04L1.toC_apply (by fun_prop)]; rfl
  have e2 : (fun x : C(ℝ≥0, ℝ) => (Lev.hitZero x, Lev.toC fun u => x (min u (Lev.hitZero x)))) = stopMap := by
    funext x; refine Prod.ext rfl ?_; ext t; rw [S04L1.toC_apply (by fun_prop)]; rfl
  rw [Lev.stoppedLaw, Lev.driftLaw, e1, e2, ← S04L1.wiener_eq', Measure.map_map measurable_stopMap (measurable_dn v d m)]
  rfl

/-! ### The path after the first hit of `-m` -/

/-- Backward part `r` up to the time `t`, then `√v w + d·`. -/
def glueUp (v d : ℝ) (q : (ℝ≥0 × HalfPath) × HalfPath) (s : ℝ≥0) : ℝ :=
  if s ≤ q.1.1 then -q.1.2 s else √v * q.2 (s - q.1.1) + d * ((s - q.1.1 : ℝ≥0) : ℝ)

theorem measurable_glueUp (v d : ℝ) : Measurable (glueUp v d) := by
  refine measurable_pi_iff.2 fun s => ?_
  have h1 : Measurable fun q : (ℝ≥0 × HalfPath) × HalfPath => s - q.1.1 := measurable_const.sub measurable_fst.fst
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst.fst) ((S04L1.measurable_eval s).comp measurable_fst.snd).neg
    (((measurable_eval_path.comp (measurable_snd.prodMk h1)).const_mul _).add ((measurable_coe_nnreal_real.comp h1).const_mul _))

/-- Last visit to `m` and the path read backwards from it. -/
def backMap (m : ℝ) (x : HalfPath) : ℝ≥0 × HalfPath := (Lev.lastVisit x m, ⟨fun u => x (Lev.lastVisit x m - u), by fun_prop⟩)

theorem backMap_eq (m : ℝ) : backMap m = fun x : C(ℝ≥0, ℝ) => (Lev.lastVisit x m, Lev.toC fun u => x (Lev.lastVisit x m - u)) := by
  funext x; refine Prod.ext rfl ?_; ext t; rw [S04L1.toC_apply (by fun_prop)]; rfl

/-- A random continuous path with almost everywhere measurable values is almost everywhere measurable. -/
theorem aemeasurable_path {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (F : Ω → HalfPath) (hF : ∀ t, AEMeasurable (fun ω => F ω t) P) :
    AEMeasurable F P := by
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hae : ∀ᵐ ω ∂P, ∀ n, F ω (q n) = (hF (q n)).mk _ ω := ae_all_iff.2 fun n => (hF (q n)).ae_eq_mk
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hG : ∀ ω ∈ Nᶜ, ∀ n, F ω (q n) = (hF (q n)).mk _ ω := fun ω hω => by
    by_contra hc; exact hω (hN hc)
  refine ⟨Nᶜ.indicator F, ContinuousMap.measurable_iff_eval.2 fun t => ?_, ?_⟩
  · obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 ((TopologicalSpace.denseRange_denseSeq ℝ≥0) t)
    choose n hn using hu
    refine measurable_of_tendsto_metrizable (f := fun j ω => Nᶜ.indicator ((hF (q (n j))).mk _) ω)
      (fun j => (hF _).measurable_mk.indicator hNm.compl) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases h : ω ∈ Nᶜ
    · simp only [indicator_of_mem h]
      refine (((F ω).continuous.tendsto t).comp hut).congr fun j => ?_
      rw [← hG ω h (n j)]
      simp only [Function.comp, q, hn j]
    · simp only [indicator_of_notMem h]
      exact tendsto_const_nhds
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω h
    rw [indicator_of_mem h]

theorem aemeasurable_backMap (h : LastPassage v d m) : AEMeasurable (backMap m) (Lev.condPosLaw v d) := by
  have hT : AEMeasurable (fun x : HalfPath => Lev.lastVisit x m) (Lev.condPosLaw v d) := by
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h.1)
    refine ⟨Nᶜ.indicator fun x : HalfPath => Lev.lastVisit x m, measurable_of_Ioi fun t => ?_, ?_⟩
    · have hsh : Measurable fun (x : HalfPath) (s : ℝ≥0) => x (t + s) := measurable_pi_iff.2 fun s => S04L1.measurable_eval _
      have e : (Nᶜ.indicator fun x : HalfPath => Lev.lastVisit x m) ⁻¹' Ioi t =
          Nᶜ ∩ (fun (x : HalfPath) (s : ℝ≥0) => x (t + s)) ⁻¹' QuantumZipper.Williams.hitPosSet m := by
        ext x
        simp only [mem_preimage, mem_Ioi, mem_inter_iff]
        by_cases hx : x ∈ Nᶜ
        · have hB : BddAbove {t | x t = m} := by
            by_contra hc; exact hx (hN fun h => hc h.2)
          rw [indicator_of_mem hx, QuantumZipper.Williams.mem_hitPosSet_iff (by fun_prop)]
          refine (QuantumZipper.Williams.lt_lastPass_iff hB t).trans ⟨fun ⟨s, h1, h2⟩ => ⟨hx, s - t, tsub_pos_of_lt h1, ?_⟩,
            fun ⟨_, s, h1, h2⟩ => ⟨t + s, lt_add_of_pos_right t h1, h2⟩⟩
          rwa [add_tsub_cancel_of_le h1.le]
        · simp [hx]
      rw [e]
      exact hNm.compl.inter (hsh (QuantumZipper.Williams.measurableSet_hitPosSet m))
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
      rw [indicator_of_mem hx]
  exact hT.prodMk (aemeasurable_path _ fun u => measurable_eval_path.comp_aemeasurable (aemeasurable_id.prodMk ((measurable_id.sub_const u).comp_aemeasurable hT)))

theorem map_backMap (h : LastPassage v d m) :
    AEMeasurable (backMap m) (Lev.condPosLaw v d) ∧ (Lev.condPosLaw v d).map (backMap m) = wiener.map fun w => stopMap (dn v d m w) := by
  have hp1 := isProbabilityMeasure_condPosLaw v d
  have hb := aemeasurable_backMap h
  have hK : AEMeasurable (fun x : C(ℝ≥0, ℝ) =>
      ((Lev.lastVisit x m, Lev.toC fun u => x (Lev.lastVisit x m - u)), Lev.toC fun u => x (Lev.lastVisit x m + u) - m)) (Lev.condPosLaw v d) := by
    have hT := measurable_fst.comp_aemeasurable hb
    refine AEMeasurable.prodMk ?_ ?_
    · rwa [← backMap_eq]
    · refine aemeasurable_path _ fun u => ?_
      have : ∀ x : C(ℝ≥0, ℝ), (Lev.toC fun u => x (Lev.lastVisit x m + u) - m) u = x (Lev.lastVisit x m + u) - m := fun x =>
        S04L1.toC_apply (by fun_prop) u
      simp only [this]
      exact (measurable_eval_path.comp_aemeasurable (aemeasurable_id.prodMk (hT.add_const u))).sub_const _
  refine ⟨hb, ?_⟩
  have h2 := AEMeasurable.map_map_of_aemeasurable (g := Prod.fst) measurable_fst.aemeasurable hK
  rw [h.2, Measure.map_fst_prod, measure_univ, one_smul, stoppedLaw_eq] at h2
  rw [backMap_eq]
  exact h2.symm

/-- The motion with drift `-d` hits zero almost surely. -/
theorem ae_exists_zero (h : LastPassage v d m) : ∀ᵐ w ∂wiener, ∃ t, dn v d m w t = 0 := by
  obtain ⟨h1, h2⟩ := map_backMap h
  have hS : MeasurableSet {q : ℝ≥0 × HalfPath | q.2 q.1 = 0} :=
    (measurable_eval_path.comp (measurable_snd.prodMk measurable_fst)) (measurableSet_singleton 0)
  have h3 : ∀ᵐ x ∂Lev.condPosLaw v d, x 0 = 0 := by
    rw [← map_rPath]
    refine (ae_map_iff (measurable_rPath v d).aemeasurable (S04L1.measurable_eval 0 (measurableSet_singleton 0))).2 ?_
    have h0 : ∀ i : Fin 3, ∀ᵐ b ∂Measure.pi fun _ : Fin 3 => wiener, b i 0 = 0 := fun i =>
      (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae isPreBrownianReal_coord.eval_zero_ae_eq_zero
    filter_upwards [h0 0, h0 1, h0 2] with b b0 b1 b2
    simp [rPath, condPos, b0, b1, b2]
  have h4 : ∀ᵐ q ∂(Lev.condPosLaw v d).map (backMap m), q.2 q.1 = 0 := by
    refine (ae_map_iff h1 hS).2 ?_
    filter_upwards [h3] with x hx
    simp [backMap, hx]
  rw [h2] at h4
  filter_upwards [ae_of_ae_map (measurable_stopMap.comp (measurable_dn v d m)).aemeasurable h4] with w hw
  exact ⟨Lev.hitZero (dn v d m w), by simpa [stopMap] using hw⟩

end MoT.S04B1
