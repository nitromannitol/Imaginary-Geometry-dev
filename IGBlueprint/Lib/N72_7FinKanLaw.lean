import IGBlueprint.Lib.N72_7FinKanIni

/-!
# Node 72.7, `AngleStep`: the strands of the two walks are almost surely equal

`core`: conditionally on the log the two words are fixed, and `sample_congr` applies. `ae_lk`: the two walks are related at every stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kan

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N72_7Fin.Fpl (sg sg_eq aem_sg mo_comp)

variable {k a : ℝ} {b : Steps} {u : BoundaryPlan} {n : ℕ} {P : Measure HField} {C C' : HField → Outward}

theorem meas_rp : Measurable rp := PathMeasurable.measurable_path'

theorem null_core [IsFiniteMeasure P] (h : MO C P) (h' : MO C' P) (i : BoundaryTurn) :
    NullMeasurableSet {ω | (C ω).state.runs k i.θ → rp (sg k i.θ (C ω)) = rp (sg k (i.θ - a) (C' ω))} P := by
  have a1 := aem_turn (k := k) h i
  have a3 := meas_rp.comp_aemeasurable (aem_sg (k := k) h i)
  have a4 := meas_rp.comp_aemeasurable (aem_sg (k := k) h' (sh a i))
  have h1 : NullMeasurableSet {ω | ((C ω).state.turn k i.θ).ready} P := by
    refine ((measurableSet_ready a1.measurable_mk).nullMeasurableSet (μ := P)).congr ?_
    filter_upwards [a1.ae_eq_mk] with ω h2
    show (_ : Prop) = _
    rw [h2]
  have h2 : NullMeasurableSet {ω | (C ω).state.done = false} P := h.done.nullMeasurableSet_preimage (measurableSet_singleton false)
  exact ((h2.inter h1).compl.union (nullMeasurableSet_eq_fun a3 a4)).congr (Eventually.of_forall fun ω => propext imp_iff_not_or.symm)

/-- **The strands of the random states.** -/
theorem core [StandardBorelSpace HField] [IsProbabilityMeasure P] (hk : flowing k) {Γ : Type} [MeasurableSpace Γ] [StandardBorelSpace Γ] {d : HField → Γ} {Φ : Γ → Skel}
    {γ : WordLog → Γ} (h : Inv P k b u C n d Φ γ) (h' : MO C' P) {W : WordLog → Word × ℝ} (hW : ∀ᵐ ω ∂P, ((C' ω).state.w, (C' ω).state.last) = W (C' ω).log)
    (hl : ∀ᵐ ω ∂P, Lk k a (C ω) (C' ω)) (i : BoundaryTurn) :
    ∀ᵐ ω ∂P, (C ω).state.runs k i.θ → rp (sg k i.θ (C ω)) = rp (sg k (i.θ - a) (C' ω)) := by
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_core h.mo h' i).compl ?_
  filter_upwards [h.fibers, CondKernelAe.ae_ae_condExpKernel (m := observed d) hl, CondKernelAe.ae_ae_condExpKernel (m := observed d) hW] with ω₀ ⟨_, a2, a3⟩ a4 a5
  set S := Φ (d ω₀) with hS
  by_cases hr : S.done = false ∧ (S.turn k i).ready
  swap
  · filter_upwards [a2] with ω b2 b3
    refine absurd ⟨b2.done.symm.trans b3.1, ?_⟩ hr
    have h1 := b3.2
    rw [b2.turn] at h1; exact h1
  obtain ⟨hd, hr⟩ := hr
  obtain ⟨ω₁, b2, b4, b5⟩ := (a2.and (a4.and a5)).exists
  have ht : ∀ {ω}, Same (C ω) (S.out ω) → (C ω).state.turn k i.θ = S.turn k i := fun h1 => h1.turn _
  have hq : Wq (S.turn k i) ((C' ω₁).state.turn k (i.θ - a)) := by
    rw [← ht b2]
    exact b4.wrd (b2.done.trans hd) i.θ
  have hfix := N47_2FinTip.sample_congr hk hr (hq.ready.1 hr) (hq.heights k)
  have hlaw : (fib P d ω₀).map (S.src k i) = (S.turn k i).field k := by
    have h1 := congrArg (Measure.map Prod.snd) (strand_law hk a3 hd hr)
    rw [N37_3.coupled_snd hk.1 hr.1, Measure.map_map measurable_snd ((a3.sst.meas_strand hd i).prodMk (a3.sst.meas_src hd i))] at h1
    exact h1
  rw [← hlaw] at hfix
  filter_upwards [ae_of_ae_map (a3.sst.meas_src hd i).aemeasurable hfix, a2, a4, a5] with ω c1 c2 c4 c5 _
  have hd1 : (C ω).state.done = false := c2.done.trans hd
  have elog : (C' ω).log = (C' ω₁).log := by rw [c4.log, b4.log, c2.log, b2.log]; rfl
  have eW : ((C' ω).state.w, (C' ω).state.last) = ((C' ω₁).state.w, (C' ω₁).state.last) := by rw [c5, b5, elog]
  have eturn : (C' ω).state.turn k (i.θ - a) = (C' ω₁).state.turn k (i.θ - a) := by
    have e1 : (C' ω).state.w = (C' ω₁).state.w := congrArg Prod.fst eW
    have e2 : (C' ω).state.last = (C' ω₁).state.last := congrArg Prod.snd eW
    rw [turn_eq, turn_eq, e1, e2]
  have efld : (C ω).state.h = S.fld ω := c2.h hd1
  unfold sg
  rw [gfld_live hd1, gfld_live (c4.done.trans hd1), eturn, ht c2, c4.src, efld]
  exact rp_same c1

/-- **The two walks are related at every stage.** -/
theorem ae_lk (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) (hu' : BoundaryPlan.valid (u.map (sh a)))
    (ha' : (b.withHeight (a * chi k)).permits k (u.map (sh a))) (n : ℕ) :
    ∀ᵐ h ∂b.law, Lk k a (Outward.atStage k b u h n) (Outward.atStage k (b.withHeight (a * chi k)) (u.map (sh a)) (shift h (a * chi k)) n) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := prob_law hk hb
  set b' := b.withHeight (a * chi k) with hb'
  have hv : b'.valid := N42_4Fin.height_valid hb _
  have hm : Measurable fun h : HField => shift h (a * chi k) := N42_4Fin.meas_shift _
  have hlaw : b.law.map (fun h => shift h (a * chi k)) = b'.law := N42_4Fin.law_height hb _
  induction n with
  | zero => exact Eventually.of_forall fun h => lk_ini hb k a h
  | succ n ih =>
    obtain ⟨Γ, _, _, d, Φ, γ, h1⟩ := inv_all hk hb hu ha n
    obtain ⟨Γ', _, _, d', Φ', γ', h2⟩ := inv_all hk hv hu' ha' n
    have := prob_law hk hv
    have hW : ∀ᵐ h ∂b.law, _ := ae_of_ae_map hm.aemeasurable (p := fun h => ((Outward.atStage k b' (u.map (sh a)) h n).state.w,
        (Outward.atStage k b' (u.map (sh a)) h n).state.last) = (fun l => ((Φ' (γ' l)).w, (Φ' (γ' l)).l)) (Outward.atStage k b' (u.map (sh a)) h n).log) (by
      rw [hlaw]
      filter_upwards [h2.same, h2.read] with ω c1 c2
      show _ = ((Φ' (γ' _)).w, (Φ' (γ' _)).l)
      rw [← c2, c1.w, c1.l]; rfl)
    have hc := fun i : {i // i ∈ u} => core (W := fun l => ((Φ' (γ' l)).w, (Φ' (γ' l)).l)) hk h1 (mo_comp hm hlaw h2.mo) hW ih i.1
    have : Countable {i // i ∈ u} := (List.finite_toSet u).to_subtype.to_countable
    have hL := ae_of_ae_map hm.aemeasurable (by rw [hlaw]; exact h2.launch hk hu' ha')
    filter_upwards [ae_all_iff.2 hc, ih, h1.launch hk hu ha, hL] with h g1 g2 g3 g4
    rw [atStage_succ, atStage_succ]
    refine lk_step g2 fun i hi hr => ?_
    have hr' := (g2.runs i.θ).2 hr
    have e1 := (g3 i hi hr).ok
    have e2 := (g4 (sh a i) (by rw [g2.idx, List.getElem?_map, hi]; rfl) hr').ok
    refine ⟨e1.reg, e1.pos, ?_⟩
    have e3 : rp (sg k i.θ _) = rp (sg k (i.θ - a) _) := g1 ⟨i, List.mem_of_getElem? hi⟩ hr
    have e4 : rp ((Outward.atStage k b' (u.map (sh a)) (shift h (a * chi k)) n).state.strand k (i.θ - a)) = _ := rp_eq e2.reg
    rw [sg_eq hr.1, sg_eq hr'.1, rp_eq e1.reg, e4] at e3
    exact (stage_eq (g2.wrd hr.1 i.θ) e1.reg e2.reg e1.pos (same_of_reg e1.reg e2.reg e1.pos e3)).symm

end IGBlueprint.Lib.N72_7Fin.Kan
