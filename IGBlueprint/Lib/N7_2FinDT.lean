import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 7.2: the density theorem on curves

`density_law`: for two words with the same positions, if on an event `C` of curves the densities on
the observation fields converge to a function `l` of the curve, then on `C` the chordal law of the
second word has the density `l` with respect to the chordal law of the first (legal) word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.StageLaw
open IGBlueprint.Lib.N61_1 (pathOf mkStage measurable_mkStage measurable_pathOf)
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint

instance (ι : Type) [Fintype ι] : StandardBorelSpace (PS ι) := by
  have : PolishSpace C(ℝ≥0, ℝ × (ι → ℝ)) := inferInstance
  exact LQGMetric.standardBorelSpace_of_measurableEquiv
    (MeasurableEquiv.continuousMapToFun ℝ≥0 (ℝ × (ι → ℝ))).symm

variable {nL nR : ℕ}

/-- The drive of a path of states, with infinite lifetime. -/
def drvOf (f : PS (Fin nL ⊕ Fin nR)) : Drive where
  W := f.W
  V s i t := match s with
    | .left => if h : i < nL then f.V (.inl ⟨i, h⟩) t else 0
    | .right => if h : i < nR then f.V (.inr ⟨i, h⟩) t else 0
  life := ⊤

theorem continuous_drvOf (f : PS (Fin nL ⊕ Fin nR)) :
    Continuous (drvOf f).W ∧ ∀ s i, Continuous ((drvOf f).V s i) := by
  have hV : ∀ i, Continuous fun t => f.V i t := fun i =>
    (continuous_apply i).comp (continuous_snd.comp f.2)
  refine ⟨continuous_fst.comp f.2, fun s i => ?_⟩
  cases s
  · by_cases h : i < nL
    · simp only [drvOf, h, dite_true]; exact hV _
    · simp only [drvOf, h, dite_false]; exact continuous_const
  · by_cases h : i < nR
    · simp only [drvOf, h, dite_true]; exact hV _
    · simp only [drvOf, h, dite_false]; exact continuous_const

theorem measurable_drvOf : Measurable (drvOf (nL := nL) (nR := nR)) := by
  refine measurable_of_comap ?_
  have hev : ∀ t : ℝ≥0, Measurable fun f : PS (Fin nL ⊕ Fin nR) => f.1 t := fun t =>
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hV : ∀ i (t : ℝ≥0), Measurable fun f : PS (Fin nL ⊕ Fin nR) => f.V i t := fun i t =>
    (measurable_pi_apply i).comp (measurable_snd.comp (hev t))
  have e : (fun d : Drive => (d.W, d.V, d.life,
      decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) ∘ drvOf (nL := nL) (nR := nR) =
      fun f => ((drvOf f).W, (drvOf f).V, (⊤ : ℝ≥0∞), true) := by
    funext f
    simp only [Function.comp, continuous_drvOf f, implies_true, and_self, decide_true]
    rfl
  rw [e]
  refine (Measurable.of_eval fun t => measurable_fst.comp (hev t)).prodMk (Measurable.prodMk
    (Measurable.of_eval fun s => Measurable.of_eval fun i => Measurable.of_eval fun t => ?_)
    measurable_const)
  cases s
  · by_cases h : i < nL
    · simp only [drvOf, h, dite_true]; exact hV _ t
    · simp only [drvOf, h, dite_false]; exact measurable_const
  · by_cases h : i < nR
    · simp only [drvOf, h, dite_true]; exact hV _ t
    · simp only [drvOf, h, dite_false]; exact measurable_const

/-- The curve of a path of states. -/
def crv (f : PS (Fin nL ⊕ Fin nR)) : Curve := pathOf (drvOf f)

theorem measurable_crv : Measurable (crv (nL := nL) (nR := nR)) :=
  measurable_pathOf.comp measurable_drvOf

theorem toPS_drvOf (f : PS (Fin nL ⊕ Fin nR)) : toPS nL nR (drvOf f) = f := by
  refine Subtype.ext (funext fun t => ?_)
  rw [toPS_eq (continuous_drvOf f)]
  refine Prod.ext rfl (funext fun i => ?_)
  rcases i with i | i <;> simp [stm, drvOf, PS.V]

/-- The drive of a frozen stage with infinite lifetime is read off its path of states. -/
theorem drvOf_toPS {a : Drive} {u : Word} (hf : a.frozen u) (hl : a.life = ⊤) :
    drvOf (toPS u.left.length u.right.length a) = a := by
  have hs := toPS_eq (nL := u.left.length) (nR := u.right.length) ⟨hf.1, hf.2.1⟩
  have h1 : (toPS u.left.length u.right.length a).W = a.W := funext fun t => by
    simp only [PS.W, hs]; rfl
  have h2 : ∀ i t, (toPS u.left.length u.right.length a).V i t =
      Sum.elim (fun i : Fin u.left.length => a.V .left i t)
        (fun i : Fin u.right.length => a.V .right i t) i := fun i t => by
    simp only [PS.V, hs]; rfl
  have h3 : (drvOf (toPS u.left.length u.right.length a)).V = a.V := by
    funext s i t
    cases s
    · by_cases h : i < u.left.length
      · simp only [drvOf, h, dite_true, h2, Sum.elim_inl]
      · simp only [drvOf, h, dite_false]
        rw [hf.2.2.1 .left i (not_lt.1 h)]
    · by_cases h : i < u.right.length
      · simp only [drvOf, h, dite_true, h2, Sum.elim_inr]
      · simp only [drvOf, h, dite_false]
        rw [hf.2.2.1 .right i (not_lt.1 h)]
  calc drvOf (toPS u.left.length u.right.length a) = ⟨a.W, a.V, ⊤⟩ := by rw [← h1, ← h3]; rfl
    _ = a := by rw [← hl]

theorem crv_toPS {a : Stage} (hg : a.generated) (hc : Continuous a.W ∧ ∀ s i, Continuous (a.V s i))
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) : crv (toPS nL nR a.toDrive) = a.path := by
  rw [← N61_1.pathOf_killed ⟨[], []⟩ hg hc.1 h0]
  refine StageMarkov.pathOf_congr (funext fun t => ?_) ?_
  · simp only [drvOf, PS.W, toPS_eq hc, stm, Drive.killed, hl, ENNReal.coe_lt_top, ite_true]
  · simp only [drvOf, Drive.killed, hl]

/-- The stage of a path of states. -/
def stgOf (f : PS (Fin nL ⊕ Fin nR)) : Stage := mkStage (drvOf f)

theorem measurable_stgOf : Measurable (stgOf (nL := nL) (nR := nR)) :=
  measurable_mkStage.comp measurable_drvOf

theorem stgOf_toPS {a : Stage} {u : Word} (hf : a.toDrive.frozen u) (hg : a.generated)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) :
    stgOf (toPS u.left.length u.right.length a.toDrive) = a := by
  unfold stgOf mkStage
  rw [drvOf_toPS hf hl]
  have h := N61_1.ctrace_killed (a := a) ⟨[], []⟩ hg hf.1 h0
  have h' : ctrace (a.toDrive.killed ⟨[], []⟩) = ctrace a.toDrive := by
    unfold ctrace
    have e1 : (a.toDrive.killed ⟨[], []⟩).W = a.W := funext fun t => by
      simp only [Drive.killed, hl, ENNReal.coe_lt_top, ite_true]
    have e2 : (a.toDrive.killed ⟨[], []⟩).life = a.life := rfl
    rw [e1, e2]
  rw [← h', h]

section Law

variable {k : ℝ} {u u' : Word}

/-- **The density theorem.** -/
theorem density_law (hko : ordinary k) (hu : u.legal) (hur : u'.ready) (hs : Same u u')
    (h0 : (0, pos u) ∈ Reg (wts u) hs.wts') {C : Set Curve} (hC : MeasurableSet C) {l : Curve → ℝ}
    (h1 : ∀ᵐ a ∂stageLaw k u, a.path ∈ C → (∀ t, stm _ _ a.toDrive t ∈ Reg (wts u) hs.wts') ∧
      Tendsto (fun n => dn k hs n (toPS _ _ a.toDrive)) atTop (𝓝 (l a.path)))
    (h2 : ∀ᵐ a ∂stageLaw k u', a.path ∈ C → a.life = ⊤ ∧
      (∀ t, stm _ _ a.toDrive t ∈ Reg (wts u) hs.wts') ∧
      Tendsto (fun n => dn k hs n (toPS _ _ a.toDrive)) atTop (𝓝 (l a.path))) :
    AEMeasurable (C.indicator l) (chordal k u) ∧ ∀ A, MeasurableSet A →
      chordal k u' (A ∩ C) = ∫⁻ c in A ∩ C, ENNReal.ofReal (l c) ∂chordal k u := by
  have hk := hko.1
  have hu0 := hu.1
  have hu' := hur.1
  have hP := isProbabilityMeasure_stageLaw hk hu0
  have hP' := isProbabilityMeasure_stageLaw hk hu'
  have hae := ae_facts hko (N5_2.ready_of_legal hu)
  have hae' := ae_facts hko hur
  have h3 := life_of_reg hk hu hu' hs h0
  have hlife := N6_3.ae_life_legal hk hu
  set μ := stLaw k u.left.length u.right.length u with hμ
  set μ' := stLaw k u.left.length u.right.length u' with hμ'
  have hm : Measurable fun a : Stage => toPS u.left.length u.right.length a.toDrive :=
    (measurable_toPS _ _).comp measurable_toDrive
  have hμp : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hμp' : IsProbabilityMeasure μ' := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hd : ∀ n, Measurable (dn k hs n) := fun n =>
    (measurable_dn hs n).mono ((PS.filt _).le n) le_rfl
  set L : PS (Fin u.left.length ⊕ Fin u.right.length) → ℝ :=
    fun f => liminf (fun n => dn k hs n f) atTop with hL
  have hLm : Measurable L := Measurable.liminf hd
  set R : Set (PS (Fin u.left.length ⊕ Fin u.right.length)) :=
    (⋂ n, PS.inR (wts u) hs.wts' n) ∩ {f | ∃ x, Tendsto (fun n => dn k hs n f) atTop (𝓝 x)} with hR
  have hRm : MeasurableSet R := (MeasurableSet.iInter fun n =>
    (PS.filt _).le n _ (PS.measurableSet_inR _ _ n)).inter (measurableSet_exists_tendsto hd)
  set G := crv ⁻¹' C ∩ R with hG
  have hGm : MeasurableSet G := (measurable_crv hC).inter hRm
  have hd0 : ∀ n f, 0 ≤ dn k hs n f := fun n f => (Real.exp_pos _).le
  have hLt : ∀ f ∈ R, Tendsto (fun n => dn k hs n f) atTop (𝓝 (L f)) := fun f hf => by
    obtain ⟨x, hx⟩ := hf.2
    show Tendsto _ _ (𝓝 (liminf (fun n => dn k hs n f) atTop))
    rwa [hx.liminf_eq]
  -- the density on the path space
  have hlevy : ∀ A, MeasurableSet A → μ' (A ∩ G) = ∫⁻ f in A ∩ G, ENNReal.ofReal (L f) ∂μ :=
    fun A hA => levy_density PS.iSup_filt (fun n => PS.measurableSet_inR (wts u) hs.wts' n)
      (fun n => (measurable_dn hs n).indicator (PS.measurableSet_inR _ _ n)) hd0
      (fun n A hA => star hk hu hu' hs h0 n hA) hGm (fun f hf n => mem_iInter.1 hf.2.1 n)
      (fun f hf => ge_of_tendsto' (hLt f hf.2) fun n => hd0 n f) (fun f hf => hLt f hf.2) hA
  -- the first law
  have hstg : μ.map stgOf = stageLaw k u := by
    rw [hμ, stLaw, Measure.map_map measurable_stgOf hm]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hae, hlife] with a ⟨hf, hg, _, hp, _⟩ hl
    exact stgOf_toPS hf hg hp hl
  have hcrv : ∀ᵐ f ∂μ, (stgOf f).path = crv f ∧
      (C.indicator l (crv f) = G.indicator L f) := by
    have h := (hae.and (hlife.and h1))
    rw [← hstg] at h
    filter_upwards [ae_of_ae_map measurable_stgOf.aemeasurable h] with f ⟨⟨hf, hg, _, hp, _⟩, hl, h1⟩
    have e : toPS u.left.length u.right.length (stgOf f).toDrive = f := toPS_drvOf f
    have hc := crv_toPS (nL := u.left.length) (nR := u.right.length) hg ⟨hf.1, hf.2.1⟩ hp hl
    rw [e] at hc
    refine ⟨hc.symm, ?_⟩
    rw [e, ← hc] at h1
    by_cases hC' : crv f ∈ C
    · obtain ⟨h1a, h1b⟩ := h1 hC'
      have hfR : f ∈ R := ⟨by
        have := (reg_iff ⟨hf.1, hf.2.1⟩).1 h1a
        rwa [e] at this, _, h1b⟩
      rw [indicator_of_mem hC', indicator_of_mem (show f ∈ G from ⟨hC', hfR⟩)]
      exact tendsto_nhds_unique h1b (hLt f hfR)
    · rw [indicator_of_notMem hC', indicator_of_notMem fun h => hC' h.1]
  have hch : chordal k u = μ.map crv := by
    show (stageLaw k u).map Stage.path = _
    rw [← hstg, AEMeasurable.map_map_of_aemeasurable (by
      rw [hstg]; exact PathMeasurable.aemeasurable_path hk hu0) measurable_stgOf.aemeasurable]
    exact Measure.map_congr (hcrv.mono fun f h => h.1)
  have hψ : AEMeasurable (C.indicator l) (chordal k u) := by
    rw [hch]
    exact AeFactor.aemeasurable_of_factor measurable_crv (hLm.indicator hGm)
      (hcrv.mono fun f h => h.2.symm)
  refine ⟨hψ, fun A hA => ?_⟩
  -- the left side
  have hleft : chordal k u' (A ∩ C) = μ' (crv ⁻¹' A ∩ G) := by
    show (stageLaw k u').map Stage.path (A ∩ C) = (stageLaw k u').map _ (crv ⁻¹' A ∩ G)
    rw [Measure.map_apply_of_aemeasurable (PathMeasurable.aemeasurable_path hk hu') (hA.inter hC),
      Measure.map_apply hm ((measurable_crv hA).inter hGm)]
    refine measure_congr ?_
    filter_upwards [hae', h2, h3] with a ⟨hf, hg, _, hp, _⟩ h2 h3
    have hc : Continuous a.W ∧ ∀ s i, Continuous (a.V s i) := ⟨hf.1, hf.2.1⟩
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hl, hr, ht⟩ := h2 h.2
      have e := crv_toPS (nL := u.left.length) (nR := u.right.length) hg hc hp hl
      exact ⟨by rw [mem_preimage, e]; exact h.1, by rw [mem_preimage, e]; exact h.2,
        (reg_iff hc).1 hr, _, ht⟩
    · have hl := h3 h.2.2.1
      have e := crv_toPS (nL := u.left.length) (nR := u.right.length) hg hc hp hl
      have h1 : crv (toPS u.left.length u.right.length a.toDrive) ∈ A := h.1
      have h2 : crv (toPS u.left.length u.right.length a.toDrive) ∈ C := h.2.1
      rw [e] at h1 h2
      exact ⟨h1, h2⟩
  have hind : ∀ A, MeasurableSet A → ∫⁻ c in A ∩ C, ENNReal.ofReal (l c) ∂chordal k u =
      ∫⁻ c in A, ENNReal.ofReal (C.indicator l c) ∂chordal k u := fun A hA => by
    rw [inter_comm, ← setLIntegral_indicator hC]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ C <;> simp [hc]
  rw [hleft, hlevy _ (measurable_crv hA), hind A hA, hch,
    ← lintegral_indicator hA, lintegral_map' ((by
      rw [← hch]; exact hψ.ennreal_ofReal.indicator hA)) measurable_crv.aemeasurable,
    ← lintegral_indicator ((measurable_crv hA).inter hGm)]
  refine lintegral_congr_ae ?_
  filter_upwards [hcrv] with f hf
  by_cases hfA : crv f ∈ A
  · rw [indicator_of_mem hfA, hf.2]
    by_cases hfG : f ∈ G
    · rw [indicator_of_mem hfG, indicator_of_mem (show f ∈ crv ⁻¹' A ∩ G from ⟨hfA, hfG⟩)]
    · rw [indicator_of_notMem hfG, indicator_of_notMem fun h => hfG h.2, ENNReal.ofReal_zero]
  · rw [indicator_of_notMem hfA, indicator_of_notMem fun h => hfA h.1]

end Law

end IGBlueprint.Lib.N7_2Fin
