import IGBlueprint.Lib.N4_6RestartGen
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6Transfer
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N8_2ArcCut

/-!
The stage sampled from the restarted field after a stopping time is the restarted stage,
for node 8.2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N4_6
open IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N15_1M IGBlueprint.Lib.N4_6RestartGen
open IGBlueprint.Lib.N4_6RestartActual
open InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec2.Assembly3 InteractingSLE.Supp12.DS3Reach InteractingSLE.Exist.Param12
open Sec5.Markov Sec7 LocalExt

/-- A stage with positive lifetime depends on the word only through its lengths. -/
theorem stageOfC_word_congr {Ω : Type} {w u : Word} (hl : u.left.length = w.left.length)
    (hr : u.right.length = w.right.length) {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} {ω : Ω} (hζ : ζ ω ≠ 0) :
    stageOfC w W VL VR ζ ω =
      stageOfC u W (fun i => VL (Fin.cast hl i)) (fun j => VR (Fin.cast hr j)) ζ ω := by
  have hf (x y : ℝ) (f : ℝ≥0 → ℝ) : StageLaw.frzPath x (ζ ω) f = StageLaw.frzPath y (ζ ω) f := by
    have : StageLaw.frzVal x (ζ ω) f = StageLaw.frzVal y (ζ ω) f := by
      funext t
      simp only [StageLaw.frzVal, if_neg hζ]
    unfold StageLaw.frzPath
    rw [this]
  have hD : StageLaw.driveOf w W VL VR ζ ω =
      StageLaw.driveOf u W (fun i => VL (Fin.cast hl i)) (fun j => VR (Fin.cast hr j)) ζ ω := by
    have hV : StageLaw.mkV w (ζ ω) (fun i t => VL i t ω) (fun j t => VR j t ω) =
        StageLaw.mkV u (ζ ω) (fun i t => VL (Fin.cast hl i) t ω)
          (fun j t => VR (Fin.cast hr j) t ω) := by
      funext side i
      cases side
      · by_cases hi : i < w.left.length
        · have hi' : i < u.left.length := by omega
          simp only [StageLaw.mkV, dif_pos hi, dif_pos hi']
          exact hf _ _ _
        · have hi' : ¬ i < u.left.length := by omega
          simp only [StageLaw.mkV, dif_neg hi, dif_neg hi']
      · by_cases hi : i < w.right.length
        · have hi' : i < u.right.length := by omega
          simp only [StageLaw.mkV, dif_pos hi, dif_pos hi']
          exact hf _ _ _
        · have hi' : ¬ i < u.right.length := by omega
          simp only [StageLaw.mkV, dif_neg hi, dif_neg hi']
    unfold StageLaw.driveOf StageLaw.mkDrive
    rw [hV]
  unfold stageOfC
  rw [hD]

section Coupled
variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {h : Ω → HField}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
  {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- At an alive stopping time, the stage sampled from the restarted field with the restarted
word is the restarted stage of the same realization. -/
theorem ae_sample_restart (hk : ordinary κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0))
    (K : Ω → DrivingHist w.left.length w.right.length) (hKm : Measurable[hT.measurableSpace] K)
    (hK : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω)
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [T1Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (C : Ω → X) (hCm : Measurable[hT.measurableSpace] C) (g : X → Word)
    (hg : Measurable g)
    (hgv : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      g (C ω) = (stageOfC w W VL VR ζ ω).reword w (T ω)) :
    ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      sampleStage (κ, g (C ω), restartField κ (h ω, K ω)) = pvStage w W VL VR ζ T ω := by
  have hk0 : 0 < κ := hk.1
  set v : Ω → Word := fun ω => wordOf (rwData w (drivingState W VL VR (T ω) ω)) with hv
  have hvL : ∀ ω, (v ω).left.length = w.left.length := fun _ => List.length_ofFn
  have hvR : ∀ ω, (v ω).right.length = w.right.length := fun _ => List.length_ofFn
  have hxL : ∀ ω i, (v ω).xL i = VL (Fin.cast (hvL ω) i) (T ω) ω - W (T ω) ω := fun ω i =>
    congrArg Prod.fst (List.get_ofFn _ i)
  have hxR : ∀ ω j, (v ω).xR j = VR (Fin.cast (hvR ω) j) (T ω) ω - W (T ω) ω := fun ω j =>
    congrArg Prod.fst (List.get_ofFn _ j)
  have hρL : ∀ ω i, (v ω).ρL i = w.ρL (Fin.cast (hvL ω) i) := fun ω i => by
    show ((v ω).left.get i).2 = (w.left.get (Fin.cast (hvL ω) i)).2
    rw [show (v ω).left.get i = _ from List.get_ofFn _ i]
    rfl
  have hρR : ∀ ω j, (v ω).ρR j = w.ρR (Fin.cast (hvR ω) j) := fun ω j => by
    show ((v ω).right.get j).2 = (w.right.get (Fin.cast (hvR ω) j)).2
    rw [show (v ω).right.get j = _ from List.get_ofFn _ j]
    rfl
  have hready : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      (v ω).ready ∧ (stageOfC w W VL VR ζ ω).reword w (T ω) = v ω := by
    filter_upwards [ae_good_stageOfC hk0 hC] with ω hgd ht
    have e : (stageOfC w W VL VR ζ ω).reword w (T ω) = v ω := reword_eq_of_good hgd ht
    exact ⟨e ▸ ready_reword_of_path hgd.2.1 ht, e⟩
  have hpath := hC.1.2.2.2.2
  have hfm : Measurable fun ω => restartField κ (h ω,K ω) :=
    (measurable_restartField κ).comp (hC.2.1.prodMk (hKm.mono hT.measurableSpace_le le_rfl))
  let F := {ω : Ω | (T ω : ℝ≥0∞) < ζ ω}
  have hF : MeasurableSet[hT.measurableSpace] F := measurableSet_lt_life hX hT
  let x : Ω → Stage := fun ω => sampleStage (κ, g (C ω), restartField κ (h ω, K ω))
  let y : Ω → Stage := pvStage w W VL VR ζ T
  have hx : Measurable x :=
    N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk
      ((hg.comp (hCm.mono hT.measurableSpace_le le_rfl)).prodMk hfm))
  have hy : Measurable y := measurable_pvStage hX T hT
  let E := Fᶜ ∪ {ω | x ω ∈ ContStage ∧ y ω ∈ ContStage ∧ stageObs (x ω) = stageObs (y ω)}
  have hEm : MeasurableSet E := by
    refine (hT.measurableSpace_le _ hF).compl.union ?_
    refine (measurableSet_contStage.preimage hx).inter
      ((measurableSet_contStage.preimage hy).inter ?_)
    have hX' := measurable_stageObs.comp hx
    have hY' := measurable_stageObs.comp hy
    have e : {ω | stageObs (x ω) = stageObs (y ω)} =
        {ω | (stageObs (x ω)).1 = (stageObs (y ω)).1} ∩
        {ω | (stageObs (x ω)).2.1 = (stageObs (y ω)).2.1} ∩
        {ω | (stageObs (x ω)).2.2.1 = (stageObs (y ω)).2.2.1} ∩
        {ω | (stageObs (x ω)).2.2.2.1 = (stageObs (y ω)).2.2.2.1} ∩
        {ω | (stageObs (x ω)).2.2.2.2 = (stageObs (y ω)).2.2.2.2} := by
      ext ω
      simp only [mem_setOf_eq, mem_inter_iff, Prod.ext_iff]
      tauto
    have h1 : MeasurableSet {ω | (stageObs (x ω)).1 = (stageObs (y ω)).1} := by
      have : {ω | (stageObs (x ω)).1 = (stageObs (y ω)).1} =
          ⋂ q, {ω | (stageObs (x ω)).1 q = (stageObs (y ω)).1 q} := by
        ext ω; simp [funext_iff]
      rw [this]
      exact MeasurableSet.iInter fun q => measurableSet_eq_fun
        ((measurable_pi_apply q).comp hX'.fst) ((measurable_pi_apply q).comp hY'.fst)
    have h2 : MeasurableSet {ω | (stageObs (x ω)).2.1 = (stageObs (y ω)).2.1} := by
      have : {ω | (stageObs (x ω)).2.1 = (stageObs (y ω)).2.1} =
          ⋂ i, ⋂ q, {ω | (stageObs (x ω)).2.1 i q = (stageObs (y ω)).2.1 i q} := by
        ext ω; simp [funext_iff]
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => measurableSet_eq_fun
        ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp hX'.snd.fst))
        ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp hY'.snd.fst))
    have h3 : MeasurableSet {ω | (stageObs (x ω)).2.2.1 = (stageObs (y ω)).2.2.1} := by
      have : {ω | (stageObs (x ω)).2.2.1 = (stageObs (y ω)).2.2.1} =
          ⋂ i, ⋂ q, {ω | (stageObs (x ω)).2.2.1 i q = (stageObs (y ω)).2.2.1 i q} := by
        ext ω; simp [funext_iff]
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => measurableSet_eq_fun
        ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp hX'.snd.snd.fst))
        ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp hY'.snd.snd.fst))
    have h4 : MeasurableSet {ω | (stageObs (x ω)).2.2.2.1 = (stageObs (y ω)).2.2.2.1} :=
      measurableSet_eq_fun hX'.snd.snd.snd.fst hY'.snd.snd.snd.fst
    have h5 : MeasurableSet {ω | (stageObs (x ω)).2.2.2.2 = (stageObs (y ω)).2.2.2.2} := by
      have : {ω | (stageObs (x ω)).2.2.2.2 = (stageObs (y ω)).2.2.2.2} =
          ⋂ q, {ω | (stageObs (x ω)).2.2.2.2 q = (stageObs (y ω)).2.2.2.2 q} := by
        ext ω; simp [funext_iff]
      rw [this]
      exact MeasurableSet.iInter fun q => measurableSet_eq_fun
        ((measurable_pi_apply q).comp hX'.snd.snd.snd.snd)
        ((measurable_pi_apply q).comp hY'.snd.snd.snd.snd)
    have h6 : MeasurableSet {ω | stageObs (x ω) = stageObs (y ω)} := by
      rw [e]
      exact (((h1.inter h2).inter h3).inter h4).inter h5
    exact h6
  have hker : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P hT.measurableSpace ω₀, ω ∈ E := by
    filter_upwards [ae_isCoupledLaw_restart hk0 hC hX T hT K hKm hK v hvL hvR hxL hxR hρL hρR,
      hready, hgv,
      Sec7.Aux122Disint.ae_ae_condExpKernel (P := P) hT.measurableSpace_le hpath,
      Sec7.Aux122Disint.ae_ae_condExpKernel_mem (P := P) hT.measurableSpace_le hF.compl,
      Sec7.Aux122Disint.ae_ae_condExpKernel_mem (P := P) hT.measurableSpace_le hF,
      Sec7.Aux122Disint.ae_ae_condExpKernel_eq (P := P) hT.measurableSpace_le hCm]
      with ω₀ hc ho hgω hcont hdead halive hsame
    by_cases hlt : (T ω₀ : ℝ≥0∞) < ζ ω₀
    · have hrdy := (ho hlt).1
      have hμ := hc hlt hrdy.1
      have hle : killedDrivingFiltration hX ≤ drivingFiltration P hX := Ito.le_usualAugmentation _ P
      have hGm := (measurable_pvStage_of hX T hT (v ω₀)
        (VL' := fun i => VL (Fin.cast (hvL ω₀) i)) (VR' := fun j => VR (Fin.cast (hvR ω₀) j))
        (fun i => Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_VL hX _))
        (fun j => Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_VR hX _))).prodMk hfm
      have hFm : AEMeasurable (fun ω => (stageOfC (v ω₀) (restartDrv W T)
          (fun i => restartMark (VL (Fin.cast (hvL ω₀) i)) W T)
          (fun j => restartMark (VR (Fin.cast (hvR ω₀) j)) W T) (restartLife ζ T) ω,
          restartField κ (h ω,K ω))) (condExpKernel P hT.measurableSpace ω₀) :=
        hGm.aemeasurable.congr (hcont.mono fun ω hp => Prod.ext
        (pvStage_eq_of T (v ω₀) (VL' := fun i => VL (Fin.cast (hvL ω₀) i))
          (VR' := fun j => VR (Fin.cast (hvR ω₀) j)) hp.2.2.2.1 (fun i => hp.2.2.2.2.1 _)
          (fun j => hp.2.2.2.2.2.1 _)) rfl)
      have hcpl : coupled κ (v ω₀) = (condExpKernel P hT.measurableSpace ω₀).map fun ω =>
          (stageOfC (v ω₀) (restartDrv W T)
            (fun i => restartMark (VL (Fin.cast (hvL ω₀) i)) W T)
            (fun j => restartMark (VR (Fin.cast (hvR ω₀) j)) W T) (restartLife ζ T) ω,
            restartField κ (h ω,K ω)) :=
        N2_3.isCoupledLaw_unique hk0 hrdy.1 (Classical.epsilon_spec ⟨_, hμ⟩) hμ
      have hsmp := N7_3Base.sampler_sampleStage.2 κ hk (v ω₀) hrdy
      rw [hcpl] at hsmp
      have hs := ae_of_ae_map hFm hsmp
      have hgen := ae_of_ae_map hFm (ae_gen_of_coupled hμ)
      filter_upwards [hs, hgen, hcont, hsame, halive hlt] with ω hs hgen hp heq hω
      right
      have ey : y ω = stageOfC (v ω₀) (restartDrv W T)
          (fun i => restartMark (VL (Fin.cast (hvL ω₀) i)) W T)
          (fun j => restartMark (VR (Fin.cast (hvR ω₀) j)) W T) (restartLife ζ T) ω := by
        have h1 := pvStage_eq_of T w (VL' := VL) (VR' := VR) hp.2.2.2.1 hp.2.2.2.2.1
          hp.2.2.2.2.2.1
        have h0 : restartLife ζ T ω ≠ 0 := (tsub_pos_of_lt (show (T ω : ℝ≥0∞) < ζ ω from hω)).ne'
        exact h1.trans (stageOfC_word_congr (w := w) (u := v ω₀) (hvL ω₀) (hvR ω₀) h0)
      have ew : g (C ω) = v ω₀ := by rw [heq, hgω hlt, (ho hlt).2]
      have ex : x ω = y ω := by
        rw [ey]
        show sampleStage (κ, g (C ω), restartField κ (h ω, K ω)) = _
        rw [ew]
        exact hs
      have hyC : y ω ∈ ContStage := by
        rw [ey]
        exact hgen.1.1
      exact ⟨ex ▸ hyC, hyC, by rw [ex]⟩
    · filter_upwards [hdead hlt] with ω hω
      exact Or.inl hω
  filter_upwards [Sec5.Lemma56Stages.ae_of_ae_condExpKernel hT.measurableSpace_le hEm hker]
    with ω hω hlt
  obtain ⟨h1, h2, h3⟩ := hω.resolve_left (fun hn => hn hlt)
  exact injOn_stageObs h1 h2 h3

/-- The force points of the restarted stage are the shifted force points. -/
theorem pvStage_V_eq {T : Ω → ℝ≥0} {ω : Ω}
    (hp : IsIntegratedSLEPath κ w.xL w.xR w.ρL w.ρR (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω))
    (hg : StageLaw.Good κ w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω)) (ht : (T ω : ℝ≥0∞) < ζ ω) :
    (∀ i, i < w.left.length → ∀ s, (pvStage w W VL VR ζ T ω).V .left i s =
        (stageOfC w W VL VR ζ ω).V .left i (T ω + s) - (stageOfC w W VL VR ζ ω).W (T ω)) ∧
      ∀ j, j < w.right.length → ∀ s, (pvStage w W VL VR ζ T ω).V .right j s =
        (stageOfC w W VL VR ζ ω).V .right j (T ω + s) - (stageOfC w W VL VR ζ ω).W (T ω) := by
  set A := stageOfC w W VL VR ζ ω with hA
  set L := ζ ω - (T ω : ℝ≥0∞) with hL
  have hsum : (T ω : ℝ≥0∞) + L = ζ ω := by rw [hL, add_comm, tsub_add_cancel_of_le ht.le]
  have hL0 : L ≠ 0 := by rw [hL]; exact (tsub_pos_of_lt ht).ne'
  have hfr (side : Side) (i : ℕ) (s : ℝ≥0) (hs : L ≤ s) :
      A.V side i (T ω + s) - A.W (T ω) = A.V side i (T ω + L.toNNReal) - A.W (T ω) := by
    have hLf : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hs
    have hζf : ζ ω ≠ ⊤ := by
      rw [← hsum]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, hLf⟩
    have hsum' : T ω + L.toNNReal = (ζ ω).toNNReal := by
      apply ENNReal.coe_injective
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hLf, ENNReal.coe_toNNReal hζf, hsum]
    have hζs : ζ ω ≤ ((T ω + s : ℝ≥0) : ℝ≥0∞) := by rw [← hsum, ENNReal.coe_add]; gcongr
    have hconst : A.V side i (T ω + s) = A.V side i (ζ ω).toNNReal :=
      (hg.1.2.2.2 (T ω + s) hζs).2 side i
    rw [hsum', hconst]
  have hs' (s : ℝ≥0) (hs : (s : ℝ≥0∞) < L) : ((T ω + s : ℝ≥0) : ℝ≥0∞) < ζ ω := by
    rw [ENNReal.coe_add, add_comm]
    exact lt_tsub_iff_right.1 (hL ▸ hs)
  have hAW : A.W (T ω) = W (T ω) ω := (hg.2.2 _ ht).1
  refine ⟨fun i hi s => ?_, fun j hj s => ?_⟩
  · let g : ℝ≥0 → ℝ := fun s => A.V .left i (T ω + s) - A.W (T ω)
    have hgc : Continuous g :=
      ((hg.1.2.1 .left i).comp (continuous_const.add continuous_id)).sub continuous_const
    have hfg (s : ℝ≥0) (hs : (s : ℝ≥0∞) < L) :
        pvW W ζ T (VL ⟨i, hi⟩) s ω = g s := by
      rw [pvW, Sec2.Restart.progVersion_eq (hp.2.2.2.2.1 _) (hs' s hs),
        Sec2.Restart.progVersion_eq hp.2.2.2.1 ht]
      have e : A.V .left i (T ω + s) = VL ⟨i, hi⟩ (T ω + s) ω := (hg.2.2 _ (hs' s hs)).2.1 ⟨i, hi⟩
      show _ = A.V .left i (T ω + s) - A.W (T ω)
      rw [e, hAW]
    have key := N2_3.frzPath_of_frozen (x₀ := w.xL ⟨i, hi⟩) (T := L) (g := g)
      (f := fun s => pvW W ζ T (VL ⟨i, hi⟩) s ω) hgc (hfr .left i) (fun h => absurd h hL0) hfg
    show StageLaw.mkV w L (fun i t => pvW W ζ T (VL i) t ω) (fun j t => pvW W ζ T (VR j) t ω)
      .left i s = g s
    simp only [StageLaw.mkV, dif_pos hi]
    exact congrFun key s
  · let g : ℝ≥0 → ℝ := fun s => A.V .right j (T ω + s) - A.W (T ω)
    have hgc : Continuous g :=
      ((hg.1.2.1 .right j).comp (continuous_const.add continuous_id)).sub continuous_const
    have hfg (s : ℝ≥0) (hs : (s : ℝ≥0∞) < L) :
        pvW W ζ T (VR ⟨j, hj⟩) s ω = g s := by
      rw [pvW, Sec2.Restart.progVersion_eq (hp.2.2.2.2.2.1 _) (hs' s hs),
        Sec2.Restart.progVersion_eq hp.2.2.2.1 ht]
      have e : A.V .right j (T ω + s) = VR ⟨j, hj⟩ (T ω + s) ω := (hg.2.2 _ (hs' s hs)).2.2 ⟨j, hj⟩
      show _ = A.V .right j (T ω + s) - A.W (T ω)
      rw [e, hAW]
    have key := N2_3.frzPath_of_frozen (x₀ := w.xR ⟨j, hj⟩) (T := L) (g := g)
      (f := fun s => pvW W ζ T (VR ⟨j, hj⟩) s ω) hgc (hfr .right j) (fun h => absurd h hL0) hfg
    show StageLaw.mkV w L (fun i t => pvW W ζ T (VL i) t ω) (fun j t => pvW W ζ T (VR j) t ω)
      .right j s = g s
    simp only [StageLaw.mkV, dif_pos hj]
    exact congrFun key s

end Coupled

/-- The sampled stage `a'` is the stage `a` run from time `t` on. -/
structure Shifted (nL nR : ℕ) (a : Stage) (t : ℝ≥0) (a' : Stage) : Prop where
  gen : a' ∈ N4_6Gen.Gen
  pos : 0 < t
  lt : (t : ℝ≥0∞) < a.life
  life : a'.life = a.life - t
  drive : ∀ s, a'.W s = a.W (t + s) - a.W t
  left : ∀ i, i < nL → ∀ s, a'.V .left i s = a.V .left i (t + s) - a.W t
  right : ∀ j, j < nR → ∀ s, a'.V .right j s = a.V .right j (t + s) - a.W t

set_option maxHeartbeats 2000000 in
private theorem cut_shift_word {k : ℝ} (hk : ordinary k) (w : Word) (hw : w.ready)
    (hnL : 0 < w.left.length) (hnR : 0 < w.right.length) {r : ℝ}
    (hr : w.xR ⟨0, hnR⟩ - w.xL ⟨0, hnL⟩ < r) (hr4 : r ≤ 4) :
    ∀ᵐ h ∂(w.field k), sampleStage (k, w, h) ∈ N4_6Gen.Gen ∧
      (sampleStage (k, w, h) ∈ cutOK hnL hnR r →
        Shifted w.left.length w.right.length (sampleStage (k, w, h))
          (cutTime hnL hnR r (sampleStage (k, w, h)))
          (sampleStage (k, stateWord w.ρL w.ρR (cutState hnL hnR r (sampleStage (k, w, h))),
            N62_4.activeCode k (sampleStage (k, w, h)) h
              (cutTime hnL hnR r (sampleStage (k, w, h)))))) := by
  classical
  have hk0 : 0 < k := hk.1
  have hwo : w.ordered := hw.1
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk0 hwo
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let A := stageOfC w W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk0 hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  have hAm : Measurable A := N4_6.measurable_stageOfC hC
  have hhm : Measurable h := measurable_snd
  have hcpl : coupled k w = P.map (fun ω => (A ω, h ω)) := by
    have h1 := isCoupledLaw_of_coupling hk0 hwo hC
    exact N2_3.isCoupledLaw_unique hk0 hwo (Classical.epsilon_spec ⟨_, h1⟩) h1
  obtain ⟨hT0, hcut⟩ := cut_stopping hk0 hw hnL hnR hr hr4 hC hX
  let T : Ω → ℝ≥0 := fun ω => cutTime hnL hnR r (A ω)
  have hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0) := hT0
  obtain ⟨K, hKm, R, hR⟩ := restart_identified_with_history hk0 hwo hC hX T hT
  let C : Ω → St w.left.length w.right.length := fun ω => histState (K ω)
  have hCm : Measurable[hT.measurableSpace] C := measurable_histState.comp hKm
  have hK : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω := by
    filter_upwards [hR, hcut] with ω hRω hc hωE
    exact (hRω hc.1 hωE).1
  have hgenA : ∀ᵐ ω ∂P, A ω ∈ N4_6Gen.Gen :=
    N4_6LandingStop.ae_stageOfC_gen hk0 hwo hC
  have hgood := ae_good_stageOfC hk0 hC
  have hfacts : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      stateWord w.ρL w.ρR (C ω) = (A ω).reword w (T ω) ∧
      C ω = cutState hnL hnR r (A ω) ∧
      restartField k (h ω, K ω) = N62_4.activeCode k (A ω) (h ω) (T ω) := by
    filter_upwards [hK, hC.1.2.2.2.2, hgood, hgenA] with ω hKω hp0 hg hgen hωE
    have hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t => W t ω)
        (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω) := hp0
    have e1 : C ω = cutState hnL hnR r (A ω) := by
      show histState (K ω) = _
      rw [histState_stopped hωE (hKω hωE)]
      obtain ⟨h1, h2, h3⟩ := hg.2.2 (T ω) hωE
      have hW : (A ω).W (T ω) = W (T ω) ω := h1
      have hL : ∀ i : Fin w.left.length, (A ω).V .left i (T ω) = VL i (T ω) ω := h2
      have hR' : ∀ j : Fin w.right.length, (A ω).V .right j (T ω) = VR j (T ω) ω := h3
      show _ = ((A ω).W (T ω), fun i : Fin w.left.length => (A ω).V .left i (T ω) - (A ω).W (T ω),
        fun j : Fin w.right.length => (A ω).V .right j (T ω) - (A ω).W (T ω))
      simp only [hW, hL, hR']
    refine ⟨by rw [e1]; rfl, e1, ?_⟩
    rw [hKω hωE, N4_6Active.restartField_eq_active (T := T) (h ω) hp hg hωE]
    exact (N62_4.activeCode_eq hgen.1.1.1 hgen.1.2.1).symm
  have hshift := ae_sample_restart hk hC hX T hT K hKm hK C hCm (stateWord w.ρL w.ρR)
    (measurable_stateWord w.ρL w.ρR) (hfacts.mono fun ω hf ht => (hf ht).1)
  have hgen' := ae_pvStage_gen hk0 hC hX T hT K hKm hK
  set Q : Stage × HField → Prop := fun p => p.1 ∈ N4_6Gen.Gen ∧ (p.1 ∈ cutOK hnL hnR r →
    Shifted w.left.length w.right.length p.1 (cutTime hnL hnR r p.1)
      (sampleStage (k, stateWord w.ρL w.ρR (cutState hnL hnR r p.1),
        N62_4.activeCode k p.1 p.2 (cutTime hnL hnR r p.1)))) with hQdef
  have hQ : ∀ᵐ ω ∂P, Q (A ω, h ω) := by
    filter_upwards [hshift, hgen', hfacts, hcut, hC.1.2.2.2.2, hgood, hgenA] with
      ω hs hg' hf hc hp0 hg hgen
    have hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t => W t ω)
        (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω) := hp0
    refine ⟨hgen, fun hin => ?_⟩
    have hωE : (T ω : ℝ≥0∞) < ζ ω := hc.2.1 hin
    obtain ⟨-, e1, e2⟩ := hf hωE
    have e : sampleStage (k, stateWord w.ρL w.ρR (cutState hnL hnR r (A ω)),
        N62_4.activeCode k (A ω) (h ω) (T ω)) = pvStage w W VL VR ζ T ω := by
      rw [← e1, ← e2]
      exact hs hωE
    show Shifted w.left.length w.right.length (A ω) (T ω) (sampleStage (k,
      stateWord w.ρL w.ρR (cutState hnL hnR r (A ω)), N62_4.activeCode k (A ω) (h ω) (T ω)))
    rw [e]
    have hV := pvStage_V_eq (T := T) hp hg hωE
    exact ⟨hg' hωE, hc.1, hωE, rfl,
      fun s => congrFun (pvStage_driver_eq (T := T) hp hg hωE) s, hV.1, hV.2⟩
  have hQmap : ∀ᵐ p ∂coupled k w, Q p := by
    rw [hcpl]
    exact ae_map_stage (hAm.prodMk hhm) (hgenA.mono fun ω hg => hg.1.1) hQ
  rw [← N7_3ActiveStep.map_sampleStage_field_eq_coupled hk hw] at hQmap
  exact ae_of_ae_map
    ((N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).prodMk measurable_id).aemeasurable hQmap

/-- **The stage sampled after the cut is the stage run from the cut time on.** -/
theorem ae_cut_shift {k : ℝ} (hk : ordinary k) {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    {ρL xL : Fin nL → ℝ} {ρR xR : Fin nR → ℝ} {r : ℝ} (hw : (mkWord ρL ρR xL xR).ready)
    (hr : xR ⟨0, hnR⟩ - xL ⟨0, hnL⟩ < r) (hr4 : r ≤ 4) :
    ∀ᵐ h ∂(mkWord ρL ρR xL xR).field k,
      sampleStage (k, mkWord ρL ρR xL xR, h) ∈ N4_6Gen.Gen ∧
      (sampleStage (k, mkWord ρL ρR xL xR, h) ∈ cutOK hnL hnR r →
        Shifted nL nR (sampleStage (k, mkWord ρL ρR xL xR, h))
          (cutTime hnL hnR r (sampleStage (k, mkWord ρL ρR xL xR, h)))
          (sampleStage (k, stateWord ρL ρR (cutState hnL hnR r
              (sampleStage (k, mkWord ρL ρR xL xR, h))),
            N62_4.activeCode k (sampleStage (k, mkWord ρL ρR xL xR, h)) h
              (cutTime hnL hnR r (sampleStage (k, mkWord ρL ρR xL xR, h)))))) := by
  have key : ∀ (w : Word) {nL nR : ℕ} (_ : w.left.length = nL) (_ : w.right.length = nR)
      (hnL : 0 < nL) (hnR : 0 < nR) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
      (_ : w.ready) (_ : ∀ (i : Fin w.left.length) (j : Fin w.right.length),
        i.val = 0 → j.val = 0 → w.xR j - w.xL i < r)
      (_ : ∀ i, w.ρL i = ρL (Fin.cast (by assumption) i))
      (_ : ∀ j, w.ρR j = ρR (Fin.cast (by assumption) j)),
      ∀ᵐ h ∂(w.field k), sampleStage (k, w, h) ∈ N4_6Gen.Gen ∧
        (sampleStage (k, w, h) ∈ cutOK hnL hnR r →
          Shifted nL nR (sampleStage (k, w, h)) (cutTime hnL hnR r (sampleStage (k, w, h)))
            (sampleStage (k, stateWord ρL ρR (cutState hnL hnR r (sampleStage (k, w, h))),
              N62_4.activeCode k (sampleStage (k, w, h)) h
                (cutTime hnL hnR r (sampleStage (k, w, h)))))) := by
    intro w nL nR eL eR hnL hnR ρL ρR hw hr hρL hρR
    subst eL eR
    obtain rfl : w.ρL = ρL := funext fun i => by simpa using hρL i
    obtain rfl : w.ρR = ρR := funext fun j => by simpa using hρR j
    exact cut_shift_word hk w hw hnL hnR (hr _ _ rfl rfl) hr4
  have eL : (mkWord ρL ρR xL xR).left.length = nL := by simp [mkWord]
  have eR : (mkWord ρL ρR xL xR).right.length = nR := by simp [mkWord]
  have hgL : ∀ i, (mkWord ρL ρR xL xR).left.get i = (xL (Fin.cast eL i), ρL (Fin.cast eL i)) :=
    fun i => List.get_ofFn _ i
  have hgR : ∀ j, (mkWord ρL ρR xL xR).right.get j = (xR (Fin.cast eR j), ρR (Fin.cast eR j)) :=
    fun j => List.get_ofFn _ j
  refine key _ eL eR hnL hnR ρL ρR hw (fun i j hi hj => ?_)
    (fun i => congrArg Prod.snd (hgL i)) (fun j => congrArg Prod.snd (hgR j))
  have h1 : (mkWord ρL ρR xL xR).xL i = xL ⟨0, hnL⟩ :=
    (congrArg Prod.fst (hgL i)).trans (congrArg xL (Fin.ext hi))
  have h2 : (mkWord ρL ρR xL xR).xR j = xR ⟨0, hnR⟩ :=
    (congrArg Prod.fst (hgR j)).trans (congrArg xR (Fin.ext hj))
  rw [h1, h2]; exact hr

end IGBlueprint.Lib.N8_2Arc
