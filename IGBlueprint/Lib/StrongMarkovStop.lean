import IGBlueprint.Lib.StrongMarkovChart
import IGBlueprint.Lib.N6_3Fix
import InteractingSLE.Spec.Restart.Aux54Ref
import InteractingSLE.Spec.Ito.FiltrationBasic

/-!
# The segment up to a time is a function of the past

Step (B) toward reading a stopping time of the curve on the stage.

* `dseg t x`: the curve of the trace up to `t` read off a driver `x` (Leo's `LP.traceAt`, frozen
  at `t`). It only reads `x` on `[0, t]` (`measurable_dseg_pathPast`), so `a ↦ dseg s (kpath a)` is
  measurable for the killed driving σ-algebra of the stage at every `t ≥ s`
  (`measurable_dseg_past`).
* `dseg_eq`: on a generated stage with a continuous driver started at `0` and infinite lifetime,
  `dseg t (kpath a) = a.segment t`. The frozen path is the segment followed by a pause, which is
  removed by a monotone change of clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint

local notation "I" => unitInterval

/-- The segment up to `t` read off a driver. -/
def dseg (t : ℝ≥0) (x : ℝ≥0 → ℝ) : Curve :=
  Curve.ofRaw (PathMeasurable.raw (N6_3.frz t (N6_3.dTrace t x)))

theorem measurable_dseg_pathPast (t : ℝ≥0) :
    Measurable[InteractingSLE.LP.ZeroOne.pathPast t] (dseg t) := by
  have e : dseg t = dseg t ∘ N6_3.stopP t := funext fun x => by
    simp only [Function.comp_apply, dseg, N6_3.dTrace_stop]
  rw [e]
  exact (PathMeasurable.measurable_path'.comp (N6_3.measurable_frz_dTrace t)).comp
    (N6_3.measurable_stopP t)

/-- **The segment up to `s` is a past function at every `t ≥ s`.** -/
theorem measurable_dseg_past (w : Word) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[N6_3.pastσ w t] fun a => dseg s (N6_3.kpath a) := by
  have h1 : Measurable[N6_3.pastσ w t, InteractingSLE.LP.ZeroOne.pathPast s] N6_3.kpath :=
    fun A hA => N6_3.measurable_kpath_past w t (InteractingSLE.LP.ZeroOne.pathPast_mono hst A hA)
  exact fun S hS => h1 (measurable_dseg_pathPast s hS)

theorem measurable_dseg (s : ℝ≥0) : Measurable fun a : Stage => dseg s (N6_3.kpath a) :=
  fun S hS => N6_3.past_le (Word.adjacent 0 0) s _ (measurable_dseg_past _ le_rfl hS)

/-- **On a good stage the segment read off the driver is the segment.** -/
theorem dseg_eq {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) {t : ℝ≥0} (ht : 0 < t) : dseg t (N6_3.kpath a) = a.segment t := by
  have hk : N6_3.kpath a = a.W := funext fun s => by simp [N6_3.kpath, hl]
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
  have hd : N6_3.dTrace t a.W = fun s => a.η (min s t) := by
    unfold N6_3.dTrace
    simp_rw [N6_3.traceAt_eq hg hl hW hw0]
    exact StageLaw.creg_eq (hη.comp (continuous_id.min continuous_const))
  rw [dseg, hk, hd]
  let R : RawCurve := ⟨fun u => pt (a.η ((t : ℝ) * (u : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)))⟩
  have hseg : a.segment t = Curve.ofRaw R := N1_2.ofFun_eq_ofRaw (q := R) fun _ => rfl
  rw [hseg]
  have htp : (0 : ℝ) < t := ht
  have htt : (0 : ℝ) ≤ t := htp.le
  have h1t : (0 : ℝ) < 1 + t := by positivity
  have hct : (t : ℝ) * (1 / (1 + t)) = 1 - 1 / (1 + t) := by field_simp; ring
  have hc0 : (0 : ℝ) < 1 / (1 + t) := by positivity
  set m : ℝ → ℝ := fun u => min (u / (t * max (1 - u) (1 / (1 + t)))) 1 with hm
  have hden : ∀ u : ℝ, 0 < (t : ℝ) * max (1 - u) (1 / (1 + t)) := fun u =>
    mul_pos htp (lt_max_of_lt_right hc0)
  have hm_mem : ∀ u : I, m u ∈ I := fun u =>
    ⟨le_min (div_nonneg u.2.1 (hden u).le) zero_le_one, min_le_right _ _⟩
  let ψ : I → I := fun u => ⟨m u, hm_mem u⟩
  have hψc : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.div (continuous_const.mul
      ((continuous_const.sub continuous_subtype_val).max continuous_const))
      fun u => (hden u).ne').min continuous_const
  have hψm : Monotone ψ := fun u v huv => by
    show m u ≤ m v
    have huv' : (u : ℝ) ≤ v := huv
    exact min_le_min_right _ (div_le_div₀ v.2.1 huv' (hden v)
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) htt))
  have hψ0 : ψ 0 = 0 := Subtype.ext (by simp [ψ, hm])
  have hm1 : m 1 = 1 := by
    simp only [hm]
    rw [sub_self, max_eq_right hc0.le, min_eq_right]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hψ1 : ψ 1 = 1 := Subtype.ext hm1
  refine N6_3.ofRaw_comp_mono hψc hψm hψ0 hψ1 fun u => ?_
  show PathMeasurable.raw (N6_3.frz t fun s => a.η (min s t)) u =
    pt (a.η ((t : ℝ) * m u).toNNReal)
  rcases u.2.2.lt_or_eq with hu | hu
  · rw [N6_3.raw_frz hη hu]
    have hu0 := u.2.1
    have h1u : 0 < 1 - (u : ℝ) := by linarith
    set r : ℝ := (u : ℝ) / (1 - u) with hr
    have hr0 : 0 ≤ r := div_nonneg hu0 h1u.le
    have key : (t : ℝ) * m u = min r t := by
      simp only [hm]
      rcases le_total (1 / (1 + (t : ℝ))) (1 - u) with hc | hc
      · rw [max_eq_left hc, mul_min_of_nonneg _ _ htt, mul_one]
        have e : (t : ℝ) * ((u : ℝ) / (t * (1 - u))) = r := by
          rw [hr]
          field_simp
        rw [e]
      · rw [max_eq_right hc]
        have hgt : 1 ≤ (u : ℝ) / (t * (1 / (1 + t))) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hrt : (t : ℝ) ≤ r := by
          rw [hr, le_div_iff₀ h1u]
          have h2 : (t : ℝ) * (1 - u) ≤ t * (1 / (1 + t)) := mul_le_mul_of_nonneg_left hc htt
          linarith
        rw [min_eq_right hgt, mul_one, min_eq_right hrt]
    rw [key]
    congr 2
    apply NNReal.eq
    rw [NNReal.coe_min, Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ (le_min hr0 htt)]
  · have hu1 : u = 1 := Subtype.ext hu
    subst hu1
    have e1 : m ((1 : I) : ℝ) = 1 := hm1
    rw [e1, mul_one, Real.toNNReal_coe, PathMeasurable.raw_apply, if_pos (N6_3.frz_good hη)]
    show (if ((1 : I) : ℝ) < 1 then _ else (N6_3.frz t fun s => a.η (min s t)).endPoint) = _
    rw [if_neg (by simp)]
    simp [Stage.endPoint, N6_3.frz]

/-! ### The strong Markov property for an almost sure stopping time -/

open IGBlueprint.Lib.N2_1 IGBlueprint.Lib.StageMarkov in
/-- **The strong Markov property of a stage law, for an almost sure stopping time.** The events
`{T ≤ t}` and `B ∩ {T ≤ t}` need only agree almost surely with events of the past at `t`: the
restart is applied in the usual augmentation of the run's filtration, which is complete
(Leo's `Ito.isIntegratedSLEEvolution_usualAugmentation`). -/
theorem stage_strong_markov_ae {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    {T : Stage → ℝ≥0} (hTm : Measurable T)
    (hT : ∀ t : ℝ≥0, ∃ D, PastMeasurable w t D ∧ ∀ᵐ a ∂stageLaw K w, (T a ≤ t ↔ a ∈ D))
    {B : Set Stage} (hBm : MeasurableSet B)
    (hB : ∀ t : ℝ≥0, ∃ D, PastMeasurable w t D ∧
      ∀ᵐ a ∂stageLaw K w, (a ∈ B ∧ T a ≤ t ↔ a ∈ D))
    (hBT : ∀ a ∈ B, 0 < T a ∧ (T a : ℝ≥0∞) < a.life) {A : Set Curve} (hA : MeasurableSet A) :
    stageLaw K w {a | a ∈ B ∧ rpathAt w T a ∈ A} =
      ∫⁻ a in B, chordal K (a.reword w (T a)) A ∂stageLaw K w := by
  have hf : Measurable (N61_1.pathOf ∘ Ψ w) := N61_1.measurable_pathOf.comp (measurable_Ψ w)
  have hcSh := measurable_cSh w hTm
  have hcSt := measurable_cSt w hTm
  have hS : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, hfrz⟩, -, hlaw⟩ := hS
  haveI := hEv.1
  have hcont : ∀ᵐ ω ∂e.law, X ω ∈ ContStage := by
    filter_upwards [hfrz] with ω h
    exact ⟨h.1.1, h.1.2.1⟩
  -- the stopping time and the event in the usual augmentation
  set F' := InteractingSLE.usualAugmentation F e.law
  have hE' := InteractingSLE.Ito.isIntegratedSLEEvolution_usualAugmentation hEv.2
  have hpull : ∀ (t : ℝ≥0) (S : Set Stage), MeasurableSet S →
      (∃ D, PastMeasurable w t D ∧ ∀ᵐ a ∂stageLaw K w, (a ∈ S ↔ a ∈ D)) →
      MeasurableSet[F' t] (X ⁻¹' S) := by
    rintro t S hSm ⟨D, hD, hae⟩
    have hDm : MeasurableSet D := N6_3.past_le w t D hD
    have hiff : MeasurableSet {a : Stage | (a ∈ S ↔ a ∈ D)} := by
      have e1 : {a : Stage | (a ∈ S ↔ a ∈ D)} = (S ∩ D) ∪ (Sᶜ ∩ Dᶜ) := by
        ext a
        simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      rw [e1]
      exact (hSm.inter hDm).union (hSm.compl.inter hDm.compl)
    rw [← hlaw, ae_map_iff hXm.aemeasurable hiff] at hae
    refine InteractingSLE.Restart.Aux54.measurableSet_usualAugmentation_of_ae_eq (hXm hSm) (hXm hDm)
      (InteractingSLE.Ito.le_usualAugmentation F e.law t _
        (measurableSet_of_past hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 hD)) ?_
    filter_upwards [hae] with ω h
    exact propext h
  have hT' : IsStoppingTime F' (fun ω => ((T (X ω) : ℝ≥0) : WithTop ℝ≥0)) := by
    intro i
    have e1 : {ω | ((T (X ω) : ℝ≥0) : WithTop ℝ≥0) ≤ i} = X ⁻¹' {a | T a ≤ i} := by
      ext ω
      simp only [mem_setOf_eq, mem_preimage]
      constructor <;> intro h <;> exact_mod_cast h
    rw [e1]
    exact hpull i _ (measurableSet_le hTm measurable_const) (hT i)
  have hA' : MeasurableSet[hT'.measurableSpace] (X ⁻¹' B) := by
    have hpi : ∀ i : ℝ≥0, MeasurableSet[F' i] (X ⁻¹' (B ∩ {a | T a ≤ i})) := fun i =>
      hpull i _ (hBm.inter (measurableSet_le hTm measurable_const)) (hB i)
    have hsup : MeasurableSet[⨆ i, F' i] (X ⁻¹' B) := by
      have e2 : X ⁻¹' B = ⋃ n : ℕ, X ⁻¹' (B ∩ {a | T a ≤ (n : ℝ≥0)}) := by
        ext ω
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
        constructor
        · intro h
          obtain ⟨n, hn⟩ := exists_nat_ge (T (X ω))
          exact ⟨n, h, hn⟩
        · rintro ⟨n, h, -⟩
          exact h
      rw [e2]
      exact MeasurableSet.iUnion fun n =>
        (le_iSup (fun i => (F' i : MeasurableSpace e.space)) (n : ℝ≥0)) _ (hpi n)
    refine (hT'.measurableSet (X ⁻¹' B)).2 ⟨hsup, fun i => ?_⟩
    have e1 : X ⁻¹' B ∩ {ω | ((T (X ω) : ℝ≥0) : WithTop ℝ≥0) ≤ i} =
        X ⁻¹' (B ∩ {a | T a ≤ i}) := by
      ext ω
      simp only [mem_setOf_eq, mem_preimage, mem_inter_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by exact_mod_cast h2⟩
    rw [e1]
    exact hpi i
  have hsh : AEMeasurable (shiftHistAt (fun t ω => (X ω).W t)
      (fun i t ω => (X ω).toDrive.left w i t) (fun j t ω => (X ω).toDrive.right w j t)
      (fun ω => (X ω).life) (fun ω => T (X ω))) (e.law.restrict (X ⁻¹' B)) := by
    refine (hcSh.comp hXm).aemeasurable.congr (ae_restrict_of_ae ?_)
    filter_upwards [hcont] with ω h
    exact cSh_eq w T h
  have hst : AEMeasurable (startAtT (fun t ω => (X ω).W t)
      (fun i t ω => (X ω).toDrive.left w i t) (fun j t ω => (X ω).toDrive.right w j t)
      (fun ω => T (X ω))) (e.law.restrict (X ⁻¹' B)) := by
    refine (hcSt.comp hXm).aemeasurable.congr (ae_restrict_of_ae ?_)
    filter_upwards [hcont] with ω h
    exact cSt_eq w T h
  have hmk := hist_strong_markov hK hE' hT' hA' (fun ω h => ⟨(hBT _ h).2, (hBT _ h).1⟩)
    hsh hst (hf hA)
  -- good starts on the stage space
  have hGm : MeasurableSet {a : Stage | a ∈ ContStage ∧ (a ∈ B → cSt w T a ∈ GoodStart)} := by
    have e1 : {a : Stage | a ∈ ContStage ∧ (a ∈ B → cSt w T a ∈ GoodStart)} =
        ContStage ∩ (Bᶜ ∪ cSt w T ⁻¹' GoodStart) := by
      ext a
      simp only [mem_setOf_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [e1]
    exact measurableSet_contStage.inter (hBm.compl.union (hcSt measurableSet_goodStart))
  have hgood : ∀ᵐ a ∂stageLaw K w, a ∈ ContStage ∧ (a ∈ B → cSt w T a ∈ GoodStart) := by
    rw [← hlaw, ae_map_iff hXm.aemeasurable hGm]
    filter_upwards [hcont, ae_startAtT_good hEv.2 (fun ω => T (X ω))] with ω h1 h2
    refine ⟨h1, fun hb => ?_⟩
    rw [cSt_eq w T h1]
    exact h2 (hBT _ hb).1 (hBT _ hb).2
  have hEm : MeasurableSet {a | a ∈ B ∧ rpathAt w T a ∈ A} :=
    hBm.inter (measurable_rpathAt w hTm hA)
  have hg : Measurable fun a => histLaw K w.ρL w.ρR (cSt w T a) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A) :=
    (measurable_histLaw_apply hK (hf hA)).comp hcSt
  rw [← hlaw, Measure.map_apply hXm hEm]
  calc e.law (X ⁻¹' {a | a ∈ B ∧ rpathAt w T a ∈ A})
      = e.law (X ⁻¹' B ∩ shiftHistAt (fun t ω => (X ω).W t)
          (fun i t ω => (X ω).toDrive.left w i t) (fun j t ω => (X ω).toDrive.right w j t)
          (fun ω => (X ω).life) (fun ω => T (X ω)) ⁻¹' ((N61_1.pathOf ∘ Ψ w) ⁻¹' A)) := by
        refine measure_congr ?_
        filter_upwards [hcont] with ω h
        show (X ω ∈ B ∧ N61_1.pathOf (Ψ w (cSh w T (X ω))) ∈ A) = (X ω ∈ B ∧ _)
        rw [cSh_eq w T h]
        rfl
    _ = ∫⁻ ω in X ⁻¹' B, histLaw K w.ρL w.ρR (startAtT (fun t ω => (X ω).W t)
          (fun i t ω => (X ω).toDrive.left w i t) (fun j t ω => (X ω).toDrive.right w j t)
          (fun ω => T (X ω)) ω) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A) ∂e.law := hmk
    _ = ∫⁻ ω in X ⁻¹' B, histLaw K w.ρL w.ρR (cSt w T (X ω)) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A)
          ∂e.law := by
        refine setLIntegral_congr_fun_ae (hXm hBm) ?_
        filter_upwards [hcont] with ω h _
        rw [cSt_eq w T h]
        rfl
    _ = ∫⁻ a in B, histLaw K w.ρL w.ρR (cSt w T a) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A)
          ∂(e.law.map X) := (setLIntegral_map hBm hg hXm).symm
    _ = ∫⁻ a in B, chordal K (a.reword w (T a)) A ∂(e.law.map X) := by
        refine setLIntegral_congr_fun_ae hBm ?_
        rw [hlaw]
        filter_upwards [hgood] with a ha haB
        have hgs := ha.2 haB
        rw [cSt_eq w T ha.1] at hgs ⊢
        show _ = chordal K (wd w (stSt w (T a) a)) A
        rw [chordal_wd hK hgs, Measure.map_apply hf hA]

end IGBlueprint.Lib.StrongMarkov
