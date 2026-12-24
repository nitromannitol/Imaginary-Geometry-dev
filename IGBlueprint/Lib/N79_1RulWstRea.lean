import IGBlueprint.Lib.N79_1RulWstTra
import IGBlueprint.Lib.N24_1FinExt
import IGBlueprint.Lib.N37_3Stage
import InteractingSLE.Spec.Supplement.GW1

/-!
# Step 1b of 79.1, `StopRun`: the stage of a stopped path

`stop_read`: in the reduced situation `Alive`, the parts `CapStep`, `ThrStep`, `RuleStep` give: up to the stop the path is the trace of the
stage of the field. The proof is `ae_codeMatch_of_model_historyRule` of IG I with the stage in place of the flow code: the stopped process is a
stopped coupling, it extends to a full coupling (`Aux54.stoppedHullExtendRStatement`), and the stage of a full coupling is a function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWst

open IGBlueprint N79_1RulWll
open InteractingSLE InteractingSLE.LawUnique InteractingSLE.Restart InteractingSLE.Restart.StoppedExtendWF InteractingSLE.Coupling
open InteractingSLE.Restart.DomainMarkov InteractingSLE.Restart.DomainMarkov.K2 InteractingSLE.Restart.DomainMarkov.Aux79
open InteractingSLE.Restart.FCDet InteractingSLE.Restart.ConverseBefore InteractingSLE.Ito
open InteractingSLE.Sec7.PocketTraversal

/-- The stage of a field (a version). -/
def stg (q : ℝ) (w : Word) : HField → Stage := Classical.epsilon fun G : HField → Stage => Measurable G ∧ ∀ᵐ a ∂coupled q w, G a.2 = a.1

theorem stg_spec {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) : ∀ᵐ a ∂coupled q w, stg q w a.2 = a.1 :=
  (Classical.epsilon_spec (N37_3Stage.exists_stageGraph hq hw)).2

/-- The facts on the stage `Y` of the field, for a path `X` with the stop `c`. -/
structure Reads (q : ℝ) (w : Word) (h : HField) (X : HalfPath) (c : ℝ≥0) (Y : Stage) : Prop where
  gen : Y.generated
  cont : Continuous Y.W
  zero : Y.W 0 = 0
  path : graphPath q w h = Y.path
  life : (X.cap c : ℝ≥0∞) ≤ Y.life
  eta : ∀ t ≤ c, X.η t = Y.η (X.cap t)

/-- A full coupling has the stage of its field. -/
theorem stage_eq {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField} (hC : IsOptionalHullCoupling q w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    ∀ᵐ ω ∂P, (stg q w (h ω)).generated ∧ (stg q w (h ω)).life = ζ ω ∧ Continuous (stg q w (h ω)).W ∧ (stg q w (h ω)).W 0 = 0 ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → (stg q w (h ω)).W t = W t ω) ∧ graphPath q w (h ω) = (stg q w (h ω)).path := by
  have hm : AEMeasurable (fun ω => (N2_3KK.stageOfC w W VL VR ζ ω, h ω)) P := ((N4_6.measurable_stageOfC hC).prodMk hC.2.1).aemeasurable
  have hl : P.map (fun ω => (N2_3KK.stageOfC w W VL VR ζ ω, h ω)) = coupled q w :=
    N2_3.isCoupledLaw_unique hq hw (N2_3KK.isCoupledLaw_of_coupling hq hw hC) (N37_3.coupled_spec hq hw)
  have h1 := stg_spec hq hw
  have h2 : ∀ᵐ y ∂coupled q w, graphPath q w y.2 = y.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hq hw) (N15_6.fieldGraph_graphPath hq hw).2
  rw [← hl] at h1 h2
  filter_upwards [ae_of_ae_map hm h1, ae_of_ae_map hm h2, N24_1Fin.ae_stageOfC hq hw hC] with ω e1 e2 ⟨e3, e4, e5, e6, e7⟩
  have e1' : stg q w (h ω) = N2_3KK.stageOfC w W VL VR ζ ω := e1
  rw [e1']
  exact ⟨e3, e4, e5, e6, e7, e2⟩

section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓗 : Filtration ℝ≥0 mΩ}
  {Q : ℝ≥0 → Ω → ℝ} {V : Ω → ℝ≥0} {q : ℝ} {w : Word} {f : Ω → HField}

/-- **The stopped coupling and its extension.** -/
theorem extend (hq : 0 < q) (hw : w.ordered) (hf : Measurable f) (hint : ∀ φ : HTest, Integrable (fun ω => f ω φ) P)
    (hz : ∀ ω, Q 0 ω = 0) (hc : ∀ ω, Continuous fun u => Q u ω) (ha : StronglyAdapted 𝓗 Q)
    (hs : ∀ u : ℝ≥0, MeasurableSet[𝓗 u] {ω | (V ω : ℝ≥0∞) ≤ u}) (h0 : ∀ᵐ ω ∂P, 0 < V ω)
    (hlaw : HasSafeLaw q w.ρL w.ρR P 𝓗 univ (fun ω => (V ω : ℝ≥0∞)) Q (geomLW Q fun _ => w.xL) (geomRW Q fun _ => w.xR) f)
    (hmem : HasSafeMembers P 𝓗 univ (fun ω => (V ω : ℝ≥0∞)) Q f)
    (hthr : ∀ᵐ ω ∂P, (V ω : ℝ≥0∞) ≤ thr w.ρL w.ρR Q (fun _ => w.xL) (fun _ => w.xR) ω)
    {R : HistorySpace w.left.length w.right.length → ℝ≥0∞} (hRm : Measurable R) (hRg : IsHistGalmarino R)
    (hR : ∀ᵐ ω ∂P, (V ω : ℝ≥0∞) = R (killedHistory Q (geomLW Q fun _ => w.xL) (geomRW Q fun _ => w.xR) (fun ω => (V ω : ℝ≥0∞)) ω))
    {ρ : ℕ → (ℝ≥0 → ℝ) → ℝ≥0∞} (hρm : ∀ n, Measurable (ρ n))
    (hρ : ∀ (n : ℕ) (x y : ℝ≥0 → ℝ), (∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ ρ n x → x u = y u) → ρ n y = ρ n x)
    (hρo : ∀ x, Monotone fun n => ρ n x) (hρf : ∀ n x, ρ n x ≤ n)
    (hρl : ∀ᵐ ω ∂P, ∀ n, ρ n (fun u => Q u ω) < V ω)
    (hρt : ∀ᵐ ω ∂P, Tendsto (fun n => ρ n fun u => Q u ω) atTop (𝓝 (V ω : ℝ≥0∞))) :
    ∀ᵐ ω ∂P, (stg q w (f ω)).generated ∧ (V ω : ℝ≥0∞) ≤ (stg q w (f ω)).life ∧ Continuous (stg q w (f ω)).W ∧ (stg q w (f ω)).W 0 = 0 ∧
      (∀ t : ℝ≥0, t < V ω → (stg q w (f ω)).W t = Q t ω) ∧ graphPath q w (f ω) = (stg q w (f ω)).path := by
  set xL : Ω → Fin w.left.length → ℝ := fun _ => w.xL with hxL
  set xR : Ω → Fin w.right.length → ℝ := fun _ => w.xR with hxR
  set Z : Ω → ℝ≥0∞ := fun ω => (V ω : ℝ≥0∞) with hZ
  have hxLm : Measurable[(⊥ : MeasurableSpace Ω)] xL := @measurable_const _ _ _ ⊥ _
  have hxRm : Measurable[(⊥ : MeasurableSpace Ω)] xR := @measurable_const _ _ _ ⊥ _
  have hxLm' : Measurable[𝓗 0] xL := @measurable_const _ _ _ (𝓗 0) _
  have hxRm' : Measurable[𝓗 0] xR := @measurable_const _ _ _ (𝓗 0) _
  have hWa := MartChar.adaptedBefore_of_stronglyAdapted hs ha
  have hVLa : ∀ i, AdaptedBefore 𝓗 Z (geomLW Q xL i) := fun i =>
    MartChar.adaptedBefore_of_stronglyAdapted hs (stronglyAdapted_geomLW ha hc hxLm' i)
  have hVRa : ∀ j, AdaptedBefore 𝓗 Z (geomRW Q xR j) := fun j =>
    MartChar.adaptedBefore_of_stronglyAdapted hs (stronglyAdapted_geomRW ha hc hxRm' j)
  have hXψ : ∀ ψ : HTest, Measurable fun ω => f ω ψ := fun ψ => (LQGMetric.measurable_distOn_apply ψ).comp hf
  have hcf := isCouplingCharFun_of_hasSafeLaw f hXψ hlaw (ae_of_all _ (isForceReg_thr hz hc xL xR Z))
    (ae_of_all _ fun ω h => absurd (mem_univ ω) h) hWa hVLa hVRa
  have hWaU : StronglyAdapted (usualAugmentation 𝓗 P) Q := fun t => (ha t).mono (Ito.le_usualAugmentation 𝓗 P t)
  have hVU : IsStoppingTime (usualAugmentation 𝓗 P) fun ω => (Z ω : WithTop ℝ≥0) := fun t => Ito.le_usualAugmentation 𝓗 P t _ (hs t)
  have hQm : ∀ t, Measurable (Q t) := fun t => (ha t).measurable.mono (𝓗.le t) le_rfl
  have hann : IsAnnouncingSeq (usualAugmentation 𝓗 P) P Z fun n ω => (ρ n fun u => Q u ω).toNNReal := by
    have hfin : ∀ n x, ρ n x ≠ ⊤ := fun n x => ((hρf n x).trans_lt (ENNReal.natCast_lt_top n)).ne
    refine ⟨fun n t => Ito.le_usualAugmentation 𝓗 P t _ ?_, fun ω n m hnm => ENNReal.toNNReal_mono (hfin m _) (hρo _ hnm), fun n => ?_, ?_⟩
    · have e : {ω | (((ρ n fun u => Q u ω).toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
          (fun ω => ρ n fun u => Q (min u t) ω) ⁻¹' Iic (t : ℝ≥0∞) := by
        ext ω
        have h1 : (((ρ n fun u => Q u ω).toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔ (ρ n fun u => Q u ω) ≤ (t : ℝ≥0∞) := by
          rw [WithTop.coe_le_coe, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hfin n _)]
        show _ ↔ (ρ n fun u => Q (min u t) ω) ≤ (t : ℝ≥0∞)
        refine h1.trans ⟨fun h => ?_, fun h => ?_⟩
        · rw [hρ n (fun u => Q u ω) (fun u => Q (min u t) ω) fun u hu => by
            simp only [min_eq_left (show u ≤ t by exact_mod_cast hu.trans h)]]
          exact h
        · rw [hρ n (fun u => Q (min u t) ω) (fun u => Q u ω) fun u hu => by
            simp only [min_eq_left (show u ≤ t by exact_mod_cast hu.trans h)]]
          exact h
      rw [e]
      have hm : Measurable[𝓗 t] fun ω => fun u => Q (min u t) ω :=
        @Measurable.of_eval _ _ _ (𝓗 t) _ _ fun u => (ha (min u t)).measurable.mono (𝓗.mono (min_le_right _ _)) le_rfl
      exact ((hρm n).comp hm) measurableSet_Iic
    · filter_upwards [hρl] with ω h
      rw [ENNReal.coe_toNNReal (hfin n _)]; exact h n
    · filter_upwards [hρt] with ω h t ht
      obtain ⟨n, hn⟩ := (h.eventually (lt_mem_nhds ht)).exists
      exact ⟨n, by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hfin n _)]; exact hn.le⟩
  obtain ⟨P₀, hP₀, 𝓦, B, hE, -, -⟩ := StoppedK2.isRandomWordEvolutionUpTo_prod_of_isCouplingCharFun
    (𝒢 := (⊥ : MeasurableSpace Ω)) hq (fun s hs h0 => Ito.measurableSet_usualAugmentation_of_null hs h0 0) bot_le
    MeasurableSet.univ hxLm hxRm (fun _ i => hw.2.1 i) (fun _ j => hw.2.2.2 j) (fun _ => hw.1) (fun _ => hw.2.2.1) hz hc hWaU hVU hann hint hcf
    (hthr.mono fun _ h _ => h)
  have hbot : ((⊥ : MeasurableSpace Ω).comap (Prod.fst : Ω × (ℕ → ℝ) → Ω)) = ⊥ := MeasurableSpace.comap_bot
  have hle : ((⊥ : MeasurableSpace Ω).comap (Prod.fst : Ω × (ℕ → ℝ) → Ω)) ≤ (inferInstance : MeasurableSpace (Ω × (ℕ → ℝ))) := by
    rw [hbot]; exact bot_le
  have hT : ∀ n, Supp8.Q3Stop.IsKernelStop ((⊥ : MeasurableSpace Ω).comap Prod.fst) (P.prod P₀) (Prod.fst ⁻¹' (univ : Set Ω))
      (fun t p => Q t p.1) (fun i t p => geomLW Q xL i t p.1) (fun j t p => geomRW Q xR j t p.1) (fun p => Z p.1)
      (fun p => (ρ n fun u => Q u p.1 : WithTop ℝ≥0)) := fun n =>
    Supp8.Q3Stop.isKernelStop_of_pathRule (ε := Unit) (rec := fun _ => ()) (ρ := fun x => ρ n x.2) hle
      (@measurable_const _ _ _ ((⊥ : MeasurableSpace Ω).comap Prod.fst) _) ((hρm n).comp measurable_snd) (fun _ x y h => hρ n x y h)
      (fun t => (hQm t).comp measurable_fst) (@MeasurableSet.univ _ ((⊥ : MeasurableSpace Ω).comap Prod.fst))
      ((ae_fst_of_ae (P₀ := P₀) hρl).mono fun _ h _ => h n)
  have hcont : ∀ᵐ ω ∂P, ω ∈ (univ : Set Ω) → Z ω ≠ ⊤ → ContinuousOn (Q · ω) (Iic (Z ω).toNNReal) ∧
      (∀ i, ContinuousOn (geomLW Q xL i · ω) (Iic (Z ω).toNNReal)) ∧ ∀ j, ContinuousOn (geomRW Q xR j · ω) (Iic (Z ω).toNNReal) :=
    ae_of_all _ fun ω _ _ => ⟨(hc ω).continuousOn, fun i => (isForcePath_geomLW hc xL ω i).1.continuousOn,
      fun j => (isForcePath_geomRW hc xR ω j).1.continuousOn⟩
  have hK := Supp8.Q3Stop.ae_isStoppedHullCoupling_kk_prod (P₀ := P₀) (F := univ) (ΘL := xL) (ΘR := xR) hE hcont hf
    (h0.mono fun _ h _ => ENNReal.coe_pos.2 h) (𝓗' := 𝓗) bot_le hWa hVLa hVRa hlaw hmem hT (fun p => hρo _)
    ((ae_fst_of_ae (P₀ := P₀) hρl).mono fun _ h _ => h) ((ae_fst_of_ae (P₀ := P₀) hρt).mono fun _ h _ => h)
  obtain ⟨p₀, hp₀⟩ := hK.exists
  obtain ⟨𝓕', W', VL', VR', B', hSC, hag, hfrz⟩ := hp₀ (mem_univ _)
  have hν : condExpKernel (P.prod P₀) ((⊥ : MeasurableSpace Ω).comap Prod.fst) p₀ = P.prod P₀ := by
    rw [hbot]; exact InteractingSLE.Theorem14.GW1.condExpKernel_bot_apply _ _
  rw [hν] at hSC hag hfrz
  have hRe : ∀ᵐ p ∂(P.prod P₀), Z p.1 = R (killedHistory W' VL' VR' (fun p => Z p.1) p) := by
    filter_upwards [hag, ae_fst_of_ae (P₀ := P₀) hR] with p hp hRp
    have he : Exist.AgreeBefore (fun t (p : Ω × (ℕ → ℝ)) => Q t p.1) W' (fun i t p => geomLW Q xL i t p.1) VL'
        (fun j t p => geomRW Q xR j t p.1) VR' (fun p => Z p.1) (fun p => Z p.1) p :=
      ⟨rfl, fun t ht => ⟨(hp t ht.le).1, fun i => (hp t ht.le).2.1 i, fun j => (hp t ht.le).2.2 j⟩⟩
    rw [Exist.killedHistory_eq_of_agreeBefore he]
    exact hRp
  obtain ⟨C, mC, K, hKm, 𝓕'', W'', VL'', VR'', B'', ζ', hC, hag'⟩ := Aux54.stoppedHullExtendRStatement hq w.xL w.xR w.ρL w.ρR hw R hRm hRg
    (P.prod P₀) 𝓕' W' VL' VR' B' (fun p => Z p.1) (fun p => f p.1) hSC hRe (Aux54.isRegularStop_of_frozen hSC hfrz)
  have hend := stage_eq hq hw hC
  have h5 : ∀ᵐ p ∂((P.prod P₀) ⊗ₘ K), (stg q w (f p.1.1)).generated ∧ Z p.1.1 ≤ (stg q w (f p.1.1)).life ∧
      Continuous (stg q w (f p.1.1)).W ∧ (stg q w (f p.1.1)).W 0 = 0 ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < Z p.1.1 → (stg q w (f p.1.1)).W t = W' t p.1) ∧ graphPath q w (f p.1.1) = (stg q w (f p.1.1)).path := by
    filter_upwards [hend, hag'] with p ⟨e1, e2, e3, e4, e5, e6⟩ ⟨e7, e8⟩
    exact ⟨e1, e2 ▸ e7, e3, e4, fun t ht => (e5 t (ht.trans_le e7)).trans (e8 t ht.le (ht.trans_le e7)).1, e6⟩
  have h6 : ∀ᵐ x ∂(P.prod P₀), (stg q w (f x.1)).generated ∧ Z x.1 ≤ (stg q w (f x.1)).life ∧
      Continuous (stg q w (f x.1)).W ∧ (stg q w (f x.1)).W 0 = 0 ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < Z x.1 → (stg q w (f x.1)).W t = W' t x) ∧ graphPath q w (f x.1) = (stg q w (f x.1)).path := by
    filter_upwards [Measure.ae_ae_of_ae_compProd h5] with x hx
    exact hx.exists.choose_spec
  refine ae_of_ae_fst (P₀ := P₀) ?_
  filter_upwards [h6, hag] with x ⟨e1, e2, e3, e4, e5, e6⟩ e7
  exact ⟨e1, e2, e3, e4, fun t ht => (e5 t (ENNReal.coe_lt_coe.2 ht)).trans (e7 t (ENNReal.coe_le_coe.2 ht.le)).1, e6⟩

end

/-- **Up to the stop the path is the trace of the stage of the field**, from the three parts. -/
theorem stop_read (hB : CapStep) (hT : ThrStep) (hD : RuleStep) {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {c : Ω → ℝ≥0} {q : ℝ} {w : Word}
    {f : Ω → HField} {W : ℕ → Ω → ℝ} {F : Set ℂ} (h : Alive P 𝒢 B τ X c q w f W F) :
    ∀ᵐ ω ∂P, Reads q w (f ω) (X ω) (c ω) (stg q w (f ω)) := by
  obtain ⟨𝓗, Q, V, hC⟩ := hB P 𝒢 B τ X c q w f W F h
  set g : Ω → HField := h.meas.mk f with hg
  have hgm : Measurable g := h.meas.measurable_mk
  have hfg : f =ᵐ[P] g := h.meas.ae_eq_mk
  have hF0 : (0 : ℂ) ∉ F := fun h0 => by
    obtain ⟨ω, h1, h2⟩ := (h.hit.and h.pos).exists
    have h3 : firstAt F (X ω) ≤ ((0 : ℝ≥0) : ℝ≥0∞) :=
      sInf_le (mem_image_of_mem _ (show (X ω).η 0 ∈ F by rw [(h.val ω).2.1]; exact h0))
    rw [← h1, ENNReal.coe_le_coe] at h3
    exact absurd h2 (not_lt.2 h3)
  obtain ⟨R, ρ, hRm, hRg, hρm, hρ, hρo, hρf, hD⟩ := hD F w.left.length w.right.length h.closed hF0
  have hD' : ∀ᵐ ω ∂P, (∀ n, ρ n (fun u => Q u ω) < V ω) ∧ Tendsto (fun n => ρ n fun u => Q u ω) atTop (𝓝 (V ω : ℝ≥0∞)) ∧
      (V ω : ℝ≥0∞) = R (killedHistory Q (geomLW Q fun _ => w.xL) (geomRW Q fun _ => w.xR) (fun ω => (V ω : ℝ≥0∞)) ω) := by
    filter_upwards [h.hit, h.pos, hC.hull, hC.ends] with ω h1 h2 h3 h4
    obtain ⟨e1, e2, e3⟩ := hD (X ω) (c ω) (fun u => Q u ω) (h.val ω) (h.inj ω) h2 h1 (hC.zero ω) (hC.cont ω) h3
    rw [h4]
    refine ⟨e1, e2, (e3 (fun i u => geomLW Q (fun _ => w.xL) i u ω) fun j u => geomRW Q (fun _ => w.xR) j u ω).trans (congrArg R ?_)⟩
    simp only [killedHistory, h4]
  have hV0 : ∀ᵐ ω ∂P, 0 < V ω := by
    filter_upwards [h.pos, hC.ends] with ω h1 h2
    rw [h2, ← N29_4Fin.cap_zero (h.val ω)]
    exact N29_8Fin.cap_strict (h.val ω) (h.inj ω) h1
  have hthr : ∀ᵐ ω ∂P, (V ω : ℝ≥0∞) ≤ thr w.ρL w.ρR Q (fun _ => w.xL) (fun _ => w.xR) ω := by
    filter_upwards [hC.hull, hC.ends, h.safe] with ω h1 h2 h3
    rw [h2]
    exact hT (X ω) w (c ω) (fun u => Q u ω) (h.val ω) (h.inj ω) h.ready (hC.zero ω) (hC.cont ω) h1 h3
  have hcongr : ∀ (D : Set Ω) (φ : HTest), ∫ ω in D, Complex.exp (Complex.I * (g ω φ : ℂ)) ∂P =
      ∫ ω in D, Complex.exp (Complex.I * (f ω φ : ℂ)) ∂P := fun D φ =>
    integral_congr_ae (ae_restrict_of_ae (hfg.mono fun ω h => by simp only [h]))
  have key := extend h.flow.1 h.ready.1 hgm (fun φ => (h.int φ).congr (hfg.mono fun ω h => by simp only [h])) hC.zero hC.cont hC.adapted hC.stop hV0
    (fun ψ u D h1 h2 => (hcongr D ψ).trans (hC.law ψ u D h1 h2))
    (fun s Fb h1 D h2 h3 a b => by rw [hcongr, hcongr]; exact hC.members s Fb h1 D h2 h3 a b) hthr hRm hRg (hD'.mono fun _ h => h.2.2)
    hρm hρ hρo hρf (hD'.mono fun _ h => h.1) (hD'.mono fun _ h => h.2.1)
  filter_upwards [key, hfg, hC.ends, hC.hull, h.pos] with ω ⟨e1, e2, e3, e4, e5, e6⟩ e7 e8 e9 e10
  rw [e8] at e2 e5
  rw [e7]
  exact ⟨e1, e3, e4, e6, e2, eta_eq (h.val ω) (h.inj ω) e10 (hC.zero ω) (hC.cont ω) e9 e1 e3 e4 e2 e5⟩

end IGBlueprint.Lib.N79_1RulWst
