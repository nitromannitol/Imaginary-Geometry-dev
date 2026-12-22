import IGBlueprint.Lib.N27_3ShoreMeas
import IGBlueprint.Lib.N27_4_CutRestart
import IGBlueprint.Lib.N4_6Ver
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N7_4ActiveFresh

/-!
# The law of the active field of a shore (node 27.3)

Given the record of one side arm at a fixed capacity, the active field of a
surviving record has the field law of the active word.  This is the Markov
property at a constant time in the canonical model of the coupling,
transported to the law of the steps field.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Gen
open InteractingSLE.LocalExt InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12
open InteractingSLE.Sec7

/-- Kernel integrals over a set of the past are probabilities of joint events. -/
private theorem setLIntegral_condExpKernel {Ω Y : Type} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    [IsFiniteMeasure P] (hm : m ≤ mΩ) {G : Ω → Y} (hG : Measurable G) {E : Set Ω}
    (hE : MeasurableSet[m] E) {B : Set Y} (hB : MeasurableSet B) :
    ∫⁻ ω in E, condExpKernel P m ω (G ⁻¹' B) ∂P = P (E ∩ G ⁻¹' B) := by
  have hT : MeasurableSet (G ⁻¹' B) := hG hB
  have hd : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    Measurable.prodMk (measurable_id'' hm) measurable_id
  have h1 : ((P.trim hm) ⊗ₘ condExpKernel P m) (E ×ˢ (G ⁻¹' B)) = P (E ∩ G ⁻¹' B) := by
    rw [compProd_trim_condExpKernel hm, @Measure.map_apply Ω (Ω × Ω) mΩ (m.prod mΩ) P _ hd _
      (MeasurableSet.prod hE hT)]
    rfl
  rw [← h1, Measure.compProd_apply_prod hE hT,
    setLIntegral_trim hm (measurable_condExpKernel hT) hE]

private theorem measurable_keyWord (k : ℝ) (g : GatePair) :
    Measurable (keyWord : ShoreKey k g → Word) := by
  have h : (keyWord : ShoreKey k g → Word) =
      fun K => N2_3KK.wordOf (rwData (recWord k g) (keyVals K)) := rfl
  rw [h]
  exact measurable_wordOf.comp ((measurable_rwData (recWord k g)).comp measurable_keyVals)

/-- The record and the restarted field, as functions of the stage and field. -/
private noncomputable def lawG (k : ℝ) (g : GatePair) (q : ℝ≥0) (p : Stage × HField) : HField :=
  restartField k (p.2, (shoreKey k g p.1 q).1)

private theorem measurable_lawG (k : ℝ) (g : GatePair) (q : ℝ≥0) :
    Measurable (lawG k g q) :=
  (measurable_restartField k).comp (measurable_snd.prodMk
    ((measurable_shoreKey k g q).comp measurable_fst).fst)

/-- The Markov property at the capacity `q` under the coupling of the record word. -/
private theorem coupled_shore {k : ℝ} (hk : 0 < k) (g : GatePair) (q : ℝ≥0)
    (hw : (recWord k g).ordered) :
    IsProbabilityMeasure (coupled k (recWord k g)) ∧
    (∀ᵐ p ∂coupled k (recWord k g), (shoreKey k g p.1 q).2 = true →
      (keyWord (shoreKey k g p.1 q)).ordered) ∧
    ∀ (S : Set (ShoreKey k g)), MeasurableSet S → (∀ x ∈ S, x.2 = true) →
      ∀ (B : Set HField), MeasurableSet B →
        coupled k (recWord k g)
            ((fun p => shoreKey k g p.1 q) ⁻¹' S ∩ lawG k g q ⁻¹' B) =
          ∫⁻ p in (fun p => shoreKey k g p.1 q) ⁻¹' S,
            (keyWord (shoreKey k g p.1 q)).field k B ∂coupled k (recWord k g) := by
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := (recWord k g).ρL) (ρR := (recWord k g).ρR) hk hw
  let π : Measure (XCode (recWord k g).left.length (recWord k g).right.length ×
      LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode (recWord k g).left.length (recWord k g).right.length) ×
    LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin (recWord k g).left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin (recWord k g).right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let ζ (p : Ω) := cζ p.1.down
  let Q : Ω → Stage := stageOfC (recWord k g) W VL VR ζ
  have hC := isOptionalHullCoupling_canon hk hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let J : Ω → Stage × HField := fun ω => (Q ω, (ω.2 : HField))
  have hJ : Measurable J := (measurable_stageOfC hC).prodMk measurable_snd
  have hlaw : P.map J = coupled k (recWord k g) :=
    N2_3.isCoupledLaw_unique hk hw (isCoupledLaw_of_coupling hk hw hC) (N4_1.coupled_spec hk hw)
  have hkey : Measurable fun p : Stage × HField => shoreKey k g p.1 q :=
    (measurable_shoreKey k g q).comp measurable_fst
  obtain ⟨K, hKm, hKe, R, hRF, hRY, hRu⟩ := restart_at hk hC hX (fun _ => q)
    (isStoppingTime_const _ _)
  have hQl (ω : Ω) : (Q ω).life = ζ ω := rfl
  have hfl (ω : Ω) : (shoreKey k g (Q ω) q).2 = true ↔ (q : ℝ≥0∞) < ζ ω := by
    simp only [shoreKey, decide_eq_true_eq, hQl]
  have hfacts : ∀ᵐ ω ∂P, (q : ℝ≥0∞) < ζ ω →
      shoreKey k g (Q ω) q = (K ω, true) ∧ (keyWord (shoreKey k g (Q ω) q)).ordered ∧
        R.u ω = keyWord (shoreKey k g (Q ω) q) := by
    filter_upwards [hKe, hRu, ae_good_stageOfC hk hC] with ω hK hu hgd hl
    have hcont := StageLaw.continuous_driveOf (w := recWord k g) (W := W) (VL := VL)
      (VR := VR) (ζ := ζ) ω
    have hW : StageLaw.reg (Q ω).W = (Q ω).W := StageLaw.reg_eq hcont.1
    have hV (s : Side) (i : ℕ) : StageLaw.reg ((Q ω).V s i) = (Q ω).V s i :=
      StageLaw.reg_eq (hcont.2 s i)
    have hat (s : ℝ≥0) (hs : s ≤ q) :
        (StageLaw.reg (Q ω).W s,
          (fun i : Fin (recWord k g).left.length => StageLaw.reg ((Q ω).V .left i) s),
          fun j : Fin (recWord k g).right.length => StageLaw.reg ((Q ω).V .right j) s) =
        (W s ω, (fun i => VL i s ω), fun j => VR j s ω) := by
      have hsl : (s : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hl
      have h3 := hgd.2.2 s hsl
      simp only [hW, hV]
      exact Prod.ext h3.1 (Prod.ext (funext fun i => h3.2.1 i) (funext fun j => h3.2.2 j))
    have hmin (r : ℚ≥0) : min (r : ℝ≥0) q ≤ q := min_le_right _ _
    have hkeyeq : shoreKey k g (Q ω) q = (K ω, true) := by
      refine Prod.ext ?_ ((hfl ω).2 hl)
      rw [hK hl]
      refine Prod.ext rfl (funext fun r => ?_)
      have hst : stopAt (fun _ : Ω => (q : WithTop ℝ≥0)) r ω = min (r : ℝ≥0) q :=
        stopAt_of_eq_coe (τ := fun _ : Ω => (q : WithTop ℝ≥0)) (ω := ω) (s := q) rfl r
      change _ = completedState W VL VR ζ (stopAt (fun _ : Ω => (q : WithTop ℝ≥0)) r ω) ω
      rw [hst]
      have hsl : ((min (r : ℝ≥0) q : ℝ≥0) : ℝ≥0∞) < ζ ω :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hmin r)) hl
      rw [completedState, if_pos hsl]
      exact hat _ (hmin r)
    have hword : keyWord (shoreKey k g (Q ω) q) = (Q ω).reword (recWord k g) q := by
      have hn : min ((⌈q⌉₊ : ℚ≥0) : ℝ≥0) q = q := by
        refine min_eq_right ?_
        rw [NNRat.cast_natCast]
        exact Nat.le_ceil q
      have hvals : keyVals (shoreKey k g (Q ω) q) =
          (StageLaw.reg (Q ω).W q,
            (fun i : Fin (recWord k g).left.length => StageLaw.reg ((Q ω).V .left i) q),
            fun j : Fin (recWord k g).right.length => StageLaw.reg ((Q ω).V .right j) q) := by
        have ht : keyTime (shoreKey k g (Q ω) q) = q := rfl
        unfold keyVals
        rw [ht]
        change (StageLaw.reg (Q ω).W (min ((⌈q⌉₊ : ℚ≥0) : ℝ≥0) q),
          (fun i : Fin (recWord k g).left.length =>
            StageLaw.reg ((Q ω).V .left i) (min ((⌈q⌉₊ : ℚ≥0) : ℝ≥0) q)),
          fun j : Fin (recWord k g).right.length =>
            StageLaw.reg ((Q ω).V .right j) (min ((⌈q⌉₊ : ℚ≥0) : ℝ≥0) q)) = _
        rw [hn]
      simp only [keyWord, hvals, hW, hV]
      rfl
    have hord : (keyWord (shoreKey k g (Q ω) q)).ordered := by
      rw [hword]
      exact N27_4.ordered_reword_of_good (B := fun t p => cb p.1.down t) hgd hl
    refine ⟨hkeyeq, hord, ?_⟩
    rw [hu hl]
    have h3 := hat q le_rfl
    have hvals : keyVals (shoreKey k g (Q ω) q) = drivingState W VL VR q ω := by
      rw [hkeyeq]
      have ht : keyTime (K ω, true) = q := by
        rw [← hkeyeq]
        rfl
      unfold keyVals
      rw [ht, hK hl]
      have hn : min ((⌈q⌉₊ : ℚ≥0) : ℝ≥0) q = q := by
        refine min_eq_right ?_
        rw [NNRat.cast_natCast]
        exact Nat.le_ceil q
      have hst : stopAt (fun _ : Ω => (q : WithTop ℝ≥0)) (⌈q⌉₊ : ℚ≥0) ω = q := by
        rw [stopAt_of_eq_coe (τ := fun _ : Ω => (q : WithTop ℝ≥0)) (ω := ω) (s := q) rfl, hn]
      change completedState W VL VR ζ
        (stopAt (fun _ : Ω => (q : WithTop ℝ≥0)) (⌈q⌉₊ : ℚ≥0) ω) ω = _
      rw [hst, completedState, if_pos hl]
    change N2_3KK.wordOf (rwData (recWord k g) (drivingState W VL VR q ω)) =
      N2_3KK.wordOf (rwData (recWord k g) (keyVals (shoreKey k g (Q ω) q)))
    rw [hvals]
  refine ⟨?_, ?_, fun S hS hSt B hB => ?_⟩
  · rw [← hlaw]
    exact ⟨by rw [Measure.map_apply hJ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  · rw [← hlaw, ae_map_iff hJ.aemeasurable]
    · filter_upwards [hfacts] with ω h h2
      exact (h ((hfl ω).1 h2)).2.1
    · have h1 : MeasurableSet {p : Stage × HField | (shoreKey k g p.1 q).2 = true} :=
        hkey.snd (measurableSet_singleton true)
      have h2 : MeasurableSet {p : Stage × HField | (keyWord (shoreKey k g p.1 q)).ordered} :=
        ((measurable_keyWord k g).comp hkey) N7_4.measurableSet_ordered_word
      have h3 : {p : Stage × HField | (shoreKey k g p.1 q).2 = true →
          (keyWord (shoreKey k g p.1 q)).ordered} =
          {p | (shoreKey k g p.1 q).2 = true}ᶜ ∪
            {p | (keyWord (shoreKey k g p.1 q)).ordered} := by
        ext p
        simp only [mem_setOf_eq, mem_union, mem_compl_iff]
        exact imp_iff_not_or
      rw [h3]
      exact h1.compl.union h2
  · have hA : MeasurableSet ((fun p : Stage × HField => shoreKey k g p.1 q) ⁻¹' S) := hkey hS
    have hfield : Measurable fun p : Stage × HField =>
        (keyWord (shoreKey k g p.1 q)).field k B :=
      (N7_3Base.measurable_word_field_apply hk hB).comp ((measurable_keyWord k g).comp hkey)
    rw [← hlaw, Measure.map_apply hJ (hA.inter (measurable_lawG k g q hB)),
      setLIntegral_map hA hfield hJ]
    let E : Set Ω := {ω | (K ω, true) ∈ S} ∩ R.F
    have hE : MeasurableSet[(isStoppingTime_const (drivingFiltration P hX) q).measurableSpace] E :=
      (show MeasurableSet[(isStoppingTime_const (drivingFiltration P hX) q).measurableSpace]
        {ω | (K ω, true) ∈ S} from
        (hKm.prodMk measurable_const) hS).inter R.mF
    have hEA : ∀ᵐ ω ∂P, (ω ∈ J ⁻¹' ((fun p => shoreKey k g p.1 q) ⁻¹' S) ↔ ω ∈ E) := by
      filter_upwards [hfacts] with ω h
      constructor
      · intro hx
        have hx' : shoreKey k g (Q ω) q ∈ S := hx
        have hl := (hfl ω).1 (hSt _ hx')
        refine ⟨?_, ?_⟩
        · show (K ω, true) ∈ S
          rwa [← (h hl).1]
        · rw [hRF]
          exact hl
      · rintro ⟨hx, hl⟩
        rw [hRF] at hl
        show shoreKey k g (Q ω) q ∈ S
        rw [(h hl).1]
        exact hx
    have hAE : J ⁻¹' ((fun p => shoreKey k g p.1 q) ⁻¹' S) =ᵐ[P] E :=
      Filter.eventuallyEq_set.2 hEA
    have h1 : P (J ⁻¹' ((fun p => shoreKey k g p.1 q) ⁻¹' S ∩ lawG k g q ⁻¹' B)) =
        P (E ∩ R.Y ⁻¹' (Prod.snd ⁻¹' B)) := by
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [hfacts, hEA] with ω h he
      have hsnd (hx : ω ∈ E) : lawG k g q (J ω) = (R.Y ω).2 := by
        have hl : (q : ℝ≥0∞) < ζ ω := by
          have := hx.2
          rwa [hRF] at this
        rw [hRY]
        change restartField k (ω.2, (shoreKey k g (Q ω) q).1) = restartField k (ω.2, K ω)
        rw [(h hl).1]
      constructor
      · rintro ⟨hx, hy⟩
        have hx' := he.1 hx
        refine ⟨hx', ?_⟩
        show (R.Y ω).2 ∈ B
        rw [← hsnd hx']
        exact hy
      · rintro ⟨hx, hy⟩
        refine ⟨he.2 hx, ?_⟩
        show lawG k g q (J ω) ∈ B
        rw [hsnd hx]
        exact hy
    rw [h1, setLIntegral_congr hAE,
      ← setLIntegral_condExpKernel R.le R.mY (hE) (measurable_snd hB)]
    refine setLIntegral_congr_fun_ae (R.le _ hE) ?_
    filter_upwards [R.law, hfacts] with ω hlawω h hx
    have hl : (q : ℝ≥0∞) < ζ ω := by
      have := hx.2
      rwa [hRF] at this
    have hord : (R.u ω).ordered := by
      rw [(h hl).2.2]
      exact (h hl).2.1
    have h2 := hlawω hx.2 hord
    rw [← Measure.map_apply R.mY (measurable_snd hB), h2,
      ← Measure.map_apply measurable_snd hB, N37_3.paired_snd hk hord, (h hl).2.2]

/-- A conditional law is identified from the joint probabilities of the
record and the transformed variable. -/
private theorem ae_condDistrib_map {H X K : Type} [MeasurableSpace H] [StandardBorelSpace H]
    [Nonempty H] [MeasurableSpace X] [MeasurableSpace K] (μ : Measure H) [IsFiniteMeasure μ]
    (Rd : H → X) (hRd : Measurable Rd) (Kh : H → K) (hKh : Measurable Kh)
    (enc : K → X) (henc : Measurable enc) (dec : X → K) (hdecm : Measurable dec)
    (hRe : ∀ h, Rd h = enc (Kh h)) (hde : ∀ x, dec (enc x) = x)
    (act : K × H → H) (hact : Measurable act) (ν : K → Measure H) (hν : Measurable ν)
    (hνp : ∀ x, IsProbabilityMeasure (ν x)) (G : Set K) (hG : MeasurableSet G)
    (hcore : ∀ S : Set K, MeasurableSet S → S ⊆ G → ∀ B : Set H, MeasurableSet B →
      μ {h | Kh h ∈ S ∧ act (Kh h, h) ∈ B} = ∫⁻ h in Kh ⁻¹' S, ν (Kh h) B ∂μ) :
    ∀ᵐ h ∂μ, Kh h ∈ G →
      (condDistrib (id : H → H) Rd μ (Rd h)).map (fun f => act (Kh h, f)) = ν (Kh h) := by
  have hdec (h : H) : dec (Rd h) = Kh h := by rw [hRe, hde]
  have hjm : Measurable fun p : X × H => act (dec p.1, p.2) :=
    hact.comp ((hdecm.comp measurable_fst).prodMk measurable_snd)
  have hactr (r : X) : Measurable fun f : H => act (dec r, f) :=
    hact.comp (measurable_const.prodMk measurable_id)
  have hmapm : Measurable fun r =>
      (condDistrib (id : H → H) Rd μ r).map (fun f => act (dec r, f)) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : (fun r => (condDistrib (id : H → H) Rd μ r).map (fun f => act (dec r, f)) B) =
        fun r => condDistrib (id : H → H) Rd μ r
          (Prod.mk r ⁻¹' ((fun p : X × H => act (dec p.1, p.2)) ⁻¹' B)) := by
      funext r
      rw [Measure.map_apply (hactr r) hB]
      rfl
    rw [h1]
    exact Kernel.measurable_kernel_prodMk_left (hjm hB)
  let κ : Kernel X H :=
    ⟨fun r => (condDistrib (id : H → H) Rd μ r).map (fun f => act (dec r, f)), hmapm⟩
  let η : Kernel X H := ⟨fun r => ν (dec r), hν.comp hdecm⟩
  haveI : IsMarkovKernel κ := ⟨fun r => ⟨by
    change (condDistrib (id : H → H) Rd μ r).map (fun f => act (dec r, f)) univ = 1
    rw [Measure.map_apply (hactr r) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  haveI : IsMarkovKernel η := ⟨fun r => hνp (dec r)⟩
  set lam : Measure X := μ.map Rd with hlam
  haveI : IsFiniteMeasure lam := ⟨by
    rw [hlam, Measure.map_apply hRd MeasurableSet.univ, preimage_univ]
    exact measure_lt_top _ _⟩
  set A : Set X := dec ⁻¹' G with hAdef
  have hA : MeasurableSet A := hdecm hG
  have hcomp : (lam.restrict A) ⊗ₘ κ = (lam.restrict A) ⊗ₘ η := by
    refine Measure.ext_prod fun {S B} hS hB => ?_
    have hSA : MeasurableSet (S ∩ A) := hS.inter hA
    rw [Measure.compProd_apply_prod hS hB, Measure.compProd_apply_prod hS hB,
      Measure.restrict_restrict hS]
    set S' : Set K := enc ⁻¹' S ∩ G with hS'def
    have hS' : MeasurableSet S' := (henc hS).inter hG
    have hmem (h : H) : Rd h ∈ S ∩ A ↔ Kh h ∈ S' := by
      rw [hS'def, hAdef]
      simp only [mem_inter_iff, mem_preimage, hdec]
      rw [hRe]
    have hpre : Rd ⁻¹' (S ∩ A) = Kh ⁻¹' S' := by
      ext h
      exact hmem h
    set T : Set (X × H) := {p | p.1 ∈ S ∩ A ∧ act (dec p.1, p.2) ∈ B} with hTdef
    have hT : MeasurableSet T := (measurable_fst hSA).inter (hjm hB)
    have hjoint : ∫⁻ r in S ∩ A, κ r B ∂lam =
        μ {h | Kh h ∈ S' ∧ act (Kh h, h) ∈ B} := by
      have h1 := compProd_map_condDistrib (X := Rd) (Y := (id : H → H)) (μ := μ)
        hRd.aemeasurable aemeasurable_id
      have h2 := congrArg (fun m : Measure (X × H) => m T) h1
      rw [Measure.map_apply (hRd.prodMk measurable_id) hT, Measure.compProd_apply hT] at h2
      have h3 : (fun h => (Rd h, id h)) ⁻¹' T = {h | Kh h ∈ S' ∧ act (Kh h, h) ∈ B} := by
        ext h
        simp only [hTdef, mem_preimage, mem_setOf_eq, id_eq, hmem, hdec]
      rw [h3] at h2
      rw [← h2, ← lintegral_indicator hSA]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ S ∩ A
      · rw [indicator_of_mem hr]
        change (condDistrib (id : H → H) Rd μ r).map (fun f => act (dec r, f)) B = _
        rw [Measure.map_apply (hactr r) hB]
        congr 1
        ext f
        exact ⟨fun hf => ⟨hr, hf⟩, fun hf => hf.2⟩
      · rw [indicator_of_notMem hr]
        have : Prod.mk r ⁻¹' T = ∅ := by
          ext f
          exact ⟨fun hf => hr hf.1, fun hf => hf.elim⟩
        rw [this, measure_empty]
    rw [hjoint, hcore S' hS' inter_subset_right B hB]
    have hf : Measurable fun r => ν (dec r) B :=
      (Measure.measurable_coe hB).comp (hν.comp hdecm)
    change _ = ∫⁻ r in S ∩ A, ν (dec r) B ∂lam
    rw [hlam, setLIntegral_map hSA hf hRd, hpre]
    refine setLIntegral_congr_fun (hKh hS') fun h _ => ?_
    rw [hdec]
  have hae : ∀ᵐ r ∂lam.restrict A, κ r = η r := Kernel.ae_eq_of_compProd_eq hcomp
  have hae' : ∀ᵐ h ∂μ, Rd h ∈ A → κ (Rd h) = η (Rd h) :=
    ae_of_ae_map hRd.aemeasurable ((ae_restrict_iff' hA).1 hae)
  filter_upwards [hae'] with h h1 hh
  have h3 := h1 (show dec (Rd h) ∈ G by rw [hdec]; exact hh)
  change (condDistrib (id : H → H) Rd μ (Rd h)).map (fun f => act (dec (Rd h), f)) =
    ν (dec (Rd h)) at h3
  rwa [hdec] at h3

/-- **The active field of a surviving record has the field law of the active word.** -/
theorem shore_law {k : ℝ} (hk : 0 < k) (g : GatePair) (hg : g.valid k) (q : ℝ≥0) :
    ∀ᵐ h ∂g.steps.law, Alive k g q h →
      ∃ _ : IsProbabilityMeasure g.steps.law,
        (keyWord (shoreKey k g (recStage k g h) q)).ordered ∧
        (condDistrib (id : HField → HField) (shoreR k g q) g.steps.law (shoreR k g q h)).map
            (keyAct (shoreKey k g (recStage k g h) q)) =
          (keyWord (shoreKey k g (recStage k g h) q)).field k := by
  have hw : (recWord k g).ordered := N5_2.word_ordered g.steps k g.x g.α
  obtain ⟨hcp, hco, hcS⟩ := coupled_shore hk g q hw
  have hJg : Measurable fun h => (recStage k g h, startField k g.x g.α h) :=
    (measurable_recStage_start k g).prodMk (measurable_startField k g.x g.α)
  have hJlaw : g.steps.law.map (fun h => (recStage k g h, startField k g.x g.α h)) =
      coupled k (recWord k g) := by
    have hF := N62_4.uniformStageGraph_law hk hw
    have hfl : startField k g.x g.α = Exist.flowField g.x (g.α * chi k) := by
      funext h
      exact N42_1Translation.pullAdd_translate _ _ _
    have h2 : g.steps.law.map (startField k g.x g.α) = (recWord k g).field k := by
      rw [hfl]
      exact N42_1WordField.word_flow_field_law hg.1 hk g.x g.α
    have h3 : (fun h => (recStage k g h, startField k g.x g.α h)) =
        (fun f => (N62_4.uniformStageGraph ((k, recWord k g), f), f)) ∘
          startField k g.x g.α := rfl
    rw [h3, ← AEMeasurable.map_map_of_aemeasurable (h2.symm ▸ hF.1)
      (measurable_startField k g.x g.α).aemeasurable, h2]
    exact hF.2
  have hμp : IsProbabilityMeasure g.steps.law := by
    constructor
    have h1 : (g.steps.law.map (fun h => (recStage k g h, startField k g.x g.α h))) univ = 1 := by
      rw [hJlaw]
      exact hcp.measure_univ
    rwa [Measure.map_apply hJg MeasurableSet.univ, preimage_univ] at h1
  haveI := hμp
  have hKh : Measurable fun h => shoreKey k g (recStage k g h) q :=
    (measurable_shoreKey k g q).comp (measurable_recStage_start k g)
  have hact : Measurable fun p : ShoreKey k g × HField => keyAct p.1 p.2 :=
    measurable_keyAct_joint
  have hν : Measurable fun K : ShoreKey k g => (keyWord K).field k := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    exact (N7_3Base.measurable_word_field_apply hk hB).comp (measurable_keyWord k g)
  have hνp (K : ShoreKey k g) : IsProbabilityMeasure ((keyWord K).field k) := by
    unfold Word.field
    exact N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm
      ((N7_3Base.continuousOn_word_mean hk _).locallyIntegrableOn
        QuantumZipper.isOpen_H.measurableSet)
  have hcore : ∀ S : Set (ShoreKey k g), MeasurableSet S → S ⊆ {x | x.2 = true} →
      ∀ B : Set HField, MeasurableSet B →
      g.steps.law {h | shoreKey k g (recStage k g h) q ∈ S ∧
          keyAct (shoreKey k g (recStage k g h) q) h ∈ B} =
        ∫⁻ h in (fun h => shoreKey k g (recStage k g h) q) ⁻¹' S,
          (keyWord (shoreKey k g (recStage k g h) q)).field k B ∂g.steps.law := by
    intro S hS hSG B hB
    have hfield : Measurable fun p : Stage × HField =>
        (keyWord (shoreKey k g p.1 q)).field k B :=
      (N7_3Base.measurable_word_field_apply hk hB).comp
        ((measurable_keyWord k g).comp ((measurable_shoreKey k g q).comp measurable_fst))
    have hkeyS : MeasurableSet ((fun p : Stage × HField => shoreKey k g p.1 q) ⁻¹' S) :=
      ((measurable_shoreKey k g q).comp measurable_fst) hS
    have htr := hcS S hS (fun x hx => hSG hx) B hB
    rw [← hJlaw, Measure.map_apply hJg (hkeyS.inter (measurable_lawG k g q hB)),
      setLIntegral_map hkeyS hfield hJg] at htr
    exact htr
  have hae := ae_condDistrib_map g.steps.law (shoreR k g q) (measurable_shoreR k g q)
    (fun h => shoreKey k g (recStage k g h) q) hKh (keyEnc k g)
    (measurableEmbedding_keyEnc k g).measurable (keyDec k g) (measurable_keyDec k g)
    (fun _ => rfl) (keyDec_keyEnc k g) (fun p => keyAct p.1 p.2) hact
    (fun K => (keyWord K).field k) hν hνp {x | x.2 = true}
    (measurable_snd (measurableSet_singleton true)) hcore
  have hord : ∀ᵐ h ∂g.steps.law, (shoreKey k g (recStage k g h) q).2 = true →
      (keyWord (shoreKey k g (recStage k g h) q)).ordered := by
    rw [← hJlaw] at hco
    exact ae_of_ae_map hJg.aemeasurable hco
  filter_upwards [hae, hord] with h h1 h2 halive
  have hflag : (shoreKey k g (recStage k g h) q).2 = true := decide_eq_true halive
  exact ⟨hμp, h2 hflag, h1 hflag⟩

end IGBlueprint.Lib.N27_3
