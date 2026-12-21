import IGBlueprint.Lib.N4_1BoundedRecordInnovations
import IGBlueprint.Lib.N4_1RecordImageStage
import IGBlueprint.Lib.N4_1RecordPathConditions
import IGBlueprint.Lib.N4_1ReferenceLocalRecord
import IGBlueprint.Lib.N4_1RecordSuccessFamily
import IGBlueprint.Lib.N4_1RecordSuccessCompare
import IGBlueprint.Lib.N4_1ClosedRecordProcess
import IGBlueprint.Lib.N4_1GeneratedRecordProtection
import IGBlueprint.Lib.N4_1ClosedCapObservation
import IGBlueprint.Lib.N4_1LocalizedLaw

/-! One bounded local comparison produces the genuine common reference
law and a reference record agreeing with the original driver through
the local stop, with full record agreement on successful completion. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W β : ℝ≥0 → Ω → ℝ} {T τ : Ω → ℝ≥0} {X : Ω → Stage}

set_option maxHeartbeats 1100000 in
theorem launch_local_comparison {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    {q : ℝ} (hq : 0<q)
    {nL nR : ℕ} (eL : nL≤A.word.left.length) (eR : nR≤A.word.right.length)
    (hXL : ∀ i : Fin nL, A.word.xL (Fin.castLE eL i)∈Icc (A.wall L) 0)
    (hXR : ∀ i : Fin nR, A.word.xR (Fin.castLE eR i)∈Icc 0 (A.wall R))
    (hLo : ∀ i, i∉range (Fin.castLEEmb eL) → A.word.xL i≤A.wall L)
    (hRo : ∀ i, i∉range (Fin.castLEEmb eR) → A.wall R≤A.word.xR i)
    (hWord : (prefixWord A.word eL eR (initialRealChart (A.wall x)
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))).ordered)
    (hX : ∀ ω, (X ω).generated ∧ (X ω).toDrive.frozen A.word)
    (hp : ∀ ω, IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR (X ω).W
      (fun i => (X ω).toDrive.left A.word i) (fun j => (X ω).toDrive.right A.word j) (β · ω) (X ω).life)
    (hT : ∀ ω, 0<T ω) (hTl : ∀ ω, (T ω:ℝ≥0∞)≤(X ω).life)
    (hbefore : ∀ ω t, t<T ω → pt ((X ω).η t)∉A.embed '' N.inner.edge.trace)
    (hterminal : ∀ ω, (T ω:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η (T ω))∈A.embed '' N.inner.edge.trace)
    (hW : Adapted F W) (hWc : ∀ ω, Continuous (W · ω))
    (hWe : ∀ ω, EqOn (W · ω) (X ω).W (Icc 0 (T ω)))
    (hβ : IsFilteredBrownianReal F β P) (hβc : ∀ ω, Continuous (β · ω))
    (hτ : IsStoppingTime F (fun ω => (τ ω:WithTop ℝ≥0)))
    (hτpos : ∀ ω, 0<τ ω) (hτT : ∀ ω, τ ω≤T ω)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => W t.toNNReal ω) (τ ω)
      (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))
    {B₀ : ℝ} (hB₀ : 1≤B₀) (hτB : ∀ ω, (τ ω:ℝ)≤B₀)
    (hbound : ∀ ω t, t≤τ ω →
      recordControlEnvelope q (A.wall x) (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))
        A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR)
        (W · ω) (τ ω) t≤B₀) :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
      ∃ Y : Ω → Stage, Measurable Y ∧ HasLawOn Q (Stage.path ∘ Y) (chordal q u) ∧
        ∀ᵐ ω ∂Q, let d := referenceRecord N (targetPhysicalChart A x φ) (Y ω).path
          ∃ z : Stage, z.generated ∧ Continuous z.W ∧ z.W 0=0 ∧ 0<z.life ∧ z.life≠⊤ ∧
          (∀ t : ℝ≥0, z.life≤t → z.W t=z.W z.life.toNNReal) ∧
          z.path=launchRecordMap N A d ∧ z.path.trace⊆pt '' launchClosedCap N A ∧
          (τ ω:ℝ≥0∞)≤z.life ∧ EqOn (W · ω) z.W (Icc 0 (τ ω)) ∧
          (τ ω=T ω → z.life=T ω ∧ d=A.segment N (X ω).path) := by
  intro K φ u
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨ha,_,hra,hC,hCH,hfill,_,hCU,hclear⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  have hW0 (ω : Ω) : W 0 ω=0 := by
    exact (hWe ω (show (0:ℝ≥0)∈Icc 0 (T ω) from ⟨bot_le,bot_le⟩)).trans (hp ω).1
  have hB (ω : Ω) (t : ℝ≥0) (ht : t≤τ ω) :
      recordInnovation q A.word.xL A.word.ρL A.word.xR A.word.ρR (W · ω) t=β t ω := by
    apply record_innovation_of_stopped_driver hq (hp ω) (hX ω).2.1 (hβc ω)
      (fun i => (hX ω).2.2.1 .left i) (fun j => (hX ω).2.2.1 .right j)
      (hτpos ω) ((ENNReal.coe_le_coe.2 (hτT ω)).trans (hTl ω)) (hWc ω)
      ((hWe ω).mono (Icc_subset_Icc_right (hτT ω))) ⟨bot_le,ht⟩
  have hforces (ω : Ω) := record_closed_forces (hp ω) (hX ω).2.1
    (fun i => (hX ω).2.2.1 .left i) (fun j => (hX ω).2.2.1 .right j)
    (hτpos ω) ((ENNReal.coe_le_coe.2 (hτT ω)).trans (hTl ω)) (hWc ω)
    ((hWe ω).mono (Icc_subset_Icc_right (hτT ω)))
  have hcond (ω : Ω) := record_path_conditions (hp ω) (hX ω).2.1
    (fun i => (hX ω).2.2.1 .left i) (fun j => (hX ω).2.2.1 .right j)
    (hτpos ω) ((ENNReal.coe_le_coe.2 (hτT ω)).trans (hTl ω)) (hWc ω)
    ((hWe ω).mono (Icc_subset_Icc_right (hτT ω)))
  obtain ⟨Q,hQ,M,hM,hMc,hMβ,hGm,hG2,hCross,hsT,hsMon,B,hBm,hBc,hBr,hSstop,hSpos,hInv,hSample⟩ :=
    bounded_record_innovations hW hWc hW0 hτ ha hl hr hra hK hφ p hq
      A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR)
      hXL hXR hLo hRo hA.1.1.2.1 hA.1.1.2.2.2 hβ hβc
      (fun ω t ht => hB ω t ht.2) (fun ω => (hforces ω).1) (fun ω => (hforces ω).2)
      hB₀ hτB hbound
  let I := fun t ω => recordImageClock (A.wall x) K (W · ω) (min t (τ ω))
  have hη (ω : Ω) : IsGeneratingTrace (W · ω) (τ ω) (X ω).η :=
    Sec7.IsGeneratingTrace.congr_lt
      ((hX ω).1.1.mono_horizon ((ENNReal.coe_le_coe.2 (hτT ω)).trans (hTl ω)))
      (fun t ht => hWe ω ⟨bot_le,(ENNReal.coe_lt_coe.1 ht).le.trans (hτT ω)⟩)
  have htrace (ω : Ω) (t : ℝ≥0) (ht : t∈Icc 0 (τ ω)) : (X ω).η t∈launchClosedCap N A := by
    have h := (actual_launch_record_stage hN hA (hX ω).1 (hX ω).2.1 (hT ω) (hTl ω)
      (hbefore ω) (hterminal ω)).2.2.2 t ⟨ht.1,ht.2.trans (hτT ω)⟩
    exact h
  haveI := hQ.isProb
  obtain ⟨Y,hYm,hYlaw,hYa⟩ := record_image_stage hW hWc hW0 hτ hτpos ha hl hr hra hK hC hCH hfill hCU hclear p
    (η:=fun ω => (X ω).η) hη htrace hq A.word eL eR hA.1.1 hXL hXR hLo hRo hWord
    (fun ω => (hforces ω).1) (fun ω => (hforces ω).2)
    (fun ω => (hcond ω).1) (fun ω => (hcond ω).2.1)
    I (fun _ _ => rfl) hsT hsMon B hBm hBc
    (fun ω t ht => by simpa only [I,min_eq_left ht] using hBr ω t ht)
    hSstop (fun ω => hSpos ω (hτpos ω)) hInv hSample
  refine ⟨Q,hQ,Y,hYm,hYlaw,?_⟩
  filter_upwards [hYa] with ω hY
  obtain ⟨hy,hf,hy0,hypos,hylife,hηeq,hkill⟩ := hY
  let s := fun t : ℝ≥0 => ((p ω).s ((p ω).C t)).toNNReal
  obtain ⟨hsc,hsm,hs0,hscoe⟩ := (p ω).image_clock
  have hIeq : (I (τ ω) ω).toNNReal=s (τ ω) := by
    change (recordImageClock (A.wall x) K (W · ω) (min (τ ω) (τ ω))).toNNReal=_
    rw [min_self]
    exact congrArg Real.toNNReal ((p ω).record_image_reads (hWc ω) (hW0 ω) hl hr hra hK hφ
      A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (τ ω) le_rfl).1
  have hS : (s (τ ω):ℝ≥0∞)≤(Y ω).life := hIeq ▸ hylife
  have hkill' (he : τ ω=T ω) (hTl' : (T ω:ℝ≥0∞)=(X ω).life) : (Y ω).life=s (τ ω) := by
    rw [←hIeq]
    exact hkill ((hcond ω).2.2 (by rw [he]; exact hTl'))
  obtain ⟨z,hzg,hzW,hz0,hzp,hzf,hzfr,hzpath,hztrace,hzlife,hzWcon,hzη,hzfull⟩ :=
    reference_local_record hN hA hx hL hLi hRi hRx hK hφ (hX ω).1 (hX ω).2.1 (hp ω).1
      hy hf.1 hy0 (hτpos ω) (hτT ω) (hTl ω) (hbefore ω) (hterminal ω) hsc hsm hs0 hS
      (fun t ht => hηeq t ht.2) hkill'
  exact ⟨z,hzg,hzW,hz0,hzp,hzf,hzfr,hzpath,hztrace,hzlife,
    ((hWe ω).mono (Icc_subset_Icc_right (hτT ω))).trans hzWcon,hzfull⟩

end IGBlueprint.Lib.N4_1


/-! Each actual launch segment is equivalent in law to the physical
record read from the normalized common reference chordal word. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1
open N4_1Cut N4_1Hit

set_option maxHeartbeats 1800000 in
theorem launch_path_ac_reference {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    {q : ℝ} (hq : 0<q) {nL nR : ℕ}
    (eL : nL≤A.word.left.length) (eR : nR≤A.word.right.length)
    (hXL : ∀ i : Fin nL, A.word.xL (Fin.castLE eL i)∈Icc (A.wall L) 0)
    (hXR : ∀ i : Fin nR, A.word.xR (Fin.castLE eR i)∈Icc 0 (A.wall R))
    (hLo : ∀ i, i∉range (Fin.castLEEmb eL) → A.word.xL i≤A.wall L)
    (hRo : ∀ i, i∉range (Fin.castLEEmb eR) → A.wall R≤A.word.xR i)
    (hWord : (prefixWord A.word eL eR (initialRealChart (A.wall x)
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))).ordered)
    {e : Experiment} {X : e.space → Stage} {h : e.space → HField}
    (hCC : CompletedCoupling q A.word e.law X h) :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
    let ν := (chordal q u).map (referenceRecord N (targetPhysicalChart A x φ))
    let μ := e.law.map (fun ω => A.segment N (X ω).path)
    μ≪ν ∧ ν≪μ := by
  intro K φ u ν μ
  obtain ⟨F,B,hC⟩ := hCC.2.1
  haveI := hC.1
  have hE := hC.2.1.1
  let r := N2_2.recordedDrive_of_coupling hC
  obtain ⟨τ₀,hτ₀,ζ,hζ,_,_,_,_,Z,hZm,hGood⟩ := closed_cap_observation_of_coupling hq hN hA hCC r
  have hZm' : Measurable Z := hZm.mono (iSup_le fun n => (hτ₀ n).measurableSpace_le) le_rfl
  obtain ⟨G,hG,hGae,hGgood⟩ := OnGood.exists_good
    (hGood.and (hCC.2.2.and (hE.2.2.2.2.and hE.1.1.cont)))
  let Ω := G
  let P := OnGood.onG e.law G
  haveI := OnGood.isProbabilityMeasure_onG hG hGae
  let F₀ := OnGood.filt (usualAugmentation F e.law) G
  let β := fun t (ω : Ω) => B t ω.1
  let X₀ := fun (ω : Ω) => X ω.1
  let T := fun (ω : Ω) => (ζ ω.1).toNNReal
  let W := fun t ω => (X₀ ω).W (min t (T ω))
  let f := fun (ω : Ω) => Z ω.1
  have hf : Measurable f := hZm'.comp measurable_subtype_coe
  have hX (ω : Ω) : (X₀ ω).generated ∧ (X₀ ω).toDrive.frozen A.word :=
    ⟨(hGgood ω.1 ω.2).2.1.2,(hGgood ω.1 ω.2).2.1.1⟩
  have hp (ω : Ω) := (hGgood ω.1 ω.2).2.2.1
  have hβ : IsFilteredBrownianReal F₀ β P :=
    OnGood.isFilteredBrownianReal_onG hG hGae (Ito.isFilteredBrownianReal_usualAugmentation hE.1)
  have hβc (ω : Ω) : Continuous (β · ω) := (hGgood ω.1 ω.2).2.2.2
  have hζst := Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE r hζ
  have hζG := OnGood.isStoppingTime_filt (G:=G) hζst
  have hBefore := OnGood.adaptedBefore_filt (G:=G)
    (Ito.adaptedBefore_mono (Ito.le_usualAugmentation F e.law) hE.2.1)
  have hζpos (ω : Ω) : 0<ζ ω.1 := (hGgood ω.1 ω.2).1.2.1
  have hζfin (ω : Ω) : ζ ω.1≠⊤ := (hGgood ω.1 ω.2).1.2.2.1
  have hζle (ω : Ω) : ζ ω.1≤(X₀ ω).life := (hGgood ω.1 ω.2).1.2.2.2.1
  have hTl (ω : Ω) : (T ω:ℝ≥0∞)≤(X₀ ω).life := by rw [T,ENNReal.coe_toNNReal (hζfin ω)]; exact hζle ω
  obtain ⟨hTstop,hTpos,hW,hWc⟩ := closed_record_process hBefore hζG hζle hζpos hζfin
    (fun ω => (hX ω).2.1)
  have hWe (ω : Ω) : EqOn (W · ω) (X₀ ω).W (Icc 0 (T ω)) :=
    fun t ht => by simp only [W,min_eq_left ht.2]
  have hW0 (ω : Ω) : W 0 ω=0 := (hWe ω ⟨bot_le,bot_le⟩).trans (hp ω).1
  have hf_eq (ω : Ω) : f ω=A.segment N (X₀ ω).path := (hGgood ω.1 ω.2).1.2.2.2.2.1
  have hbefore (ω : Ω) (t : ℝ≥0) (ht : t<T ω) :
      pt ((X₀ ω).η t)∉A.embed '' N.inner.edge.trace := (hGgood ω.1 ω.2).1.2.2.2.2.2.1 t ht
  have hterminal (ω : Ω) : (T ω:ℝ≥0∞)=(X₀ ω).life ∨
      pt ((X₀ ω).η (T ω))∈A.embed '' N.inner.edge.trace := by
    rw [T,ENNReal.coe_toNNReal (hζfin ω)]
    exact (hGgood ω.1 ω.2).1.2.2.2.2.2.2
  obtain ⟨G₀,R₀,hG₀,hRm,hRc,hRg,hRead⟩ := exists_protected_record_reader hN hA
  have hrecord (ω : Ω) : f ω∈G₀ ∧ (R₀ (f ω)).life=T ω ∧ (R₀ (f ω)).W=W · ω := by
    let b := actualStoppedStage (X₀ ω) (T ω)
    obtain ⟨hbg,hbp,hbt,_⟩ := actual_launch_record_stage hN hA (hX ω).1 (hX ω).2.1
      (hTpos ω) (hTl ω) (hbefore ω) (hterminal ω)
    have hbc : Continuous b.W := (hX ω).2.1.comp (continuous_const.min continuous_id)
    have hb0 : b.W 0=0 := by simpa [b] using (hp ω).1
    have hbfr (t : ℝ≥0) (ht : b.life≤t) : b.W t=b.W b.life.toNNReal := by
      have ht' : T ω≤t := ENNReal.coe_le_coe.1 ht
      simp [b,min_eq_left ht']
    have hbp' : b.path=launchRecordMap N A (f ω) := by rw [hf_eq ω]; exact hbp
    obtain ⟨hg,hl,hwb,_⟩ := hRead b (f ω) hbg hbc hb0 (ENNReal.coe_pos.2 (hTpos ω))
      ENNReal.coe_ne_top hbfr hbp' hbt
    refine ⟨hg,hl,?_⟩
    rw [hwb]
    funext t
    exact congrArg (X₀ ω).W (min_comm _ _)
  let E₀ := fun d=>recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
    (Fin.castLEEmb eL) (Fin.castLEEmb eR) (R₀ d).W (R₀ d).life.toNNReal
  let B₀ := recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
    (Fin.castLEEmb eL) (Fin.castLEEmb eR) (fun _ => 0) 0 0
  have hGood₀ (d : Curve) (hd : d∈G₀) : (R₀ d).generated ∧ Continuous (R₀ d).W ∧
      (R₀ d).W 0=0 ∧ 0<(R₀ d).life ∧ (R₀ d).life≠⊤ ∧
      ∀ t : ℝ≥0, (R₀ d).η t∈launchClosedCap N A := by
    obtain ⟨hg,h0,hpos,hfin,_,hcap⟩ := hRg d hd
    exact ⟨hg,(hRc d).1,h0,hpos,hfin,hcap⟩
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨E,hE,hEm,hEc,hCover⟩ := record_success_family hN hA hx hL hLi hRi hRx hl hr hK hφ
    hG₀ hRm hGood₀ (Fin.castLEEmb eL) (Fin.castLEEmb eR) hXL hXR hLo hRo q
  have hp₀ (ω : Ω) : Nonempty (ProtectedChartGeometry (fun t : ℝ => W t.toNNReal ω) (T ω)
      (A.wall x) (A.wall L) (A.wall R) K φ) := by
    obtain ⟨hf₀,hTf,hWf⟩ := hrecord ω
    obtain ⟨hg,hc,h0,_,_,hcap⟩ := hGood₀ _ hf₀
    have h := generated_record_protection hN hA hx hL hLi hRi hRx hg hc h0 (hTpos ω)
      (by rw [hTf]) (fun t _ => hcap t) hφ
    simpa only [hWf] using h
  let p₀ : ∀ ω, ProtectedChartGeometry (fun t : ℝ => W t.toNNReal ω) (T ω)
      (A.wall x) (A.wall L) (A.wall R) K φ := fun ω => Classical.choice (hp₀ ω)
  let Y₀ := fun t ω => recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
    (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (T ω) t
  obtain ⟨ha,_,hra,_,_,_,_,_,_⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  have hY₀ : StoppedScalarRead F₀ T Y₀ := (record_control_reads hW hWc hW0 hTstop ha hl hr hra hK hφ p₀
    q A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR) hXL hXR hLo hRo).2
  have hBinit (ω : Ω) : Y₀ 0 ω≤B₀ := (recordControlEnvelope_zero (hW0 ω) q (A.wall x) K
    A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (T ω)).le
  have hBnon : 0≤B₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let τ := fun n : ℕ => fun ω : Ω => recordControlStop (T ω) ((n:ℝ≥0)+1) (B₀+(n:ℝ)+1) (Y₀ · ω)
  obtain ⟨hτst,_,hτle,hτpos,hτbound,_⟩ := exact_recordControlStops hTstop hY₀.adapted.adapted
    hY₀.continuous hY₀.frozen hBinit
  have hfcover : ∀ᵐ ω ∂P, ∃ n, f ω∈E n := ae_of_all _ fun ω => hCover _ (hrecord ω).1
  obtain ⟨hFc,hFi,_,_⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hK hφ
  have hRefM := measurable_referenceRecord hN hFc hFi
  have hlocal (n : ℕ) : ∃ Q : Measure Ω, P≪Q ∧ Q≪P ∧
      ∃ Z' : Ω → Curve, Measurable Z' ∧ Q.map Z'=ν ∧
        (∀ᵐ ω ∂Q, Z' ω∈G₀) ∧
        (∀ᵐ ω ∂P, (f ω∈E n ↔ Z' ω∈E n) ∧ (f ω∈E n → f ω=Z' ω)) := by
    let Bn := B₀+(n:ℝ)+1
    have hNn : 1≤Bn := by dsimp [Bn]; positivity
    have hτB (ω : Ω) : (τ n ω:ℝ)≤Bn := by
      have h := NNReal.coe_le_coe.2 (hτle n ω).2
      dsimp [Bn]
      push_cast at h
      linarith
    let p := fun ω => (p₀ ω).restrict (hτle n ω).1
    have hbound (ω : Ω) (t : ℝ≥0) (ht : t≤τ n ω) :
        recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
          (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (τ n ω) t≤Bn := by
      simpa only [Y₀,recordControlEnvelope,min_eq_left ht,min_eq_left (ht.trans (hτle n ω).1)] using hτbound n ω t ht
    obtain ⟨Q,hQ,Y,hYm,hYlaw,hLocal⟩ := launch_local_comparison hN hA hx hL hLi hRi hRx hl hr hK hq
      eL eR hXL hXR hLo hRo hWord hX hp hTpos hTl hbefore hterminal hW hWc hWe hβ hβc
      (hτst n) (fun ω => hτpos n ω (hTpos ω)) (fun ω => (hτle n ω).1) p hNn hτB hbound
    let Zraw := referenceRecord N (targetPhysicalChart A x φ) ∘ Stage.path ∘ Y
    have hZraw := hRefM.comp_aemeasurable hYlaw.1
    let Z' := hZraw.mk Zraw
    have hZ'm : Measurable Z' := hZraw.measurable_mk
    have hZ'law : Q.map Z'=ν := by
      rw [←Measure.map_congr hZraw.ae_eq_mk,show Zraw=referenceRecord N (targetPhysicalChart A x φ) ∘ (Stage.path ∘ Y) from rfl,
        ←AEMeasurable.map_map_of_aemeasurable hRefM.aemeasurable hYlaw.1,hYlaw.2]
    have hValid : ∀ᵐ ω ∂Q, Z' ω∈G₀ ∧ ∃ z : Stage, z.life=(R₀ (Z' ω)).life ∧ z.W=(R₀ (Z' ω)).W ∧
        (τ n ω:ℝ≥0∞)≤z.life ∧ EqOn (W · ω) z.W (Icc 0 (τ n ω)) ∧
        (τ n ω=T ω → z.life=T ω ∧ Z' ω=f ω) := by
      filter_upwards [hLocal,hZraw.ae_eq_mk] with ω hloc hz
      obtain ⟨z,hzg,hzW,hz0,hzp,hzf,hzfr,hzpath,hztrace,hzlife,hzWcon,hzfull⟩ := hloc
      have hzpath' : z.path=launchRecordMap N A (Z' ω) := by rw [←hz]; exact hzpath
      obtain ⟨hzg₀,hzl,hzw,_⟩ := hRead z (Z' ω) hzg hzW hz0 hzp hzf hzfr hzpath' hztrace
      refine ⟨hzg₀,z,hzl.symm,hzw.symm,hzlife,hzWcon,fun ht => ?_⟩
      obtain ⟨hzz,hd⟩ := hzfull ht
      exact ⟨hzz,by rw [←hz,hf_eq ω]; exact hd⟩
    refine ⟨Q,hQ.ac',hQ.ac,Z',hZ'm,hZ'law,hValid.mono fun _ h => h.1,?_⟩
    filter_upwards [hQ.ac'.ae_le hValid] with ω hVal
    obtain ⟨hzg₀,z,hzl,hzw,hzlife,hzWcon,hzfull⟩ := hVal
    obtain ⟨hf₀,hTf,hWf⟩ := hrecord ω
    have hTime : (R₀ (f ω)).life.toNNReal=T ω := by rw [hTf,ENNReal.toNNReal_coe]
    have hYeq : E₀ (f ω)=Y₀ · ω := by simp only [E₀,Y₀,hWf,hTime]
    have hzTime : τ n ω≤(R₀ (Z' ω)).life.toNNReal := ENNReal.coe_le_coe.1
      (by rw [←ENNReal.coe_toNNReal (hGood₀ _ hzg₀).2.2.2.2.1,←hzl]; exact hzlife)
    have hEq : EqOn (R₀ (f ω)).W (R₀ (Z' ω)).W (Icc 0 (τ n ω)) := by rw [hWf,←hzw]; exact hzWcon
    have hStop : recordControlStop (R₀ (f ω)).life.toNNReal ((n:ℝ≥0)+1) Bn (E₀ (f ω))=τ n ω := by rw [hTime,hYeq]; rfl
    have hfull : τ n ω=T ω → (R₀ (Z' ω)).life.toNNReal=(R₀ (f ω)).life.toNNReal := by
      intro he
      rw [←hzl,(hzfull he).1,hTf]
    have hS := record_success_agrees_prefix q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
      (Fin.castLEEmb eL) (Fin.castLEEmb eR) (hRc _).1 (hEc _ hf₀).1 (hEc _ hzg₀).1
      (by rw [hStop]; exact hzTime) (by rw [hStop]; exact hEq)
      (fun h => hfull (by simpa only [hStop,hTime] using h))
    rw [hEm,hEm]
    exact ⟨⟨fun h => ⟨hzg₀,hS.1.1 h.2⟩,fun h => ⟨hf₀,hS.1.2 h.2⟩⟩,
      fun h => (hzfull (by simpa only [hStop,hTime] using hS.2 h.2)).2.symm⟩
  have hνcover : ∀ᵐ d∂ν, ∃ n, d∈E n := by
    obtain ⟨Q,_,_,Z',hZ'm,hZ'law,hV,_⟩ := hlocal 0
    have hvalid : ∀ᵐ d∂ν, d∈G₀ := by
      rw [←hZ'law]
      exact (ae_map_iff hZ'm.aemeasurable hG₀).2 hV
    exact hvalid.mono fun d hd => hCover d hd
  have hAC := equivalent_map_of_localized_readings hf hE hfcover hνcover
    (fun n => by obtain ⟨Q,hPQ,hQP,Z',hm,hlaw,_,hA⟩ := hlocal n
                 exact ⟨Q,hPQ,hQP,Z',hm,hlaw,hA⟩)
  have hmap : P.map f=μ := by
    change (OnGood.onG e.law G).map (Z ∘ Subtype.val)=_
    rw [←Measure.map_map hZm' measurable_subtype_coe,OnGood.map_val hG hGae]
    exact Measure.map_congr (hGood.mono fun _ h => h.2.2.2.2.1)
  rwa [hmap] at hAC

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_path_ac_reference
