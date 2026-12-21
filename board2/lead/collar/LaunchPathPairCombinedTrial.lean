import IGBlueprint.Lib.N4_1LaunchLocalComparison
import IGBlueprint.Lib.N4_1ProtectedChartRestrict
import IGBlueprint.Lib.N4_1RecordSuccessFamily
import IGBlueprint.Lib.N4_1RecordSuccessCompare
import IGBlueprint.Lib.N4_1ClosedRecordProcess
import IGBlueprint.Lib.N4_1GeneratedRecordProtection
import IGBlueprint.Lib.N4_1ClosedCapObservation
import IGBlueprint.Lib.N4_1LocalizedLaw
import IGBlueprint.Lib.N4_1ReferenceDilation
import IGBlueprint.Lib.N4_1ReferenceSupport
import IGBlueprint.Lib.N4_1CommonTargetWords
import IGBlueprint.Lib.N4_1CommonBuffer
import IGBlueprint.Lib.N4_1ProtectedHullData
import IGBlueprint.Lib.N61_1U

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
  have hTl (ω : Ω) : (T ω:ℝ≥0∞)≤(X₀ ω).life := by
    change ((ζ ω.1).toNNReal:ℝ≥0∞)≤(X₀ ω).life
    rw [ENNReal.coe_toNNReal (hζfin ω)]
    exact hζle ω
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
    change ((ζ ω.1).toNNReal:ℝ≥0∞)=(X₀ ω).life ∨ _
    rw [ENNReal.coe_toNNReal (hζfin ω)]
    exact (hGgood ω.1 ω.2).1.2.2.2.2.2.2
  obtain ⟨G₀,R₀,hG₀,hRm,hRc,hRg,hRead⟩ := exists_protected_record_reader hN hA
  have hrecord (ω : Ω) : f ω∈G₀ ∧ (R₀ (f ω)).life=T ω ∧ (R₀ (f ω)).W=(W · ω) := by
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
    have hNn : 1≤Bn := by dsimp [Bn]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hτB (ω : Ω) : (τ n ω:ℝ)≤Bn := by
      have h := NNReal.coe_le_coe.2 (hτle n ω).2
      dsimp [Bn]
      push_cast at h
      linarith
    let p := fun ω => (p₀ ω).restrict (hτle n ω).1
    have hbound (ω : Ω) (t : ℝ≥0) (ht : t≤τ n ω) :
        recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
          (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (τ n ω) t≤Bn := by
      have hb := hτbound n ω t ht
      change Y₀ t ω≤Bn at hb
      have hmin : min t (T ω)=t := min_eq_left (ht.trans (hτle n ω).1)
      simp only [Y₀,recordControlEnvelope,hmin] at hb
      simpa only [recordControlEnvelope,min_eq_left ht] using hb
    obtain ⟨Q,hQ,Y,hYm,hYlaw,hLocal⟩ := launch_local_comparison hN hA hx hL hLi hRi hRx hl hr hK hq
      eL eR hXL hXR hLo hRo hWord hX hp hTpos hTl hbefore hterminal hW hWc hWe hβ hβc
      (hτst n) (fun ω => hτpos n ω (hTpos ω)) (fun ω => (hτle n ω).1) p hNn hτB hbound
    let Zraw := referenceRecord N (targetPhysicalChart A x φ) ∘ Stage.path ∘ Y
    have hZraw : AEMeasurable Zraw Q := hRefM.comp_aemeasurable hYlaw.1
    let Z' := hZraw.mk Zraw
    have hZ'm : Measurable Z' := hZraw.measurable_mk
    have hzAe : Zraw =ᵐ[Q] Z' := hZraw.ae_eq_mk
    have hZ'law : Q.map Z'=ν := by
      rw [←Measure.map_congr hzAe,show Zraw=referenceRecord N (targetPhysicalChart A x φ) ∘ (Stage.path ∘ Y) from rfl,
        ←AEMeasurable.map_map_of_aemeasurable hRefM.aemeasurable hYlaw.1,hYlaw.2]
    have hValid : ∀ᵐ ω ∂Q, Z' ω∈G₀ ∧ ∃ z : Stage, z.life=(R₀ (Z' ω)).life ∧ z.W=(R₀ (Z' ω)).W ∧
        (τ n ω:ℝ≥0∞)≤z.life ∧ EqOn (W · ω) z.W (Icc 0 (τ n ω)) ∧
        (τ n ω=T ω → z.life=T ω ∧ Z' ω=f ω) := by
      filter_upwards [hLocal,hzAe] with ω hloc hz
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
    have hYeq : E₀ (f ω)=(Y₀ · ω) := by simp only [E₀,Y₀,hWf,hTime]
    have hzTime : τ n ω≤(R₀ (Z' ω)).life.toNNReal := ENNReal.coe_le_coe.1
      (by rw [ENNReal.coe_toNNReal (hGood₀ _ hzg₀).2.2.2.2.1,←hzl]; exact hzlife)
    have hEq : EqOn (R₀ (f ω)).W (R₀ (Z' ω)).W (Icc 0 (τ n ω)) := by rw [hWf,←hzw]; exact hzWcon
    have hStop : recordControlStop (R₀ (f ω)).life.toNNReal ((n:ℝ≥0)+1) Bn (E₀ (f ω))=τ n ω := by rw [hTime,hYeq]
    have hfull : τ n ω=T ω → (R₀ (Z' ω)).life.toNNReal=(R₀ (f ω)).life.toNNReal := by
      intro he
      rw [←hzl,(hzfull he).1,hTf]
    have hS := record_success_agrees_prefix q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
      (Fin.castLEEmb eL) (Fin.castLEEmb eR) (hRc _).1 (hEc _ hf₀).1 (hEc _ hzg₀).1
      (by rw [hStop]; exact hzTime) (by rw [hStop]; exact hEq)
      (fun h => hfull ((hStop.symm.trans h).trans hTime))
    rw [hEm,hEm]
    exact ⟨⟨fun h => ⟨hzg₀,hS.1.1 h.2⟩,fun h => ⟨hf₀,hS.1.2 h.2⟩⟩,
      fun h => (hzfull ((hStop.symm.trans (hS.2 h.2)).trans hTime)).2.symm⟩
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


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

/-- Scaling the initial chart multiplies every retained force coordinate
and keeps its weight. -/
theorem prefixWord_dilate {w : Word} {nL nR : ℕ} (hL : nL≤w.left.length) (hR : nR≤w.right.length)
    (g : ℝ → ℝ) {c : ℝ} (hc : 0<c) :
    N61_1.wdil c (prefixWord w hL hR (fun y => g y/c))=prefixWord w hL hR g := by
  unfold N61_1.wdil prefixWord
  congr 1 <;> rw [List.map_ofFn] <;> congr 1 <;> funext i <;> apply Prod.ext <;> dsimp
  all_goals first | rfl | rw [mul_comm,div_mul_cancel₀ _ hc.ne']

/-- The common physical observation of a ready chordal reference is
invariant under a positive dilation of its chart and its force word. -/
theorem reference_law_dilate {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ ψ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hF : IsHPHull (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hψ : IsMapOut (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) ψ)
    {c : ℝ} (hc : 0<c)
    (hchart : ∀ z∈closure (points N.inner.inside), targetInitialChart (B.wall x) ψ (localCoord B.embed z)=
      (c:ℂ)*targetInitialChart (A.wall x) φ (localCoord A.embed z))
    {q : ℝ} (hq : 0<q) {w : Word} (hw : w.ready) :
    (chordal q (N61_1.wdil c w)).map (referenceRecord N (targetPhysicalChart B x ψ))=
      (chordal q w).map (referenceRecord N (targetPhysicalChart A x φ)) := by
  let K := closure (onSphere N.inner.inside)
  let F := targetPhysicalChart A x φ
  let G := targetPhysicalChart B x ψ
  obtain ⟨hFc,hFi,_,_⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hE hφ
  obtain ⟨hGc,hGi,_,_⟩ := target_physical_chart hN hB hx hL hLi hRi hRx hF hψ
  have hd := N61_1.continuous_dilation hc.ne'
  have hdi : Function.Injective (dilation c) := Function.LeftInverse.injective (congrFun (N61_1.dil_inv_comp hc.ne'))
  have hEq : EqOn G (dilation c ∘ F) K := by
    intro p hp
    have hn : p≠pole := fun he => hN.1.2.2.2.2.2.2.2 (he ▸ hp)
    rcases p with _ | z
    · exact (hn rfl).elim
    · have hz : z∈closure (points N.inner.inside) := by
        rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
        exact hp
      exact congrArg pt (hchart z hz)
  have hm := (N17_2Chart.continuous_mapCurve hd).measurable
  rw [N61_1.chordal_wdil' hq hw.1 hc,Measure.map_map (measurable_referenceRecord hN hGc hGi) hm]
  apply Measure.map_congr
  filter_upwards [reference_cut_support hN hA hx hL hLi hRi hRx hE hφ hq hw] with a ha
  exact referenceRecord_map_injective hN hFc hFi hGc hGi hd hdi hEq ha

end IGBlueprint.Lib.N4_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

/-- The physical path segments of any two matching coupled launches
have mutually absolutely continuous laws. -/
theorem launch_path_pair_ac {N : Nest} {A B : Launch} {q : ℝ} (hq : 0<q)
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B)
    {eA eB : Experiment} {XA : eA.space → Stage} {XB : eB.space → Stage}
    {hAfield : eA.space → HField} {hBfield : eB.space → HField}
    (hCCA : CompletedCoupling q A.word eA.law XA hAfield)
    (hCCB : CompletedCoupling q B.word eB.law XB hBfield) :
    Equivalent (eA.law.map fun ω => A.segment N (XA ω).path)
      (eB.law.map fun ω => B.segment N (XB ω).path) := by
  obtain ⟨L,R,x,hL,hRi,hRx,hxm,hm⟩ := exists_common_buffer hN hA hAB
  have hx : x∈Ioo N.inner.r N.middle.r := ⟨hRi.trans hRx,hxm⟩
  have hmL := hm L (by simp)
  have hmR := hm R (by simp)
  let KA := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
  let KB := H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)
  have hKA : IsHPHull KA := launch_target_outer_hull hN hA hx
  have hKB : IsHPHull KB := launch_target_outer_hull hN hB hx
  let φ := mapOut KA
  let ψ := mapOut KB
  have hφ : IsMapOut KA φ := ConformalImage.isMapOut_mapOut hKA
  have hψ : IsMapOut KB ψ := ConformalImage.isMapOut_mapOut hKB
  obtain ⟨c,nAL,nAR,nBL,nBR,hAL,hAR,hBL,hBR,hc,hu,hv,hlaw,hmAL,hmAR,hmBL,hmBR,hoAL,hoAR,hoBL,hoBR,hchart⟩ :=
    common_target_words hq hN hA hB hAB hx hL.1 hL.2 hRi hRx hmL hmR hKA hKB hφ hψ
  have hL0 : L<0 := hL.2.trans hN.1.1
  have hR0 : 0<R := hN.1.2.1.trans hRi
  have hI : Icc L R⊆Ioo N.outer.l N.outer.r := fun y hy =>
    ⟨(hN.2.2.2.2.1.trans hL.1).trans_le hy.1,hy.2.trans_lt (hRx.trans (hxm.trans hN.2.2.2.2.2.1))⟩
  have hleft (E : Launch) (hE : E.valid N) : E.wall L<0 := by
    rw [← wall_origin hE]
    exact hE.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self (hI ⟨le_rfl,(hL0.trans hR0).le⟩))
      (Ioo_subset_Icc_self (hI ⟨hL0.le,hR0.le⟩)) hL0
  have hright (E : Launch) (hE : E.valid N) : 0<E.wall R := by
    rw [← wall_origin hE]
    exact hE.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self (hI ⟨hL0.le,hR0.le⟩))
      (Ioo_subset_Icc_self (hI ⟨(hL0.trans hR0).le,le_rfl⟩)) hR0
  let u := prefixWord A.word hAL hAR (initialRealChart (A.wall x) φ)
  let v := prefixWord B.word hBL hBR (fun y => initialRealChart (B.wall x) ψ y/c)
  let v' := prefixWord B.word hBL hBR (initialRealChart (B.wall x) ψ)
  have hv' : N61_1.wdil c v=v' := prefixWord_dilate hBL hBR _ hc
  have hv'o : v'.ordered := hv' ▸ N61_1.ordered_wdil hc hv.1
  have hAc := launch_path_ac_reference hN hA hx hL.1.le hL.2 hRi hRx (hleft A hA) (hright A hA) hKA hq
    hAL hAR (fun i => ⟨(hmAL i).1.le,hA.1.1.2.1 _⟩) (fun i => ⟨hA.1.1.2.2.2 _,(hmAR i).2.le⟩)
    (fun i hi => (hoAL i hi).le) (fun i hi => (hoAR i hi).le) hu.1 hCCA
  have hBc := launch_path_ac_reference hN hB hx hL.1.le hL.2 hRi hRx (hleft B hB) (hright B hB) hKB hq
    hBL hBR (fun i => ⟨(hmBL i).1.le,hB.1.1.2.1 _⟩) (fun i => ⟨hB.1.1.2.2.2 _,(hmBR i).2.le⟩)
    (fun i hi => (hoBL i hi).le) (fun i hi => (hoBR i hi).le) hv'o hCCB
  have hlaw' : chordal q u=chordal q v := hlaw
  have hRef' : (chordal q v').map (referenceRecord N (targetPhysicalChart B x ψ))=
      (chordal q u).map (referenceRecord N (targetPhysicalChart A x φ)) := by
    have h := reference_law_dilate hN hA hB hx hL.1.le hL.2 hRi hRx hKA hKB hφ hψ hc hchart hq hv
    rw [hv',←hlaw'] at h
    exact h
  change (eB.law.map fun ω => B.segment N (XB ω).path)≪
    (chordal q v').map (referenceRecord N (targetPhysicalChart B x ψ)) ∧
    (chordal q v').map (referenceRecord N (targetPhysicalChart B x ψ))≪
    (eB.law.map fun ω => B.segment N (XB ω).path) at hBc
  rw [hRef'] at hBc
  exact ⟨hAc.1.trans hBc.2,hBc.1.trans hAc.2⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.launch_path_pair_ac
