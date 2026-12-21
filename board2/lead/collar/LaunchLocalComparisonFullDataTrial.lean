import IGBlueprint.Lib.N4_1BoundedRecordInnovations
import IGBlueprint.Lib.N4_1RecordImageStage
import IGBlueprint.Lib.N4_1RecordPathConditions
import IGBlueprint.Lib.N4_1ReferenceLocalRecord

/-! One bounded local comparison produces the genuine common reference
law and a reference record agreeing with the original driver through
the local stop, with full record agreement on successful completion. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open Sec2 Sec2.Assembly2

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W β : ℝ≥0 → Ω → ℝ} {T τ : Ω → ℝ≥0} {X : Ω → Stage}

set_option maxHeartbeats 1100000 in
theorem launch_local_comparison_full_data {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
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
    let D := fun t ω => recordSlope (A.wall x) K (W · ω) (min t (τ ω))
    let G := fun t ω => recordImageInnovation q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
      (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (min t (τ ω))
    let I := fun t ω => recordImageClock (A.wall x) K (W · ω) (min t (τ ω))
    let C := fun t ω => recordChartDrift q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
      (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (min t (τ ω))
    let J := extendedRecordClock I τ
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
      ∃ M : ℝ≥0 → Ω → ℝ, IsFilteredBrownianReal F M Q ∧ (∀ ω, Continuous (M · ω)) ∧
        (∀ ω t, t≤τ ω→M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω) ∧
        Martingale G F Q ∧ Martingale (fun t ω => G t ω^2-I t ω) F Q ∧
        Martingale (fun t ω => G t ω*M (min t (τ ω)) ω-
          ∫ u in (0:ℝ)..((min t (τ ω):ℝ≥0):ℝ),D u.toNNReal ω) F Q ∧
        ∃ (hsT : ∀ u, IsStoppingTime F (invClock J u))
          (hsMon : ∀ u v, u≤v→∀ ω, invClock J u ω ≤ invClock J v ω)
          (B : ℝ≥0 → Ω → ℝ),
          IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt F hsT hsMon) B Q ∧
          (∀ ω, Continuous (B · ω)) ∧
          (∀ ω t, t≤τ ω→B (I t ω).toNNReal ω=G t ω) ∧
          IsStoppingTime (Zhan.Retarget.timeChangeFilt F hsT hsMon)
            (fun ω => ((I (τ ω) ω).toNNReal:WithTop ℝ≥0)) ∧
          (∀ ω u, I (invClockT J u ω) ω=min (u:ℝ) (I (τ ω) ω)) ∧
          ∃ Y : Ω → Stage, Measurable Y ∧ HasLawOn Q (Stage.path ∘ Y) (chordal q u) ∧
      Evolves q u Q (usualAugmentation (Zhan.Retarget.timeChangeFilt F hsT hsMon) Q) (Stage.toDrive ∘ Y) B ∧
      (∀ ω, Continuous (Y ω).W ∧ ∀ s i, Continuous ((Y ω).V s i)) ∧
      (∀ᵐ ω ∂Q, (Y ω).generated ∧ (Y ω).toDrive.frozen u ∧ (Y ω).W 0=0 ∧
        (0<(I (τ ω) ω).toNNReal) ∧ ((I (τ ω) ω).toNNReal:ℝ≥0∞)≤(Y ω).life ∧
        (∀ t≤(I (τ ω) ω).toNNReal, (Y ω).W t=(p ω).U t-(p ω).U 0 ∧
          (∀ i : Fin u.left.length, (Y ω).toDrive.left u i t=
            chartImageForces (τ ω) ((p ω).s ∘ (p ω).C)
              (fun z => canonicalChart (A.wall x) K (W · ω) z.toNNReal)
              (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) z.toNNReal)
              t (.inl (Fin.cast (prefixWord_left_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-(p ω).U 0) ∧
          (∀ i : Fin u.right.length, (Y ω).toDrive.right u i t=
            chartImageForces (τ ω) ((p ω).s ∘ (p ω).C)
              (fun z => canonicalChart (A.wall x) K (W · ω) z.toNNReal)
              (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) z.toNNReal)
              t (.inr (Fin.cast (prefixWord_right_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-(p ω).U 0)) ∧
        (∀ t≤τ ω, (Y ω).η ((p ω).s ((p ω).C t)).toNNReal=
          targetInitialChart (A.wall x) φ ((X ω).η t)) ∧
        (τ ω=T ω → (T ω:ℝ≥0∞)=(X ω).life → (Y ω).life=(I (τ ω) ω).toNNReal)) ∧
        ∀ᵐ ω ∂Q, let d := referenceRecord N (targetPhysicalChart A x φ) (Y ω).path
          ∃ z : Stage, z.generated ∧ Continuous z.W ∧ z.W 0=0 ∧ 0<z.life ∧ z.life≠⊤ ∧
          (∀ t : ℝ≥0, z.life≤t → z.W t=z.W z.life.toNNReal) ∧
          z.path=launchRecordMap N A d ∧ z.path.trace⊆pt '' launchClosedCap N A ∧
          (τ ω:ℝ≥0∞)≤z.life ∧ EqOn (W · ω) z.W (Icc 0 (τ ω)) ∧
          (τ ω=T ω → z.life=T ω ∧ d=A.segment N (X ω).path) := by
  intro K φ u D G I C J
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
  have hη (ω : Ω) : IsGeneratingTrace (W · ω) (τ ω) (X ω).η :=
    Sec7.IsGeneratingTrace.congr_lt
      ((hX ω).1.1.mono_horizon ((ENNReal.coe_le_coe.2 (hτT ω)).trans (hTl ω)))
      (fun t ht => hWe ω ⟨bot_le,(ENNReal.coe_lt_coe.1 ht).le.trans (hτT ω)⟩)
  have htrace (ω : Ω) (t : ℝ≥0) (ht : t∈Icc 0 (τ ω)) : (X ω).η t∈launchClosedCap N A := by
    have h := (actual_launch_record_stage hN hA (hX ω).1 (hX ω).2.1 (hT ω) (hTl ω)
      (hbefore ω) (hterminal ω)).2.2.2 t ⟨ht.1,ht.2.trans (hτT ω)⟩
    exact h
  haveI := hQ.isProb
  obtain ⟨Y,hYm,hYlaw,hYE,hYc,hYa⟩ := record_image_stage_data hW hWc hW0 hτ hτpos ha hl hr hra hK hC hCH hfill hCU hclear p
    (η:=fun ω => (X ω).η) hη htrace hq A.word eL eR hA.1.1 hXL hXR hLo hRo hWord
    (fun ω => (hforces ω).1) (fun ω => (hforces ω).2)
    (fun ω => (hcond ω).1) (fun ω => (hcond ω).2.1)
    I (fun _ _ => rfl) hsT hsMon B hBm hBc
    (fun ω t ht => by simpa only [I,min_eq_left ht] using hBr ω t ht)
    hSstop (fun ω => hSpos ω (hτpos ω)) hInv hSample
  refine ⟨Q,hQ,M,hM,hMc,hMβ,hGm,hG2,hCross,hsT,hsMon,B,hBm,hBc,hBr,hSstop,hInv,
    Y,hYm,hYlaw,hYE,hYc,?_,?_⟩
  · filter_upwards [hYa] with ω hy
    obtain ⟨hg,hf,h0,hpos,hlife,hread,hηeq,hkill⟩ := hy
    refine ⟨hg,hf,h0,hpos,hlife,hread,hηeq,?_⟩
    intro he hTl'
    exact hkill ((hcond ω).2.2 (he ▸ hTl'))
  filter_upwards [hYa] with ω hY
  obtain ⟨hy,hf,hy0,hypos,hylife,hYread,hηeq,hkill⟩ := hY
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


set_option maxHeartbeats 1100000 in
theorem launch_local_comparison_data {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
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
    let D := fun t ω => recordSlope (A.wall x) K (W · ω) (min t (τ ω))
    let G := fun t ω => recordImageInnovation q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
      (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (min t (τ ω))
    let I := fun t ω => recordImageClock (A.wall x) K (W · ω) (min t (τ ω))
    let C := fun t ω => recordChartDrift q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
      (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (min t (τ ω))
    let J := extendedRecordClock I τ
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
      ∃ M : ℝ≥0 → Ω → ℝ, IsFilteredBrownianReal F M Q ∧ (∀ ω, Continuous (M · ω)) ∧
        (∀ ω t, t≤τ ω→M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω) ∧
        Martingale G F Q ∧ Martingale (fun t ω => G t ω^2-I t ω) F Q ∧
        Martingale (fun t ω => G t ω*M (min t (τ ω)) ω-
          ∫ u in (0:ℝ)..((min t (τ ω):ℝ≥0):ℝ),D u.toNNReal ω) F Q ∧
        ∃ (hsT : ∀ u, IsStoppingTime F (invClock J u))
          (hsMon : ∀ u v, u≤v→∀ ω, invClock J u ω ≤ invClock J v ω)
          (B : ℝ≥0 → Ω → ℝ),
          IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt F hsT hsMon) B Q ∧
          (∀ ω, Continuous (B · ω)) ∧
          (∀ ω t, t≤τ ω→B (I t ω).toNNReal ω=G t ω) ∧
          IsStoppingTime (Zhan.Retarget.timeChangeFilt F hsT hsMon)
            (fun ω => ((I (τ ω) ω).toNNReal:WithTop ℝ≥0)) ∧
          (∀ ω u, I (invClockT J u ω) ω=min (u:ℝ) (I (τ ω) ω)) ∧
          ∃ Y : Ω → Stage, Measurable Y ∧ HasLawOn Q (Stage.path ∘ Y) (chordal q u) ∧
      Evolves q u Q (usualAugmentation (Zhan.Retarget.timeChangeFilt F hsT hsMon) Q) (Stage.toDrive ∘ Y) B ∧
      (∀ ω, Continuous (Y ω).W ∧ ∀ s i, Continuous ((Y ω).V s i)) ∧
      (∀ᵐ ω ∂Q, (Y ω).generated ∧ (Y ω).toDrive.frozen u ∧ (Y ω).W 0=0 ∧
        (0<(I (τ ω) ω).toNNReal) ∧ ((I (τ ω) ω).toNNReal:ℝ≥0∞)≤(Y ω).life ∧
        (∀ t≤(I (τ ω) ω).toNNReal, (Y ω).W t=(p ω).U t-(p ω).U 0 ∧
          (∀ i : Fin u.left.length, (Y ω).toDrive.left u i t=
            chartImageForces (τ ω) ((p ω).s ∘ (p ω).C)
              (fun z => canonicalChart (A.wall x) K (W · ω) z.toNNReal)
              (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) z.toNNReal)
              t (.inl (Fin.cast (prefixWord_left_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-(p ω).U 0) ∧
          (∀ i : Fin u.right.length, (Y ω).toDrive.right u i t=
            chartImageForces (τ ω) ((p ω).s ∘ (p ω).C)
              (fun z => canonicalChart (A.wall x) K (W · ω) z.toNNReal)
              (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) z.toNNReal)
              t (.inr (Fin.cast (prefixWord_right_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-(p ω).U 0))) ∧
        ∀ᵐ ω ∂Q, let d := referenceRecord N (targetPhysicalChart A x φ) (Y ω).path
          ∃ z : Stage, z.generated ∧ Continuous z.W ∧ z.W 0=0 ∧ 0<z.life ∧ z.life≠⊤ ∧
          (∀ t : ℝ≥0, z.life≤t → z.W t=z.W z.life.toNNReal) ∧
          z.path=launchRecordMap N A d ∧ z.path.trace⊆pt '' launchClosedCap N A ∧
          (τ ω:ℝ≥0∞)≤z.life ∧ EqOn (W · ω) z.W (Icc 0 (τ ω)) ∧
          (τ ω=T ω → z.life=T ω ∧ d=A.segment N (X ω).path) := by
  intro K φ u D G I C J
  obtain ⟨Q,hQ,M,hM,hMc,hMβ,hG,hG2,hCross,hsT,hsMon,B,hBm,hBc,hBr,hSstop,hInv,
    Y,hYm,hYlaw,hYE,hYc,hYread,hRecord⟩ :=
    launch_local_comparison_full_data hN hA hx hL hLi hRi hRx hl hr hK hq eL eR
      hXL hXR hLo hRo hWord hX hp hT hTl hbefore hterminal hW hWc hWe hβ hβc
      hτ hτpos hτT p hB₀ hτB hbound
  refine ⟨Q,hQ,M,hM,hMc,hMβ,hG,hG2,hCross,hsT,hsMon,B,hBm,hBc,hBr,hSstop,hInv,
    Y,hYm,hYlaw,hYE,hYc,?_,hRecord⟩
  filter_upwards [hYread] with ω h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩


set_option maxHeartbeats 1100000 in
/-- The original path-only API, obtained from the full comparison data. -/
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
  obtain ⟨Q,hQ,M,hM,hMc,hMβ,hG,hG2,hCross,hsT,hsMon,B,hBm,hBc,hBr,hSstop,hInv,
    Y,hYm,hYlaw,hYE,hYc,hYread,hRecord⟩ :=
    launch_local_comparison_data hN hA hx hL hLi hRi hRx hl hr hK hq eL eR
      hXL hXR hLo hRo hWord hX hp hT hTl hbefore hterminal hW hWc hWe hβ hβc
      hτ hτpos hτT p hB₀ hτB hbound
  exact ⟨Q,hQ,Y,hYm,hYlaw,hRecord⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_local_comparison_full_data
#print axioms IGBlueprint.Lib.N4_1.launch_local_comparison_data
#print axioms IGBlueprint.Lib.N4_1.launch_local_comparison
