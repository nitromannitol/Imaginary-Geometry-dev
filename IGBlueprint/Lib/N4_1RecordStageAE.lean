import IGBlueprint.Lib.N4_1RecordForceStage
import IGBlueprint.Lib.N4_1RecordForceCertificate
import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1OriginalStageRecord
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_1ClosedForcePath
import IGBlueprint.Lib.N21_1PairCodeIntegrals
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N4_1Cut N2_2Integrand N21_1Pair

/-- The actual original signed path gives the closed force
certificates of its canonical stopped driver. -/
theorem record_force_closed_of_actual {q : ℝ} {w : Word} {a : Stage} {β : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) (he : EqOn W a.W (Icc 0 T)) :
    (∀ i, ClosedForce (fun u : ℝ => W u.toNNReal) (fun u => recordLeft (w.xL i) W u.toNNReal) T) ∧
    (∀ i, ClosedForce (fun u : ℝ => W u.toNNReal) (fun u => recordRight (w.xR i) W u.toNNReal) T) :=
  record_closed_forces hp hf.1 (fun i => hf.2.1 _ _) (fun i => hf.2.1 _ _) hT hTl hW he


set_option maxHeartbeats 1200000 in
/-- The full-measure geometric and force certificates transfer to the
physical marginal by their measurable record descriptions. -/
theorem launch_record_stage_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) {q : ℝ}
    {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0∞} {Z : Ω → Curve}
    (hZ : Measurable Z) {G : Set Curve} {R : Curve → Stage}
    (hG : MeasurableSet G) (hRm : Measurable R)
    (hRc : ∀ d, Continuous (R d).W ∧ Continuous (R d).η)
    (hRg : ∀ d∈G, (R d).generated ∧ (R d).W 0=0 ∧ 0<(R d).life ∧ (R d).life≠⊤ ∧
      (R d).path=launchRecordMap N A d ∧ ∀ t : ℝ≥0, (R d).η t∈launchClosedCap N A)
    (hRead : ∀ (a : Stage) (d : Curve), a.generated → Continuous a.W → a.W 0=0 →
      0<a.life → a.life≠⊤ → (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) →
      a.path=launchRecordMap N A d → a.path.trace⊆pt '' launchClosedCap N A →
      d∈G ∧ (R d).life=a.life ∧ (R d).W=a.W ∧ (R d).η=a.η)
    (hgeom : ∀ᵐ ω ∂P, (X ω).generated ∧ (X ω).toDrive.frozen A.word ∧
      0<σ ω ∧ σ ω≠⊤ ∧ σ ω≤(X ω).life ∧ Z ω=A.segment N (X ω).path ∧
      (∀ t<(σ ω).toNNReal,pt ((X ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σ ω=(X ω).life ∨ pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace))
    (hpath : ∀ᵐ ω ∂P, IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR (X ω).W
      (fun i => (X ω).toDrive.left A.word i) (fun i => (X ω).toDrive.right A.word i) (B · ω) (X ω).life) :
    (∀ᵐ d ∂P.map Z, let a := recordForceStage A.word (R d); let T := a.life.toNNReal
        a.generated ∧ a.W 0=0 ∧ 0<T ∧ a.life=(T:ℝ≥0∞) ∧
        a.path=launchRecordMap N A d ∧ (∀ u,a.η u∈launchClosedCap N A) ∧
        (∀ i, ClosedForce (fun u : ℝ => a.W u.toNNReal) (fun u => a.toDrive.left A.word i u.toNNReal) T) ∧
        (∀ i, ClosedForce (fun u : ℝ => a.W u.toNNReal) (fun u => a.toDrive.right A.word i u.toNNReal) T)) ∧
      (∀ᵐ ω ∂P, let a := R (Z ω); let b := actualStoppedStage (X ω) (σ ω).toNNReal
        a.W=b.W ∧ a.life=b.life ∧ a.η=b.η) := by
  let W : Curve → ℝ≥0 → ℝ := fun d => (R d).W
  let T : Curve → ℝ≥0 := fun d => (R d).life.toNNReal
  let Gf := {d | (∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal)
      (fun u => recordLeft (A.word.xL i) (W d) u.toNNReal) (T d)) ∧
    (∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal)
      (fun u => recordRight (A.word.xR i) (W d) u.toNNReal) (T d))}
  have hTm : Measurable T := ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp hRm)
  have hWm (t : ℝ≥0) : Measurable (fun d => W d t) := (N4_1Stage.measurable_W_at t).comp hRm
  have hWc (d : Curve) : Continuous (W d) := (hRc d).1
  have hGf : MeasurableSet Gf := record_force_closed_measurable A.word hTm hWm hWc
  have hAll : ∀ᵐ ω ∂P, let a := R (Z ω); let b := actualStoppedStage (X ω) (σ ω).toNNReal
      Z ω∈G∩Gf ∧ a.W=b.W ∧ a.life=b.life ∧ a.η=b.η := by
    filter_upwards [hgeom,hpath] with ω h hp
    obtain ⟨hg,hf,hpos,hfin,hle,hZ',hbefore,hterm⟩ := h
    let t := (σ ω).toNNReal
    have ht : 0<t := ENNReal.toNNReal_pos hpos.ne' hfin
    have he : (t:ℝ≥0∞)=σ ω := ENNReal.coe_toNNReal hfin
    have hTl : (t:ℝ≥0∞)≤(X ω).life := he.symm ▸ hle
    have hterminal : (t:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η t)∈A.embed '' N.inner.edge.trace := he.symm ▸ hterm
    let b := actualStoppedStage (X ω) t
    obtain ⟨hbg,hbp,hbt,_⟩ := actual_launch_record_stage hN hA hg hf.1 ht hTl hbefore hterminal
    have hbc : Continuous b.W := hf.1.comp (continuous_const.min continuous_id)
    have hb0 : b.W 0=0 := by simpa [b] using hp.1
    have hbfr (u : ℝ≥0) (hu : b.life≤u) : b.W u=b.W b.life.toNNReal := by
      have hu' : t≤u := ENNReal.coe_le_coe.1 hu
      simp [b,min_eq_left hu']
    have hbp' : b.path=launchRecordMap N A (Z ω) := hZ'.symm ▸ hbp
    obtain ⟨hd,hbl,hbw,hbη⟩ := hRead b (Z ω) hbg hbc hb0 (ENNReal.coe_pos.2 ht)
      ENNReal.coe_ne_top hbfr hbp' hbt
    have hbl' : (R (Z ω)).life=t := hbl
    have hprefix : EqOn (W (Z ω)) (X ω).W (Icc 0 t) := by
      intro u hu
      change (R (Z ω)).W u=(X ω).W u
      rw [hbw]
      exact congrArg (X ω).W (min_eq_right hu.2)
    have hforce := record_force_closed_of_actual hf hp ht hTl (hWc (Z ω)) hprefix
    have hdf : Z ω∈Gf := by
      have heT : T (Z ω)=t := by unfold T; rw [hbl',ENNReal.toNNReal_coe]
      change (∀ i, ClosedForce (fun u : ℝ => W (Z ω) u.toNNReal)
        (fun u => recordLeft (A.word.xL i) (W (Z ω)) u.toNNReal) (T (Z ω))) ∧ _
      rw [heT]
      exact hforce
    exact ⟨⟨hd,hdf⟩,hbw,hbl,hbη⟩
  have hGood : ∀ᵐ d ∂P.map Z,d∈G∩Gf :=
    (ae_map_iff hZ.aemeasurable (hG.inter hGf)).2 (hAll.mono fun _ h => h.1)
  refine ⟨?_,hAll.mono fun _ h=>h.2⟩
  filter_upwards [hGood] with d hd
  obtain ⟨hg,hW0,hpos,hfin,hp,hη⟩ := hRg d hd.1
  have ht : 0<(R d).life.toNNReal := ENNReal.toNNReal_pos hpos.ne' hfin
  have he : (R d).life=(((R d).life.toNNReal:ℝ≥0):ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  refine ⟨recordForceStage_generated hg,hW0,ht,he,?_,hη,?_,?_⟩
  · rw [recordForceStage_path]; exact hp
  · intro i
    rw [recordForceStage_left]
    exact hd.2.1 i
  · intro i
    rw [recordForceStage_right]
    exact hd.2.2 i

end IGBlueprint.Lib.N4_1
