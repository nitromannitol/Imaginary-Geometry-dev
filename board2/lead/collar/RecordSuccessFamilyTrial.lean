import IGBlueprint.Lib.N4_1GeneratedRecordProtection
import IGBlueprint.Lib.N4_1RecordControlRead

/-! The complete finite physical record supplies a countable Borel
exhaustion by successful canonical comparison controls. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 700000 in
theorem record_success_family {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    {φ : ℂ → ℂ}
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {G : Set Curve} (hG : MeasurableSet G) {R₀ : Curve → Stage} (hRm : Measurable R₀)
    (hGood : ∀ d∈G, (R₀ d).generated ∧ Continuous (R₀ d).W ∧ (R₀ d).W 0=0 ∧
      0<(R₀ d).life ∧ (R₀ d).life≠⊤ ∧ ∀ t : ℝ≥0, (R₀ d).η t∈launchClosedCap N A)
    {mL mR : ℕ} (eL : Fin mL ↪ Fin A.word.left.length) (eR : Fin mR ↪ Fin A.word.right.length)
    (hXL : ∀ i, A.word.xL (eL i)∈Icc (A.wall L) 0)
    (hXR : ∀ i, A.word.xR (eR i)∈Icc 0 (A.wall R))
    (hLo : ∀ i, i∉range eL → A.word.xL i≤A.wall L)
    (hRo : ∀ i, i∉range eR → A.wall R≤A.word.xR i)
    (q : ℝ) :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let A₀ := recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR eL eR
    let B := A₀ (fun _ => 0) 0 0
    let Y := fun d => A₀ (R₀ d).W (R₀ d).life.toNNReal
    ∃ E : ℕ → Set Curve, (∀ n, MeasurableSet (E n)) ∧
      (∀ d n, d∈E n ↔ d∈G ∧ successfulRecord (R₀ d).life.toNNReal ((n:ℝ≥0)+1) (B+(n:ℝ)+1) (Y d)) ∧
      (∀ d∈G, Continuous (Y d) ∧ ∀ t, Y d t=Y d (min t (R₀ d).life.toNNReal)) ∧
      ∀ d∈G, ∃ n, d∈E n := by
  intro K A₀ B Y
  let Ω := G
  let F := Filtration.const ℝ≥0 (inferInstance : MeasurableSpace Ω) le_rfl
  let w := fun t (d : Ω) => (R₀ d.1).W t
  let T := fun d : Ω => (R₀ d.1).life.toNNReal
  have hw (t : ℝ≥0) : Measurable (w t) :=
    ((N2_3.measurable_drive_W_at t).comp (N2_3.measurable_toDrive.comp hRm)).comp measurable_subtype_coe
  have hWa : Adapted F w := fun t => hw t
  have hWc (d : Ω) : Continuous (w · d) := (hGood d.1 d.2).2.1
  have hW0 (d : Ω) : w 0 d=0 := (hGood d.1 d.2).2.2.1
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp
    ((N2_3.measurable_drive_life.comp (N2_3.measurable_toDrive.comp hRm)).comp measurable_subtype_coe)
  have hTstop : IsStoppingTime F (fun d => (T d:WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet {d : Ω | (T d:WithTop ℝ≥0)≤t}
    simp only [WithTop.coe_le_coe]
    exact measurableSet_le hT measurable_const
  have hp (d : Ω) : Nonempty (ProtectedChartGeometry (fun t : ℝ => w t.toNNReal d) (T d)
      (A.wall x) (A.wall L) (A.wall R) K φ) := by
    obtain ⟨hg,hc,h0,hpos,hfin,hcap⟩ := hGood d.1 d.2
    exact generated_record_protection hN hA hx hL hLi hRi hRx hg hc h0
      (ENNReal.toNNReal_pos hpos.ne' hfin) (ENNReal.coe_toNNReal hfin).le (fun t _ => hcap t) hφ
  let p : ∀ d : Ω, ProtectedChartGeometry (fun t : ℝ => w t.toNNReal d) (T d)
      (A.wall x) (A.wall L) (A.wall R) K φ := fun d => Classical.choice (hp d)
  obtain ⟨ha,_,hra,_,_,_,_,_,_⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  have hRead := (record_control_reads hWa hWc hW0 hTstop ha hl hr hra hK hφ p q
    A.word.xL A.word.ρL A.word.xR A.word.ρR eL eR hXL hXR hLo hRo).2
  have hYc (d : Ω) : Continuous (Y d.1) := hRead.continuous d
  have hYf (d : Ω) (t : ℝ≥0) : Y d.1 t=Y d.1 (min t (T d)) := hRead.frozen t d
  let E := fun n : ℕ => (Subtype.val : Ω → Curve) ''
    {d : Ω | successfulRecord (T d) ((n:ℝ≥0)+1) (B+(n:ℝ)+1) (Y d.1)}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    apply (MeasurableEmbedding.subtype_coe hG).measurableSet_image.2
    exact measurableSet_successfulRecord hT ((n:ℝ≥0)+1) (B+(n:ℝ)+1)
      (fun t => (hRead.adapted t).measurable)
  have he (d : Curve) (n : ℕ) : d∈E n ↔ d∈G ∧
      successfulRecord (R₀ d).life.toNNReal ((n:ℝ≥0)+1) (B+(n:ℝ)+1) (Y d) := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.2,hz⟩
    · rintro ⟨hd,hs⟩
      exact ⟨⟨d,hd⟩,hs,rfl⟩
  refine ⟨E,hE,he,fun d hd => ⟨hYc ⟨d,hd⟩,hYf ⟨d,hd⟩⟩,?_⟩
  intro d hd
  have h := eventual_successfulRecord (hYc ⟨d,hd⟩) (hYf ⟨d,hd⟩) B
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨n,(he d n).2 ⟨hd,hn⟩⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_success_family
