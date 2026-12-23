import IGBlueprint.Lib.N47_2FinWalWrd
import IGBlueprint.Lib.N47_2FinWalOrd
import IGBlueprint.Lib.N47_2FinWalTwo
import IGBlueprint.Lib.N17_1FinFrame
import IGBlueprint.Lib.N15_1Once
import IGBlueprint.Lib.N5_3UniformGraph
import IGBlueprint.Lib.N42_3FinChord

/-!
# Node 47.2, the walks and the counterflow of fixed boundary data

`tri_fixed`: for fixed boundary data which permit the two walks, almost surely the two outward walks and the path which `jointGraph`
reads off the returned field satisfy the conditions `Tri` for the frontier order (nodes 15.1, 17.1 and the first paper).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField IGBlueprint.Lib.N16_1Fin
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

variable {K : ℝ} {b : Steps}

theorem jointGraph_spec : Measurable jointGraph ∧ ∀ k w, 0 < k → w.ordered → FieldGraph k w (fun H => jointGraph ((k, w), H)) := by
  exact Classical.epsilon_spec N5_3.exists_uniform_pathGraph

/-- **A frame on the space of the field.** -/
theorem frame_law (hK : 4 < K) (hb : b.valid) [IsProbabilityMeasure b.law] (hl : (b.innerWord K).legal) :
    ∃ (X : HField → Stage) (E : History HField), N17_1Fin.Frame K b (b.innerWord K) b.law (fun ω => ω) X E := by
  have hk := N15_1.dual_pos hK
  have hk4 := N15_1.dual_lt_four hK
  have hK0 : 0 < K := by linarith
  have hgff : IsGFFWithBoundaryData b.law (fun ω : HField => ω) b.value b.changes := (gff_of_law hb).2
  have hw : flowWord K (returnData (Real.pi * chiC (dual K)) (chiC (dual K)) b.value) (returnExcept b.changes) 0 = b.innerWord K :=
    (inner_eq K b).symm
  have hcf := Theorem14.GW4Traverse.isCenteredCounterflowDriver_cfDrv theorem12Param hk
    b.value b.changes N2_3.theorem13 hb hgff
  set W : ℝ≥0 → HField → ℝ := fun t ω => (Theorem14.GW4Traverse.cfDrv theorem12Param hk b.value b.changes ω).1 t
  set ζ : HField → ℝ≥0∞ := fun ω => (Theorem14.GW4Traverse.cfDrv theorem12Param hk b.value b.changes ω).2
  obtain ⟨p1, p2, p3⟩ := counterflow_path hk (N17_1Fin.dual_dual hK0) hb hgff hcf hl hw
  classical
  let X : HField → Stage := fun ω => ⟨⟨fun t => W t ω, fun _ _ _ => 0, ζ ω⟩,
    if h : ∃ a : Stage, Nice a ∧ (a.W = fun t => W t ω) ∧ drvPath (fun t => W t ω) (ζ ω) = a.path then
      h.choose.η else fun _ => 0⟩
  have hX : ∀ᵐ ω ∂b.law, Nice (X ω) ∧ drvPath (fun t => W t ω) (ζ ω) = (X ω).path := by
    filter_upwards [p3] with ω ⟨h1, h2⟩
    have hη : (X ω).η = h2.choose.η := dite_eq_left h2
    obtain ⟨hn, hW, hp⟩ := h2.choose_spec
    have hlife : (X ω).life = h2.choose.life := h1.trans hn.2.1.symm
    have hW' : (X ω).W = h2.choose.W := hW.symm
    refine ⟨?_, ?_⟩
    · unfold Nice Stage.generated at hn ⊢
      rw [hη, hlife, hW']
      exact hn
    · refine Eq.trans hp ?_
      unfold Stage.path Stage.fromTime Stage.endPoint
      rw [hη, hlife]
      congr 1
  obtain ⟨E, hE⟩ := exists_isStagedHistory hk hk4 b.value b.changes hb hgff
  refine ⟨X, E, hb, hgff, hcf, hX.mono fun _ h => h.1, hE, ?_, ?_⟩
  · exact p1.congr (hX.mono fun _ h => h.2)
  · rw [← p2]
    exact (Measure.map_congr (hX.mono fun _ h => h.2)).symm

/-- **The path read off the returned field is the counterflow.** -/
theorem frame_path (hK : 4 < K) (hl : (b.innerWord K).legal) [IsProbabilityMeasure b.law] {X : HField → Stage} {E : History HField}
    (F : N17_1Fin.Frame K b (b.innerWord K) b.law (fun ω => ω) X E) :
    ∀ᵐ ω ∂b.law, jointGraph ((K, b.innerWord K), signedIn (dual K) ω) = (X ω).path := by
  have hK0 : 0 < K := by linarith
  have h1 := N33_1FinBd.counterflow_pair (N15_1.dual_pos hK) (N17_1Fin.dual_dual hK0) F.valid F.gff F.flow hl (inner_eq K b).symm
  have h2 := (jointGraph_spec.2 K _ hK0 hl.1).2
  rw [← h1.2] at h2
  filter_upwards [ae_of_ae_map h1.1 h2, F.live] with ω h3 h4
  rw [N42_3Fin.signedIn_eq]
  refine h3.trans ?_
  show drvPath (X ω).W (X ω).life = _
  rw [h4.2.1]
  exact h4.drvPath

/-- A tame curve with the finite points of a simple chord is this chord. -/
theorem eq_chord {q L : Curve} (hq : N42_1Fin.Tame q) (hs : L.Simple) (hh : halfChord L) (h : q.finiteTrace = L.finiteTrace) :
    q = L := by
  have h0 : pt '' L.finiteTrace ⊆ q.trace := by rw [← h]; rintro _ ⟨z, hz, rfl⟩; exact hz
  have h1 : pole ∈ q.trace := by
    have hc : Tendsto L.run (𝓝[<] 1) (𝓝 (L.run 1)) := (N17_2Window.continuous_run L).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hf : L.run 1 = pole := hh.2.1
    rw [hf] at hc
    refine (N9_8.isClosed_trace q).mem_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    refine h0 ?_
    have hne : L.run t ≠ pole := fun e => ht.2.ne (hs ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hf.symm))
    have hmem : L.run t ∈ L.trace := ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    rw [N17_1Fin.trace_of_finite hh] at hmem
    exact hmem.resolve_left hne
  have h2 : q.trace = L.trace := by rw [N17_1Fin.trace_of_finite hh, ← h]; exact N42_3Fin.trace_of_pole h1
  have h3 : q.Nontrivial := by
    refine ⟨pole, h1, pt 0, ?_, (OnePoint.coe_ne_infty _).symm⟩
    rw [← hq.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact N15_8Fin.ext_trace (hq.simple h3) hs (hq.start.trans hh.1.symm) h2

theorem walk_tame {k : ℝ} (hk : flowing k) (hb : b.valid) (ha : b.permits k tipPlan) (s : Side) :
    ∀ᵐ ω ∂b.law, N42_1Fin.Tame (Outward.result k b [foreverTurn s.θ s] ω).state.past := by
  have hv : BoundaryPlan.valid [foreverTurn s.θ s] := side_valid s
  filter_upwards [N42_1Fin.ae_path hk hb hv (permits_mono ha (side_sub s))] with ω h1
  rw [N42_1Fin.result_eq hk hv.2.2 h1]
  exact (h1.st _).tame

/-- The walks as curves. -/
def wk (k : ℝ) (b : Steps) (s : Side) (ω : HField) : Curve := (Outward.result k b [foreverTurn s.θ s] ω).state.past

/-- **The conditions hold for fixed boundary data.** -/
theorem tri_fixed (hK : 4 < K) (hb : b.valid) (ha : b.permits (dual K) tipPlan) :
    ∀ᵐ ω ∂b.law, Tri (wk (dual K) b .left ω) (wk (dual K) b .right ω) (jointGraph ((K, b.innerWord K), signedIn (dual K) ω)) := by
  have hP : IsProbabilityMeasure b.law := (gff_of_law hb).1
  have hk := dual_flowing hK
  have hl := inner_legal hK hb ha
  obtain ⟨X, E, F⟩ := frame_law hK hb hl
  have hE := F.hist
  have hζ : ∀ᵐ ω ∂b.law, (X ω).life = ⊤ := F.live.mono fun _ h => h.2.1
  have h12 : InteractingSLE.Exist.Theorem12Statement.{0} := InteractingSLE.Wire.T14Asm7.h12
  have h13 : InteractingSLE.Exist.Theorem13Statement.{0} := InteractingSLE.Wire.T14Asm7.h13
  have hPP := InteractingSLE.Wire.walkProperRegStatements_of_thm12_thm13 h12 h13 h12 h13
  have hNR := InteractingSLE.Theorem14.WalkPiece.rightWalkNegRealRegStatement_of_theorem13 hPP.1 h13
  have hr := (n15_1 K hK).1 (b.innerWord K) (N5_2.ready_of_legal hl)
  rw [← F.law] at hr
  filter_upwards [frame_path hK hl F, F.live, two_walks hk hb ha hE, walk_tame hk hb ha .left, walk_tame hk hb ha .right,
    (n15_1 K hK).2 b.law b _ X E hb F.gff F.flow F.live' hE, N15_1.walks_in_range hK b.law b _ X E hb F.gff F.flow F.live' hE,
    hNR (dual K) hk.1 hk.2 b.value b.changes hb b.law _ F.gff _ _ F.flow hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    ae_of_ae_map F.meas hr] with ω e1 e2 e3 e4 e5 e6 e7 e8 e9
  obtain ⟨L, R, hL, hR, o1, o2, o3, o4, o5, o6, -, -, o7, o8, -, o9, -⟩ := e6
  have eL : wk (dual K) b .left ω = L := eq_chord e4 o1 o3 ((e3 .left).trans hL.symm)
  have eR : wk (dual K) b .right ω = R := eq_chord e5 o2 o4 ((e3 .right).trans hR.symm)
  obtain ⟨⟨-, r1⟩, -, r2⟩ := e7
  rw [← hR, ← e2.completed] at r1
  rw [← hL, ← e2.completed] at r2
  rw [eL, eR, e1]
  refine ⟨⟨X ω, e2, rfl⟩, o1, o2, o3, o4, o5, o6, fun x y hxy hy => ?_, o7, o8, e9.1, o9, r1, r2⟩
  by_contra hn
  push Not at hn
  rw [N15_1.walk_right] at hR
  have h1 : ((↑) : ℝ → ℂ) '' Icc x y ⊆ ExplState.physSet (dual K) b.value b.changes
      (boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true)
      (fun i => E (boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true) i ω) ∩ ((↑) : ℝ → ℂ) '' Iio 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hR ▸ hn z hz, z, hz.2.trans_lt hy, rfl⟩
  have h2 := e8 _ h1 (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn)
  exact hxy.ne (Complex.ofReal_injective (h2 ⟨x, ⟨le_rfl, hxy.le⟩, rfl⟩ ⟨y, ⟨hxy.le, le_rfl⟩, rfl⟩))

end IGBlueprint.Lib.N47_2Fin.Wal
