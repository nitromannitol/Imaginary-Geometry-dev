import IGBlueprint.Lib.N16_1FinRet
import IGBlueprint.Lib.N15_1Components
import IGBlueprint.S15Shore
import IGBlueprint.Lib.N15_8FinArc
import InteractingSLE.Spec.Supplement.GW4TraverseField

/-!
# Node 17.1: a field and its boundary walks for a given word

`Frame K b w P h X E`: a field `h` of step data `b`, its complete centred counterflow `X`, whose path is a chord
of the word `w`, and the staged histories `E` of the boundary walks. `exists_frame`: such data exist for every
step function whose returned word is legal. `Frame.front`: the frontier order of node 15.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open IGBlueprint.Lib.N16_1Fin
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

/-- The frontier facts of a counterflow `c` with its two walks. -/
structure Front (L R c : Curve) : Prop where
  order : frontierOrder L R c
  closed : IsClosed c.finiteTrace
  dense : closure (c.finiteTrace ∩ QuantumZipper.H) = c.finiteTrace
  sideR : rightSideOf c.finiteTrace = rightSideOf R.finiteTrace
  sideL : leftSideOf c.finiteTrace = leftSideOf L.finiteTrace
  rimR : frontier (rightSideOf c.finiteTrace) ∩ QuantumZipper.H = R.finiteTrace ∩ QuantumZipper.H
  rimL : frontier (leftSideOf c.finiteTrace) ∩ QuantumZipper.H = L.finiteTrace ∩ QuantumZipper.H
  floorR : R.finiteTrace ∩ ((↑) : ℝ → ℂ) '' Ici 0 = c.finiteTrace ∩ ((↑) : ℝ → ℂ) '' Ici 0
  floorL : L.finiteTrace ∩ ((↑) : ℝ → ℂ) '' Iic 0 = c.finiteTrace ∩ ((↑) : ℝ → ℂ) '' Iic 0

theorem trace_of_finite {c : Curve} (hc : halfChord c) : c.trace = insert pole (pt '' c.finiteTrace) := by
  ext z
  constructor
  · intro hz
    induction z using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe w => exact Or.inr ⟨w, hz, rfl⟩
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · rw [← hc.2.1]; exact N15_8Fin.finish_mem c
    · exact hw

/-- A simple chord is determined by its finite points. -/
theorem chord_ext {c d : Curve} (hc : c.Simple) (hd : d.Simple) (hc' : halfChord c) (hd' : halfChord d)
    (h : c.finiteTrace = d.finiteTrace) : c = d :=
  N15_8Fin.ext_trace hc hd (hc'.1.trans hd'.1.symm) (by rw [trace_of_finite hc', trace_of_finite hd', h])

/-- A field with its counterflow and the histories of its boundary walks. -/
structure Frame (K : ℝ) (b : Steps) (w : Word) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField) (X : Ω → Stage) (E : History Ω) : Prop where
  valid : b.valid
  gff : IsGFFWithBoundaryData P h b.value b.changes
  flow : IsCenteredCounterflowDriver (dual K) P h (fun t ω => (X ω).W t) (fun ω => (X ω).life)
  live : ∀ᵐ ω ∂P, Nice (X ω)
  hist : IGHistories (dual K) b P h E
  meas : AEMeasurable (fun ω => (X ω).path) P
  law : P.map (fun ω => (X ω).path) = chordal K w

theorem dual_dual {K : ℝ} (hK : 0 < K) : 16 / dual K = K := by
  unfold dual; field_simp

/-- **Frames exist.** -/
theorem exists_frame {K : ℝ} (hK : 4 < K) {b : Steps} (hb : b.valid) {w : Word} (hl : w.legal)
    (hw : flowWord K (returnData (Real.pi * chiC (dual K)) (chiC (dual K)) b.value)
      (returnExcept b.changes) 0 = w) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (h : Ω → HField) (X : Ω → Stage) (E : History Ω),
      Frame K b w P h X E := by
  have hk := N15_1.dual_pos hK
  have hk4 := N15_1.dual_lt_four hK
  have hK0 : 0 < K := by linarith
  obtain ⟨c, hcs, hcJ, hcb⟩ := Supp8.HullDetGen.exists_sorted_fn_eq hb
  have hgff : IsGFFWithBoundaryData c.gffLaw (id : HField → HField) b.value b.changes :=
    isGFFWithBoundaryData_of_subset (S' := (c.jumps : Set ℝ)) (by rw [hcJ])
      (fun x hx => hcb x (by rw [hcJ] at hx; exact hx)) (c.isGFFWithBoundaryData_gffLaw hcs)
  have hcf := Theorem14.GW4Traverse.isCenteredCounterflowDriver_cfDrv theorem12Param hk
    b.value b.changes N2_3.theorem13 hb hgff
  set W : ℝ≥0 → HField → ℝ := fun t ω => (Theorem14.GW4Traverse.cfDrv theorem12Param hk b.value b.changes ω).1 t
  set ζ : HField → ℝ≥0∞ := fun ω => (Theorem14.GW4Traverse.cfDrv theorem12Param hk b.value b.changes ω).2
  obtain ⟨p1, p2, p3⟩ := counterflow_path hk (dual_dual hK0) hb hgff hcf hl hw
  classical
  let X : HField → Stage := fun ω => ⟨⟨fun t => W t ω, fun _ _ _ => 0, ζ ω⟩,
    if h : ∃ a : Stage, Nice a ∧ (a.W = fun t => W t ω) ∧ drvPath (fun t => W t ω) (ζ ω) = a.path then
      h.choose.η else fun _ => 0⟩
  have hX : ∀ᵐ ω ∂c.gffLaw, Nice (X ω) ∧ drvPath (fun t => W t ω) (ζ ω) = (X ω).path := by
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
  refine ⟨HField, inferInstance, inferInstance, c.gffLaw, inferInstance, id, X, E, hb, hgff, hcf,
    hX.mono fun _ h => h.1, hE, ?_, ?_⟩
  · exact p1.congr (hX.mono fun _ h => h.2)
  · rw [← p2]
    exact (Measure.map_congr (hX.mono fun _ h => h.2)).symm

namespace Frame

variable {K : ℝ} {b : Steps} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

theorem live' (F : Frame K b w P h X E) : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated :=
  F.live.mono fun _ h => ⟨h.2.1, h.1⟩

/-- **The frontier of the counterflow of a frame.** -/
theorem front (F : Frame K b w P h X E) (hK : 4 < K) : ∀ᵐ ω ∂P, ∃ L R : Curve,
    Front L R ((X ω).path.map exchange) ∧ L.finiteTrace = boundaryWalkSet (dual K) b E .left ω ∧
      R.finiteTrace = boundaryWalkSet (dual K) b E .right ω := by
  filter_upwards [(n15_1 K hK).2 P b h X E F.valid F.gff F.flow F.live' F.hist,
    N15_1.walk_chords hK P b h X E F.valid F.gff F.flow F.live' F.hist, F.live] with ω h1 h2 h3
  obtain ⟨L, R, hL, hR, ho⟩ := h1
  obtain ⟨L', R', hL', hR', sL, sR, cL, cR, ⟨k1, k2⟩, ⟨s1, s2⟩, ⟨r1, r2⟩, f1, f2⟩ := h2
  obtain rfl := chord_ext ho.1 sL ho.2.2.1 cL (hL.trans hL'.symm)
  obtain rfl := chord_ext ho.2.1 sR ho.2.2.2.1 cR (hR.trans hR'.symm)
  have hr := h3.completed
  exact ⟨L, R, ⟨ho, by rw [hr]; exact k1, by rw [hr]; exact k2, by rw [hr, hR]; exact s1,
    by rw [hr, hL]; exact s2, by rw [hr, hR]; exact r1, by rw [hr, hL]; exact r2,
    by rw [hr, hR]; exact f1, by rw [hr, hL]; exact f2⟩, hL, hR⟩

end Frame

end IGBlueprint.Lib.N17_1Fin
