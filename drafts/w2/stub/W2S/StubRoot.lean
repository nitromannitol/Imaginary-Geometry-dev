import W2S.E5Rules
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.CurveBorel

/-! Root of `stub_lenses` (node 78.1, geometry of lem:singlestub). The statement of the task is derived from
five named statements: `OuterMeasurable` and `FirstGeometry` (both already in the task list, with their own
suppliers) and three new deterministic pieces `FacesAreLenses`, `OuterFromChords`, `SecondFromStub`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The traversal of one lens of the first path `A` by the second path `B` (the `part` of `pairComponents`). -/
def lensPart (A : Curve) (l : Lens) (B : Curve) : Curve := l.traversal (relativeLift (heldLift A) B).packedLine

/-- The last time of the second path inside the filled stub of the first one (`0` if there is none): the access `O`. -/
def accessTime (s : ℝ) (x : DirectedPair) : ℝ :=
  sSup {t | t ∈ unitInterval ∧ x.2.run t ∈ interior (stubHull (orderedPrefix x.1 s))}

/-- The retained segment and the second path from the access on. -/
def stubOuter (s : ℝ) (x : DirectedPair) : Curve × Curve :=
  (orderedPrefix x.1 s, x.2.part (accessTime s x) 1)

/-- The indices of the bounded faces of a stub: the first point of `planeList` in each. Read from the stub alone. -/
def faceIdx (S : Curve) : Set ℕ :=
  {m | pt (planeList m) ∈ S.traceᶜ ∧ pt (planeList m) ∉ connectedComponentIn S.traceᶜ pole ∧
    ∀ i < m, pt (planeList i) ∉ connectedComponentIn S.traceᶜ (pt (planeList m))}

/-- `l` is a normalized lens of `A` whose first point of `planeList` has index `m`. -/
def stubLensAt (A : Curve) (m : ℕ) (l : Lens) : Prop :=
  (l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled) ∧ planeList m ∈ l.physical ∧
    ∀ i < m, planeList i ∉ l.physical

def lensAt (A : Curve) (m : ℕ) : Lens := Classical.epsilon (stubLensAt A m)

def lensIdx (A : Curve) : Set ℕ := {m | ∃ l, stubLensAt A m l}

/-- What is used of the first path: it holds almost surely. -/
def GoodFirst (s : ℝ) (A : Curve) : Prop :=
  A ∈ properCurves ∧ stubGeometry A ∧ singleTip A s ∧
    ∀ U, IsComp ((heldLift A).gapRegion ((heldLift A).translate 1)) U →
      ∃ l : Lens, (l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled) ∧ points l.dom = U

/-- What is used of the second path given the first: it holds almost surely. -/
def GoodSecond (A B : Curve) : Prop :=
  B ∈ properCurves ∧ orderedLifts (heldLift A) (relativeLift (heldLift A) B) (A, B) ∧
  (∀ l : Lens, l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled →
    l.crosses (relativeLift (heldLift A) B).packedLine) ∧
  ∀ l j : Lens, l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled →
    j.incident (heldLift A) ((heldLift A).translate 1) ∧ j.scaled →
    (heldLift A).packedLine.precedes l.exit j.entry →
    (relativeLift (heldLift A) B).packedLine.precedes l.exit j.entry

/-! ### The pieces -/

/-- Supplier: `stubOuter_aemeasurable` of the task file. -/
def OuterMeasurable (p : PairParameters) (P : Measure DirectedPair) (u : ℝ) (n : ℕ) : Prop :=
  AEMeasurable (stubOuter (u - (n : ℝ))) P

/-- Supplier: `geometry_ae` (node 77.5). -/
def FirstGeometry (P : Measure DirectedPair) : Prop :=
  ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1

/-- Piece 1: there is a lens, and every bounded face of the stub is a lens of the whole first path. -/
def FacesAreLenses : Prop :=
  ∀ (s : ℝ) (A : Curve), GoodFirst s A → (∃ B, GoodSecond A B) →
    (lensIdx A).Nonempty ∧ faceIdx (orderedPrefix A s) ⊆ lensIdx A

/-- Piece 2: the outer part is fixed by the chords of the lenses outside the stub. -/
def OuterFromChords : Prop :=
  ∀ (s : ℝ) (A : Curve), GoodFirst s A → ∀ B B' : Curve, GoodSecond A B → GoodSecond A B' →
    (∀ m ∈ lensIdx A \ faceIdx (orderedPrefix A s), lensPart A (lensAt A m) B = lensPart A (lensAt A m) B') →
    (stubOuter s (A, B)).2 = (stubOuter s (A, B')).2

/-- Piece 3: one Borel map, which does not see `A`, puts the second path together. -/
def SecondFromStub : Prop :=
  ∀ s : ℝ, ∃ h : (Curve × Curve) × (ℕ → Curve) → Curve, Measurable h ∧
    ∀ A : Curve, GoodFirst s A → ∀ B : Curve, GoodSecond A B → ∀ ζ : ℕ → Curve,
      (∀ m ∈ faceIdx (orderedPrefix A s), ζ m = lensPart A (lensAt A m) B) → B = h (stubOuter s (A, B), ζ)

/-! ### The root -/

theorem eq_compProd_of_given {P : Measure DirectedPair} [IsFiniteMeasure P] {κ : Kernel Curve Curve}
    [IsMarkovKernel κ] (h : Given P Prod.fst Prod.snd (fun A => κ A)) : P = (P.map Prod.fst).compProd κ := by
  refine Measure.ext_prod fun {S T} hS hT => ?_
  have h5 := h.2.2.2.2 S T hS hT
  rw [show (S ×ˢ T : Set DirectedPair) = {ω | Prod.fst ω ∈ S ∧ Prod.snd ω ∈ T} from rfl, h5,
    show {ω : DirectedPair | Prod.fst ω ∈ S ∧ Prod.snd ω ∈ T} = S ×ˢ T from rfl,
    Measure.compProd_apply_prod hS hT, setLIntegral_map hS (κ.measurable_coe hT) measurable_fst]

theorem lensAt_spec {A : Curve} {m : ℕ} (h : m ∈ lensIdx A) : stubLensAt A m (lensAt A m) :=
  Classical.epsilon_spec h

theorem lensAt_injOn (A : Curve) : InjOn (fun m => (lensAt A m).dom) (lensIdx A) := by
  intro m hm k hk h
  have e : (lensAt A m).physical = (lensAt A k).physical := by
    simp only at h
    unfold Lens.physical
    rw [h]
  have a := lensAt_spec hm
  have b := lensAt_spec hk
  rcases lt_trichotomy m k with c | c | c
  · exact (b.2.2 m c (e ▸ a.2.1)).elim
  · exact c
  · exact (a.2.2 k c (e.symm ▸ b.2.1)).elim

theorem stub_lenses_of (hF : FacesAreLenses) (hO : OuterFromChords) (hS : SecondFromStub)
    (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (n : ℕ) (hM : OuterMeasurable p P u n) (hG : FirstGeometry P) :
    ∃ h : (Curve × Curve) × (ℕ → Curve) → Curve, Measurable h ∧
      ∀ κ : Kernel Curve Curve, IsMarkovKernel κ → Given P Prod.fst Prod.snd (fun A => κ A) →
        ∀ᵐ A ∂P.map Prod.fst, pairComponents p A (κ A) →
          ∃ (lens : ℕ → Lens) (J J' : Set ℕ) (g : (ℕ → Curve) → Curve),
            (∀ m ∈ J ∪ J', (lens m).incident (heldLift A) ((heldLift A).translate 1) ∧ (lens m).scaled) ∧
            InjOn (fun m => (lens m).dom) (J ∪ J') ∧ Disjoint J J' ∧ (J ∪ J').Nonempty ∧ Measurable g ∧
            ∀ᵐ B ∂κ A,
              (stubOuter (u - (n : ℝ)) (A, B)).2
                  = g (J'.piecewise (fun m => lensPart A (lens m) B) (fun _ => default)) ∧
              ∀ ζ : ℕ → Curve, (∀ m ∈ J, ζ m = lensPart A (lens m) B) →
                B = h (stubOuter (u - (n : ℝ)) (A, B), ζ) := by
  set s : ℝ := u - (n : ℝ) with hs
  haveI : IsProbabilityMeasure P := hP.1
  obtain ⟨h, hh, hrec⟩ := hS s
  refine ⟨h, hh, fun κ hκ hgiven => ?_⟩
  haveI := hκ
  have hc := eq_compProd_of_given hgiven
  have hM' : AEMeasurable (stubOuter s) P := hM
  obtain ⟨M, hMm, hMe⟩ : ∃ M : DirectedPair → Curve × Curve, Measurable M ∧ stubOuter s =ᵐ[P] M :=
    ⟨hM'.mk _, hM'.measurable_mk, hM'.ae_eq_mk⟩
  have hx : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ x.2 ∈ properCurves ∧ stubGeometry x.1 ∧ singleTip x.1 s ∧
      stubOuter s x = M x := by
    filter_upwards [hP.2.1, hG, hu, hMe] with x h1 h2 h3 h4
    refine ⟨h1.1, h1.2, h2.2, ?_, h4⟩
    have := (h3 (-(n : ℚ))).1
    rwa [show u + ((-(n : ℚ) : ℚ) : ℝ) = s by rw [hs]; push_cast; ring] at this
  rw [hc] at hx
  filter_upwards [Measure.ae_ae_of_ae_compProd hx] with A hA hpc
  have hgood : ∀ᵐ B ∂κ A, GoodSecond A B := by
    filter_upwards [hA, hpc.2.2.2] with B h1 h2
    exact ⟨h1.2.1, h2.1, h2.2.1, h2.2.2⟩
  obtain ⟨B₀, hB₀⟩ := hgood.exists
  have hfirst : GoodFirst s A := by
    obtain ⟨B, h1⟩ := hA.exists
    exact ⟨h1.1, h1.2.2.1, h1.2.2.2.1, hpc.1⟩
  obtain ⟨hne, hsub⟩ := hF s A hfirst ⟨B₀, hB₀⟩
  set J : Set ℕ := faceIdx (orderedPrefix A s) with hJ
  set J' : Set ℕ := lensIdx A \ J with hJ'
  have hU : J ∪ J' = lensIdx A := union_diff_cancel hsub
  set prt : Curve → ℕ → Curve := fun B => J'.piecewise (fun m => lensPart A (lensAt A m) B) (fun _ => default) with hprt
  set φ : Curve → Curve := fun B => (stubOuter s (A, B)).2 with hφ
  have hprtm : AEMeasurable prt (κ A) := by
    refine aemeasurable_pi_iff.2 fun m => ?_
    by_cases hm : m ∈ J'
    · have e : (fun B => prt B m) = fun B => lensPart A (lensAt A m) B := by
        funext B; simp only [hprt]; rw [piecewise_eq_of_mem _ _ _ hm]
      rw [e]
      exact (hpc.2.1 (lensAt A m) (lensAt_spec hm.1).1).1
    · have e : (fun B => prt B m) = fun _ => (default : Curve) := by
        funext B; simp only [hprt]; rw [piecewise_eq_of_notMem _ _ _ hm]
      rw [e]
      exact aemeasurable_const
  have hφm : AEMeasurable φ (κ A) := by
    refine ⟨fun B => (M (A, B)).2, (hMm.comp measurable_prodMk_left).snd, ?_⟩
    filter_upwards [hA] with B h1
    simp only [hφ]
    rw [h1.2.2.2.2]
  let ψ : (ℕ → Curve) → Curve := fun z =>
    if hz : ∃ B, GoodSecond A B ∧ prt B = z then φ hz.choose else default
  have hψ : ∀ᵐ B ∂κ A, φ B = ψ (prt B) := by
    filter_upwards [hgood] with B hB
    have hz : ∃ B', GoodSecond A B' ∧ prt B' = prt B := ⟨B, hB, rfl⟩
    have c := hz.choose_spec
    simp only [ψ, dif_pos hz]
    refine hO s A hfirst B hz.choose hB c.1 fun m hm => ?_
    have e := congrFun c.2 m
    simp only [hprt] at e
    rw [piecewise_eq_of_mem J' _ _ hm, piecewise_eq_of_mem J' _ _ hm] at e
    exact e.symm
  obtain ⟨g, hg, -, hfac⟩ := IGBlueprint.Lib.AeFactor.ae_factor (P := κ A)
    hprtm.measurable_mk hφm.measurable_mk (ψ := ψ) (by
      filter_upwards [hψ, hprtm.ae_eq_mk, hφm.ae_eq_mk] with B h1 h2 h3
      rw [← h3, ← h2, h1])
  refine ⟨lensAt A, J, J', g, ?_, ?_, ?_, ?_, hg, ?_⟩
  · intro m hm
    exact (lensAt_spec (hU ▸ hm)).1
  · rw [hU]
    exact lensAt_injOn A
  · exact disjoint_sdiff_right
  · rw [hU]
    exact hne
  · filter_upwards [hgood, hfac, hprtm.ae_eq_mk, hφm.ae_eq_mk] with B hB h1 h2 h3
    refine ⟨?_, fun ζ hζ => hrec A hfirst B hB ζ hζ⟩
    have key : φ B = g (prt B) := by rw [h3, h2, h1]
    convert key using 3

end IGBlueprint.E3

#print axioms IGBlueprint.E3.stub_lenses_of
