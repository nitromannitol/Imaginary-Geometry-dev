import IGBlueprint.Lib.N78_1FinWrd
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N77_5RayOuter
import IGBlueprint.Lib.N53_2FinExp
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N29_5FinCurve

/-! Node 78.1: the words and the root of `stub_lenses`, from `StubLenses.lean` of the other group (l. 1730 to the end), text and names unchanged, over the
common words. -/

section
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
end

section
/-! Piece `FacesAreLenses` of `stub_lenses`: every bounded face of the stub is a lens of the first path. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)

/-- The finite points of the exponential of a lifted line are those of the line, and the origin. -/
theorem stub_lift_trace {a : Passage} {A : Curve} (h : a.lifts A) :
    (∀ w : ℂ, pt w ∈ A.trace → w = 0 ∨ w ∈ Complex.exp '' range a.pos) ∧
      ∀ x : ℝ, pt (Complex.exp (a.pos x)) ∈ A.trace := by
  have hp := N77_5Second.pl h.1
  have htr := N29_5Fin.packed_trace hp
  have hsub : a.packedLine.trace ⊆ N53_2Fin.Pts := by
    rw [htr]
    rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩
    by_cases h0 : t ≤ 0
    · left; simp [N29_5Fin.lineArc, h0]
    by_cases h1 : 1 ≤ t
    · right; left; simp [N29_5Fin.lineArc, h0, h1]
    · right; right
      exact ⟨a.pos (lt t), by rw [N29_5Fin.lineArc_mid ⟨not_le.1 h0, not_le.1 h1⟩]⟩
  have hA : A.trace = expPacked '' a.packedLine.trace := by
    rw [← h.2]; exact N53_2Fin.exp_trace hsub
  constructor
  · intro w hw
    rw [hA, htr] at hw
    obtain ⟨_, ⟨_, ⟨t, _, rfl⟩, rfl⟩, e⟩ := hw
    by_cases h0 : t ≤ 0
    · have e1 : lineArc a.pos t = -1 := by simp [N29_5Fin.lineArc, h0]
      rw [e1, N42_4Fin.expPacked_neg] at e
      exact Or.inl (OnePoint.coe_injective e).symm
    by_cases h1 : 1 ≤ t
    · have e1 : lineArc a.pos t = 1 := by simp [N29_5Fin.lineArc, h0, h1]
      rw [e1, N42_4Fin.expPacked_one] at e
      exact absurd e.symm (OnePoint.coe_ne_infty w)
    · rw [N29_5Fin.lineArc_mid ⟨not_le.1 h0, not_le.1 h1⟩, N34_5FinPrj.expPacked_pk] at e
      exact Or.inr ⟨_, ⟨lt t, rfl⟩, OnePoint.coe_injective e⟩
  · intro x
    obtain ⟨t, ht, hx⟩ := N29_5Fin.exists_lt x
    rw [hA, htr]
    refine ⟨pt (pk (a.pos x)), ⟨pk (a.pos x), ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩, rfl⟩,
      N34_5FinPrj.expPacked_pk _⟩
    rw [N29_5Fin.lineArc_mid ht, hx]

/-- The stub lies on the curve, holds the origin, and the curve leaves it only outwards. -/
theorem stub_prefix {A : Curve} {s : ℝ} (hA : A ∈ properCurves) (hg : stubGeometry A) :
    (orderedPrefix A s).trace ⊆ A.trace ∧ pt 0 ∈ (orderedPrefix A s).trace ∧
      A.trace ⊆ (orderedPrefix A s).trace ∪ closedExterior (orderedPrefix A s) := by
  obtain ⟨t, ht⟩ := N77_5RayMeas.prefix_nonempty hg s
  have htr : (orderedPrefix A s).trace = A.run '' Icc 0 t := by
    have e : orderedPrefix A s = A.part 0 t := ht.2.symm
    rw [e]; exact N15_1.trace_part A le_rfl ht.1.1 ht.1.2
  refine ⟨?_, ?_, ?_⟩
  · rw [htr]
    exact image_mono (Icc_subset_Icc le_rfl ht.1.2)
  · rw [htr]
    exact ⟨0, ⟨le_rfl, ht.1.1⟩, hA.1⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hc : (coordinateRay A).capTime A s ≤ t := csInf_le ⟨0, fun v hv => hv.1.1⟩ ht
    by_cases h : u ≤ (coordinateRay A).capTime A s
    · left
      rw [htr]
      exact ⟨u, ⟨hu.1, h.trans hc⟩, rfl⟩
    · right
      exact hg.2.2.1 s ⟨u, ⟨(not_le.1 h).le, hu.2⟩, rfl⟩

theorem facesAreLenses : FacesAreLenses := by
  intro s A hA ⟨B, hB⟩
  obtain ⟨hprop, hg, _, hlens⟩ := hA
  have hord := hB.2.1
  have hlift : (heldLift A).lifts A := hord.1
  obtain ⟨T, _, hlp⟩ := N77_5Second.triple_of hord
  obtain ⟨_, _, _, hbij, -⟩ := hlp
  obtain ⟨htr1, htr2⟩ := stub_lift_trace hlift
  have hD : DenseRange planeList := Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f)
    ⟨_, TopologicalSpace.denseRange_denseSeq ℂ⟩
  set a := heldLift A with ha
  set c := (heldLift A).translate 1 with hc
  -- the lens of a gap component has a first point of the list
  have hcomp : ∀ y ∈ a.gapRegion c, ∃ l : Lens, (l.incident a c ∧ l.scaled) ∧
      l.physical = Complex.exp '' connectedComponentIn (a.gapRegion c) y := by
    intro y hy
    obtain ⟨l, hl, e⟩ := hlens _ ⟨y, hy, rfl⟩
    exact ⟨l, hl, by rw [Lens.physical, e]⟩
  constructor
  · obtain ⟨x, _, hx⟩ := N77_5Second.exists_gap T (show (0 : ℝ) < 1 by norm_num)
    have hy : (relativeLift a B).pos x ∈ a.gapRegion c := hx
    obtain ⟨l, hl, e⟩ := hcomp _ hy
    have hopen : IsOpen l.physical := Complex.isOpenMap_exp _ l.dom.isOpen
    have hne : l.physical.Nonempty := by
      rw [e]; exact ⟨_, _, mem_connectedComponentIn hy, rfl⟩
    have hex : ∃ i, planeList i ∈ l.physical := hD.exists_mem_open hopen hne
    exact ⟨Nat.find hex, l, hl, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  · rintro m ⟨hm1, hm2, hm3⟩
    obtain ⟨hsub, h0, hext⟩ := stub_prefix (s := s) hprop hg
    set S := orderedPrefix A s with hS
    set z := planeList m with hz
    have hSc : IsClosed S.trace := (N4_1.isCompact_trace S).isClosed
    have hzA : pt z ∉ A.trace := by
      intro hzA
      rcases hext hzA with h | h
      · exact hm1 h
      · have hV : IsOpen (connectedComponentIn S.traceᶜ (pt z)) := hSc.isOpen_compl.connectedComponentIn
        obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h _ hV (mem_connectedComponentIn hm1)
        apply hm2
        rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
        exact mem_connectedComponentIn hm1
    have hz0 : z ≠ 0 := fun h => hm1 (h ▸ h0)
    have hzs : z ∈ a.slitRegion := by
      rintro (h | ⟨_, ⟨x, rfl⟩, h⟩)
      · exact hz0 h
      · exact hzA (h ▸ htr2 x)
    obtain ⟨y, hy, hyz⟩ := hbij.surjOn hzs
    obtain ⟨l, hl, e⟩ := hcomp y hy
    have hzl : z ∈ l.physical := by
      rw [e]; exact ⟨y, mem_connectedComponentIn hy, hyz⟩
    refine ⟨l, hl, hzl, fun i hi hil => hm3 i hi ?_⟩
    have hconn : IsPreconnected ((fun w : ℂ => pt w) '' l.physical) := by
      rw [e]
      exact (isPreconnected_connectedComponentIn.image _ Complex.continuous_exp.continuousOn).image _
        OnePoint.continuous_coe.continuousOn
    have hin : (fun w : ℂ => pt w) '' l.physical ⊆ S.traceᶜ := by
      rintro _ ⟨w, hw, rfl⟩ hwS
      rw [e] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      have hvs := hbij.mapsTo (connectedComponentIn_subset _ _ hv)
      rcases htr1 _ (hsub hwS) with h | h
      · exact hvs (Or.inl h)
      · exact hvs (Or.inr h)
    exact hconn.subset_connectedComponentIn ⟨z, hzl, rfl⟩ hin ⟨_, hil, rfl⟩

end IGBlueprint.E3
end

section
/-! The piece `OuterFromChords` of `stub_lenses`, reduced to one geometric statement, `OuterSuffix`: the second path from
the access on is the image of a tail of the packed lift, and that tail is the closure of the chords of the outer lenses. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint IGBlueprint.Lib

/-- **Open.** The second path from the access on is the projection of the tail, after some time `σ`, of its packed lift;
the tail ends at the end `pt 1` of the packed line and is the closure of the pieces of the lift across the lenses not enclosed by the stub. -/
def OuterSuffix : Prop :=
  ∀ s : ℝ, ∀ A : Curve, GoodFirst s A → ∀ B : Curve, GoodSecond A B →
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧
      B.part (accessTime s (A, B)) 1 = ((relativeLift (heldLift A) B).packedLine.part σ 1).map expPacked ∧
      ((relativeLift (heldLift A) B).packedLine.part σ 1).finish = pt 1 ∧
      ((relativeLift (heldLift A) B).packedLine.part σ 1).trace =
        closure (⋃ m ∈ lensIdx A \ faceIdx (orderedPrefix A s),
          ((relativeLift (heldLift A) B).packedLine.between (lensAt A m).entry (lensAt A m).exit).trace)

/-- Two simple curves with the same trace and the same finish have the same start. -/
theorem start_of_trace_finish {a b : Curve} (ha : a.Simple) (hb : b.Simple) (hfn : a.finish = b.finish)
    (htr : a.trace = b.trace) : a.start = b.start := by
  let ea := N7_4.homeo_of_simple ha
  let eb := N7_4.homeo_of_simple hb
  let e : unitInterval ≃ₜ unitInterval := ea.trans ((Homeomorph.setCongr htr).trans eb.symm)
  have he : ∀ u, b.rep (e u) = a.rep u := fun u =>
    congrArg Subtype.val (eb.apply_symm_apply (Homeomorph.setCongr htr (ea u)))
  have h1 : e 1 = 1 := by
    refine N7_1C.injective_rep hb ?_
    rw [he, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
    exact hfn
  have h0 : e 0 = 0 := by
    rcases e.continuous.strictMono_of_inj e.injective with h | h
    · obtain ⟨v, hv⟩ := e.surjective 0
      refine le_antisymm ?_ unitInterval.nonneg'
      calc e 0 ≤ e v := h.monotone unitInterval.nonneg'
        _ = 0 := hv
    · have h01 : (0 : unitInterval) < 1 := zero_lt_one
      have := h h01
      rw [h1] at this
      exact absurd this (not_lt.2 unitInterval.le_one')
  have := he 0
  rw [h0, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at this
  exact this.symm

/-- **`OuterFromChords` from `OuterSuffix`.** -/
theorem outerFromChords_of (hS : OuterSuffix) : OuterFromChords := by
  intro s A hA B B' hB hB' hchord
  obtain ⟨σ, h0, h1, hP, hfin, htr⟩ := hS s A hA B hB
  obtain ⟨σ', h0', h1', hP', hfin', htr'⟩ := hS s A hA B' hB'
  show B.part (accessTime s (A, B)) 1 = B'.part (accessTime s (A, B')) 1
  rw [hP, hP']
  set b := (relativeLift (heldLift A) B).packedLine with hb
  set b' := (relativeLift (heldLift A) B').packedLine with hb'
  have hbs : b.Simple := N29_5Fin.packed_simple (N77_5Second.pl hB.2.1.2.1.1)
  have hbs' : b'.Simple := N29_5Fin.packed_simple (N77_5Second.pl hB'.2.1.2.1.1)
  have hbtw : ∀ m ∈ lensIdx A \ faceIdx (orderedPrefix A s),
      b.between (lensAt A m).entry (lensAt A m).exit = b'.between (lensAt A m).entry (lensAt A m).exit := by
    intro m hm
    have hsp := lensAt_spec hm.1
    have hl := hsp.1
    have hv := hl.1.1
    set l := lensAt A m with hlm
    have hbij : BijOn l.chart (closure half) (closure l.room) := hv.2.2.2.1
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hco : ContinuousOn (InverseOn l.chart (closure half)) (closure l.room) := by
      rw [← hbij.image_eq]
      exact N14_1.continuousOn_inverseOn hK hv.2.2.1 hbij.injOn
    have hinj : InjOn (InverseOn l.chart (closure half)) (closure l.room) := by
      intro x hx y hy hxy
      rw [← hbij.image_eq] at hx hy
      rw [← (N14_1.inverseOn_spec hx).2, ← (N14_1.inverseOn_spec hy).2, hxy]
    have hsub : (b.between l.entry l.exit).trace ⊆ closure l.room := by
      rw [(hB.2.2.1 l hl).2.1]; exact inter_subset_right
    have hsub' : (b'.between l.entry l.exit).trace ⊆ closure l.room := by
      rw [(hB'.2.2.1 l hl).2.1]; exact inter_subset_right
    exact N7_4.map_injective_on isClosed_closure.isCompact hsub hsub' hco hinj (hchord m hm)
  have htrace : (b.part σ 1).trace = (b'.part σ' 1).trace := by
    rw [htr, htr']
    exact congrArg closure (iUnion₂_congr fun m hm => by rw [hbtw m hm])
  have hs1 : (b.part σ 1).Simple := N4_5B.simple_part hbs h0 h1 le_rfl
  have hs2 : (b'.part σ' 1).Simple := N4_5B.simple_part hbs' h0' h1' le_rfl
  have hfn : (b.part σ 1).finish = (b'.part σ' 1).finish := by rw [hfin, hfin']
  rw [N7_4.eq_of_simple_trace_ends hs1 hs2 (start_of_trace_finish hs1 hs2 hfn htrace) hfn htrace]

end IGBlueprint.E3
end

section
/-! `stub_lenses` from the statements that are still open: `OuterSuffix`, `SecondFromStub` and the two supplied ones,
`OuterMeasurable` and `FirstGeometry`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

theorem stub_lenses_of_open (hO : OuterSuffix) (hS : SecondFromStub)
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
                B = h (stubOuter (u - (n : ℝ)) (A, B), ζ) :=
  stub_lenses_of facesAreLenses (outerFromChords_of hO) hS p P hP u hu n hM hG

end IGBlueprint.E3
end
