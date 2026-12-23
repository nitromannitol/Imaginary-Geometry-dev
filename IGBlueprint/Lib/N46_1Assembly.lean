import IGBlueprint.OccupiedStrip
import IGBlueprint.S40Gaps
import IGBlueprint.S19
import IGBlueprint.S29Off
import IGBlueprint.Lib.N46_1BandOrder
import IGBlueprint.Lib.N46_1LoopZero
import IGBlueprint.Lib.N46_1Fibre
import IGBlueprint.Lib.N46_1Walls
import IGBlueprint.Lib.N46_1GapLaw
import IGBlueprint.Lib.N46_1Visit
import IGBlueprint.Lib.N46_1PastSide
import IGBlueprint.Lib.N46_1Readout
import IGBlueprint.Lib.N46_1Project
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N46_1ArmSheet
import IGBlueprint.Lib.N46_1PairMeas
import IGBlueprint.Lib.N46_1Trace

/-! # The assembly of node 46.1 -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

private theorem exchange_twice (y : Sph) : exchange (exchange y) = y := by
  induction y using OnePoint.rec with
  | infty =>
    show exchange (exchange pole) = pole
    simp [exchange, invert, dilation, atInfinity, pole, pt]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      simp [exchange, invert, dilation, atInfinity, pole, pt]
    · have h := IGBlueprint.Lib.N17_2Raw.exchange_pt hz
      show exchange (exchange (pt z)) = pt z
      rw [h, IGBlueprint.Lib.N17_2Raw.exchange_pt (by simpa using inv_ne_zero hz)]
      congr 1
      push_cast
      rw [mul_inv, inv_inv, inv_neg_one]
      ring

/-- The gap chord of a valid lens fills the closed room when the chord fills the half plane. -/
private theorem trace_chart (l : Lens) (hl : l.valid) {c : Curve} (hc : c.trace = closure half) :
    (c.map (l.chart ∘ exchange)).trace = closure l.room := by
  have hmt := IGBlueprint.Lib.N17_2Raw.mapsTo_exchange
  have hch : ContinuousOn l.chart (closure half) := hl.2.2.1
  rw [IGBlueprint.Lib.N19_2.trace_map_eq hc.le
    (hch.comp IGBlueprint.Lib.N17_2Rev.continuous_exchange.continuousOn hmt), hc, image_comp]
  have e : exchange '' closure half = closure half := by
    refine Subset.antisymm hmt.image_subset fun y hy => ?_
    exact ⟨exchange y, hmt hy, exchange_twice y⟩
  rw [e]
  exact hl.2.2.2.1.image_eq

private theorem filling_critical (K : ℝ) (hK : 8 ≤ K) : (criticalPair K).filling K := by
  have hc : (-2 : ℝ) < crit K := by unfold crit; linarith
  have h0 : (0 : ℝ) ≤ crit K := by unfold crit; linarith
  have hcum : ∀ s r, 0 ≤ r → (criticalPair K).cum s r = crit K := by
    intro s r hr
    cases s <;>
      simp [Word.cum, Word.atSide, criticalPair, Word.adjacent, Side.select, hr, Finset.card_univ]
    all_goals
      show ((Finset.univ : Finset (Fin 1)).card : ℝ) * crit K = crit K
      simp
  refine ⟨⟨?_, fun s r hr => by rw [hcum s r hr]; exact hc⟩, fun s r hr => (hcum s r hr).le⟩
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Word.xL, criticalPair, Word.adjacent]
  · fin_cases i; simp [Word.xL, criticalPair, Word.adjacent]
  · fin_cases i; fin_cases j; exact le_rfl
  · fin_cases i; simp [Word.xR, criticalPair, Word.adjacent]

private theorem sq_lt (x : ℝ) : |squeeze x| < 1 := by
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan x
  have hπ := Real.pi_pos
  rw [abs_lt, squeeze]
  constructor
  · rw [lt_div_iff₀ hπ]; linarith
  · rw [div_lt_one hπ]; linarith

private theorem unpack_packed46 (w : ℂ) : unpack (packed w) = w := by
  have h : packed (unpack (packed w)) = packed w :=
    Classical.epsilon_spec (p := fun u => packed u = packed w) ⟨w, rfl⟩
  set u := unpack (packed w)
  have h' := OnePoint.coe_injective h
  have hinj : ∀ a b : ℝ, squeeze a = squeeze b → a = b := by
    intro a b hab
    unfold squeeze at hab
    have hπ := Real.pi_ne_zero
    field_simp at hab
    exact Real.arctan_injective (by linarith)
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp at hre him
  have e1 : u.re = w.re := hinj _ _ hre
  rw [e1] at him
  have hpos : (1 : ℝ) - |squeeze w.re| ≠ 0 := by
    have := sq_lt w.re; intro h0; linarith
  refine Complex.ext e1 (hinj _ _ ?_)
  exact mul_left_cancel₀ hpos him

private theorem packed_ne (w : ℂ) (e : ℝ) (he : |e| = 1) : packed w ≠ pt (e : ℂ) := by
  intro h
  have h' := congrArg Complex.re (OnePoint.coe_injective h)
  simp at h'
  have := sq_lt w.re
  rw [h', he] at this
  exact lt_irrefl 1 this

private theorem expPacked_packed (w : ℂ) : expPacked (packed w) = pt (Complex.exp w) := by
  have h1 : packed w ≠ pt (-1) := by simpa using packed_ne w (-1) (by simp)
  have h2 : packed w ≠ pt 1 := by simpa using packed_ne w 1 (by simp)
  rw [expPacked, if_neg h1, if_neg h2, unpack_packed46]

private theorem clause2 (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h19 : type_of% @IGBlueprint.n19_2)
    (hshape' : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p (sectorField p x)))
    (hcond : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p) (gapGraphs p ∅)) :
    Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p) (highChordKernel K p) := by
    obtain ⟨κ, hκ, hR⟩ := hcond
    refine ⟨κ, hκ, ?_⟩
    have hk0 : 0 < K := by linarith
    filter_upwards [hR, shape_walls K p hK hp hκ.1 hshape', fibre_walls K p hK hp κ hκ] with d hd hs hf
    have hs' := hs
    obtain ⟨-, -, hne, -, hlens, h8, -⟩ := hs
    have hconn := (h8 hK).2
    have hcomp : IsComp (sectorInterior p d) (sectorInterior p d) := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, (hconn.isPreconnected.connectedComponentIn ha).symm⟩
    have hex : ∃ l : Lens, l.occupied p d ∧ l.scaled := by
      obtain ⟨l, h1, h2, -⟩ := hlens _ hcomp
      exact ⟨l, h1, h2⟩
    have hsp : (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled :=
      Classical.epsilon_spec hex
    set l := occupiedStrip p d with hl
    have hdom : points l.dom = sectorInterior p d := by
      have hv : IsComp (sectorInterior p d) (points l.dom) := hsp.1.1.2.1
      obtain ⟨a, ha, he⟩ := hv
      rw [he]
      exact hconn.isPreconnected.connectedComponentIn ha
    have hlaw := (hd.2 l hsp.1).1
    have hg := gap_law K p hK hp l (κ d) hlaw
    have hw := filling_critical K hK
    have hgr := IGBlueprint.Lib.N15_6.fieldGraph_graphPath (k := K) hk0 hw.1.1
    have hpair : HasLawOn (κ d) (fun h : PlaneField =>
        (graphPath K (criticalPair K) (signedIn (dual K) (shift (l.field p 0 h) (π * chi (dual K)))),
          signedIn (dual K) (shift (l.field p 0 h) (π * chi (dual K)))))
        (paired K (criticalPair K)) := by
      have hm : Measurable fun g : HField => (graphPath K (criticalPair K) g, g) :=
        hgr.1.prodMk measurable_id
      refine ⟨hm.comp_aemeasurable hg.1, ?_⟩
      have e : (fun h : PlaneField => (graphPath K (criticalPair K)
            (signedIn (dual K) (shift (l.field p 0 h) (π * chi (dual K)))),
          signedIn (dual K) (shift (l.field p 0 h) (π * chi (dual K))))) =
          (fun g : HField => (graphPath K (criticalPair K) g, g)) ∘
            fun h : PlaneField => signedIn (dual K) (shift (l.field p 0 h) (π * chi (dual K))) := rfl
      rw [e, ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hg.1, hg.2,
        ← IGBlueprint.Lib.N37_3.paired_snd hk0 hw.1.1,
        AEMeasurable.map_map_of_aemeasurable hm.aemeasurable measurable_snd.aemeasurable]
      conv_rhs => rw [← Measure.map_id (μ := paired K (criticalPair K))]
      exact Measure.map_congr (hgr.2.mono fun q hq => by
        show (graphPath K (criticalPair K) q.2, q.2) = q
        rw [hq])
    -- the chord fills the closed room
    have hfill : ∀ᵐ h ∂κ d, (l.gapChord K p h).trace = packedSector p d := by
      have hpath := IGBlueprint.Lib.N15_6.hasLawOn_graphPath (k := K) hk0 hw.1.1
      have h19 := h19 K hK _ hw half (pt 0) pole id IGBlueprint.Lib.N17_2Close.stripChart_id
      have hchord : chordIn id K (criticalPair K) = chordal K (criticalPair K) := by
        have e : (fun c : Curve => c.map id) = id := by
          funext c
          exact IGBlueprint.Lib.N1_1.map_id c
        rw [chordIn, inChart, e, Measure.map_id]
      rw [hchord, ← hpath.2, ← hg.2,
        AEMeasurable.map_map_of_aemeasurable (hg.2 ▸ hpath.1) hg.1] at h19
      have h19' := ae_of_ae_map ((hg.2 ▸ hpath.1).comp_aemeasurable hg.1) h19
      have hval : l.valid := hsp.1.1.1
      have hcl := closure_gap K p hK hp d l hs' hsp.1 hdom
      refine h19'.mono fun h hh => ?_
      rw [← hcl]
      exact trace_chart l hval hh
    refine ⟨hsp.1, hsp.2, hdom, hpair, ?_⟩
    filter_upwards [hf, hfill] with h h1 h2
    have e : highStrip K p h = l.gapChord K p h := by rw [highStrip, h1, ← hl]
    exact ⟨e, e ▸ h2⟩

private theorem clause_point (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (z : ℂ) (hz : z ≠ 0)
    (htrace : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep) ∧
      (highProjection K p x.rep).trace = expPacked '' packedSector p (sectorWalls p x.rep)) :
    ∀ᵐ x ∂wpField p.r, pt z ∈ (highProjection K p x.rep).trace →
      ∃! j : ℤ, stripInside p (deck j z.log) x.rep := by
  filter_upwards [htrace,
      walls_miss K p hK hp z hz] with x hx hmiss hmem
  obtain ⟨hs, htr⟩ := hx
  obtain ⟨-, -, -, hinj, -⟩ := hs
  rw [htr] at hmem
  obtain ⟨y, hy, he⟩ := hmem
  have hw : ∃ w, Complex.exp w = z ∧ w ∈ sectorClosed p (sectorWalls p x.rep) := by
    rcases hy with rfl | rfl | ⟨w, hw, rfl⟩
    · rw [expPacked, if_pos rfl] at he
      exact absurd (OnePoint.coe_injective he).symm hz
    · have h1 : (pt 1 : Sph) ≠ pt (-1) := fun h => by
        have h' := congrArg Complex.re (OnePoint.coe_injective h)
        norm_num at h'
      rw [expPacked, if_neg h1, if_pos rfl] at he
      exact absurd he.symm (OnePoint.coe_ne_infty z)
    · rw [expPacked_packed] at he
      exact ⟨w, OnePoint.coe_injective he, hw⟩
  obtain ⟨w, hwz, hwc⟩ := hw
  have hwG := hmiss w hwz hwc
  have hex : ∀ j : ℤ, Complex.exp (deck j z.log) = z := by
    intro j
    have e : deck j z.log = z.log + j * (2 * π * Complex.I) := by
      simp only [deck, fullTurn]; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log hz]
  obtain ⟨j, hj⟩ : ∃ j : ℤ, w = deck j z.log := by
    have : Complex.exp w = Complex.exp z.log := by rw [hwz, Complex.exp_log hz]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
    refine ⟨n, ?_⟩
    rw [hn]; simp only [deck, fullTurn]; push_cast; ring
  have hjG : deck j z.log ∈ sectorInterior p (sectorWalls p x.rep) := by rwa [← hj]
  refine ⟨j, hjG, fun i hi => ?_⟩
  have := hinj hi hjG (by rw [hex, hex])
  simp only [deck] at this
  have h2 := add_left_cancel this
  have h3 : (fullTurn : ℂ) ≠ 0 := by
    simp [fullTurn, Real.pi_ne_zero]
  exact_mod_cast mul_left_cancel₀ h3 (mul_right_cancel₀ Complex.I_ne_zero h2)

/-- **Node 46.1**, from the pieces which are still open and the cited nodes: the strip trace (`grounded_trace`),
the strip inside the sector, membership of the marked pair and the chart arms. -/
theorem n46_1_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h29 : type_of% @IGBlueprint.n29_12) (h404 : type_of% @IGBlueprint.n40_4)
    (h19 : type_of% @IGBlueprint.n19_2)
    (htrace : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep) ∧
      (highProjection K p x.rep).trace = expPacked '' packedSector p (sectorWalls p x.rep))
    (hin : ∀ᵐ x ∂wpField p.r, (highStrip K p x.rep).trace ⊆ packedSector p (sectorWalls p x.rep))
    (hmem : ∀ u : ℂ, Recovers (wpField p.r) (fun x => regularPair p x.rep u)
      (fun x => decide (stripInside p u x.rep)))
    (hchart : ∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (chartChord K p x.rep).trace = closure half ∧
      ∀ z ∈ H, ((stripLens p x.rep).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          ((chartChord K p x.rep).through {pt z}).trace = closure A ∧
          (∃! t, t ∈ (chartChord K p x.rep).times (pt z)) ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂) :
    let P := wpField p.r
    let F := sectorField p
    let Z := sectorWalls p ∘ F
    (∀ᵐ h ∂P, sectorShape K p (Z h)) ∧
    Conditional P Z F (highChordKernel K p) ∧
    ∀ z : ℂ, z ≠ 0 →
      (∀ u : ℂ, Complex.exp u = z → stripFromPair K p u) ∧
      ∀ᵐ h ∂P, pt z ∈ (highProjection K p h.rep).trace →
        ∃! j : ℤ, stripInside p (deck j z.log) h.rep := by
  intro P F Z
  have h404 := h404 K p ∅ hp countable_empty (fun u hu => absurd hu (notMem_empty u))
  have hshape' : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p (sectorField p x)) :=
    h404.2.1.mono fun x hx => hx.1
  have hcond : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p) (gapGraphs p ∅) :=
    h404.2.2
  refine ⟨hshape', clause2 K p hK hp h19 hshape' hcond, fun z hz => ⟨fun u hu => ?_,
    clause_point K p hK hp z hz htrace⟩⟩
  have hA := arms_of_chart K p hK hp u h29 htrace (hchart u)
  have harm := hA.mono fun x h hin => (h hin).2.1
  have hcont := hA.mono fun x h hin => (h hin).1
  have hband := band_order K p hK hp u h29 htrace (hchart u)
  have hshape := htrace.mono fun _ h => h.1
  have hfull : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep)
          (π * chi (dual K))))).trace = closure half :=
    (hchart u).mono fun x h hin => (h hin).1
  have hpast := past_side_of K p hK hp u harm hband hshape hfull
  refine ⟨hmem u, readout K p hK hp u harm hband (hmem u) hpast hcont, ?_⟩
  have hloop := loop_zero_of K p hK hp u harm hband hshape hin
    ((hchart u).mono fun x h hin' => by
      obtain ⟨htr, hdisk⟩ := h hin'
      refine ⟨htr, fun z hz hzu => ?_⟩
      obtain ⟨L, R, A, T₁, T₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h10, h11⟩ := hdisk z hz hzu
      exact ⟨L, R, A, T₁, T₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩)
    (hA.mono fun x h hin' => (h hin').2.2)
  have hmiss := walls_miss K p hK hp (Complex.exp u) (Complex.exp_ne_zero u)
  have hvisit := visit_once K p hK u hshape hin hmiss
    ((hchart u).mono fun x h hin => by
      obtain ⟨htr, hdisk⟩ := h hin
      refine ⟨htr, fun z hz hzu => ?_⟩
      obtain ⟨L, R, A, T₁, T₂, -, -, -, -, -, -, -, -, -, h10, -, -⟩ := hdisk z hz hzu
      exact h10)
  filter_upwards [hin, hvisit, hloop, htrace, hmiss, harm, hband] with x hs hv hl ht hm ha hb hx
  obtain ⟨a1, a2, a3, a4⟩ := ha hx
  exact ⟨hv hx, prefix_project p (sectorWalls p x.rep) (highStrip K p x.rep) u hs hx hm
    ht.1.2.2.2.1, a1, a2, a3, a4, hb hx, hl hx⟩

/-- **Node 46.1**, with the three arm pieces still open: the second arm goes to infinity (`arm_far`), whether the
first arm joins lift `0` of the lower wall is read from its mark (`arm_zero`), and the order of the arms is read from
the pair of marks (`arm_order`). -/
theorem n46_1_of_arms (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3) (h40 : type_of% @IGBlueprint.n40_4)
    (hfar : ∀ u : ℂ, ∀ᵐ x ∂wpField p.r, (regularArms p x.rep u).2.toInfinity)
    (hzero : ∀ u : ℂ, ∃ Z : RegularMark → Bool, Measurable Z ∧ ∀ᵐ x ∂wpField p.r,
      Z (regularPair p x.rep u).1 = decide (RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 0))
    (horder : ∀ u : ℂ, ∃ O : RegularPair → Bool, Measurable O ∧ ∀ᵐ x ∂wpField p.r,
      O (regularPair p x.rep u) = decide (ArmsUp (regularArms p x.rep u).1 (regularArms p x.rep u).2)) :
    let P := wpField p.r
    let F := sectorField p
    let Z := sectorWalls p ∘ F
    (∀ᵐ h ∂P, sectorShape K p (Z h)) ∧
    Conditional P Z F (highChordKernel K p) ∧
    ∀ z : ℂ, z ≠ 0 →
      (∀ u : ℂ, Complex.exp u = z → stripFromPair K p u) ∧
      ∀ᵐ h ∂P, pt z ∈ (highProjection K p h.rep).trace →
        ∃! j : ℤ, stripInside p (deck j z.log) h.rep := by
  have htrace := grounded_trace K p hK hp h40 h19
  have h404 := h40 K p ∅ hp countable_empty (fun u hu => absurd hu (notMem_empty u))
  have hshape' : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p (sectorField p x)) :=
    h404.2.1.mono fun x hx => hx.1
  have hc2 := clause2 K p hK hp h19 hshape' h404.2.2
  have hchart := fun u => chart_arms_carried K p hK hp u (htrace.mono fun _ h => h.1)
    h19 h29 h27 h275 h432 h434 h44 h40 hc2
  refine n46_1_of K p hK hp h29 h40 h19 htrace (strip_inside K p hK hp h40 h19) (fun u => ?_) hchart
  obtain ⟨Z, hZ, hz⟩ := hzero u
  obtain ⟨O, hO, ho⟩ := horder u
  refine ⟨pair_meas K p hK hp u h29, fun q => Z q.1 && O q, ?_, ?_⟩
  · exact (measurable_of_countable (fun b : Bool × Bool => b.1 && b.2)).comp
      ((hZ.comp measurable_fst).prodMk hO)
  filter_upwards [hz, ho, arm_sheet_of K p hK hp u h19 h29 h27 h275 h432 h434 h44 h40 (hfar u) hc2 htrace]
    with x hz ho hs
  show (Z (regularPair p x.rep u).1 && O (regularPair p x.rep u)) = decide (stripInside p u x.rep)
  rw [hz, ho, ← Bool.decide_and]
  exact decide_eq_decide.2 hs.symm

end IGBlueprint.Lib.N46_1
