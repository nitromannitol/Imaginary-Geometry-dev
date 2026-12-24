import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N78_2Passes
import IGBlueprint.Lib.N78_2Copies
import IGBlueprint.Lib.N78_MpqTop
import IGBlueprint.Lib.N78_MpqBef
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N30_1Disk
import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N33_1FinDsk
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.ExtYuBranch
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N3_2Select
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N78_2Measure
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N77_4DeformGap
import IGBlueprint.Lib.N77_4DeformPole
import IGBlueprint.Lib.N77_4DeformCurve
import IGBlueprint.Lib.N29_1SideTranslate
import IGBlueprint.Lib.N29_5FinOrd
import QuantumZipper.Proofs.GFF.K3.Conformal
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_5FinCell
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N77_4StubLift
import IGBlueprint.Lib.N80_4MapAnalytic

/-!
# Node 78.1, `chambers_exist`: the two lines of a chamber

Taken over from the other group, `proposals/w1-decorlaw-root/DL78/PiecesChambers.lean`, commit 949428d3, proofs unchanged, under another name space.
`chamber_lines`, and the order of the moving path in it.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped Real Topology
open Filter

namespace IGBlueprint.Lib.N78_MxpB.ChamberTime
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric Function IGBlueprint IGBlueprint.Piece
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Cell loop lineArc pk Gap)
open IGBlueprint.Piece.N77_4 (Cross extPath extPath_mid uc)
open IGBlueprint.Piece.N78_LastChamber
open InteractingSLE.WangWu (jordanIn)
open scoped Real Classical

theorem chamber_lines (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A X : Curve) (s : Bool)
    (o : I.ordered (if s then (A, X) else (X, A))) (D : Chamber) (hD : D ∈ I.disks A s)
    (ne : Disjoint (closure D.U) I.oneEdge ∨ D.enter ≠ I.start s) :
    ∃ (F : ℝ) (b c : ℝ → ℂ) (h0 h1 : ℝ), ∃ (_ : Path I.modulus F h0 b) (_ : Path I.modulus F h1 c),
      (∃ σ, Held I.modulus σ X) ∧
      range (IGBlueprint.Piece.N77_4.extPath b) ⊆ closure (downSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) ∧
      range (IGBlueprint.Piece.N77_4.extPath c) ⊆ closure (upSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) ∧
      (I.pieces A s).1.trace = pt '' (b '' Icc 0 1) ∧
      (I.pieces A s).2.trace = pt '' (c '' Icc 0 1) ∧
      (I.pieces A s).1.start = pt ((F : ℂ) * Complex.I) ∧
      pt ⁻¹' D.U ⊆ upSet (IGBlueprint.Piece.N77_4.extPath b) ∧ pt ⁻¹' D.U ⊆ downSet (IGBlueprint.Piece.N77_4.extPath c) ∧
      IsPreconnected (pt ⁻¹' D.U) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have sep : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  have turn : fullTurn = 2 * Real.pi := rfl
  have s1 := sep.1
  have s2 := sep.2
  rw [turn] at s2
  obtain ⟨comp, ⟨f, ch⟩, gap, ent, lv⟩ : IsComp (I.strip \ ((I.pieces A s).1.trace ∪
      (I.pieces A s).2.trace)) D.U ∧ D.marked ∧ D.U ⊆ pt '' I.gap A s ∧
      D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
      (D.leave ∈ I.oneEdge ∨ D.leave ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
        (I.pieces A s).1.firstTime {D.enter} < (I.pieces A s).1.firstTime {D.leave}) :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2⟩
  have enter_near : D.enter ∈ closure D.U := (N78_LastChamber.disk_model ch).2
  have leave_near : D.leave ∈ closure D.U := by
    obtain ⟨⟨⟨⟨hu, fc⟩, -, fy⟩, -⟩⟩ := And.intro ch trivial
    have pm : (pole : Sph) ∈ closure half := IGBlueprint.Lib.N1_1.pole_mem_closure_half
    rw [← hu.2.2.1.image_eq, ← fy]
    exact fc.image_closure (mem_image_of_mem f pm)
  have eoff : D.enter ∉ I.oneEdge :=
    (IGBlueprint.PassesProof.passes_at I hI hs A X s o D.enter ent).2
  have eX := (IGBlueprint.PassesProof.passes_at I hI hs A X s o D.enter ent).1
  have poles : pole ∉ (if s then (A, X) else (X, A)).1.trace ∧
      pole ∉ (if s then (A, X) else (X, A)).2.trace :=
    IGBlueprint.Piece.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
  have held : ∀ (Y : Curve) (q : Bool),
      (Y = if q then (if s then (A, X) else (X, A)).2 else (if s then (A, X) else (X, A)).1) →
      pole ∉ Y.trace → Held I.modulus (if q then I.force else I.driver) Y := by
    intro Y q hY hp
    have p := o.1 q
    rw [← hY] at p
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := p
    exact ⟨q1, q2, q3, q4, q5, hp⟩
  have pos : ∀ (Y : Curve) (j : ℤ),
      ((I.extendedLine Y).translate j).pos = IGBlueprint.Piece.N77_4.extPath (lifted Y j) := by
    intro Y j
    have e : (I.extendedLine Y).pos = IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc Y) :=
      IGBlueprint.Piece.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
    funext t
    show deck j ((I.extendedLine Y).pos t) = _
    rw [e]
    simp only [deck, IGBlueprint.Piece.N77_4.extPath, lifted, fullTurn]
    push_cast
    ring
  -- the chamber in the plane
  set V : Set ℂ := pt ⁻¹' D.U with hV
  obtain ⟨z0, z0m, Ucomp⟩ := comp
  have Usub : D.U ⊆ I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) := by
    rw [Ucomp]
    exact connectedComponentIn_subset _ _
  have Urange : (D.U : Set Sph) ⊆ range pt := fun z hz => by
    obtain ⟨w, -, e⟩ := (Usub hz).1
    exact ⟨w, e⟩
  have ptinj : Function.Injective pt := OnePoint.coe_injective
  have popen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have pcont : Continuous pt := OnePoint.continuous_coe
  have UV : pt '' V = D.U := image_preimage_eq_of_subset Urange
  have Vc : IsPreconnected V := by
    have : IsPreconnected (D.U : Set Sph) := by
      rw [Ucomp]
      exact isPreconnected_connectedComponentIn
    exact this.preimage_of_isOpenMap ptinj popen Urange
  have Vn : V.Nonempty := by
    have : z0 ∈ (D.U : Set Sph) := by
      rw [Ucomp]
      exact mem_connectedComponentIn z0m
    obtain ⟨w, e⟩ := Urange this
    exact ⟨w, show pt w ∈ D.U from e ▸ this⟩
  have Vstrip : V ⊆ {w : ℂ | w.re ∈ Ioo 0 I.modulus} := by
    intro w hw
    obtain ⟨w', h, e⟩ := (Usub hw).1
    rwa [ptinj e] at h
  have Vcl : ∀ w : ℂ, pt w ∈ closure D.U → w ∈ closure V := fun w hw => by
    rw [hV, ← popen.preimage_closure_eq_closure_preimage pcont]
    exact hw
  have gapV : ∀ {G : Set ℂ}, D.U ⊆ pt '' G → V ⊆ G := fun {G} h w hw => by
    obtain ⟨w', h', e⟩ := h hw
    rwa [ptinj e] at h'
  -- the two boundary arcs, and the chamber between them
  obtain ⟨F, b, c, h0, h1, Pb, Pc, hX, hb, hc, eB, eC, st, lower, upper⟩ :
      ∃ (F : ℝ) (b c : ℝ → ℂ) (h0 h1 : ℝ), ∃ (Pb : Path I.modulus F h0 b)
        (Pc : Path I.modulus F h1 c), (∃ σ, Held I.modulus σ X) ∧
        range (IGBlueprint.Piece.N77_4.extPath b) ⊆ closure (downSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) ∧
        range (IGBlueprint.Piece.N77_4.extPath c) ⊆ closure (upSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) ∧
        (I.pieces A s).1.trace = pt '' (b '' Icc 0 1) ∧
        (I.pieces A s).2.trace = pt '' (c '' Icc 0 1) ∧
        (I.pieces A s).1.start = pt ((F : ℂ) * Complex.I) ∧
        V ⊆ upSet (IGBlueprint.Piece.N77_4.extPath b) ∧ V ⊆ downSet (IGBlueprint.Piece.N77_4.extPath c) := by
    cases s
    · have hX : Held I.modulus I.driver X := held X false rfl poles.1
      have hA : Held I.modulus I.force A := held A true rfl poles.2
      have off0 : pt ((I.driver : ℂ) * Complex.I) ∉ A.openTrace := by
        have q := (o.1 true).2.2.2.2.2 0 false
        have e : pt (deck 0 (value (I.start false))) = pt ((I.driver : ℂ) * Complex.I) := by
          show pt (deck 0 ((I.driver : ℂ) * Complex.I)) = _
          simp [deck]
        rwa [e] at q
      have off1 : pt (((I.driver + 2 * Real.pi : ℝ) : ℂ) * Complex.I) ∉ A.openTrace := by
        have q := (o.1 true).2.2.2.2.2 1 false
        have e : pt (deck 1 (value (I.start false))) =
            pt (((I.driver + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
          show pt (deck 1 ((I.driver : ℂ) * Complex.I)) = _
          congr 1
          simp only [deck, fullTurn]
          push_cast
          ring
        rwa [e] at q
      have low : range (IGBlueprint.Piece.N77_4.extPath (lifted A (-1))) ⊆ closure (downSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) := by
        have q := (o.2.2 (-1)).2.1.2.2.1
        change range ((I.extendedLine A).translate (-1)).pos ⊆
          closure (downSet ((I.extendedLine X).translate (-1 + 1)).pos) at q
        rw [pos, pos, show (-1 + 1 : ℤ) = 0 by ring, lifted_zero X] at q
        exact q
      have high : range (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A)) ⊆ closure (upSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) := by
        have q := (o.2.2 0).1.2.2.2
        change range ((I.extendedLine A).translate 0).pos ⊆
          closure (upSet ((I.extendedLine X).translate 0).pos) at q
        rw [pos, pos, lifted_zero, lifted_zero] at q
        exact q
      obtain ⟨b, c, h1, Pb, Pc, P0, P1, hb, hc, tB, tC, ⟨yb, ybI, τ, τI, eτ, ib⟩,
          ⟨yc, ycI, σ, σI, eσ, ic⟩⟩ := legs_first hm sep hX hA off0 off1 low high
      have eB : (I.pieces A false).1.trace = pt '' (b '' Icc 0 1) := tB
      have eC : (I.pieces A false).2.trace = pt '' (c '' Icc 0 1) := tC
      have g : D.U ⊆ pt '' (upSet (IGBlueprint.Piece.N77_4.extPath (lifted A (-1))) ∩ downSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A))) := by
        have eg : I.gap A false =
            upSet ((I.extendedLine A).translate (-1)).pos ∩
              downSet ((I.extendedLine A).translate 0).pos := by
          have z : (I.extendedLine A).translate 0 = I.extendedLine A := by
            show ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage) = _
            have : deck 0 = id := by funext w; simp [deck]
            rw [this]
            rfl
          rw [z]
          rfl
        rwa [eg, pos, pos, lifted_zero] at gap
      have Vg := gapV g
      -- a contact away from the start of the partner
      obtain ⟨z, zX, zoff, zne, zB, zV⟩ : ∃ z : Sph, z ∈ X.trace ∧ z ∉ I.oneEdge ∧ z ≠ X.start ∧
          z ∈ (I.pieces A false).1.trace ∩ (I.pieces A false).2.trace ∧ z ∈ closure D.U := by
        by_cases h : D.enter = X.start
        · have dis : Disjoint (closure D.U) I.oneEdge :=
            ne.resolve_right fun k => k (h.trans hX.start)
          obtain ⟨lp, lt0⟩ := lv.resolve_left (fun k => Set.disjoint_left.1 dis leave_near k)
          obtain ⟨lX, loff⟩ := IGBlueprint.PassesProof.passes_at I hI hs A X false o D.leave lp
          refine ⟨D.leave, lX, loff, fun h' => ?_, lp, leave_near⟩
          rw [h.trans h'.symm] at lt0
          exact lt_irrefl _ lt0
        · exact ⟨D.enter, eX, eoff, h, ent, enter_near⟩
      rw [hX.trace] at zX
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := zX
      set w := IGBlueprint.Piece.N77_4.uc X t with hw
      have wre : w.re ∈ Icc 0 I.modulus := (hX.cross hm).re t ht
      have wm : w.re < I.modulus := lt_of_le_of_ne wre.2 fun e => zoff ⟨w, e, rfl⟩
      have wV : w ∈ closure V := Vcl w zV
      have wseg : ∀ y ∈ Icc (I.force - fullTurn) I.force, w ≠ (y : ℂ) * Complex.I := by
        intro y hy e
        have off : Disjoint (X.trace \ {X.start})
            (pt '' ((fun y : ℝ => (y : ℂ) * Complex.I) '' Icc (I.force - fullTurn) I.force)) :=
          o.2.1
        refine off.ne_of_mem (a := pt w) ⟨?_, zne⟩
          (b := pt w) ⟨w, ⟨y, hy, e.symm⟩, rfl⟩ rfl
        rw [hX.trace]
        exact ⟨w, ⟨t, ht, rfl⟩, rfl⟩
      have wdr : w ≠ (I.driver : ℂ) * Complex.I :=
        wseg _ ⟨by rw [turn]; linarith, by linarith⟩
      have mb : w ∈ b '' Icc 0 1 := by
        have := zB.1
        rw [eB] at this
        obtain ⟨w', h, e⟩ := this
        rwa [ptinj e] at h
      have mc : w ∈ c '' Icc 0 1 := by
        have := zB.2
        rw [eC] at this
        obtain ⟨w', h, e⟩ := this
        rwa [ptinj e] at h
      have end_of : ∀ (d x : ℝ → ℂ) (y τ' F' H' h' : ℝ), Path I.modulus F' h' d →
          Path I.modulus H' h' x → τ' ∈ Icc (0 : ℝ) 1 →
          d '' Icc 0 1 = (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc F' y ∪ x '' Icc τ' 1 →
          d 1 = x 1 := by
        intro d x y τ' F' H' h' Pd Px hτ img
        have mem : d 1 ∈ d '' Icc 0 1 := mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)
        rw [img] at mem
        rcases mem with ⟨q, -, e⟩ | ⟨q, hq, e⟩
        · have := congrArg Complex.re e
          rw [Pd.one] at this
          simp at this
          linarith
        · have qI : q ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hq.1, hq.2⟩
          have q1 : q = 1 := Px.far q qI (by rw [e]; exact Pd.one)
          rw [← e, q1]
      have Bl0 : Path I.modulus (I.force - 2 * Real.pi) (h1 - 2 * Real.pi) (lifted A (-1)) := P0
      have tb : b 1 = lifted A (-1) 1 := end_of b _ yb τ _ _ _ Pb Bl0 τI ib
      have tc : c 1 = IGBlueprint.Piece.N77_4.uc A 1 := end_of c _ yc σ _ _ _ Pc P1 σI ic
      have Lb := Pb.toCross.properLine hm
      have Lc := Pc.toCross.properLine hm
      have L0 := P0.toCross.properLine hm
      have L1 := P1.toCross.properLine hm
      have ybI' := ybI
      rw [turn] at ybI'
      have leb : Below (IGBlueprint.Piece.N77_4.extPath (lifted A (-1))) (IGBlueprint.Piece.N77_4.extPath b) := by
        refine below_of_up L0 Lb (leg_bound_up (y := yb) hm P0.toCross Pb (by linarith [Real.pi_pos])
          ybI'.1 (ib ▸ union_subset_union_right _ (image_mono (Icc_subset_Icc_left τI.1))) tb)
      have lec : Below (IGBlueprint.Piece.N77_4.extPath c) (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A)) := by
        refine below_of_down Lc L1 (leg_bound_down (y := yc) hm P1.toCross Pc (by linarith)
          ycI.2 (ic ▸ union_subset_union_right _ (image_mono (Icc_subset_Icc_left σI.1))) tc)
      have rext : ∀ (d : ℝ → ℂ) (q : ℂ), q ∈ d '' Icc 0 1 → q ∈ range (IGBlueprint.Piece.N77_4.extPath d) := by
        rintro d q ⟨r, hr, rfl⟩
        exact ⟨r, IGBlueprint.Piece.N77_4.extPath_mid _ hr⟩
      have free : ∀ v ∈ V, v ∉ range (IGBlueprint.Piece.N77_4.extPath b) ∧ v ∉ range (IGBlueprint.Piece.N77_4.extPath c) := by
        have one : ∀ (d : ℝ → ℂ) (F' h' : ℝ), Path I.modulus F' h' d →
            (∀ v ∈ V, v ∉ d '' Icc 0 1) → ∀ v ∈ V, v ∉ range (IGBlueprint.Piece.N77_4.extPath d) := by
          intro d F' h' Pd off v hv r
          have re := Vstrip hv
          rw [IGBlueprint.Piece.N77_4.mem_range_extPath] at r
          rcases r with ⟨q, hq, e⟩ | r | ⟨q, hq, e⟩
          · have := re.1
            rw [← e, Pd.zero] at this
            simp at this
            linarith
          · exact off v hv r
          · have := re.2
            rw [← e] at this
            simp [Pd.one] at this
            linarith
        intro v hv
        refine ⟨one b _ _ Pb (fun v hv h => ?_) v hv, one c _ _ Pc (fun v hv h => ?_) v hv⟩
        · exact (Usub hv).2 (Or.inl (by rw [eB]; exact mem_image_of_mem _ h))
        · exact (Usub hv).2 (Or.inr (by rw [eC]; exact mem_image_of_mem _ h))
      have nb : ∀ (x : ℝ → ℂ) (τ' H' h' y : ℝ), Path I.modulus H' h' x → τ' ∈ Icc (0 : ℝ) 1 →
          x τ' = (y : ℂ) * Complex.I → y ∈ Icc (I.force - fullTurn) I.force →
          H' ∈ Icc (I.force - fullTurn) I.force → uIcc I.driver y ⊆ Icc (I.force - fullTurn) I.force →
          ∀ (d : ℝ → ℂ) (h'' : ℝ), Path I.modulus I.driver h'' d → d 1 = x 1 →
          d '' Icc 0 1 = (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver y ∪ x '' Icc τ' 1 →
          w ∈ d '' Icc 0 1 →
          w ∈ range (IGBlueprint.Piece.N77_4.extPath x) ∧
            ∀ᶠ q in 𝓝 w, (q ∈ range (IGBlueprint.Piece.N77_4.extPath x) ↔ q ∈ range (IGBlueprint.Piece.N77_4.extPath d)) := by
        intro x τ' H' h' y Px hτ ex hy hH seg d h'' Pd top img mw
        have mx : w ∈ x '' Icc τ' 1 := by
          rw [img] at mw
          rcases mw with ⟨q, hq, e⟩ | h
          · exact absurd e.symm (wseg q (seg hq))
          · exact h
        obtain ⟨q, hq, eq⟩ := mx
        have qI : q ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hq.1, hq.2⟩
        refine ⟨⟨q, by rw [IGBlueprint.Piece.N77_4.extPath_mid _ qI, eq]⟩, ?_⟩
        have early : w ∉ x '' Icc 0 τ' := by
          rintro ⟨r, hr, er⟩
          have rI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hτ.2⟩
          have rq : r = q := Px.inj rI qI (er.trans eq.symm)
          have qt : q = τ' := le_antisymm (rq ▸ hr.2) hq.1
          exact wseg y hy (by rw [← eq, qt, ex])
        have segw : w ∉ (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver y := by
          rintro ⟨r, hr, er⟩
          exact wseg r (seg hr) er.symm
        have ray : ∀ a ∈ Icc (I.force - fullTurn) I.force,
            w ∉ {z : ℂ | z.re ≤ 0 ∧ z.im = a} := by
          rintro a ha ⟨h1, h2⟩
          refine wseg a ha ?_
          apply Complex.ext
          · simp
            exact le_antisymm h1 wre.1
          · simp [h2]
        have rc : ∀ a : ℝ, IsClosed {z : ℂ | z.re ≤ 0 ∧ z.im = a} := fun a =>
          (isClosed_le Complex.continuous_re continuous_const).inter
            (isClosed_eq Complex.continuous_im continuous_const)
        have ec : IsClosed (x '' Icc 0 τ') :=
          (isCompact_Icc.image_of_continuousOn
            (Px.cont.mono (Icc_subset_Icc_right hτ.2))).isClosed
        have sc : IsClosed ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver y) :=
          (isCompact_uIcc.image (by fun_prop)).isClosed
        have dH : I.driver ∈ Icc (I.force - fullTurn) I.force :=
          ⟨by rw [turn]; linarith, by linarith⟩
        filter_upwards [ec.isOpen_compl.mem_nhds early, sc.isOpen_compl.mem_nhds segw,
          (rc H').isOpen_compl.mem_nhds (ray H' hH),
          (rc I.driver).isOpen_compl.mem_nhds (ray _ dH)] with p pe ps pH pd
        rw [IGBlueprint.Piece.N77_4.mem_range_extPath, IGBlueprint.Piece.N77_4.mem_range_extPath, img, top]
        constructor
        · rintro (⟨r, hr, e⟩ | ⟨r, hr, e⟩ | h)
          · exact absurd ⟨by rw [← e, Px.zero]; simpa using hr, by rw [← e, Px.zero]; simp⟩ pH
          · rcases le_total r τ' with c | c
            · exact absurd ⟨r, ⟨hr.1, c⟩, e⟩ pe
            · exact Or.inr (Or.inl (Or.inr ⟨r, ⟨c, hr.2⟩, e⟩))
          · exact Or.inr (Or.inr h)
        · rintro (⟨r, hr, e⟩ | (h | ⟨r, hr, e⟩) | h)
          · exact absurd ⟨by rw [← e, Pd.zero]; simpa using hr, by rw [← e, Pd.zero]; simp⟩ pd
          · exact absurd h ps
          · exact Or.inr (Or.inl ⟨r, ⟨hτ.1.trans hr.1, hr.2⟩, e⟩)
          · exact Or.inr (Or.inr h)
      have segb : uIcc I.driver yb ⊆ Icc (I.force - fullTurn) I.force := by
        rw [uIcc_of_ge ybI.2]
        exact Icc_subset_Icc ybI.1 (by linarith)
      have segc : uIcc I.driver yc ⊆ Icc (I.force - fullTurn) I.force := by
        rw [uIcc_of_le ycI.1]
        exact Icc_subset_Icc (by rw [turn]; linarith) ycI.2
      obtain ⟨wa, sameb⟩ := nb (lifted A (-1)) τ (I.force - 2 * Real.pi) _ yb Bl0 τI eτ
        ⟨ybI.1, by linarith [ybI.2]⟩ ⟨by rw [turn], by linarith [Real.pi_pos]⟩ segb b _ Pb tb ib mb
      obtain ⟨wa', samec⟩ := nb (IGBlueprint.Piece.N77_4.uc A) σ I.force _ yc P1 σI eσ
        ⟨(by rw [turn]; linarith [ycI.1] : I.force - fullTurn ≤ yc), ycI.2⟩
        ⟨by rw [turn]; linarith [Real.pi_pos], le_rfl⟩ segc c _ Pc tc ic mc
      have lower : V ⊆ upSet (IGBlueprint.Piece.N77_4.extPath b) := by
        have ev := no_between_near L0 Lb leb wa sameb
        obtain ⟨v, hv, hvV⟩ := mem_closure_iff_nhds.1 wV _ ev
        have vu : v ∈ upSet (IGBlueprint.Piece.N77_4.extPath b) := by
          have two : v ∈ upSet (IGBlueprint.Piece.N77_4.extPath b) ∪ downSet (IGBlueprint.Piece.N77_4.extPath b) := by
            rw [Lb.sides.2.2.2.1]; exact (free v hvV).1
          exact two.resolve_right (hv (Vg hvV).1)
        refine (side_of_preconnected Lb Vc fun v hv => (free v hv).1).resolve_right fun d => ?_
        exact Set.disjoint_left.1 Lb.sides.2.2.1 vu (d hvV)
      have upper : V ⊆ downSet (IGBlueprint.Piece.N77_4.extPath c) := by
        have wc : w ∈ range (IGBlueprint.Piece.N77_4.extPath c) := rext c w mc
        have ev := no_between_near Lc L1 lec wc (samec.mono fun _ h => h.symm)
        obtain ⟨v, hv, hvV⟩ := mem_closure_iff_nhds.1 wV _ ev
        have vd : v ∈ downSet (IGBlueprint.Piece.N77_4.extPath c) := by
          have two : v ∈ upSet (IGBlueprint.Piece.N77_4.extPath c) ∪ downSet (IGBlueprint.Piece.N77_4.extPath c) := by
            rw [Lc.sides.2.2.2.1]; exact (free v hvV).2
          exact two.resolve_left fun u => hv u (Vg hvV).2
        refine (side_of_preconnected Lc Vc fun v hv => (free v hv).2).resolve_left fun u => ?_
        exact Set.disjoint_left.1 Lc.sides.2.2.1 (u hvV) vd
      exact ⟨_, b, c, _, _, Pb, Pc, ⟨_, hX⟩, hb, hc, eB, eC,
        leg_start _ _ _ (between_start (near_right sep hA)), lower, upper⟩
    · have hA : Held I.modulus I.driver A := held A false rfl poles.1
      have hX : Held I.modulus I.force X := held X true rfl poles.2
      have low : range (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A)) ⊆ closure (downSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) := by
        have q := (o.2.2 0).1.2.2.1
        change range ((I.extendedLine A).translate 0).pos ⊆
          closure (downSet ((I.extendedLine X).translate 0).pos) at q
        rw [pos, pos, lifted_zero, lifted_zero] at q
        exact q
      have high : range (IGBlueprint.Piece.N77_4.extPath (lifted A 1)) ⊆ closure (upSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) := by
        have q := (o.2.2 0).2.1.2.2.2
        change range ((I.extendedLine A).translate (0 + 1)).pos ⊆
          closure (upSet ((I.extendedLine X).translate 0).pos) at q
        rw [pos, pos, show (0 + 1 : ℤ) = 1 by ring, lifted_zero X] at q
        exact q
      obtain ⟨b, c, h0, Pb, Pc, P0, P1, hb, hc, tB, tC, ib, ic⟩ :=
        legs_second hm sep hA hX o.2.1 low high
      have eB : (I.pieces A true).1.trace = pt '' (b '' Icc 0 1) := tB
      have eC : (I.pieces A true).2.trace = pt '' (c '' Icc 0 1) := tC
      have g : D.U ⊆ pt '' (upSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A)) ∩ downSet (IGBlueprint.Piece.N77_4.extPath (lifted A 1))) := by
        have eg : I.gap A true =
            upSet (I.extendedLine A).pos ∩ downSet ((I.extendedLine A).translate 1).pos := rfl
        have z : (I.extendedLine A).pos = IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A) :=
          IGBlueprint.Piece.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ A
        rwa [eg, pos, z] at gap
      have Vg := gapV g
      have end_of : ∀ (d x : ℝ → ℂ) (y F' H' h' : ℝ), Path I.modulus F' h' d →
          Path I.modulus H' h' x →
          d '' Icc 0 1 = (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc F' y ∪ x '' Icc 0 1 →
          d 1 = x 1 := by
        intro d x y F' H' h' Pd Px img
        have mem : d 1 ∈ d '' Icc 0 1 := mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)
        rw [img] at mem
        rcases mem with ⟨q, -, e⟩ | ⟨q, hq, e⟩
        · have := congrArg Complex.re e
          rw [Pd.one] at this
          simp at this
          linarith
        · have q1 : q = 1 := Px.far q hq (by rw [e]; exact Pd.one)
          rw [← e, q1]
      have tb : b 1 = IGBlueprint.Piece.N77_4.uc A 1 := end_of b _ _ _ _ _ Pb P0 ib
      have tc : c 1 = lifted A 1 1 := end_of c _ _ _ _ _ Pc P1 ic
      have Lb := Pb.toCross.properLine hm
      have Lc := Pc.toCross.properLine hm
      have L0 := P0.toCross.properLine hm
      have L1 := P1.toCross.properLine hm
      have leb : Below (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A)) (IGBlueprint.Piece.N77_4.extPath b) :=
        below_of_up L0 Lb (leg_bound_up (y := I.driver) hm P0.toCross Pb (by linarith) le_rfl
          ib.subset tb)
      have lec : Below (IGBlueprint.Piece.N77_4.extPath c) (IGBlueprint.Piece.N77_4.extPath (lifted A 1)) :=
        below_of_down Lc L1 (leg_bound_down (y := I.driver + 2 * Real.pi) hm P1.toCross Pc
          (by linarith) le_rfl ic.subset tc)
      -- right of the left edge each arc runs along its line
      have same : ∀ (d x : ℝ → ℂ) (y F' H' h' : ℝ), Path I.modulus F' h' d →
          Path I.modulus H' h' x →
          d '' Icc 0 1 = (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc F' y ∪ x '' Icc 0 1 →
          d 1 = x 1 → ∀ q : ℂ, 0 < q.re → (q ∈ range (IGBlueprint.Piece.N77_4.extPath x) ↔ q ∈ range (IGBlueprint.Piece.N77_4.extPath d)) := by
        intro d x y F' H' h' Pd Px img top q q0
        rw [IGBlueprint.Piece.N77_4.mem_range_extPath, IGBlueprint.Piece.N77_4.mem_range_extPath, img, top]
        constructor
        · rintro (⟨r, hr, e⟩ | h | h)
          · rw [← e, Px.zero] at q0
            simp at q0
            linarith
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr h)
        · rintro (⟨r, hr, e⟩ | (⟨r, -, e⟩ | h) | h)
          · rw [← e, Pd.zero] at q0
            simp at q0
            linarith
          · rw [← e] at q0
            simp at q0
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      have far : ∀ (d : ℝ → ℂ) (F' h' : ℝ), Path I.modulus F' h' d →
          ∃ q : ℂ, 0 < q.re ∧ q ∈ upSet (IGBlueprint.Piece.N77_4.extPath d) := by
        intro d F' h' Pd
        refine ⟨((I.modulus + 1 : ℝ) : ℂ) + ((h' + 1 : ℝ) : ℂ) * Complex.I, by simp; linarith, ?_⟩
        refine (Pd.toCross.properLine hm).mem_upSet_of_ray fun t ht r => ?_
        have := ((Pd.bank hm).far _ (by simp)).1 r
        simp at this
        linarith
      have free : ∀ v ∈ V, v ∉ range (IGBlueprint.Piece.N77_4.extPath b) ∧ v ∉ range (IGBlueprint.Piece.N77_4.extPath c) := by
        have one : ∀ (d : ℝ → ℂ) (F' h' : ℝ), Path I.modulus F' h' d →
            (∀ v ∈ V, v ∉ d '' Icc 0 1) → ∀ v ∈ V, v ∉ range (IGBlueprint.Piece.N77_4.extPath d) := by
          intro d F' h' Pd off v hv r
          have re := Vstrip hv
          rw [IGBlueprint.Piece.N77_4.mem_range_extPath] at r
          rcases r with ⟨q, hq, e⟩ | r | ⟨q, hq, e⟩
          · have := re.1
            rw [← e, Pd.zero] at this
            simp at this
            linarith
          · exact off v hv r
          · have := re.2
            rw [← e] at this
            simp [Pd.one] at this
            linarith
        intro v hv
        refine ⟨one b _ _ Pb (fun v hv h => ?_) v hv, one c _ _ Pc (fun v hv h => ?_) v hv⟩
        · exact (Usub hv).2 (Or.inl (by rw [eB]; exact mem_image_of_mem _ h))
        · exact (Usub hv).2 (Or.inr (by rw [eC]; exact mem_image_of_mem _ h))
      have sameb := same b _ _ _ _ _ Pb P0 ib tb
      have samec : ∀ q : ℂ, 0 < q.re →
          (q ∈ range (IGBlueprint.Piece.N77_4.extPath c) ↔ q ∈ range (IGBlueprint.Piece.N77_4.extPath (lifted A 1))) := fun q q0 =>
        (same c _ _ _ _ _ Pc P1 ic tc q q0).symm
      have lower : V ⊆ upSet (IGBlueprint.Piece.N77_4.extPath b) := by
        refine (side_of_preconnected Lb Vc fun v hv => (free v hv).1).resolve_right fun d => ?_
        obtain ⟨v, hv⟩ := Vn
        obtain ⟨q, q0, qu⟩ := far b _ _ Pb
        exact half_empty L0 Lb leb sameb ⟨q, q0, qu⟩ v (Vstrip hv).1 (Vg hv).1 (d hv)
      have upper : V ⊆ downSet (IGBlueprint.Piece.N77_4.extPath c) := by
        refine (side_of_preconnected Lc Vc fun v hv => (free v hv).2).resolve_left fun u => ?_
        obtain ⟨v, hv⟩ := Vn
        obtain ⟨q, q0, qu⟩ := far (lifted A 1) _ _ P1
        exact half_empty Lc L1 lec samec ⟨q, q0, qu⟩ v (Vstrip hv).1 (u hv) (Vg hv).2
      exact ⟨_, b, c, _, _, Pb, Pc, ⟨_, hX⟩, hb, hc, eB, eC,
        leg_start _ _ _ hA.start, lower, upper⟩
  exact ⟨F, b, c, h0, h1, Pb, Pc, hX, hb, hc, eB, eC, st, lower, upper, Vc⟩

theorem jordanIn_re_le {J : Set ℂ} {c : ℝ} (h : ∀ x ∈ J, x.re ≤ c) : jordanIn J ⊆ {x | x.re ≤ c} := by
  intro x hx
  by_contra hn
  have hn' : c < x.re := not_le.1 hn
  have sub : {y : ℂ | c < y.re} ⊆ connectedComponentIn Jᶜ x :=
    (convex_halfSpace_re_gt c).isPreconnected.subset_connectedComponentIn hn'
      (fun y hy k => (not_lt.2 (h y k)) hy)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hx.2.subset sub)
  have m : ((max (c + 1) (R + 1) : ℝ) : ℂ) ∈ {y : ℂ | c < y.re} := by
    show c < (max (c + 1) (R + 1) : ℝ)
    exact lt_of_lt_of_le (lt_add_one c) (le_max_left _ _)
  have := (Complex.abs_re_le_norm _).trans (hR _ m)
  rw [Complex.ofReal_re] at this
  exact absurd (((le_max_right _ _).trans (le_abs_self _)).trans this) (by linarith)

/-- The cell of two nested lines which holds a preconnected free set, and the contacts it reaches. -/
theorem cell_of {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {V : Set ℂ}
    (Vc : IsPreconnected V) (Vf : V ⊆ upSet f) (Vg : V ⊆ downSet g) {z : ℂ} (hz : z ∈ V) :
    ∃ s₀ s₁ t₀ t₁, ∃ _ : Cell f g s₀ s₁ t₀ t₁,
      (∀ x ∈ closure V, pk x ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) ∧
      ∀ q ∈ closure V, ∀ sq tq τ : ℝ, f sq = q → g tq = q → τ ∈ Ioo (0 : ℝ) 1 →
        IGBlueprint.Lib.N29_5Fin.lt τ = sq → τ = s₀ ∨ τ = s₁ := by
  have Gz : z ∈ Gap f g := ⟨Vf hz, Vg hz⟩
  obtain ⟨s₀, s₁, t₀, t₁, C, hzin, -⟩ := IGBlueprint.Lib.N29_5Fin.exists_cell hf hg hfg Gz
  have pkc := IGBlueprint.Lib.N29_5Fin.continuous_pk
  have inside : pk '' V ⊆ jordanIn (loop f g s₀ s₁ t₀ t₁) := by
    refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn (C.jordan hf hg)
      (Vc.image _ pkc.continuousOn) (Set.disjoint_left.2 ?_) ⟨pk z, ⟨z, hz, rfl⟩, hzin⟩
    rintro _ ⟨x, hx, rfl⟩
    exact C.gap_off_loop hf hg ⟨Vf hx, Vg hx⟩
  have cl : ∀ x ∈ closure V, pk x ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) := fun x hx =>
    closure_mono inside (image_closure_subset_closure_image pkc (mem_image_of_mem pk hx))
  refine ⟨s₀, s₁, t₀, t₁, C, cl, fun q hq sq tq τ e1 e2 hτ eτ => ?_⟩
  have s0I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨C.s0, C.slt.le.trans C.s1⟩
  have s1I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨C.s0.trans C.slt.le, C.s1⟩
  have at_f : lineArc f τ = pk q := by rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hτ, eτ, e1]
  have mem := C.mem_times hf hf hg ⟨Subset.rfl, Subset.rfl⟩ hfg s0I s1I C.slt rfl rfl
    (Ioo_subset_Icc_self hτ) (at_f ▸ cl q hq)
  obtain ⟨τ', hτ', eτ'⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt tq
  have at_g : lineArc g τ' = pk q := by rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hτ', eτ', e2]
  rcases mem.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases mem.2.eq_or_lt with h' | h'
  · exact Or.inr h'
  exact absurd (at_f.trans at_g.symm) (C.free τ ⟨h, h'⟩ τ' (Ioo_subset_Icc_self hτ'))

/-- A chamber between two contacts: the middle line is in it only between them. -/
theorem between_two {f g k : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hk : ProperLine k)
    (h1 : Below f k) (h2 : Below k g) (hfg : Below f g) {V : Set ℂ} (Vc : IsPreconnected V)
    (Vf : V ⊆ upSet f) (Vg : V ⊆ downSet g) {z : ℂ} (hz : z ∈ V) {tz : ℝ} (ez : k tz = z)
    {q p : ℂ} (hq : q ∈ closure V) (hp : p ∈ closure V) {sq tq aq sp tp ap : ℝ} (q1 : f sq = q)
    (q2 : g tq = q) (q3 : k aq = q) (p1 : f sp = p) (p2 : g tp = p) (p3 : k ap = p)
    (lt : sq < sp) : aq ≤ tz ∧ tz ≤ ap := by
  obtain ⟨s₀, s₁, t₀, t₁, C, cl, ends⟩ := cell_of hf hg hfg Vc Vf Vg hz
  obtain ⟨σ₀, σ₁, a0, a1, a01, e0, e1⟩ := C.exists_times hf hk hg h1 h2
  obtain ⟨σz, hσz, eσz⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt tz
  obtain ⟨τq, hτq, eτq⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt sq
  obtain ⟨τp, hτp, eτp⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt sp
  obtain ⟨αq, hαq, eαq⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt aq
  obtain ⟨αp, hαp, eαp⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt ap
  have mono := IGBlueprint.Lib.N29_5Fin.lt_strictMono
  have mz := C.mem_times hf hk hg h1 h2 a0 a1 a01 e0 e1 (Ioo_subset_Icc_self hσz)
    (by rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hσz, eσz, ez]; exact cl z (subset_closure hz))
  have τlt : τq < τp := (mono.lt_iff_lt hτq hτp).1 (by rw [eτq, eτp]; exact lt)
  have cq := ends q hq sq tq τq q1 q2 hτq eτq
  have cp := ends p hp sp tp τp p1 p2 hτp eτp
  have both : τq = s₀ ∧ τp = s₁ := by
    have hs := C.slt
    rcases cq with h | h <;> rcases cp with h' | h'
    · exact absurd τlt (by rw [h, h']; exact lt_irrefl _)
    · exact ⟨h, h'⟩
    · rw [h, h'] at τlt; exact absurd (τlt.trans hs) (lt_irrefl _)
    · exact absurd τlt (by rw [h, h']; exact lt_irrefl _)
  have same : ∀ (x : ℂ) (sx ax τ α σ : ℝ), τ ∈ Ioo (0 : ℝ) 1 → α ∈ Ioo (0 : ℝ) 1 →
      σ ∈ Icc (0 : ℝ) 1 → IGBlueprint.Lib.N29_5Fin.lt τ = sx → f sx = x →
      IGBlueprint.Lib.N29_5Fin.lt α = ax → k ax = x → lineArc k σ = lineArc f τ → α = σ := by
    intro x sx ax τ α σ hτ hα hσ eτ e1 eα e3 e
    refine IGBlueprint.Lib.N29_5Fin.lineArc_injOn hk (Ioo_subset_Icc_self hα) hσ ?_
    rw [e, IGBlueprint.Lib.N29_5Fin.lineArc_mid hα, IGBlueprint.Lib.N29_5Fin.lineArc_mid hτ,
      eα, eτ, e1, e3]
  have u0 : αq = σ₀ := same q sq aq τq αq σ₀ hτq hαq a0 eτq q1 eαq q3 (both.1 ▸ e0)
  have u1 : αp = σ₁ := same p sp ap τp αp σ₁ hτp hαp a1 eτp p1 eαp p3 (both.2 ▸ e1)
  rw [← eαq, ← eσz, ← eαp, u0, u1]
  exact ⟨mono.monotoneOn (u0 ▸ hαq) hσz mz.1, mono.monotoneOn hσz (u1 ▸ hαp) mz.2⟩

/-- A chamber which reaches further to the right than the lines before a contact starts there. -/
theorem after_one {f g k : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hk : ProperLine k)
    (h1 : Below f k) (h2 : Below k g) (hfg : Below f g) {V : Set ℂ} (Vc : IsPreconnected V)
    (Vf : V ⊆ upSet f) (Vg : V ⊆ downSet g) {z : ℂ} (hz : z ∈ V) {tz : ℝ} (ez : k tz = z)
    {q w : ℂ} (hq : q ∈ closure V) (hw : w ∈ closure V) {sq tq aq r : ℝ} (q1 : f sq = q)
    (q2 : g tq = q) (q3 : k aq = q) (fr : ∀ t ≤ sq, (f t).re ≤ r) (gr : ∀ t ≤ tq, (g t).re ≤ r)
    (rw' : r < w.re) : aq ≤ tz := by
  obtain ⟨s₀, s₁, t₀, t₁, C, cl, ends⟩ := cell_of hf hg hfg Vc Vf Vg hz
  obtain ⟨σ₀, σ₁, a0, a1, a01, e0, e1⟩ := C.exists_times hf hk hg h1 h2
  obtain ⟨σz, hσz, eσz⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt tz
  obtain ⟨τq, hτq, eτq⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt sq
  obtain ⟨αq, hαq, eαq⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt aq
  have mono := IGBlueprint.Lib.N29_5Fin.lt_strictMono
  have mz := C.mem_times hf hk hg h1 h2 a0 a1 a01 e0 e1 (Ioo_subset_Icc_self hσz)
    (by rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hσz, eσz, ez]; exact cl z (subset_closure hz))
  rcases ends q hq sq tq τq q1 q2 hτq eτq with h | h
  · have u0 : αq = σ₀ := by
      refine IGBlueprint.Lib.N29_5Fin.lineArc_injOn hk (Ioo_subset_Icc_self hαq) a0 ?_
      rw [e0, ← h, IGBlueprint.Lib.N29_5Fin.lineArc_mid hαq,
        IGBlueprint.Lib.N29_5Fin.lineArc_mid hτq, eαq, eτq, q1, q3]
    rw [← eαq, ← eσz, u0]
    exact mono.monotoneOn (u0 ▸ hαq) hσz mz.1
  exfalso
  have sm := IGBlueprint.Lib.N29_5Fin.strictMono_squeeze
  have low : (-1 : ℝ) ≤ squeeze r :=
    (abs_lt.1 (IGBlueprint.Lib.N29_5Fin.abs_squeeze_lt r)).1.le
  have arc : ∀ (d : ℝ → ℂ) (τ sd : ℝ), τ ∈ Ioo (0 : ℝ) 1 → IGBlueprint.Lib.N29_5Fin.lt τ = sd →
      (∀ t ≤ sd, (d t).re ≤ r) → ∀ u ≤ τ, (lineArc d u).re ≤ squeeze r := by
    intro d τ sd hτ eτ dr u hu
    rcases le_or_gt u 0 with u0 | u0
    · have : lineArc d u = -1 := by rw [lineArc, if_pos u0]
      rw [this]
      simpa using low
    have uI : u ∈ Ioo (0 : ℝ) 1 := ⟨u0, hu.trans_lt hτ.2⟩
    rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid uI, IGBlueprint.Lib.N29_5Fin.pk_re]
    exact sm.monotone (dr _ (eτ ▸ mono.monotoneOn uI hτ hu))
  obtain ⟨τ', hτ', eτ'⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt tq
  have t1 : t₁ = τ' := by
    refine IGBlueprint.Lib.N29_5Fin.lineArc_injOn hg ⟨C.t0.trans C.tlt.le, C.t1⟩
      (Ioo_subset_Icc_self hτ') ?_
    rw [← C.closing, ← h, IGBlueprint.Lib.N29_5Fin.lineArc_mid hτq,
      IGBlueprint.Lib.N29_5Fin.lineArc_mid hτ', eτq, eτ', q1, q2]
  have onloop : ∀ x ∈ loop f g s₀ s₁ t₀ t₁, x.re ≤ squeeze r := by
    rintro x (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact arc f τq sq hτq eτq fr u (h ▸ hu.2)
    · exact arc g τ' tq hτ' eτ' gr u (t1 ▸ hu.2)
  have closed : IsClosed {x : ℂ | x.re ≤ squeeze r} :=
    isClosed_le Complex.continuous_re continuous_const
  have := closure_minimal (jordanIn_re_le onloop) closed (cl w hw)
  have this : (pk w).re ≤ squeeze r := this
  rw [IGBlueprint.Lib.N29_5Fin.pk_re] at this
  exact absurd (sm.le_iff_le.1 this) (not_le.2 rw')

end IGBlueprint.Lib.N78_MxpB.ChamberTime

