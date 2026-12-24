import IGBlueprint.Lib.N11_4TrimChoiceKey
import IGBlueprint.Lib.N11_4TrimCommon
import IGBlueprint.Lib.N11_4TrimWord
import IGBlueprint.Lib.N11_4TrimTails

/-! # Node 11.4: `FieldsStep`, the completion misses the gates and the first part

The completion is `R`, moved to the height of the record, and a piece of the gate side of the box.  The piece is
in the middle of the side, behind the gates.  `R` starts there and can reach the first part only through its
boundary: not through the boundary of the half plane (the hull), a gate, the other hull (too far), the path (it is
seen only on the crossing, which `R` misses) or a flank (beyond its trimmed part it is met only at the other
end). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

namespace Choice

/-! ### The middle of the side of the box -/

theorem cross_start_mid {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {c : Curve}
    (h : (J.box κ).F.front c) : ((J.box κ).F.box.crossing c).start ∈ vMid (J.box κ).F.box := by
  obtain ⟨-, -, -, -, -, hbv, -⟩ := N11_4F.box_facts hJ hκ
  have hc : N11_4R.Crosses (J.box κ).F.box ((J.box κ).F.box.crossing c) := hbv.2.2.2.2.2.2.2.1 _ h.2.2.1
  have inj : InjOn (J.box κ).F.box.F EndBox.frame := (box_valid hJ hκ).1.2.1
  set d := (J.box κ).F.box.crossing c with hd
  obtain ⟨z, hz, e⟩ := hc.2.2.2 (show d.start ∈ d.trace from ⟨0, unitInterval.zero_mem, rfl⟩)
  obtain ⟨z', hz', e'⟩ := hc.2.1
  have zz : z = z' := inj hz.1.1 hz'.1 (e.trans e'.symm)
  exact ⟨z, ⟨hz.1.1, zz ▸ hz'.2, hz.1.2.le⟩, e⟩

theorem vHeight_mid {B : EndBox} (hB : B.valid) {z : ℂ} (hz : z ∈ EndBox.frame) : vHeight B (B.F z) = z.im := by
  have m : B.F z ∈ B.area := ⟨z, hz, rfl⟩
  unfold vHeight
  rw [if_pos m]
  have ex : ∃ w ∈ EndBox.frame, B.F w = B.F z := ⟨z, hz, rfl⟩
  rw [hB.2.1 (Function.invFunOn_mem ex) hz (Function.invFunOn_eq ex)]

theorem vSeg_mid {B : EndBox} (hB : B.valid) {p q : Sph} (hp : p ∈ vMid B) (hq : q ∈ vMid B) :
    vSeg B (vHeight B p) (vHeight B q) ⊆ vMid B := by
  obtain ⟨a, ⟨fa, -, ia⟩, rfl⟩ := hp
  obtain ⟨b, ⟨fb, -, ib⟩, rfl⟩ := hq
  rintro _ ⟨u, hu, rfl⟩
  rw [vHeight_mid hB fa, vHeight_mid hB fb]
  set m := (1 - u) * a.im + u * b.im with hm
  have h1 : |m| ≤ 1 := by
    have u1 : 0 ≤ 1 - u := by linarith [hu.2]
    rw [abs_le] at ia ib ⊢
    have k1 := mul_le_mul_of_nonneg_left ia.1 u1
    have k2 := mul_le_mul_of_nonneg_left ia.2 u1
    have k3 := mul_le_mul_of_nonneg_left ib.1 hu.1
    have k4 := mul_le_mul_of_nonneg_left ib.2 hu.1
    constructor <;> linarith
  have h2 : max (-4) (min 4 m) = m := by
    rw [abs_le] at h1
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  unfold vPoint
  rw [← hm, h2]
  refine ⟨⟨0, m⟩, ⟨⟨by norm_num, h1.trans (by norm_num)⟩, rfl, h1⟩, rfl⟩

/-! ### The hull of the other end is far -/

theorem near_opp {e e' : End} (h : e' ≠ e) {a b : ℝ} (hab : 0 ≤ a + b) : Disjoint (e'.near b) (e.near a) := by
  have opp : e'.sign = -e.sign := by
    cases h0 : e <;> cases h1 : e' <;> simp_all [End.sign]
  rw [disjoint_left]
  intro z hz' hz
  induction z using OnePoint.rec with
  | infty =>
    change pole ∈ e.near a at hz
    change pole ∈ e'.near b at hz'
    rw [near_pole] at hz hz'
    exact h (hz'.trans hz.symm)
  | coe w =>
    change pt w ∈ e.near a at hz
    change pt w ∈ e'.near b at hz'
    by_cases hw : w = 0
    · subst hw
      rw [near_zero] at hz hz'
      exact h (hz'.trans hz.symm)
    have k1 := (near_coe e a hw).1 hz
    have k2 := (near_coe e' b hw).1 hz'
    rw [opp, neg_mul] at k2
    linarith

theorem notMem_far {e e' : End} (h : e' ≠ e) {a b : ℝ} (hab : 0 ≤ a + b) {q : Sph} (hq : q ∈ e.near a) :
    q ∉ closure (e'.near b) := fun k =>
  disjoint_left.1 ((near_opp h hab).closure_left (isOpen_endNear e a)) k hq

theorem broad_through {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P) :
    ∃ n, Through P.X.broad J.e J.L n := by
  cases κ with
  | redraw =>
    simp only [Junction.flank] at hP
    split at hP
    · rename_i hw
      cases hP
      exact ⟨12, hJ.models.edgeThrough J.h t hw⟩
    · exact absurd hP (by simp)
  | walk s =>
    simp only [Junction.flank] at hP
    split at hP
    · exact absurd hP (by simp)
    · cases hP
      exact ⟨8, (hJ.models.midThrough J.i).1⟩
  | free => exact absurd hP (by simp [Junction.flank])

theorem way_near {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P) :
    (⋃ r ∈ {r | Way P.X J.e r}, r.trace) ⊆ J.e.near (-(4 * J.L)) := by
  obtain ⟨n, hn⟩ := broad_through hJ hP
  intro q hq
  obtain ⟨r, hr, hq⟩ := mem_iUnion₂.1 hq
  obtain ⟨i, hi, hm⟩ := N11_4F.mem_patch hn.ends.1 hr.2.2.2.1 hq
  exact hn.banks i hi ⟨hm, hr.1 hq⟩

theorem not_half_closure_ray (s : Side) {q : Sph} (hq : q ∈ half) : q ∉ closure s.physicalRay := by
  have dj : Disjoint half s.physicalRay := by
    rw [disjoint_left]
    rintro z hz ⟨u, -, rfl⟩
    exact N15_6P.realPt_not_half u hz
  exact (dj.closure_right N17_2Far.isOpen_half).notMem_of_mem_left hq

/-- The hull of the other end does not reach the window of the completion. -/
theorem hull_far {J₀ J₁ : Junction} (E : MidChord.Ends J₀ J₁) (κ : Shape) {x : MidChord}
    (ap : 40 * J₀.L ≤ x.height₀ J₀ κ + x.height₁ J₁ κ) {q : Sph} (qh : q ∈ half)
    (qn : q ∈ J₀.e.near (x.height₀ J₀ κ - 5 * J₀.L)) : q ∉ hull J₁ κ x.D₁ := by
  have ne : J₁.e ≠ J₀.e := E.other.symm
  have L := E.scale
  have pos := E.ok₀.pos
  have o1 := off_bounds E.ok₁ κ
  have b0 := o1.1.1
  have b1 := o1.1.2
  have h1 : x.height₁ J₁ κ = x.D₁ + (J₁.box κ).off := rfl
  rintro (h | h)
  · exact notMem_far ne (by linarith) qn h
  obtain ⟨t, h⟩ := mem_iUnion.1 h
  unfold behind at h
  cases hP : J₁.flank κ t with
  | none =>
    rw [hP] at h
    exact not_half_closure_ray t qh h.1
  | some P =>
    rw [hP] at h
    have p0 := ((o1.2.2 t P hP).1).1
    obtain ⟨w, hw | hw, rfl⟩ := h
    · obtain ⟨-, hB, hA, -⟩ := flank_facts E.ok₁ hP
      have hwa : w ∈ P.X.B.area := by
        obtain ⟨z, hz, rfl⟩ := hw
        exact ⟨z, hz.1, rfl⟩
      have m : w ∈ J₁.e.near (-J₁.L) := box_near J₁.e hB hA (by have := E.ok₁.pos; linarith) hwa
      have m' : dilation (Real.exp (J₁.e.sign * (x.D₁ + P.off))) w ∈ J₁.e.near (x.D₁ + P.off - J₁.L) := by
        rw [near_up, show x.D₁ + P.off - J₁.L - (x.D₁ + P.off) = -J₁.L by ring]
        exact m
      exact notMem_far ne (by linarith) qn (subset_closure m')
    · have gc : Continuous (dilation (Real.exp (J₁.e.sign * (x.D₁ + P.off)))) :=
        N17_2Rev.continuous_dilation (Real.exp_pos _)
      have sub : dilation (Real.exp (J₁.e.sign * (x.D₁ + P.off))) '' (⋃ r ∈ {r | Way P.X J₁.e r}, r.trace) ⊆
          J₁.e.near (x.D₁ + P.off - 4 * J₁.L) := by
        rintro _ ⟨z, hz, rfl⟩
        rw [near_up, show x.D₁ + P.off - 4 * J₁.L - (x.D₁ + P.off) = -(4 * J₁.L) by ring]
        exact way_near E.ok₁ hP hz
      exact notMem_far ne (by linarith) qn
        (closure_mono sub (image_closure_subset_closure_image gc ⟨w, hw, rfl⟩))

/-! ### A flank beyond its cut at the other end -/

/-- What is on the part of the flank cut at the other end is not deep for this end. -/
theorem late_part {J₀ J₁ : Junction} (E : MidChord.Ends J₀ J₁) {κ : Shape} (a₀ : J₀.allows κ) (a₁ : J₁.allows κ)
    {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : MidChord} (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (t : Side) {P : Piece} (hP : J₀.flank κ t = some P) {q : Sph}
    (hq : q ∈ ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace) :
    q ∉ J₀.e.near (x.D₀ + P.off - 6 * J₀.L) := by
  have ne : J₁.e ≠ J₀.e := E.other.symm
  intro deep
  have far := other_far E a₀ a₁ ok hs t hP
  set c := x.c t with hc
  set Z := cutOf J₁ κ t x.D₁ with hZ
  set a := J₀.e.outward c with ha
  set b := (J₁.e.outward c).rev with hb
  have cs : c.Simple := (hs t).2
  have as' : a.Simple := outward_simple cs J₀.e
  have bs : b.Simple := N14_1.simple_rev (outward_simple cs J₁.e)
  have at' : a.trace = c.trace := outward_trace J₀.e c
  have bt : b.trace = c.trace := by rw [hb, N14_1.trace_rev_eq, outward_trace]
  set τ := b.firstTime Z with hτ
  have τ01 : τ ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have fin : (c.cutTo J₁.e Z).finish = b.run τ := by
    show (b.after (b.through Z)).rev.finish = _
    rw [N14_1.after_through_simple bs Z, rev_finish']
    exact Lib.N1_1J.part_start _ _ _
  have start : a.start = b.start := by
    have h1 : b.start = J₁.e.turn pole := by
      have e : b.start = (J₁.e.outward c).finish := Lib.N1_1J.part_start _ 1 0
      rw [e]
      exact (outward_ends J₁.e (hs t).1).2
    rw [(outward_ends J₀.e (hs t).1).1, h1]
    have tb : ∀ z, End.turn .bottom z = z := fun z => by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    have tt : ∀ z, End.turn .top z = exchange z := fun z => by
      unfold End.turn
      rw [if_neg (by decide)]
    cases h0 : J₀.e <;> cases h1 : J₁.e
    · exact absurd (h1.trans h0.symm) ne
    · rw [tb, tt, exchange_pole']
    · rw [tt, tb, exchange_zero']
    · exact absurd (h1.trans h0.symm) ne
  rw [trace_cutTo_simple cs] at hq
  obtain ⟨s', hs', es'⟩ := hq
  have s'01 : s' ∈ unitInterval := ⟨τ01.1.trans hs'.1, hs'.2⟩
  have qc : q ∈ a.trace := by
    rw [at', ← bt]
    exact ⟨s', s'01, es'⟩
  obtain ⟨s, hs1, es⟩ := qc
  have full : a.run '' Icc 0 1 = b.run '' Icc 0 1 := at'.trans bt.symm
  have arcs : a.run '' Icc 0 s = b.run '' Icc 0 s' :=
    same_arc as' bs start unitInterval.one_mem unitInterval.one_mem full hs1 s'01 hs1.2 (es.trans es'.symm)
  obtain ⟨u, hu, eu⟩ : b.run τ ∈ a.run '' Icc 0 s := arcs ▸ ⟨τ, ⟨τ01.1, hs'.1⟩, rfl⟩
  have u01 : u ∈ unitInterval := ⟨hu.1, hu.2.trans hs1.2⟩
  have k : a.run u ∉ J₀.e.near (x.D₀ + P.off - 8 * J₀.L) := by
    rw [eu, ← fin]
    exact far
  exact flank_late E.ok₀ hP cs (hs t).1 (ok.flanks₀ t) u01 hs1 hu.2 k (es.symm ▸ deep)

/-! ### Open sets -/

/-- A point of an open set which is in the closure of a component belongs to it. -/
theorem mem_of_closure {A : Set Sph} (hA : IsOpen A) {z p : Sph} (hp : p ∈ closure (connectedComponentIn A z))
    (hpA : p ∈ A) : p ∈ connectedComponentIn A z := by
  have hloc : LocallyConnectedSpace Sph := inferInstance
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hp _ hA.connectedComponentIn (mem_connectedComponentIn hpA)
  rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
  exact mem_connectedComponentIn hpA

theorem isCompact_transverse : IsCompact transverse := by
  have e : transverse = (fun y : ℝ => (⟨0, y⟩ : ℂ)) '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨-, hz⟩, h0⟩
      exact ⟨z.im, hz, Complex.ext h0.symm rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨by norm_num, hy⟩, rfl⟩
  have c : Continuous fun y : ℝ => (⟨0, y⟩ : ℂ) := by
    have h : (fun y : ℝ => (⟨0, y⟩ : ℂ)) = fun y : ℝ => (y : ℂ) * Complex.I := by
      funext y
      exact Complex.ext (by simp) (by simp)
    rw [h]
    exact Complex.continuous_ofReal.mul continuous_const
  rw [e]
  exact isCompact_Icc.image c

theorem isOpen_cutHalf (x : MidChord) : IsOpen (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) := by
  have : Finite Side :=
    Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  exact N17_2Far.isOpen_half.sdiff
    ((isClosed_iUnion_of_finite fun t => (isCompact_trace _).isClosed).union (isCompact_trace _).isClosed)

/-! ### The fields -/

theorem fieldsStep (κ : Shape) : FieldsStep κ := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St _ _ _ x ok hs R G
  have E := St.ends
  have a₀ := St.allows₀
  have a₁ := St.allows₁
  have g := St.gates x ok hs
  set z := trim J₀ J₁ κ x with hz
  set γ := dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) with hγ
  have gc : Continuous γ := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have gi : Function.Injective γ := (N14_2.dilationHomeo (Real.exp_pos _)).injective
  set B := (J₀.box κ).F.box with hB
  have bv : B.valid := (box_valid E.ok₀ a₀).1
  have cs : (x.cross J₀ κ).start ∈ vMid B := cross_start_mid E.ok₀ a₀ ok.front
  set V := vSeg B (vHeight B R.finish) (vHeight B (x.cross J₀ κ).start) with hV
  have Vm : γ '' V ⊆ γ '' vMid B := image_mono (vSeg_mid bv G.joinR cs)
  have ce : compl J₀ κ R z = γ '' R.trace ∪ γ '' V := image_union _ _ _
  have cn : compl J₀ κ R z ⊆ J₀.e.near (x.height₀ J₀ κ - 5 * J₀.L) := compl_near E.ok₀ a₀ G.near
  have fR : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails) (γ '' R.trace) := by
    intro i
    have ex : EqOn (W z i) (phys (x.key J₀ J₁ κ) i) withRails := g.same i
    rw [← ex.image_eq]
    exact G.free i
  have fr : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails) (compl J₀ κ R z) := by
    intro i
    rw [ce, disjoint_union_right]
    exact ⟨fR i, (g.offHull i).mono_right (Vm.trans (subset_union_right.trans subset_union_left))⟩
  refine ⟨fr, ?_, ?_⟩
  swap
  · rintro q ⟨qc, -⟩
    exact near_mono J₀.e (show x.height₀ J₀ κ - 20 * J₀.L ≤ x.height₀ J₀ κ - 5 * J₀.L by
      have := E.ok₀.pos; linarith) (cn qc)
  set F := firstPart J₀ J₁ κ phys x with hF
  have beh : Disjoint (closure F) (hull J₀ κ x.D₀ ∪ γ '' vMid B) := g.behind
  have regO : IsOpen x.d.region := by
    have hloc : LocallyConnectedSpace Sph := inferInstance
    obtain ⟨y, -, e⟩ := ok.region
    rw [e]
    exact (isOpen_cutHalf x).connectedComponentIn
  have cutC : IsClosed (firstCut J₀ J₁ κ phys x) := by
    refine (isClosed_iUnion_of_finite fun i => ?_).union (isClosed_hull (flankBoxes E.ok₁ κ) _)
    exact (isCompact_transverse.image_of_continuousOn ((g.clear i).cont.mono fun w hw => hw.1)).isClosed
  have FO : IsOpen F := by
    have hloc : LocallyConnectedSpace Sph := inferInstance
    exact (regO.sdiff cutC).connectedComponentIn
  -- no point of `R` is on the boundary of the first part
  have key : ∀ p ∈ γ '' R.trace, p ∈ closure F → p ∈ F := by
    intro p pR pF
    by_contra hpF
    have pc : p ∈ compl J₀ κ R z := by
      rw [ce]
      exact Or.inl pR
    have pn := cn pc
    have notHull : p ∉ hull J₀ κ x.D₀ := fun h => disjoint_left.1 beh pF (Or.inl h)
    have ph : p ∈ half := by
      by_contra h
      exact notHull (Or.inl (G.edge ⟨pc, h⟩))
    have notCut : p ∉ firstCut J₀ J₁ κ phys x := by
      rintro (h | h)
      · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (fR i) ⟨w, hw.1, e⟩ pR
      · exact hull_far E κ ok.apart ph pn h
    have notReg : p ∉ x.d.region := fun h => hpF (mem_of_closure (regO.sdiff cutC) pF ⟨h, notCut⟩)
    have FR : F ⊆ x.d.region := fun w hw => (connectedComponentIn_subset _ _ hw).1
    have pcuts : p ∈ (⋃ t, (x.c t).trace) ∪ x.P.trace := by
      by_contra h
      apply notReg
      obtain ⟨y, -, e⟩ := ok.region
      rw [e]
      exact mem_of_closure (isOpen_cutHalf x) (e ▸ closure_mono FR pF) ⟨ph, h⟩
    rcases pcuts with pc' | pP
    swap
    · obtain ⟨w, hw, ew⟩ := g.pathOnly ⟨pF, pP⟩
      obtain ⟨r, hr, er⟩ := pR
      have : w = r := gi (ew.trans er.symm)
      have e1 : r ∈ ({(x.cross J₀ κ).start} : Set Sph) := G.cross ⟨Or.inl hr, this ▸ hw⟩
      exact disjoint_left.1 beh pF (Or.inr ⟨r, (mem_singleton_iff.1 e1).symm ▸ cs, er⟩)
    obtain ⟨t, pt'⟩ := mem_iUnion.1 pc'
    have base : basePt J₀ J₁ κ phys x ∈ x.d.region \ firstCut J₀ J₁ κ phys x := by
      obtain ⟨y, hy⟩ : F.Nonempty := closure_nonempty_iff.1 ⟨p, pF⟩
      exact connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
    have Fc : F ⊆ connectedComponentIn (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
        (basePt J₀ J₁ κ phys x) := by
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn base)
        fun w hw => ?_
      have m := connectedComponentIn_subset _ _ hw
      exact ⟨m.1, fun h => m.2 (Or.inl h)⟩
    rcases g.short₀ t ⟨closure_mono Fc pF, pt'⟩ with h | h
    · exact disjoint_left.1 G.offFlanks ⟨pc, ph⟩ (mem_iUnion.2 ⟨t, h⟩)
    have o0 := off_bounds E.ok₀ κ
    have pos := E.ok₀.pos
    cases hP : J₀.flank κ t with
    | none =>
      have k := ok.flanks₀ t
      rw [hP] at k
      exact not_half_closure_ray t ph (k ⟨pt', near_mono J₀.e (by linarith) pn⟩)
    | some P =>
      refine late_part E a₀ a₁ ok hs t hP h (near_mono J₀.e ?_ pn)
      unfold MidChord.height₀
      have := ((o0.2.2 t P hP).1).2
      have := o0.1.1
      linarith
  rw [disjoint_left]
  intro q qF qc
  rw [ce] at qc
  rcases qc with qR | qV
  swap
  · exact disjoint_left.1 beh qF (Or.inr (Vm qV))
  have pre : IsPreconnected (γ '' R.trace) :=
    (isPreconnected_Icc.image _ (N1_2.continuousOn_run R)).image _ gc.continuousOn
  have sub : γ '' R.trace ⊆ F ∪ (closure F)ᶜ := by
    intro p hp
    by_cases h : p ∈ closure F
    · exact Or.inl (key p hp h)
    · exact Or.inr h
  have all := pre.subset_left_of_subset_union FO isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) sub ⟨q, qR, key q qR qF⟩
  have fin : R.finish ∈ R.trace := ⟨1, unitInterval.one_mem, rfl⟩
  exact disjoint_left.1 beh (subset_closure (all ⟨_, fin, rfl⟩)) (Or.inr ⟨_, G.joinR, rfl⟩)

end Choice

end IGBlueprint.Lib.N11_4
