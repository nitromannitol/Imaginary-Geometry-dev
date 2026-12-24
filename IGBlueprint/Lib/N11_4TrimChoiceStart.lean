import IGBlueprint.Lib.N11_4TrimChoiceFar
import IGBlueprint.Lib.N59_2FinTip
import IGBlueprint.Lib.N11_4TrimChoiceOffA

/-! # Node 11.4: the region at the start of the crossing

Near the start of the crossing both obstacle sets are the crossing.  So a point just behind the start, on the
horizontal line of the chart, is joined off both sets to a point of the past. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real unitInterval ComplexConjugate

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F

namespace Choice

variable {J₀ J₁ : Junction} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {S : Set MidRec}
  {x₀ x : MidChord}

theorem convex_roomStart : Convex ℝ roomStart := by
  have e : roomStart = Complex.reLm ⁻¹' Ioo (1 / 2) (3 / 2) ∩ Complex.imLm ⁻¹' Icc (-2) 2 := by
    ext z
    simp [roomStart, abs_le, and_assoc]
  rw [e]
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)

theorem roomStart_frame : roomStart ⊆ EndBox.frame := by
  rintro z ⟨h1, h2, h3⟩
  exact ⟨⟨by linarith, by linarith⟩, h3.trans (by norm_num)⟩

theorem dil_exp_zero (z : Sph) : dilation (Real.exp 0) z = z := by
  rw [Real.exp_zero]
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    change ((((1 : ℝ) : ℂ) * w : ℂ) : Sph) = (w : Sph)
    rw [Complex.ofReal_one, one_mul]

theorem dil_exp_injective (a : ℝ) : Function.Injective (dilation (Real.exp a)) := by
  refine Function.LeftInverse.injective (g := dilation (Real.exp (-a))) fun z => ?_
  rw [dil_add, neg_add_cancel, dil_exp_zero]

/-- What the two obstacle sets contain, apart from the crossing, with what covers the closings. -/
def offCross (J₀ J₁ : Junction) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord)
    (b : Bridge J₀ .redraw x) : Set Sph :=
  halfᶜ ∪ (⋃ t, beyond J₀ .redraw x t) ∪ (⋃ s, b.arm s) ∪
    (⋃ i, closure (phys (x.key J₀ J₁ .redraw) i '' withRails)) ∪
    (J₀.e.near (x.height₀ J₀ .redraw - 5 * J₀.L))ᶜ ∪ hull J₀ .redraw x.D₀ ∪ hull J₁ .redraw x.D₁

theorem finite_side : Finite Side :=
  Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
    cases a <;> cases b <;> simp_all

theorem isClosed_arm (hJ : J₀.OK) (b : Bridge J₀ .redraw x) (s : Side) : IsClosed (b.arm s) := by
  obtain ⟨-, -, eB, -⟩ := box_facts hJ (κ := .redraw) trivial
  have hB : (J₀.box .redraw).X.B.valid := eB ▸ (box_valid hJ (κ := .redraw) trivial).1
  have seg : ∀ {B : EndBox}, B.valid → ∀ a c : ℂ, a ∈ roomStart → c ∈ roomStart →
      IsCompact (B.F '' segment ℝ a c) := fun hv a c ha hc =>
    (isCompact_seg a c).image_of_continuousOn
      (hv.1.mono ((convex_roomStart.segment_subset ha hc).trans roomStart_frame))
  refine (IsClosed.union ?_ ?_).union ?_
  · exact ((seg hB _ _ b.start (b.face s).1).image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed
  · exact ((isCompact_Icc.image_of_continuousOn ((b.cont s).mono (Icc_subset_Icc (b.time s).1.le le_rfl))).image
      (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed
  · cases hP : J₀.flank .redraw s with
    | none => simp
    | some P =>
      have e : (⋃ Q ∈ (some P : Option Piece), dilation (Real.exp (J₀.e.sign * (x.D₀ + Q.off))) ''
          (Q.X.B.F '' segment ℝ (b.ζ s) (b.ξ' s))) = dilation (Real.exp (J₀.e.sign * (x.D₀ + P.off))) ''
          (P.X.B.F '' segment ℝ (b.ζ s) (b.ξ' s)) := by simp
      rw [e]
      obtain ⟨hz, hx, -⟩ := b.tie s P hP
      exact ((seg (flank_facts hJ hP).2.1 _ _ hz hx).image
        (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed

theorem isClosed_offCross (E : MidChord.Ends J₀ J₁) (b : Bridge J₀ .redraw x) :
    IsClosed (offCross J₀ J₁ phys x b) := by
  have := finite_side
  refine (((((N17_2Far.isOpen_half.isClosed_compl.union ?_).union ?_).union ?_).union ?_).union ?_).union ?_
  · exact isClosed_iUnion_of_finite fun _ => isClosed_closure
  · exact isClosed_iUnion_of_finite fun s => isClosed_arm E.ok₀ b s
  · exact isClosed_iUnion_of_finite fun _ => isClosed_closure
  · exact (isOpen_endNear _ _).isClosed_compl
  · exact isClosed_hull (flankBoxes E.ok₀ .redraw) _
  · exact isClosed_hull (flankBoxes E.ok₁ .redraw) _

/-- A closing is behind the cuts or deep. -/
theorem closings_hull (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) :
    closings J₀ J₁ .redraw x₀ (trim J₀ J₁ .redraw x) ⊆ hull J₀ .redraw x.D₀ ∪ hull J₁ .redraw x.D₁ := by
  have key : ∀ {J : Junction}, J.OK → ∀ (t : Side) (c₀ c' c : Curve) (D₀ H₀ D H : ℝ),
      FlankAt J D₀ H₀ .redraw t c₀ → FlankAt J D H .redraw t c' →
      cutPoint J.e c = (c'.cutTo J.e (cutOf J .redraw t D)).finish →
      closing J .redraw c₀ D₀ D t c ⊆ hull J .redraw D := by
    intro J hJ t c₀ c' c D₀ H₀ D H f₀ f hcp
    cases hP : J.flank .redraw t with
    | none =>
      unfold closing
      rw [hP]
      exact empty_subset _
    | some P =>
      refine (closing_behind hJ hP f₀ f hcp).trans (union_subset ?_ subset_union_left)
      exact (subset_iUnion (fun t => behind J .redraw t D) t).trans subset_union_right
  refine iUnion_subset fun t => union_subset_union ?_ ?_
  · exact key St.ends.ok₀ t _ _ _ _ _ _ _ (flankAt₀ St.base St.simple t) (flankAt₀ ok hs t)
      (cutPoint_trim St.ends St.allows₀ St.allows₁ ok hs t).1
  · exact key St.ends.ok₁ t _ _ _ _ _ _ _ (flankAt₁ St.base St.simple t) (flankAt₁ ok hs t)
      (cutPoint_trim St.ends St.allows₀ St.allows₁ ok hs t).2

theorem obstacles_sub (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (b : Bridge J₀ .redraw x) :
    setA J₀ J₁ .redraw phys x b ∪ setB J₀ J₁ .redraw x₀ x b ⊆
      offCross J₀ J₁ phys x b ∪ up J₀ .redraw x '' (x.cross J₀ .redraw).trace := by
  have sh : shared J₀ .redraw x b ⊆ offCross J₀ J₁ phys x b ∪ up J₀ .redraw x '' (x.cross J₀ .redraw).trace := by
    rintro z (((h | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  refine union_subset (union_subset (union_subset sh fun z h => ?_) fun z h => ?_) (union_subset sh fun z h => ?_)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · rcases closings_hull St ok hs h with h | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)

/-- A point of the middle of the launch side of the middle box is off the two other arms of each side. -/
theorem arm_off (hJ : J₀.OK) (b : Bridge J₀ .redraw x) (s : Side) {w : Sph} (hw : w ∈ vMid (J₀.box .redraw).F.box) :
    up J₀ .redraw x w ∉ b.arm s := by
  obtain ⟨-, -, eB, -, hA, -⟩ := box_facts hJ (κ := .redraw) trivial
  have hB : (J₀.box .redraw).X.B.valid := eB ▸ (box_valid hJ (κ := .redraw) trivial).1
  have hw' := hw
  rw [eB] at hw'
  obtain ⟨z, hz, rfl⟩ := hw'
  have eu : up J₀ .redraw x ((J₀.box .redraw).X.B.F z) = dilation (Real.exp (J₀.e.sign * x.D₀))
      (dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) ((J₀.box .redraw).X.B.F z)) := by
    rw [dil_add, ← mul_add]
    rfl
  rintro ((⟨y, ⟨ζ, hζ, rfl⟩, e⟩ | ⟨y, hy, e⟩) | h)
  · have m := (convex_roomStart.segment_subset b.start (b.face s).1) hζ
    have ee := dil_exp_injective _ e
    have := hB.2.1 (roomStart_frame m) hz.1 ee
    have h1 := m.1
    rw [this, hz.2.1] at h1
    linarith
  · rw [eu] at e
    have ee := dil_exp_injective _ e
    refine disjoint_left.1 (b.offMid s) hy (ee ▸ ⟨_, ?_, rfl⟩)
    exact hw
  · obtain ⟨P, hP, y, ⟨ζ, hζ, rfl⟩, e⟩ := mem_iUnion₂.1 h
    have wall : J₀.e.wallValue (J₀.p.wall s) ≠ 0 ∧ P = J₀.edgePiece s := by
      change J₀.flank .redraw s = some P at hP
      simp only [Junction.flank] at hP
      split at hP
      · exact ⟨by assumption, (Option.some.inj hP).symm⟩
      · exact absurd hP (by simp)
    obtain ⟨hz', hx', -⟩ := b.tie s P hP
    have m := (convex_roomStart.segment_subset hz' hx') hζ
    obtain ⟨hwall, rfl⟩ := wall
    rw [eu] at e
    have apart := (hJ.models.apart J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits s hwall).1
    have e' : dilation (Real.exp (J₀.e.sign * (J₀.edgePiece s).off)) ((J₀.edgePiece s).X.B.F ζ)
        = dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) ((J₀.box .redraw).X.B.F z) := by
      apply dil_exp_injective (J₀.e.sign * x.D₀)
      rw [dil_add, ← mul_add]
      exact e
    have za : (J₀.box .redraw).X.B.F z ∈ (J₀.box .redraw).X.B.area := ⟨z, hz.1, rfl⟩
    have ina : dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) ((J₀.box .redraw).X.B.F z)
        ∈ boxAt J₀.e ((J₀.a : ℝ) * J₀.L) (J₀.A.mid J₀.i).B := ⟨_, za, rfl⟩
    have inc : (J₀.edgePiece s).X.B.F ζ ∈ (J₀.A.edge J₀.h s).B.area := ⟨ζ, roomStart_frame m, rfl⟩
    exact disjoint_left.1 apart.boxes ina ⟨_, inc, e'⟩

/-- The start of the crossing is off everything but the crossing. -/
theorem offCross_miss (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (hK : (J₀.box .redraw).K.Nonempty)
    (b : Bridge J₀ .redraw x) {w : Sph} (hw : w ∈ vMid (J₀.box .redraw).F.box)
    (hq : up J₀ .redraw x w ∈ half)
    (hv : up J₀ .redraw x w ∈ up J₀ .redraw x '' ((J₀.box .redraw).F.box.toV (x.past J₀ .redraw)).trace) :
    up J₀ .redraw x w ∉ offCross J₀ J₁ phys x b := by
  have hJ := St.ends.ok₀
  obtain ⟨-, -, eB, -, hA, -⟩ := box_facts hJ (κ := .redraw) trivial
  have hB : (J₀.box .redraw).X.B.valid := eB ▸ (box_valid hJ (κ := .redraw) trivial).1
  have wa : w ∈ (J₀.box .redraw).X.B.area := by
    rw [eB] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨z, hz.1, rfl⟩
  have pos := hJ.pos
  have wn : up J₀ .redraw x w ∈ J₀.e.near (x.height₀ J₀ .redraw - 5 * J₀.L) := by
    refine (near_up _ _ _ _).2 (near_mono J₀.e (d' := -J₀.L) (by linarith) ?_)
    exact box_near J₀.e hB hA (by linarith) wa
  rintro ((((((h | h) | h) | h) | h) | h) | h)
  · exact h hq
  · obtain ⟨t, h⟩ := mem_iUnion.1 h
    have f := flankAt₀ ok hs t
    exact start_beyond hJ t f.simple f.chord f.ok hK hw hq h
  · obtain ⟨s, h⟩ := mem_iUnion.1 h
    exact arm_off hJ b s hw h
  · obtain ⟨i, h⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (St.closed x ok hs i) h (Or.inr hv)
  · exact h wn
  · exact start_hull hJ x.D₀ hw hq h
  · exact hull_far St.ends .redraw ok.apart hq wn h

/-- **The start region.**  Points just behind the start of the crossing are joined off both obstacle sets to a
point of the past. -/
theorem start_join (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (hK : (J₀.box .redraw).K.Nonempty)
    (b : Bridge J₀ .redraw x) :
    ∃ p, AtPast J₀ .redraw x p ∧ ∃ ε > (0 : ℝ), ∀ r ∈ Ico (-ε) 0,
      up J₀ .redraw x ((J₀.box .redraw).F.box.F ⟨r, vHeight (J₀.box .redraw).F.box (x.cross J₀ .redraw).start⟩)
        ∈ connectedComponentIn (setA J₀ J₁ .redraw phys x b ∪ setB J₀ J₁ .redraw x₀ x b)ᶜ p := by
  have hJ := St.ends.ok₀
  have pos := hJ.pos
  obtain ⟨⟨n, hn, th⟩, -, eB, eO, hA, bv, tv, -⟩ := box_facts hJ (κ := .redraw) trivial
  set B := (J₀.box .redraw).F.box with hBdef
  have bB : B.valid := bv.1
  have hA' : B.area ⊆ band 0 (J₀.L / 2) := eB.symm ▸ hA
  have inj : InjOn B.F EndBox.frame := bB.2.1
  have fr := ok.front
  obtain ⟨-, -, hKc, hfol, -⟩ := fr
  set past := x.past J₀ .redraw with hpast
  have Ps : past.Simple := map_simple' ok.path_simple (Real.exp_pos _)
  have pc := N11_3Fin.run_cont past
  obtain ⟨T, sg, cut, -, -⟩ := N11_3Fin.exists_cut bB past
  have TI : T ∈ unitInterval := cut.T_mem
  have sgI : sg ∈ unitInterval := ⟨cut.σ_mem.1, cut.σ_mem.2.trans TI.2⟩
  have crs : x.cross J₀ .redraw = N11_3Fin.seg past.run sg T := cut.cross
  have cst : (x.cross J₀ .redraw).start = past.run sg := by
    rw [crs]
    exact (N11_3Fin.seg_ends pc sgI TI).1
  have cfin : (x.cross J₀ .redraw).finish = past.run T := by
    rw [crs]
    exact (N11_3Fin.seg_ends pc sgI TI).2
  have ctr : (x.cross J₀ .redraw).trace = past.run '' Icc sg T := by
    rw [crs, N11_3Fin.seg_trace pc sgI TI, uIcc_of_le cut.σ_mem.2]
  have cr : N11_4R.Crosses B (x.cross J₀ .redraw) := bv.2.2.2.2.2.2.2.1 _ hKc
  have qm : past.run sg ∈ vMid B := cst ▸ cross_start_mid hJ (κ := .redraw) trivial ok.front
  set q := past.run sg with hq
  -- the crossing is not a point
  have sgT : sg < T := by
    refine lt_of_le_of_ne cut.σ_mem.2 fun e => ?_
    obtain ⟨z, hz, ez⟩ := cr.2.1
    obtain ⟨z', hz', ez'⟩ := cr.2.2.1
    have : z = z' := inj hz.1 hz'.1 (by rw [ez, ez', cst, cfin, hq, e])
    have h0 := hz.2
    rw [this, hz'.2] at h0
    norm_num at h0
  set V := B.toV past with hV
  have Vseg : V = N11_3Fin.seg past.run 0 sg := cut.toV
  have Vfin : V.finish = q := by
    rw [Vseg]
    exact (N11_3Fin.seg_ends pc N11_3Fin.I0 sgI).2
  -- nor is the past before it
  have sg0 : 0 < sg := by
    refine lt_of_le_of_ne sgI.1 fun e => ?_
    have Vtr : V.trace = {q} := by
      rw [Vseg, N11_3Fin.seg_trace pc N11_3Fin.I0 sgI, ← e, uIcc_self, image_singleton, hq, e]
    have Vfol : (J₀.box .redraw).X.broad.follows V.rev := eO ▸ hfol
    obtain ⟨tm, htm, hat, -⟩ := th.ends.2.2.2 V.rev Vfol
    have m : V.rev.run tm ∈ V.rev.trace := ⟨tm, htm, rfl⟩
    rw [N14_1.trace_rev_eq, Vtr, mem_singleton_iff] at m
    rw [m] at hat
    obtain ⟨w', ew', nw'⟩ := OffAProof.atLevel_turn hat
    have nL : 8 * J₀.L ≤ n * J₀.L := mul_le_mul_of_nonneg_right hn pos.le
    have deep : q ∈ J₀.e.near (J₀.L / 2) := by
      have h := OffAProof.turn_near J₀.e (d := J₀.L / 2) (w := w') (by rw [nw']; exact Real.exp_lt_exp.2 (by linarith))
      rwa [← ew', OffAProof.turn_turn'] at h
    refine vMid_shallow J₀.e bB hA' (d := 0) (d' := J₀.L / 2) (by linarith) qm ?_
    rwa [mul_zero, dil_exp_zero]
  set U := up J₀ .redraw x with hU
  have Uc : Continuous U := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have Ui : Function.Injective U := dil_exp_injective _
  have halfU : ∀ z ∈ B.area, U z ∈ half := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := bB.2.2 hz
    exact ⟨(Real.exp (J₀.e.sign * x.height₀ J₀ .redraw) : ℂ) * y,
      show 0 < ((Real.exp (J₀.e.sign * x.height₀ J₀ .redraw) : ℂ) * y).im by
        rw [Complex.im_ofReal_mul]
        exact mul_pos (Real.exp_pos _) hy, rfl⟩
  have area : ∀ t ∈ Icc sg T, past.run t ∈ B.area := by
    intro t ht
    obtain ⟨z, hz, e⟩ := cr.2.2.2 (show past.run t ∈ (x.cross J₀ .redraw).trace from ctr ▸ ⟨t, ht, rfl⟩)
    exact ⟨z, ⟨⟨hz.2.1.trans' (by norm_num), hz.2.2.trans (by norm_num)⟩, hz.1.2.le.trans (by norm_num)⟩, e⟩
  -- the crossing backwards, as an arc with its tip at the start
  set τ : ℝ → ℝ := fun u => T + u * (sg - T) with hτ
  have τm : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc sg T := by
    intro u hu
    simp only [hτ]
    constructor <;> nlinarith [mul_nonneg hu.1 (sub_nonneg.2 sgT.le), mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 sgT.le)]
  have τI : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ unitInterval := fun u hu =>
    ⟨sgI.1.trans (τm u hu).1, (τm u hu).2.trans TI.2⟩
  set γ : ℝ → ℂ := fun u => value (U (past.run (τ u))) with hγ
  have pγ : ∀ u ∈ Icc (0 : ℝ) 1, pt (γ u) = U (past.run (τ u)) := by
    intro u hu
    obtain ⟨y, -, ey⟩ := halfU _ (area _ (τm u hu))
    have : γ u = y := by
      change value (U (past.run (τ u))) = y
      rw [← ey]
      rfl
    rw [this, ey]
  have γc : ContinuousOn γ (Icc 0 1) := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    refine ContinuousOn.congr ?_ fun u hu => pγ u hu
    exact Uc.comp_continuousOn (pc.comp (by fun_prop) fun u hu => τI u hu)
  have γi : InjOn γ (Icc 0 1) := by
    intro u hu v hv e
    have h := congrArg pt e
    rw [pγ u hu, pγ v hv] at h
    have h' := Ps (τI u hu) (τI v hv) (Ui h)
    simp only [hτ] at h'
    exact mul_right_cancel₀ (sub_ne_zero.2 sgT.ne) (by linarith)
  set a := γ 1 with ha
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have pa : pt a = U q := by
    rw [ha, pγ 1 one]
    congr 2
    simp only [hτ]
    ring
  have tip : N59_2Fin.TipArc (γ '' Icc 0 1) a γ ∅ :=
    ⟨isCompact_empty, γc, γi, rfl, (empty_union _).symm, fun _ _ => notMem_empty _⟩
  -- the other obstacles stay away from the tip
  have qa : q ∈ B.area := area sg ⟨le_rfl, sgT.le⟩
  have Vq : q ∈ V.trace := Vfin ▸ ⟨1, unitInterval.one_mem, rfl⟩
  set O := offCross J₀ J₁ phys x b with hO
  have qO : U q ∉ O := offCross_miss St ok hs hK b qm (halfU q qa) ⟨q, Vq, rfl⟩
  have ptc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 ((isClosed_offCross (phys := phys) St.ends b).isOpen_compl.preimage ptc)
    a (show pt a ∉ O from pa ▸ qO)
  obtain ⟨δ', δ'0, -, conn⟩ := tip.local_conn δ0
  -- a point of the past near the tip
  set G : Set Sph := U ⁻¹' (pt '' ball a δ' ∩ half ∩ (closure (J₀.e.near (x.D₀ + 7 * J₀.L)))ᶜ) with hG
  have Go : IsOpen G := ((((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _ isOpen_ball).inter
    N17_2Far.isOpen_half).inter isClosed_closure.isOpen_compl).preimage Uc
  have ptb : U q ∈ pt '' ball a δ' := ⟨a, mem_ball_self δ'0, pa⟩
  have qG : q ∈ G := by
    refine ⟨⟨ptb, halfU q qa⟩, ?_⟩
    have o1 := (off_bounds hJ .redraw).1.2
    have o0 := (off_bounds hJ .redraw).1.1
    have eq5 : x.height₀ J₀ .redraw = x.D₀ + (J₀.box .redraw).off := rfl
    have shallow : U q ∉ J₀.e.near (x.D₀ + 5 * J₀.L) := vMid_shallow J₀.e bB hA' (by linarith) qm
    obtain ⟨e', he⟩ : ∃ e' : End, e' ≠ J₀.e := by
      cases J₀.e
      · exact ⟨.top, by decide⟩
      · exact ⟨.bottom, by decide⟩
    have off6 : U q ∉ extendedLevel J₀.e (x.D₀ + 6 * J₀.L) := fun h =>
      shallow (level_near J₀.e (by linarith) h)
    have other : U q ∈ e'.near (-(x.D₀ + 6 * J₀.L)) := by
      rcases near_or_near he off6 with h | h
      · exact absurd (near_mono J₀.e (by linarith) h) shallow
      · exact h
    have dj : Disjoint (e'.near (-(x.D₀ + 6 * J₀.L))) (J₀.e.near (x.D₀ + 7 * J₀.L)) := near_opp he (by linarith)
    exact (dj.closure_right (isOpen_endNear _ _)).notMem_of_mem_left other
  have Vc := N11_3Fin.run_cont V
  have V1 : V.run 1 = q := Vfin
  have near1 : V.run ⁻¹' G ∈ 𝓝[unitInterval] (1 : ℝ) :=
    Vc 1 unitInterval.one_mem (Go.mem_nhds (V1.symm ▸ qG))
  obtain ⟨η, η0, hη⟩ := Metric.mem_nhdsWithin_iff.1 near1
  set u : ℝ := max (1 / 2) (1 - η / 2) with hu
  have u1 : u < 1 := max_lt (by norm_num) (by linarith)
  have u0 : 0 ≤ u := le_trans (by norm_num) (le_max_left _ _)
  have uG : ∀ v ∈ Icc u 1, V.run v ∈ G := by
    intro v hv
    refine hη ⟨?_, u0.trans hv.1, hv.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have := (le_max_right (1 / 2 : ℝ) (1 - η / 2)).trans hv.1
    constructor <;> linarith [hv.2]
  have uu : u ∈ Icc u 1 := ⟨le_rfl, u1.le⟩
  have atp : AtPast J₀ .redraw x (U (V.run u)) :=
    ⟨u, ⟨u0, u1⟩, rfl, (uG u uu).1.2, fun v hv => ⟨(uG v hv).1.2, fun h => (uG v hv).2 h⟩⟩
  obtain ⟨zp, zpb, ezp⟩ := (uG u uu).1.1
  -- it is off the crossing
  have zpS : zp ∉ γ '' Icc 0 1 := by
    rintro ⟨t, ht, rfl⟩
    have vc : ContinuousOn (fun y => past.run (0 + (sg - 0) * y)) unitInterval :=
      N11_3Fin.seg_cont pc N11_3Fin.I0 sgI
    have vi : InjOn (fun y => past.run (0 + (sg - 0) * y)) unitInterval := by
      intro y hy y' hy' e
      have h := Ps (N11_3Fin.mid_mem N11_3Fin.I0 sgI hy) (N11_3Fin.mid_mem N11_3Fin.I0 sgI hy') e
      exact mul_left_cancel₀ sg0.ne' (by linarith)
    obtain ⟨ψ, cl, hψ⟩ := N29_7Fin.run_ofFun vc vi
    have uI : u ∈ unitInterval := ⟨u0, u1.le⟩
    have Vu : V.run u = past.run (0 + (sg - 0) * ψ u) := by
      rw [Vseg]
      exact hψ u uI
    have ψI := cl.maps uI
    have ψ1 : ψ u < 1 := cl.one ▸ cl.mono uI unitInterval.one_mem u1
    have h := ezp
    rw [pγ t ht] at h
    have h' := Ps (τI t ht) (N11_3Fin.mid_mem N11_3Fin.I0 sgI ψI) (Ui (h.trans (congrArg U Vu)))
    have := (τm t ht).1
    rw [h'] at this
    have lt : sg * ψ u < sg * 1 := mul_lt_mul_of_pos_left ψ1 sg0
    linarith
  -- points just behind the start
  obtain ⟨z0, hz0, ez0⟩ := qm
  set h₀ := vHeight B (x.cross J₀ .redraw).start with hh₀
  have eh : h₀ = z0.im := by
    rw [hh₀, cst, ← ez0]
    exact vHeight_mid bB hz0.1
  have h1 : |h₀| ≤ 1 := eh ▸ hz0.2.2
  have z0e : (⟨0, h₀⟩ : ℂ) = z0 := Complex.ext hz0.2.1.symm eh
  have inframe : ∀ r ∈ Icc (-1 : ℝ) 0, (⟨r, h₀⟩ : ℂ) ∈ EndBox.frame := fun r hr =>
    ⟨⟨show (-4 : ℝ) ≤ r by linarith [hr.1], show r ≤ 5 by linarith [hr.2]⟩, h1.trans (by norm_num)⟩
  have lc : ContinuousOn (fun r : ℝ => B.F ⟨r, h₀⟩) (Icc (-1) 0) := by
    have e : (fun r : ℝ => (⟨r, h₀⟩ : ℂ)) = fun r : ℝ => (r : ℂ) + (h₀ : ℂ) * Complex.I := by
      funext r
      apply Complex.ext <;> simp
    exact bB.1.comp (e ▸ (by fun_prop : Continuous fun r : ℝ => (r : ℂ) + (h₀ : ℂ) * Complex.I).continuousOn)
      fun r hr => inframe r hr
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have l0 : B.F ⟨0, h₀⟩ = q := by rw [z0e, ez0]
  have near0 : (fun r : ℝ => B.F ⟨r, h₀⟩) ⁻¹' G ∈ 𝓝[Icc (-1 : ℝ) 0] (0 : ℝ) :=
    lc 0 h00 (Go.mem_nhds (show B.F ⟨0, h₀⟩ ∈ G from l0.symm ▸ qG))
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhdsWithin_iff.1 near0
  refine ⟨_, atp, min (ε / 2) 1, lt_min (by linarith) one_pos, fun r hr => ?_⟩
  have r1 : -1 ≤ r := le_trans (neg_le_neg (min_le_right _ _)) hr.1
  have rI : r ∈ Icc (-1 : ℝ) 0 := ⟨r1, hr.2.le⟩
  have rG : B.F ⟨r, h₀⟩ ∈ G := by
    refine hε ⟨?_, rI⟩
    have := le_trans (neg_le_neg (min_le_left (ε / 2) 1)) hr.1
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith, by linarith [hr.2]⟩
  obtain ⟨zb, zbb, ezb⟩ := rG.1.1
  have zbS : zb ∉ γ '' Icc 0 1 := by
    rintro ⟨t, ht, rfl⟩
    rw [pγ t ht] at ezb
    have e := Ui ezb
    obtain ⟨y, hy, ey⟩ := cr.2.2.2 (show past.run (τ t) ∈ (x.cross J₀ .redraw).trace from
      ctr ▸ ⟨τ t, τm t ht, rfl⟩)
    have yf : y ∈ EndBox.frame :=
      ⟨⟨hy.2.1.trans' (by norm_num), hy.2.2.trans (by norm_num)⟩, hy.1.2.le.trans (by norm_num)⟩
    have := inj yf (inframe r rI) (ey.trans e)
    have h0 := hy.2.1
    rw [this] at h0
    exact absurd h0 (not_le.2 hr.2)
  have joined := conn zp ⟨zpb, zpS⟩ zb ⟨zbb, zbS⟩
  have sub : pt '' (ball a δ \ γ '' Icc 0 1)
      ⊆ (setA J₀ J₁ .redraw phys x b ∪ setB J₀ J₁ .redraw x₀ x b)ᶜ := by
    rintro _ ⟨z, ⟨zb', zS⟩, rfl⟩ h
    rcases obstacles_sub St ok hs b h with h | ⟨y, hy, ey⟩
    · exact hδ zb' h
    · rw [ctr] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      set s : ℝ := (T - t) / (T - sg) with hsdef
      have d0 : 0 < T - sg := sub_pos.2 sgT
      have sI : s ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.2]) d0.le, (div_le_one d0).2 (by linarith [ht.1])⟩
      have ts : τ s = t := by
        have e : s * (T - sg) = T - t := div_mul_cancel₀ _ d0.ne'
        simp only [hτ]
        linear_combination -e
      refine zS ⟨s, sI, OnePoint.coe_injective ?_⟩
      change pt (γ s) = pt z
      rw [pγ s sI, ts]
      exact ey
  have pre : IsPreconnected (pt '' connectedComponentIn (ball a δ \ γ '' Icc 0 1) zp) :=
    isPreconnected_connectedComponentIn.image _ ptc.continuousOn
  have zpD : zp ∈ ball a δ \ γ '' Icc 0 1 := connectedComponentIn_nonempty_iff.1 ⟨zb, joined⟩
  have := pre.subset_connectedComponentIn (x := pt zp) ⟨zp, mem_connectedComponentIn zpD, rfl⟩
    ((image_mono (connectedComponentIn_subset _ _)).trans sub) ⟨zb, joined, rfl⟩
  have ezp' : pt zp = U (V.run u) := ezp
  have ezb' : pt zb = U (B.F ⟨r, h₀⟩) := ezb
  rwa [ezp', ezb'] at this

end Choice

end IGBlueprint.Lib.N11_4
