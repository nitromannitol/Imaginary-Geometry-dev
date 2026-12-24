import IGBlueprint.Lib.N11_4TrimChoiceDeep
import IGBlueprint.Lib.N11_4TrimBridge
import IGBlueprint.Lib.N11_4TrimChoicePath
import IGBlueprint.Lib.N57_2FinGlw
import IGBlueprint.Lib.N15_3Access

/-! # Node 11.4: the finishing step for `.redraw`

The two joins of a point of the past with a point deep at the first end, off the gates and off the closings, give by
Janiszewski one join off both.  With the closing rays at the end it gives the rough path of the choice step. -/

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

/-! ### Janiszewski off an arbitrary point -/

theorem jan_off {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) {β : ℂ}
    {y : Sph} (hx : pt β ∉ A ∪ B) (hy : y ∉ A ∪ B) (h1 : y ∈ connectedComponentIn Aᶜ (pt β))
    (h2 : y ∈ connectedComponentIn Bᶜ (pt β)) : y ∈ connectedComponentIn (A ∪ B)ᶜ (pt β) := by
  set a : ℂ := -Complex.I - β with ha
  have inv : ∀ c d : ℂ, c + d = 0 → ∀ z : Sph, translate d (translate c z) = z := by
    intro c d h z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe w =>
      change ((w + c + d : ℂ) : Sph) = (w : Sph)
      rw [add_assoc, h, add_zero]
  let M : Sph ≃ₜ Sph :=
    { toFun := translate a
      invFun := translate (-a)
      left_inv := inv a (-a) (add_neg_cancel a)
      right_inv := inv (-a) a (neg_add_cancel a)
      continuous_toFun := N5_2.continuous_translate a
      continuous_invFun := N5_2.continuous_translate (-a) }
  have e : M (pt β) = north (-1) := by
    change ((β + a : ℂ) : Sph) = (((((-1 : ℝ)) : ℂ) * Complex.I : ℂ) : Sph)
    congr 1
    rw [ha]
    push_cast
    ring
  have hxA : pt β ∈ Aᶜ := fun h => hx (Or.inl h)
  have hxB : pt β ∈ Bᶜ := fun h => hx (Or.inr h)
  have off : ∀ z : Sph, z ∉ A ∪ B → M z ∉ M '' A ∪ M '' B := by
    intro z hz
    rw [← image_union, M.injective.mem_set_image]
    exact hz
  have j : ∀ C : Set Sph, pt β ∈ Cᶜ → y ∈ connectedComponentIn Cᶜ (pt β) →
      M y ∈ connectedComponentIn (M '' C)ᶜ (M (pt β)) := by
    intro C hC h
    rw [← M.image_compl, ← M.image_connectedComponentIn hC]
    exact mem_image_of_mem _ h
  have k := N57_2Fin.jan_all (M.isClosed_image.2 hA) (M.isClosed_image.2 hB)
    (by rw [← image_inter M.injective]; exact hAB.image _ M.continuous.continuousOn)
    (x := M (pt β)) (y := M y) (e ▸ off _ hx) (off _ hx) (off _ hy) (j A hxA h1) (j B hxB h2)
  have hxAB : pt β ∈ (A ∪ B)ᶜ := hx
  rw [← image_union, ← M.image_compl, ← M.image_connectedComponentIn hxAB, M.injective.mem_set_image] at k
  exact k

/-! ### The two obstacle sets -/

/-- A flank beyond its cut is an arc of the flank from its far end. -/
theorem beyond_arc (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    ∃ τ ∈ unitInterval, beyond J₀ .redraw x t = (J₀.e.outward (x.c t)).rev.run '' Icc 0 τ := by
  have f := flankAt₀ ok hs t
  cases hP : J₀.flank .redraw t with
  | none =>
    obtain ⟨τ, hτ, -, -, e, -⟩ := wall_beyond (D := x.D₀) hP f.simple f.chord
    exact ⟨τ, hτ, e⟩
  | some P =>
    obtain ⟨τ, hτ, -, -, e, -⟩ := label_beyond (D := x.D₀) (H := x.height₀ J₀ .redraw) St.ends.ok₀ hP
      f.simple f.chord f.ok
    exact ⟨τ, hτ, e⟩

/-- The lower half and the flanks beyond their cuts are connected. -/
theorem core_pre (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) :
    IsPreconnected (halfᶜ ∪ ⋃ t, beyond J₀ .redraw x t) := by
  have : Nonempty Side := ⟨.left⟩
  rw [union_iUnion]
  obtain ⟨p, hp⟩ := N15_3Acc.isConnected_compl_half.nonempty
  refine isPreconnected_iUnion ⟨p, mem_iInter.2 fun _ => Or.inl hp⟩ fun t => ?_
  obtain ⟨τ, hτ, e⟩ := beyond_arc St ok hs t
  have r0 : (J₀.e.outward (x.c t)).rev.run 0 = J₀.e.turn pole :=
    (N1_1J.part_start _ _ _).trans (outward_ends J₀.e (flankAt₀ ok hs t).chord).2
  have low : J₀.e.turn pole ∉ half := by
    intro h
    have := OffAProof.turn_mem_half J₀.e h
    rw [OffAProof.turn_turn'] at this
    exact N1_1.pole_not_mem_half this
  refine IsPreconnected.union (J₀.e.turn pole) low ?_ N15_3Acc.isConnected_compl_half.isPreconnected ?_
  · rw [e, ← r0]
    exact ⟨0, ⟨le_rfl, hτ.1⟩, rfl⟩
  · rw [e]
    exact isPreconnected_Icc.image _ ((N1_2.continuousOn_run _).mono (Icc_subset_Icc le_rfl hτ.2))

theorem shared_pre (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (b : Bridge J₀ .redraw x) :
    IsPreconnected (shared J₀ .redraw x b) := by
  have hJ := St.ends.ok₀
  have : Nonempty Side := ⟨.left⟩
  obtain ⟨-, -, eB, -, -, bv, -⟩ := box_facts hJ (κ := .redraw) trivial
  have hB : (J₀.box .redraw).X.B.valid := eB ▸ bv.1
  have crossPre : IsPreconnected (up J₀ .redraw x '' (x.cross J₀ .redraw).trace) := by
    refine IsPreconnected.image ?_ _ (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
    exact isPreconnected_Icc.image _ (N1_2.continuousOn_run _)
  have e : shared J₀ .redraw x b = ⋃ s : Side, ((halfᶜ ∪ ⋃ t, beyond J₀ .redraw x t) ∪ b.arm s)
      ∪ up J₀ .redraw x '' (x.cross J₀ .redraw).trace := by
    unfold shared
    rw [← iUnion_union, ← union_iUnion, union_right_comm]
  rw [e]
  have inCross : up J₀ .redraw x ((J₀.box .redraw).X.B.F b.ξ) ∈ up J₀ .redraw x '' (x.cross J₀ .redraw).trace :=
    mem_image_of_mem _ b.onCross
  refine isPreconnected_iUnion ⟨up J₀ .redraw x ((J₀.box .redraw).X.B.F b.ξ),
    mem_iInter.2 fun _ => Or.inr inCross⟩ fun s => ?_
  set F := (J₀.box .redraw).X.B with hF
  have segPre : ∀ {X : EndBox}, X.valid → ∀ a c : ℂ, a ∈ roomStart → c ∈ roomStart →
      IsPreconnected (X.F '' segment ℝ a c) := fun hv a c ha hc =>
    (convex_segment a c).isPreconnected.image _
      (hv.1.mono ((convex_roomStart.segment_subset ha hc).trans roomStart_frame))
  have dil2 : ∀ (u v : ℝ) (z : Sph), dilation (Real.exp (J₀.e.sign * u)) (dilation (Real.exp (J₀.e.sign * v)) z)
      = dilation (Real.exp (J₀.e.sign * (u + v))) z := by
    intro u v z
    rw [dil_add]
    congr 2
    ring
  set P1 := up J₀ .redraw x '' (F.F '' segment ℝ b.ξ (b.η s)) with hP1
  set P2 := dilation (Real.exp (J₀.e.sign * x.D₀)) '' (b.γ s '' Icc (b.t₀ s) 1) with hP2
  have pre1 : IsPreconnected P1 := (segPre hB _ _ b.start (b.face s).1).image _
    (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
  have pre2 : IsPreconnected P2 := (isPreconnected_Icc.image _
    ((b.cont s).mono (Icc_subset_Icc (b.time s).1.le le_rfl))).image _
    (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
  have t01 : b.t₀ s ≤ 1 := (b.time s).2.le
  have p12 : IsPreconnected (P1 ∪ P2) := by
    refine IsPreconnected.union (up J₀ .redraw x (F.F (b.η s))) ?_ ?_ pre1 pre2
    · exact mem_image_of_mem _ (mem_image_of_mem _ (right_mem_segment ℝ _ _))
    · refine ⟨b.γ s (b.t₀ s), mem_image_of_mem _ ⟨le_rfl, t01⟩, ?_⟩
      rw [b.meet s, dil2]
      rfl
  have endP2 : dilation (Real.exp (J₀.e.sign * x.D₀)) (b.γ s 1) ∈ P2 :=
    mem_image_of_mem _ (mem_image_of_mem _ ⟨t01, le_rfl⟩)
  have armMeet : IsPreconnected (b.arm s) ∧ ∃ p ∈ b.arm s, p ∈ halfᶜ ∪ ⋃ t, beyond J₀ .redraw x t := by
    unfold Bridge.arm
    rw [← hF, ← hP1, ← hP2]
    cases hP : J₀.flank .redraw s with
    | none =>
      have e0 : (⋃ Q ∈ (none : Option Piece), dilation (Real.exp (J₀.e.sign * (x.D₀ + Q.off))) ''
          (Q.X.B.F '' segment ℝ (b.ζ s) (b.ξ' s))) = ∅ := by simp
      rw [e0, union_empty]
      refine ⟨p12, _, Or.inr endP2, Or.inl ?_⟩
      have g := b.goal s
      unfold Junction.roomGoal at g
      rw [hP] at g
      obtain ⟨⟨u, -, eu⟩, -⟩ := g
      rw [← eu]
      change pt (((Real.exp (J₀.e.sign * x.D₀) : ℝ) : ℂ) * (u : ℂ)) ∈ halfᶜ
      refine N15_3Acc.mem_compl_half.2 (le_of_eq ?_)
      rw [Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero]
    | some P =>
      have e0 : (⋃ Q ∈ (some P : Option Piece), dilation (Real.exp (J₀.e.sign * (x.D₀ + Q.off))) ''
          (Q.X.B.F '' segment ℝ (b.ζ s) (b.ξ' s))) = dilation (Real.exp (J₀.e.sign * (x.D₀ + P.off))) ''
          (P.X.B.F '' segment ℝ (b.ζ s) (b.ξ' s)) := by simp
      rw [e0]
      obtain ⟨hz, hx, g1, g2⟩ := b.tie s P hP
      have pre3 : IsPreconnected (dilation (Real.exp (J₀.e.sign * (x.D₀ + P.off))) ''
          (P.X.B.F '' segment ℝ (b.ζ s) (b.ξ' s))) := (segPre (flank_facts hJ hP).2.1 _ _ hz hx).image _
        (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
      refine ⟨IsPreconnected.union (dilation (Real.exp (J₀.e.sign * x.D₀)) (b.γ s 1)) (Or.inr endP2) ?_ p12 pre3,
        dilation (Real.exp (J₀.e.sign * (x.D₀ + P.off))) (P.X.B.F (b.ξ' s)), Or.inr ?_,
        Or.inr (mem_iUnion.2 ⟨s, g2⟩)⟩
      · rw [g1, dil2]
        exact mem_image_of_mem _ (mem_image_of_mem _ (left_mem_segment ℝ _ _))
      · exact mem_image_of_mem _ (mem_image_of_mem _ (right_mem_segment ℝ _ _))
  obtain ⟨armPre, p, pa, pc⟩ := armMeet
  refine IsPreconnected.union (up J₀ .redraw x (F.F b.ξ)) (Or.inr ?_) inCross
    (IsPreconnected.union p pc pa (core_pre St ok hs) armPre) crossPre
  unfold Bridge.arm
  exact Or.inl (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ (left_mem_segment ℝ _ _))))

/-- The closing of a flank at the first end lies in the hull of that end. -/
theorem closing_own (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ .redraw x).2.1 t) ⊆ hull J₀ .redraw x.D₀ := by
  cases hP : J₀.flank .redraw t with
  | none =>
    rw [closing_none hP]
    exact empty_subset _
  | some P =>
    refine (closing_behind St.ends.ok₀ hP (flankAt₀ St.base St.simple t) (flankAt₀ ok hs t)
      (cutPoint_trim St.ends St.allows₀ St.allows₁ ok hs t).1).trans (union_subset ?_ subset_union_left)
    exact (subset_iUnion (fun t => behind J₀ .redraw t x.D₀) t).trans subset_union_right

/-- The closing of a flank at the other end hangs on the trimmed flank. -/
theorem closing_hangs (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (b : Bridge J₀ .redraw x) (t : Side) :
    IsPreconnected (shared J₀ .redraw x b ∪
      closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ .redraw x).2.1 t)) := by
  have sh := shared_pre St ok hs b
  cases hP : J₁.flank .redraw t with
  | none =>
    rw [closing_none hP, union_empty]
    exact sh
  | some P =>
    have p := parts₁ St ok hs hP
    set c := (trim J₀ J₁ .redraw x).2.1 t with hc
    set g := farTail J₁ .redraw (x₀.c t) x₀.D₁ t P with hg
    set m := Real.exp (J₁.e.sign * (x.D₁ - x₀.D₁)) with hm
    have gpre : IsPreconnected g.trace := isPreconnected_Icc.image _ (N1_2.continuousOn_run _)
    obtain ⟨w, ew, -⟩ := OffAProof.atLevel_turn p.level
    rw [← hg] at ew
    have rpre : IsPreconnected (endRay J₁.e g.finish) := by
      unfold endRay
      have : IsPreconnected (univ : Set unitInterval) := isPreconnected_univ
      rw [← image_univ]
      refine this.image _ (Continuous.continuousOn ((OffAProof.turn_cont J₁.e).comp ?_))
      rw [ew]
      exact OnePoint.continuous_coe.comp
        ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
    have meet : g.finish ∈ endRay J₁.e g.finish := by
      refine ⟨1, ?_⟩
      change J₁.e.turn (dilation (1 : ℝ) (J₁.e.turn g.finish)) = g.finish
      have one : ∀ z : Sph, dilation (1 : ℝ) z = z := fun z => by
        have := dil_exp_zero z
        rwa [Real.exp_zero] at this
      rw [one, OffAProof.turn_turn']
    have tpre : IsPreconnected (dilation m '' (g.trace ∪ endRay J₁.e g.finish)) :=
      (IsPreconnected.union g.finish (show g.finish ∈ g.trace from ⟨1, unitInterval.one_mem, rfl⟩) meet gpre rpre).image _
        (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
    have cpre : IsPreconnected (closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t c) := by
      rw [p.eq]
      refine IsPreconnected.union (dilation m (x₀.c t |>.cutTo J₁.e (cutOf J₁ .redraw t x₀.D₁)).finish)
        (mem_image_of_mem _ (Or.inl p.first)) ?_ tpre p.link_pre
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, p.link_zero⟩
    have hang : cutPoint J₁.e c ∈ closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t c := by
      rw [p.eq]
      exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, p.link_one⟩
    have on : cutPoint J₁.e c ∈ c.trace := by
      unfold cutPoint
      split
      · exact ⟨0, unitInterval.zero_mem, rfl⟩
      · exact ⟨1, unitInterval.one_mem, rfl⟩
    have inSh : cutPoint J₁.e c ∈ shared J₀ .redraw x b := by
      refine Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, ?_⟩)))
      exact trim_beyond St.ends St.allows₀ St.allows₁ ok hs t on
    exact IsPreconnected.union _ inSh hang sh cpre

/-- What the two obstacle sets have in common is connected. -/
theorem inter_pre (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (b : Bridge J₀ .redraw x) :
    IsPreconnected (setA J₀ J₁ .redraw phys x b ∩ setB J₀ J₁ .redraw x₀ x b) := by
  have : Nonempty Side := ⟨.left⟩
  have e : setA J₀ J₁ .redraw phys x b ∩ setB J₀ J₁ .redraw x₀ x b = ⋃ t : Side, (shared J₀ .redraw x b ∪
      closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ .redraw x).2.1 t)) := by
    rw [← union_iUnion]
    refine Subset.antisymm ?_ (union_subset (fun z h => ⟨Or.inl (Or.inl h), Or.inl h⟩) ?_)
    · rintro z ⟨hA, hB⟩
      by_cases sh : z ∈ shared J₀ .redraw x b
      · exact Or.inl sh
      obtain ⟨t, h | h⟩ := mem_iUnion.1 (hB.resolve_left sh)
      swap
      · exact Or.inr (mem_iUnion.2 ⟨t, h⟩)
      exfalso
      rcases hA with (h' | h') | h'
      · exact sh h'
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
        exact disjoint_left.1 (St.closed x ok hs i) hi (Or.inl (closing_own St ok hs t h))
      · exact h' (closing_near St ok hs t h)
    · refine iUnion_subset fun t z h => ⟨?_, Or.inr (mem_iUnion.2 ⟨t, Or.inr h⟩)⟩
      by_cases zh : z ∈ half
      swap
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl zh))))
      exact Or.inr fun hn => hull_far St.ends .redraw ok.apart zh hn (closing_other St ok hs t h)
  rw [e]
  obtain ⟨p, hp⟩ := N15_3Acc.isConnected_compl_half.nonempty
  refine isPreconnected_iUnion ⟨p, mem_iInter.2 fun _ => Or.inl (Or.inl (Or.inl (Or.inl hp)))⟩
    fun t => closing_hangs St ok hs b t

theorem isClosed_shared (hJ : J₀.OK) (b : Bridge J₀ .redraw x) : IsClosed (shared J₀ .redraw x b) := by
  have := finite_side
  refine ((N17_2Far.isOpen_half.isClosed_compl.union ?_).union ?_).union ?_
  · exact isClosed_iUnion_of_finite fun _ => isClosed_closure
  · exact ((isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).image
      (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed
  · exact isClosed_iUnion_of_finite fun s => isClosed_arm hJ b s

theorem isClosed_setA (hJ : J₀.OK) (b : Bridge J₀ .redraw x) : IsClosed (setA J₀ J₁ .redraw phys x b) := by
  have := finite_side
  refine ((isClosed_shared hJ b).union ?_).union (isOpen_endNear _ _).isClosed_compl
  exact isClosed_iUnion_of_finite fun _ => isClosed_closure

theorem isClosed_setB (E : MidChord.Ends J₀ J₁) (b : Bridge J₀ .redraw x) :
    IsClosed (setB J₀ J₁ .redraw x₀ x b) :=
  (isClosed_shared E.ok₀ b).union
    (isCompact_closings (flankBoxes E.ok₀ .redraw) (flankBoxes E.ok₁ .redraw) _ _).isClosed

/-! ### The chart of the end -/

/-- The chart of the end, on the finite points. -/
def turnC (e : End) (z : ℂ) : ℂ := if e = .bottom then z else -z⁻¹

theorem turnC_turnC (e : End) (z : ℂ) : turnC e (turnC e z) = z := by
  unfold turnC
  split
  · rfl
  · rw [inv_neg, inv_inv, neg_neg]

theorem turnC_ne (e : End) {z : ℂ} (hz : z ≠ 0) : turnC e z ≠ 0 := by
  unfold turnC
  split
  · exact hz
  · exact neg_ne_zero.2 (inv_ne_zero hz)

theorem turn_coe (e : End) {z : ℂ} (hz : z ≠ 0) : e.turn (pt z) = pt (turnC e z) := by
  cases e
  · rw [OffAProof.turn_bottom]
    rfl
  · rw [OffAProof.turn_top, show turnC .top z = -z⁻¹ from if_neg (by decide)]
    exact OffAProof.exch_coe hz

theorem turnC_contOn (e : End) : ContinuousOn (turnC e) {z | z ≠ 0} := by
  cases e
  · have : turnC .bottom = id := funext fun z => if_pos rfl
    rw [this]
    exact continuousOn_id
  · have : turnC .top = fun z => -z⁻¹ := funext fun z => if_neg (by decide)
    rw [this]
    exact (continuousOn_inv₀.mono fun z hz => hz).neg

theorem turnC_ofReal (e : End) (a : ℝ) : turnC e (a : ℂ) = ((turnC e (a : ℂ)).re : ℂ) := by
  unfold turnC
  split
  · simp
  · rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_re]

/-- Whether a point of the chart lies on the line of the ray of angle `β`. -/
theorem turnC_line (e : End) {r : ℝ} (hr : 0 < r) (α β : ℝ) :
    (turnC e ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
      conj (turnC e (Complex.exp ((β : ℂ) * Complex.I)))).im = 0 ↔ Real.sin (α - β) = 0 := by
  have cj : ∀ a : ℝ, conj (Complex.exp ((a : ℂ) * Complex.I)) = Complex.exp (-((a : ℂ) * Complex.I)) := by
    intro a
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have im : ∀ c a : ℝ, ((c : ℂ) * Complex.exp ((a : ℂ) * Complex.I)).im = c * Real.sin a := by
    intro c a
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  cases e
  · have t : ∀ z, turnC .bottom z = z := fun z => if_pos rfl
    have eq : (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * conj (Complex.exp ((β : ℂ) * Complex.I))
        = (r : ℂ) * Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) := by
      rw [cj, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [t, t, eq, im, mul_eq_zero, or_iff_right hr.ne']
  · have t : ∀ z, turnC .top z = -z⁻¹ := fun z => if_neg (by decide)
    have eq : -((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ * conj (-(Complex.exp ((β : ℂ) * Complex.I))⁻¹)
        = ((r⁻¹ : ℝ) : ℂ) * Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) := by
      rw [map_neg, map_inv₀, cj, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg, neg_neg, neg_mul_neg,
        mul_assoc, ← Complex.exp_add, Complex.ofReal_inv]
      congr 2
      push_cast
      ring
    rw [t, t, eq, im, mul_eq_zero, or_iff_right (inv_ne_zero hr.ne'), show β - α = -(α - β) by ring,
      Real.sin_neg, neg_eq_zero]

/-- One side of the launch is the negative side. -/
theorem exists_negSide (e : End) : ∃ t : Side, e.turn '' t.physicalRay = realPt '' Iio 0 := by
  cases e
  · refine ⟨.left, ?_⟩
    have t : End.turn .bottom = id := funext OffAProof.turn_bottom
    have r : Side.left.ray = Iio 0 := by
      ext x
      simp [Side.ray, Side.sign]
    rw [t, image_id]
    unfold Side.physicalRay
    rw [r]
  · refine ⟨.right, ?_⟩
    have r : Side.right.ray = Ioi 0 := by
      ext x
      simp [Side.ray, Side.sign]
    have ex : ∀ v : ℝ, v ≠ 0 → End.turn .top (realPt v) = realPt (-v⁻¹) := by
      intro v hv
      rw [OffAProof.turn_top]
      show exchange ((v : ℂ) : Sph) = (((-v⁻¹ : ℝ) : ℂ) : Sph)
      rw [OffAProof.exch_coe (Complex.ofReal_ne_zero.2 hv), Complex.ofReal_neg, Complex.ofReal_inv]
    unfold Side.physicalRay
    rw [r]
    ext z
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [ex v (ne_of_gt hv)]
      exact ⟨_, show -v⁻¹ < 0 from neg_neg_of_pos (inv_pos.2 hv), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hv : 0 < -u⁻¹ := neg_pos.2 (inv_lt_zero.2 hu)
      refine ⟨_, ⟨-u⁻¹, hv, rfl⟩, ?_⟩
      rw [ex _ (ne_of_gt hv), inv_neg, inv_inv, neg_neg]

/-! ### Sectors of the upper half disc -/

def Sec (R a b : ℝ) : Set ℂ := {ζ | ‖ζ‖ < R ∧ 0 < ζ.im ∧ a < ζ.arg ∧ ζ.arg < b}

theorem arg_upper {ζ : ℂ} (h : 0 < ζ.im) : 0 < ζ.arg ∧ ζ.arg < π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun e => ?_,
    Complex.arg_lt_pi_iff.2 (Or.inr h.ne')⟩
  have := (Complex.arg_eq_zero_iff.1 e.symm).2
  linarith

theorem im_rot (ζ : ℂ) (a : ℝ) :
    (ζ * Complex.exp (((-a : ℝ) : ℂ) * Complex.I)).im = ‖ζ‖ * Real.sin (ζ.arg - a) := by
  have e : ζ * Complex.exp (((-a : ℝ) : ℂ) * Complex.I)
      = (‖ζ‖ : ℂ) * Complex.exp (((ζ.arg - a : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I ζ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem rot_pos {ζ : ℂ} (h : 0 < ζ.im) {a : ℝ} (ha : a ∈ Icc 0 π) :
    0 < (ζ * Complex.exp (((-a : ℝ) : ℂ) * Complex.I)).im ↔ a < ζ.arg := by
  have n : 0 < ‖ζ‖ := norm_pos_iff.2 fun e => by simp [e] at h
  obtain ⟨g0, g1⟩ := arg_upper h
  rw [im_rot, mul_pos_iff_of_pos_left n]
  constructor
  · intro k
    by_contra c
    exact absurd k (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [not_lt.1 c])
      (by linarith [ha.2])))
  · intro k
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1])

theorem rot_neg {ζ : ℂ} (h : 0 < ζ.im) {b : ℝ} (hb : b ∈ Icc 0 π) :
    (ζ * Complex.exp (((-b : ℝ) : ℂ) * Complex.I)).im < 0 ↔ ζ.arg < b := by
  have n : 0 < ‖ζ‖ := norm_pos_iff.2 fun e => by simp [e] at h
  obtain ⟨g0, g1⟩ := arg_upper h
  rw [im_rot]
  constructor
  · intro k
    by_contra c
    exact absurd k (not_lt.2 (mul_nonneg n.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [not_lt.1 c]) (by linarith [hb.1]))))
  · intro k
    exact mul_neg_of_pos_of_neg n (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hb.2]))

theorem convex_Sec (R : ℝ) {a b : ℝ} (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π) : Convex ℝ (Sec R a b) := by
  have e : Sec R a b = ball 0 R ∩ {ζ : ℂ | 0 < ζ.im} ∩
      (LinearMap.mulRight ℝ (Complex.exp (((-a : ℝ) : ℂ) * Complex.I))) ⁻¹' {ζ : ℂ | 0 < ζ.im} ∩
      (LinearMap.mulRight ℝ (Complex.exp (((-b : ℝ) : ℂ) * Complex.I))) ⁻¹' {ζ : ℂ | ζ.im < 0} := by
    ext ζ
    simp only [Sec, mem_setOf_eq, mem_inter_iff, mem_ball_zero_iff, mem_preimage, LinearMap.mulRight_apply]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, (rot_pos h2 ha).2 h3⟩, (rot_neg h2 hb).2 h4⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, (rot_pos h2 ha).1 h3, (rot_neg h2 hb).1 h4⟩
  rw [e]
  exact (((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).inter
    ((convex_halfSpace_im_gt 0).linear_preimage _)).inter ((convex_halfSpace_im_lt 0).linear_preimage _)

theorem polar {s α : ℝ} (hs : 0 < s) (hα : α ∈ Ioo 0 π) :
    ‖(s : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ = s ∧ 0 < ((s : ℂ) * Complex.exp ((α : ℂ) * Complex.I)).im ∧
      ((s : ℂ) * Complex.exp ((α : ℂ) * Complex.I)).arg = α := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hs.le]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hs (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have := Complex.arg_mul_cos_add_sin_mul_I hs (θ := α) ⟨by linarith [hα.1, Real.pi_pos], hα.2.le⟩
    rwa [← Complex.ofReal_cos, ← Complex.ofReal_sin] at this

/-! ### The finishing step -/

theorem finish_redraw : Finish .redraw := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs hK so joinA joinB
  have hJ := St.ends.ok₀
  have pos := hJ.pos
  obtain ⟨b⟩ := bridgeExists .redraw J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs
  obtain ⟨-, -, -, -, -, bv, -⟩ := box_facts hJ (κ := .redraw) trivial
  obtain ⟨p, atp, ε, ε0, sj⟩ := start_join St ok hs hK b
  set B := (J₀.box .redraw).F.box with hBdef
  have bB : B.valid := bv.1
  have inj : InjOn B.F EndBox.frame := bB.2.1
  set H := x.height₀ J₀ .redraw with hH
  set z := trim J₀ J₁ .redraw x with hz
  set A := setA J₀ J₁ .redraw phys x b with hAdef
  set C := setB J₀ J₁ .redraw x₀ x b with hCdef
  have Ac : IsClosed A := isClosed_setA hJ b
  have Cc : IsClosed C := isClosed_setB St.ends b
  -- the lift to the height of the box
  set k := Real.exp (J₀.e.sign * H) with hk
  have kpos : 0 < k := Real.exp_pos _
  have kne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 kpos.ne'
  have upw : ∀ w : ℂ, up J₀ .redraw x (pt w) = pt ((k : ℂ) * w) := fun _ => rfl
  have upc : Continuous (up J₀ .redraw x) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have upi : Function.Injective (up J₀ .redraw x) := dil_exp_injective _
  have im_of : ∀ w : ℂ, up J₀ .redraw x (pt w) ∈ half → 0 < w.im := by
    intro w h
    rw [upw] at h
    obtain ⟨y, hy, e⟩ := h
    change 0 < y.im at hy
    rw [OnePoint.coe_injective e, Complex.im_ofReal_mul] at hy
    exact pos_of_mul_pos_right hy kpos.le
  have half_up : ∀ y ∈ half, up J₀ .redraw x y ∈ half := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(k : ℂ) * w, ?_, rfl⟩
    change 0 < ((k : ℂ) * w).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos kpos hw
  have finite : ∀ y ∈ half, ∃ v : ℂ, 0 < v.im ∧ y = pt v := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  have lowA : halfᶜ ⊆ A := fun y h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
  -- the crossing
  have fr := ok.front
  obtain ⟨-, -, hKc, -, -⟩ := fr
  set past := x.past J₀ .redraw with hpast
  have pc := N11_3Fin.run_cont past
  obtain ⟨T, sg, cut, -, -⟩ := N11_3Fin.exists_cut bB past
  have TI : T ∈ unitInterval := cut.T_mem
  have sgI : sg ∈ unitInterval := ⟨cut.σ_mem.1, cut.σ_mem.2.trans TI.2⟩
  have crs : x.cross J₀ .redraw = N11_3Fin.seg past.run sg T := cut.cross
  have cst : (x.cross J₀ .redraw).start = past.run sg := by
    rw [crs]
    exact (N11_3Fin.seg_ends pc sgI TI).1
  have ctr : (x.cross J₀ .redraw).trace = past.run '' Icc sg T := by
    rw [crs, N11_3Fin.seg_trace pc sgI TI, uIcc_of_le cut.σ_mem.2]
  have cr : N11_4R.Crosses B (x.cross J₀ .redraw) := bv.2.2.2.2.2.2.2.1 _ hKc
  have qm : past.run sg ∈ vMid B := cst ▸ cross_start_mid hJ (κ := .redraw) trivial ok.front
  set h₀ := vHeight B (x.cross J₀ .redraw).start with hh₀
  obtain ⟨z0, ⟨z0f, z0re, z0im⟩, z0q⟩ := id qm
  have z0h : h₀ = z0.im := by
    rw [hh₀, cst, ← z0q]
    exact vHeight_mid bB z0f
  have h₀1 : |h₀| ≤ 1 := z0h ▸ z0im
  have z0e : z0 = ⟨0, h₀⟩ := Complex.ext z0re z0h.symm
  have q0F : B.F ⟨0, h₀⟩ = past.run sg := by rw [← z0e, z0q]
  have inF : ∀ m h : ℝ, |m| ≤ 1 → |h| ≤ 4 → (⟨m, h⟩ : ℂ) ∈ EndBox.frame := by
    intro m h hm hh
    have := abs_le.1 hm
    exact ⟨⟨by change -4 ≤ m; linarith, by change m ≤ 5; linarith⟩, hh⟩
  have areaH : ∀ w ∈ EndBox.frame, B.F w ∈ half := fun w hw => bB.2.2 ⟨w, hw, rfl⟩
  have notcross : ∀ m h : ℝ, m ≤ 0 → (⟨m, h⟩ : ℂ) ∈ EndBox.frame → B.F ⟨m, h⟩ ∈ (x.cross J₀ .redraw).trace →
      m = 0 ∧ h = h₀ := by
    intro m h hm mf hc
    obtain ⟨y, hy, e⟩ := cr.2.2.2 hc
    have ey : y = ⟨m, h⟩ := inj hy.1.1 mf e
    have m0 : m = 0 := by
      have := hy.2.1
      rw [ey] at this
      exact le_antisymm hm this
    refine ⟨m0, ?_⟩
    subst m0
    rw [ctr] at hc
    obtain ⟨s, hs', es⟩ := hc
    have sI : s ∈ unitInterval := ⟨sgI.1.trans hs'.1, hs'.2.trans TI.2⟩
    have onv : past.run s ∈ B.v := by
      rw [es]
      exact ⟨⟨0, h⟩, ⟨mf, rfl⟩, rfl⟩
    have ssg : s = sg := by
      by_contra c
      exact cut.v_off s sI (lt_of_le_of_ne hs'.1 (Ne.symm c)) hs'.2 onv
    rw [ssg, ← q0F] at es
    have := inj (inF 0 h₀ (by simp) (h₀1.trans (by norm_num))) mf es
    exact (congrArg Complex.im this).symm
  -- the tube along the box side
  have tube : ∃ η > (0 : ℝ), η ≤ 1 / 2 ∧ ∀ m h : ℝ, |m| ≤ η → |h - h₀| ≤ η →
      up J₀ .redraw x (B.F ⟨m, h⟩) ∉ offCross J₀ J₁ phys x b := by
    have cont : ContinuousWithinAt (fun w => up J₀ .redraw x (B.F w)) EndBox.frame z0 :=
      upc.continuousAt.comp_continuousWithinAt (bB.1 z0 z0f)
    have off : up J₀ .redraw x (B.F z0) ∉ offCross J₀ J₁ phys x b := by
      rw [z0q]
      refine offCross_miss St ok hs hK b qm (half_up _ ?_) (mem_image_of_mem _ ?_)
      · rw [← z0q]
        exact areaH _ z0f
      · have e : B.toV past = N11_3Fin.seg past.run 0 sg := cut.toV
        rw [← hBdef, ← hpast, e, N11_3Fin.seg_trace pc N11_3Fin.I0 sgI]
        exact ⟨sg, right_mem_uIcc, rfl⟩
    obtain ⟨d, d0, hd⟩ := Metric.mem_nhdsWithin_iff.1
      (cont.preimage_mem_nhdsWithin ((isClosed_offCross St.ends b).isOpen_compl.mem_nhds off))
    refine ⟨min (d / 4) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _, fun m h hm hh => ?_⟩
    have m1 : |m| ≤ 1 := hm.trans ((min_le_right _ _).trans (by norm_num))
    have h4 : |h| ≤ 4 := by
      have := abs_sub_abs_le_abs_sub h h₀
      have := hh.trans (min_le_right _ _)
      linarith
    refine hd ⟨?_, inF m h m1 h4⟩
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [z0e]
    change |m - 0| + |h - h₀| < d
    rw [sub_zero]
    have := hm.trans (min_le_left _ _)
    have := hh.trans (min_le_left _ _)
    linarith
  obtain ⟨η, η0, η1, tube⟩ := tube
  obtain ⟨r, rlo, rhi⟩ := exists_rat_btwn (show -(min ε η) < 0 from neg_neg_of_pos (lt_min ε0 η0))
  have r0 : (r : ℝ) < 0 := rhi
  have rε : -ε ≤ (r : ℝ) := (neg_le_neg (min_le_left _ _)).trans rlo.le
  have rη : -η ≤ (r : ℝ) := (neg_le_neg (min_le_right _ _)).trans rlo.le
  have rabs : |(r : ℝ)| ≤ η := abs_le.2 ⟨rη, r0.le.trans η0.le⟩
  have r1 : |(r : ℝ)| ≤ 1 := rabs.trans (η1.trans (by norm_num))
  have near4 : ∀ h : ℝ, |h - h₀| ≤ η → |h| ≤ 4 := by
    intro h hh
    have := abs_sub_abs_le_abs_sub h h₀
    linarith
  have obs : ∀ q : Sph, q ∉ offCross J₀ J₁ phys x b → q ∉ up J₀ .redraw x '' (x.cross J₀ .redraw).trace →
      q ∉ A ∪ C := by
    intro q h1 h2 h
    rcases obstacles_sub St ok hs b h with h | h
    exacts [h1 h, h2 h]
  have tubeAC : ∀ m h : ℝ, (r : ℝ) ≤ m → m ≤ 0 → |h - h₀| ≤ η → (m = 0 → h ≠ h₀) →
      up J₀ .redraw x (B.F ⟨m, h⟩) ∉ A ∪ C := by
    intro m h rm m0 hh ne
    have mabs : |m| ≤ η := abs_le.2 ⟨rη.trans rm, m0.trans η0.le⟩
    refine obs _ (tube m h mabs hh) fun hc => ?_
    have mf := inF m h (mabs.trans (η1.trans (by norm_num))) (near4 h hh)
    obtain ⟨e0, eh⟩ := notcross m h m0 mf (upi.mem_set_image.1 hc)
    exact ne e0 eh
  -- the deep end
  set δ := deepLevel J₀ J₁ x with hδ
  have δ0 : x.D₀ + 20 * J₀.L ≤ δ := le_max_left _ _
  set R := Real.exp (-δ) with hR
  have R0 : 0 < R := Real.exp_pos _
  set θ : Side → ℝ := dirOf J₀ .redraw x₀ x.D₀ with hθ
  have θI : ∀ s, θ s ∈ Icc (0 : ℝ) π := fun s => OffAProof.dirOf_mem St.simple x.D₀ s
  obtain ⟨t, tneg⟩ := exists_negSide J₀.e
  have θlt : θ t.opp < θ t := so x.D₀ t tneg
  have sides : ∀ s : Side, s = t ∨ s = t.opp := by
    intro s
    cases s <;> cases t <;> simp [Side.opp]
  set zOf : ℂ → ℂ := fun w => ((Real.exp (-H) : ℝ) : ℂ) * turnC J₀.e w with hzOf
  set wOf : ℂ → ℂ := fun ζ => turnC J₀.e (((Real.exp H : ℝ) : ℂ) * ζ) with hwOf
  have eH : ((Real.exp (-H) : ℝ) : ℂ) * ((Real.exp H : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have eH' : ((Real.exp H : ℝ) : ℂ) * ((Real.exp (-H) : ℝ) : ℂ) = 1 := by rw [mul_comm, eH]
  have Hne : ((Real.exp H : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have zw : ∀ ζ, zOf (wOf ζ) = ζ := fun ζ => by
    simp only [hzOf, hwOf, turnC_turnC]
    rw [← mul_assoc, eH, one_mul]
  have wz : ∀ w, wOf (zOf w) = w := fun w => by
    simp only [hzOf, hwOf]
    rw [← mul_assoc, eH', one_mul, turnC_turnC]
  have lift_w : ∀ ζ : ℂ, ζ ≠ 0 → up J₀ .redraw x (pt (wOf ζ)) = J₀.e.turn (pt ζ) := by
    intro ζ hζ
    have n : ((Real.exp H : ℝ) : ℂ) * ζ ≠ 0 := mul_ne_zero Hne hζ
    rw [show pt (wOf ζ) = J₀.e.turn (pt (((Real.exp H : ℝ) : ℂ) * ζ)) from (turn_coe _ n).symm]
    have h := OffAProof.turn_dil J₀.e H (J₀.e.turn (pt (((Real.exp H : ℝ) : ℂ) * ζ)))
    rw [OffAProof.turn_turn'] at h
    have h' := congrArg J₀.e.turn h
    rw [OffAProof.turn_turn'] at h'
    refine h'.trans (congrArg J₀.e.turn ?_)
    change pt (((Real.exp (-H) : ℝ) : ℂ) * (((Real.exp H : ℝ) : ℂ) * ζ)) = pt ζ
    rw [← mul_assoc, eH, one_mul]
  have wcont : ContinuousOn wOf {ζ | ζ ≠ 0} :=
    (turnC_contOn J₀.e).comp (continuousOn_const.mul continuousOn_id) fun ζ hζ => mul_ne_zero Hne hζ
  have zcont : ContinuousOn zOf {w | w ≠ 0} := continuousOn_const.mul (turnC_contOn J₀.e)
  -- what a deep point is free of
  have room : ∀ w : ℂ, up J₀ .redraw x (pt w) ∈ J₀.e.near δ → w ∈ roomSet J₀ .redraw W z ∧
      ∀ y, pt w ∉ sidePiece J₀ .redraw z y := by
    intro w qn
    have dp := deep St ok hs b qn
    have area : pt w ∉ B.area := fun h => dp.area (mem_image_of_mem _ h)
    refine ⟨⟨?_, ?_, ?_, Or.inr (near_mono J₀.e (show x.D₀ + 8 * J₀.L ≤ δ by linarith) qn)⟩, ?_⟩
    · have := (near_up J₀.e H (H - 5 * J₀.L) (pt w)).1 dp.near
      rwa [show H - 5 * J₀.L - H = -(5 * J₀.L) by ring] at this
    · rintro (h | h)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        rw [((St.gates x ok hs).same i).image_eq] at hi
        exact dp.gates i hi
      · obtain ⟨s, hs'⟩ := mem_iUnion.1 h
        exact dp.beyond s (trim_beyond St.ends St.allows₀ St.allows₁ ok hs s hs')
    · exact fun h => dp.cross (mem_image_of_mem _ h)
    · intro y h
      obtain ⟨u, -, e⟩ := h
      refine area ⟨_, ?_, e⟩
      exact inF 0 _ (by simp) (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  have deepQ : ∀ ζ : ℂ, ‖ζ‖ < R → J₀.e.turn (pt ζ) ∈ J₀.e.near δ := fun ζ h => OffAProof.turn_near J₀.e h
  have on_ray : ∀ (s : Side) (ζ : ℂ), ‖ζ‖ < R → ζ ≠ 0 →
      J₀.e.turn (pt ζ) ∈ closing J₀ .redraw (x₀.c s) x₀.D₀ x.D₀ s (z.2.1 s) →
      ζ = (‖ζ‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I) ∧ ζ.arg = θ s ∧
        ∃ P, J₀.flank .redraw s = some P ∧ J₀.e.turn (pt ζ) ∈
          dilation (Real.exp (J₀.e.sign * (x.D₀ - x₀.D₀))) ''
            endRay J₀.e (farTail J₀ .redraw (x₀.c s) x₀.D₀ s P).finish := by
    intro s ζ hζ ne h
    obtain ⟨P, hP, hy, hl⟩ := (deep St ok hs b (deepQ ζ hζ)).own s h
    obtain ⟨κ, κ0, e⟩ := ray_angle hP hl hy
    have e' := congrArg J₀.e.turn e
    rw [OffAProof.turn_turn', OffAProof.turn_turn'] at e'
    have eζ : ζ = (κ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I) := OnePoint.coe_injective e'
    have κpos : 0 < κ := by
      refine lt_of_le_of_ne κ0 fun c => ne ?_
      rw [eζ, ← c, Complex.ofReal_zero, zero_mul]
    have n : ‖ζ‖ = κ := by
      rw [eζ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg κ0]
    refine ⟨by rw [n]; exact eζ, ?_, P, hP, hy⟩
    rw [eζ, Complex.arg_real_mul _ κpos, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have := Complex.arg_cos_add_sin_mul_I (θ := θ s) ⟨by linarith [(θI s).1, Real.pi_pos], (θI s).2⟩
    rwa [← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
  have closed_w : ∀ w : ℂ, up J₀ .redraw x (pt w) ∈ J₀.e.near δ →
      up J₀ .redraw x (pt w) ∈ closings J₀ J₁ .redraw x₀ z →
      ∃ s, up J₀ .redraw x (pt w) ∈ closing J₀ .redraw (x₀.c s) x₀.D₀ x.D₀ s (z.2.1 s) := by
    intro w qn h
    obtain ⟨s, h | h⟩ := mem_iUnion.1 h
    · exact ⟨s, h⟩
    · exact ((deep St ok hs b qn).other s h).elim
  have free : ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im → (∀ s, ζ.arg ≠ θ s) →
      J₀.e.turn (pt ζ) ∉ A ∪ C ∧ ∀ y, wOf ζ ∈ pathSet J₀ J₁ .redraw x₀ W z y ∩ {w | 0 < w.im} := by
    intro ζ hζ him ha
    have ne : ζ ≠ 0 := fun c => by simp [c] at him
    have qn := deepQ ζ hζ
    have dp := deep St ok hs b qn
    have qh : J₀.e.turn (pt ζ) ∈ half := OffAProof.turn_mem_half J₀.e ⟨ζ, him, rfl⟩
    have lw := lift_w ζ ne
    have noc : J₀.e.turn (pt ζ) ∉ closings J₀ J₁ .redraw x₀ z := by
      intro h
      rw [← lw] at h
      obtain ⟨s, hs'⟩ := closed_w _ (lw.symm ▸ qn) h
      rw [lw] at hs'
      exact ha s (on_ray s ζ hζ ne hs').2.1
    refine ⟨?_, fun y => ?_⟩
    · rintro ((((((h | h) | h) | h) | h) | h) | ((((h | h) | h) | h) | h))
      · exact h qh
      · obtain ⟨s, hs'⟩ := mem_iUnion.1 h
        exact dp.beyond s hs'
      · exact dp.cross h
      · obtain ⟨s, hs'⟩ := mem_iUnion.1 h
        exact dp.arm s hs'
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact dp.gates i hi
      · exact h dp.near
      · exact h qh
      · obtain ⟨s, hs'⟩ := mem_iUnion.1 h
        exact dp.beyond s hs'
      · exact dp.cross h
      · obtain ⟨s, hs'⟩ := mem_iUnion.1 h
        exact dp.arm s hs'
      · exact noc h
    · have rm := room (wOf ζ) (lw.symm ▸ qn)
      refine ⟨⟨⟨rm.1, fun h => noc ?_⟩, rm.2 y⟩, im_of _ (lw.symm ▸ qh)⟩
      rw [← lw]
      exact h
  have mem_open : ∀ w : ℂ, up J₀ .redraw x (pt w) ∉ A ∪ C →
      w ∈ openSet J₀ J₁ .redraw x₀ W z ∧ 0 < w.im := by
    intro w h
    have hA : up J₀ .redraw x (pt w) ∉ A := fun c => h (Or.inl c)
    have hC : up J₀ .redraw x (pt w) ∉ C := fun c => h (Or.inr c)
    have qh : up J₀ .redraw x (pt w) ∈ half := by
      by_contra c
      exact hA (lowA c)
    have sh : up J₀ .redraw x (pt w) ∉ shared J₀ .redraw x b := fun c => hC (Or.inl c)
    refine ⟨⟨⟨?_, ?_, ?_, Or.inl qh⟩, fun c => hC (Or.inr c)⟩, im_of w qh⟩
    · have qn : up J₀ .redraw x (pt w) ∈ J₀.e.near (H - 5 * J₀.L) := by
        by_contra c
        exact hA (Or.inr c)
      have := (near_up J₀.e H (H - 5 * J₀.L) (pt w)).1 qn
      rwa [show H - 5 * J₀.L - H = -(5 * J₀.L) by ring] at this
    · rintro (c | c)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 c
        rw [((St.gates x ok hs).same i).image_eq] at hi
        exact hA (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hi⟩)))
      · obtain ⟨s, hs'⟩ := mem_iUnion.1 c
        exact sh (Or.inl (Or.inl (Or.inr (mem_iUnion.2
          ⟨s, trim_beyond St.ends St.allows₀ St.allows₁ ok hs s hs'⟩))))
    · exact fun c => sh (Or.inl (Or.inr (mem_image_of_mem _ c)))
  -- joins inside a sector
  have secJoin : ∀ a c : ℝ, a ∈ Icc 0 π → c ∈ Icc 0 π → (∀ s, θ s ≤ a ∨ c ≤ θ s) → ∀ y,
      ∀ ζ₁ ∈ Sec R a c, ∀ ζ₂ ∈ Sec R a c,
      JoinedIn (pathSet J₀ J₁ .redraw x₀ W z y ∩ {w | 0 < w.im}) (wOf ζ₁) (wOf ζ₂) := by
    intro a c ha hc away y ζ₁ h1 ζ₂ h2
    have j : JoinedIn (Sec R a c) ζ₁ ζ₂ :=
      ((convex_Sec R ha hc).isPathConnected ⟨ζ₁, h1⟩).joinedIn ζ₁ h1 ζ₂ h2
    have nz : Sec R a c ⊆ {ζ | ζ ≠ 0} := fun ζ h e => by
      have := h.2.1
      rw [e] at this
      simp at this
    refine (j.map_continuousOn (wcont.mono nz)).mono ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    refine (free ζ hζ.1 hζ.2.1 fun s e => ?_).2 y
    rcases away s with h | h
    · exact absurd hζ.2.2.1 (not_lt.2 (e ▸ h))
    · exact absurd hζ.2.2.2 (not_lt.2 (e ▸ h))
  -- the point between the two rays
  have θo0 := (θI t.opp).1
  have θt1 := (θI t).2
  set θq := (θ t.opp + θ t) / 2 with hθq
  have q1 : θ t.opp < θq := by rw [hθq]; linarith
  have q2 : θq < θ t := by rw [hθq]; linarith
  have θqI : θq ∈ Ioo 0 π := ⟨θo0.trans_lt q1, q2.trans_le θt1⟩
  set s₁ := R / 2 with hs₁
  have s0 : 0 < s₁ := half_pos R0
  have sR : s₁ < R := half_lt_self R0
  set ζq := (s₁ : ℂ) * Complex.exp ((θq : ℂ) * Complex.I) with hζq
  obtain ⟨qn1, qim, qarg⟩ := polar s0 θqI
  rw [← hζq] at qn1 qim qarg
  have qR : ‖ζq‖ < R := qn1.symm ▸ sR
  have ζq0 : ζq ≠ 0 := fun c => by simp [c] at qim
  have qoff : ∀ s, ζq.arg ≠ θ s := by
    intro s e
    rw [qarg] at e
    rcases sides s with rfl | rfl
    · exact q2.ne e
    · exact q1.ne' e
  set q := J₀.e.turn (pt ζq) with hq
  have qfree : q ∉ A ∪ C := (free ζq qR qim qoff).1
  have atd : AtDeep J₀ .redraw x₀ x q := by
    refine ⟨s₁, θq, s0, ?_, rfl, near_mono J₀.e (by linarith) (deepQ ζq qR)⟩
    have e : ∀ s : Side, θ s = dirOf J₀ .redraw x₀ x.D₀ s := fun _ => rfl
    rw [← e, ← e]
    have cases2 : (t = .left ∧ t.opp = .right) ∨ (t = .right ∧ t.opp = .left) := by
      cases t <;> simp [Side.opp]
    rcases cases2 with ⟨a, c⟩ | ⟨a, c⟩
    · rw [a] at q2
      rw [c] at q1
      exact ⟨min_lt_iff.2 (Or.inr q1), lt_max_iff.2 (Or.inl q2)⟩
    · rw [a] at q2
      rw [c] at q1
      exact ⟨min_lt_iff.2 (Or.inl q1), lt_max_iff.2 (Or.inr q2)⟩
  -- the join off both obstacle sets
  obtain ⟨wb, wbim, ewb⟩ := finite _ (areaH _ (inF r h₀ r1 (h₀1.trans (by norm_num))))
  set b₀ := up J₀ .redraw x (B.F ⟨r, h₀⟩) with hb₀
  have b0j : b₀ ∈ connectedComponentIn (A ∪ C)ᶜ p := sj r ⟨rε, r0⟩
  have b0off : b₀ ∉ A ∪ C := connectedComponentIn_subset _ _ b0j
  have b0pt : b₀ = pt ((k : ℂ) * wb) := by rw [hb₀, ewb, upw]
  have via : ∀ D : Set Sph, D ⊆ A ∪ C → q ∈ connectedComponentIn Dᶜ p → q ∈ connectedComponentIn Dᶜ b₀ := by
    intro D hD h
    have := connectedComponentIn_mono p (compl_subset_compl.2 hD) b0j
    rwa [connectedComponentIn_eq this] at h
  have qAC : q ∈ connectedComponentIn (A ∪ C)ᶜ b₀ := by
    have hA := via A subset_union_left (joinA b p q atp atd)
    have hC := via C subset_union_right (joinB b p q atp atd)
    rw [b0pt] at hA hC b0off ⊢
    exact jan_off Ac Cc (inter_pre St ok hs b) b0off qfree hA hC
  set wq := wOf ζq with hwq
  have lq : up J₀ .redraw x (pt wq) = q := lift_w ζq ζq0
  set V : Set ℂ := {w | up J₀ .redraw x (pt w) ∉ A ∪ C} with hV
  have Vo : IsOpen V := (Ac.union Cc).isOpen_compl.preimage (upc.comp OnePoint.continuous_coe)
  have jV : JoinedIn V wb wq := by
    set g : ℂ → Sph := fun w => up J₀ .redraw x (pt w) with hg
    have gemb : IsOpenEmbedding g :=
      OnePoint.isOpenEmbedding_coe.comp (Homeomorph.mulLeft₀ (k : ℂ) kne).isOpenEmbedding
    set P := g ⁻¹' connectedComponentIn (A ∪ C)ᶜ b₀ with hP
    have img : g '' P = connectedComponentIn (A ∪ C)ᶜ b₀ := by
      refine image_preimage_eq_of_subset fun y hy => ?_
      have yn : y ∉ A ∪ C := connectedComponentIn_subset _ _ hy
      have yh : y ∈ half := by
        by_contra c
        exact yn (Or.inl (lowA c))
      obtain ⟨v, -, rfl⟩ := finite y yh
      refine ⟨v / k, ?_⟩
      change pt ((k : ℂ) * (v / k)) = pt v
      rw [mul_div_cancel₀ _ kne]
    have Ppre : IsPreconnected P := by
      refine (gemb.isInducing.isPreconnected_image).1 ?_
      rw [img]
      exact isPreconnected_connectedComponentIn
    have gb : g wb = b₀ := by rw [hb₀, ewb]
    have bP : wb ∈ P := by
      rw [hP, mem_preimage, gb]
      exact mem_connectedComponentIn b0off
    have qP : wq ∈ P := by
      rw [hP, mem_preimage, show g wq = q from lq]
      exact qAC
    have PV : P ⊆ V := fun w hw =>
      connectedComponentIn_subset (A ∪ C)ᶜ b₀ (show g w ∈ connectedComponentIn (A ∪ C)ᶜ b₀ from hw)
    have wqU := Ppre.subset_connectedComponentIn bP PV qP
    have bU : wb ∈ connectedComponentIn V wb := mem_connectedComponentIn (PV bP)
    have pcU : IsPathConnected (connectedComponentIn V wb) :=
      ((Vo.connectedComponentIn).isConnected_iff_isPathConnected).1 ⟨⟨_, bU⟩, isPreconnected_connectedComponentIn⟩
    exact (pcU.joinedIn _ bU _ wqU).mono (connectedComponentIn_subset _ _)
  obtain ⟨γ, hγ⟩ := jV
  have Kc : IsClosed (pt '' range γ) :=
    ((isCompact_range γ.continuous).image OnePoint.continuous_coe).isClosed
  -- a height off the path
  have q0off : B.F z0 ∉ pt '' range γ := by
    rintro ⟨w, ⟨u, rfl⟩, e⟩
    refine hγ u (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
    rw [e, z0q]
    refine mem_image_of_mem _ ?_
    rw [ctr]
    exact ⟨sg, ⟨le_rfl, cut.σ_mem.2⟩, rfl⟩
  obtain ⟨d₂, d20, hd₂⟩ := Metric.mem_nhdsWithin_iff.1
    ((bB.1 z0 z0f).preimage_mem_nhdsWithin (Kc.isOpen_compl.mem_nhds q0off))
  set μ := min η (d₂ / 2) with hμ
  have μ0 : 0 < μ := lt_min η0 (half_pos d20)
  have μη : μ ≤ η := min_le_left _ _
  set y := if 0 ≤ h₀ then h₀ - μ else h₀ + μ with hy
  have yh : |y - h₀| = μ := by
    rw [hy]
    split
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos μ0]
    · rw [add_sub_cancel_left, abs_of_pos μ0]
  have yne : y ≠ h₀ := fun c => by
    rw [c, sub_self, abs_zero] at yh
    exact μ0.ne yh
  have y1 : |y| ≤ 1 := by
    have h1 := abs_le.1 h₀1
    have μ1 : μ ≤ 1 / 2 := μη.trans η1
    rw [hy, abs_le]
    split_ifs with c
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  -- the piece of the box side
  have sp : ∀ a ∈ sidePiece J₀ .redraw z y, ∃ h : ℝ, |h - h₀| ≤ μ ∧ a = B.F ⟨0, h⟩ := by
    rintro a ⟨u, hu, rfl⟩
    change ∃ h : ℝ, |h - h₀| ≤ μ ∧ B.F ⟨0, max (-4) (min 4 ((1 - u) * y + u * h₀))⟩ = B.F ⟨0, h⟩
    have near : |(1 - u) * y + u * h₀ - h₀| ≤ μ := by
      rw [show (1 - u) * y + u * h₀ - h₀ = (1 - u) * (y - h₀) by ring, abs_mul, yh,
        abs_of_nonneg (by linarith [hu.2])]
      exact mul_le_of_le_one_left μ0.le (by linarith [hu.1])
    have four := abs_le.1 (near4 _ (near.trans μη))
    refine ⟨_, near, ?_⟩
    rw [min_eq_right four.2, max_eq_right four.1]
  have sidep : SideOK J₀ J₁ .redraw x₀ z y := by
    have spoff : ∀ a ∈ sidePiece J₀ .redraw z y, up J₀ .redraw x a ∉ offCross J₀ J₁ phys x b ∧
        up J₀ .redraw x a ∈ half := by
      intro a ha
      obtain ⟨h, hh, rfl⟩ := sp a ha
      refine ⟨tube 0 h (by simpa using η0.le) (hh.trans μη), half_up _ (areaH _ ?_)⟩
      exact inF 0 h (by simp) (near4 h (hh.trans μη))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [disjoint_left]
      rintro _ ⟨⟨a, ha, rfl⟩, -⟩ c
      obtain ⟨s, hs'⟩ := mem_iUnion.1 c
      exact (spoff a ha).1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.2
        ⟨s, trim_beyond St.ends St.allows₀ St.allows₁ ok hs s hs'⟩)))))))
    · rw [disjoint_left]
      rintro _ ⟨⟨a, ha, rfl⟩, -⟩ c
      rcases closings_hull St ok hs c with c | c
      · exact (spoff a ha).1 (Or.inl (Or.inr c))
      · exact (spoff a ha).1 (Or.inr c)
    · rintro a ⟨ha, c⟩
      obtain ⟨h, hh, rfl⟩ := sp a ha
      have e := (notcross 0 h le_rfl (inF 0 h (by simp) (near4 h (hh.trans μη))) c).2
      change B.F ⟨0, h⟩ = (x.cross J₀ .redraw).start
      rw [e, q0F, cst]
    · rintro _ ⟨⟨a, ha, rfl⟩, c⟩
      exact absurd (spoff a ha).2 c
  -- the path from the point between the rays to the box side
  have offsp : ∀ w : ℂ, 0 < w.im → ∀ m h : ℝ, m < 0 → (⟨m, h⟩ : ℂ) ∈ EndBox.frame → pt w = B.F ⟨m, h⟩ →
      pt w ∉ sidePiece J₀ .redraw z y := by
    intro w _ m h m0 mf e c
    obtain ⟨h', hh, e'⟩ := sp _ c
    have := inj mf (inF 0 h' (by simp) (near4 h' (hh.trans μη))) (e.symm.trans e')
    exact m0.ne (congrArg Complex.re this)
  have onF : ∀ h : ℝ, |h - h₀| ≤ μ → up J₀ .redraw x (B.F ⟨r, h⟩) ∉ A ∪ C := fun h hh =>
    tubeAC r h le_rfl r0.le (hh.trans μη) fun c => absurd c r0.ne
  have frr : ∀ h : ℝ, |h - h₀| ≤ μ → (⟨r, h⟩ : ℂ) ∈ EndBox.frame := fun h hh =>
    inF r h r1 (near4 h (hh.trans μη))
  have yle : |y - h₀| ≤ μ := yh.le
  obtain ⟨vb, vbim, evb⟩ := finite _ (areaH _ (frr y yle))
  have h0le : |h₀ - h₀| ≤ μ := by simpa using μ0.le
  have between : ∀ h ∈ uIcc h₀ y, |h - h₀| ≤ μ := fun h hh =>
    (abs_sub_left_of_mem_uIcc hh).trans yle
  set f : ℝ → ℂ := fun h => value (B.F ⟨r, h⟩) with hf
  have ptf : ∀ h : ℝ, |h - h₀| ≤ μ → pt (f h) = B.F ⟨r, h⟩ := by
    intro h hh
    obtain ⟨v, -, e⟩ := finite _ (areaH _ (frr h hh))
    rw [hf]
    change pt (value (B.F ⟨r, h⟩)) = _
    rw [e]
    rfl
  have fcont : ContinuousOn f (uIcc h₀ y) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    have c : ContinuousOn (fun h : ℝ => B.F ⟨r, h⟩) (uIcc h₀ y) := by
      refine bB.1.comp ?_ fun h hh => frr h (between h hh)
      have : Continuous fun h : ℝ => ((r : ℝ) : ℂ) + (h : ℂ) * Complex.I := by fun_prop
      refine this.continuousOn.congr fun h _ => ?_
      apply Complex.ext <;> simp
    exact c.congr fun h hh => ptf h (between h hh)
  have fwb : f h₀ = wb := by
    change value (B.F ⟨r, h₀⟩) = wb
    rw [ewb]
    rfl
  have fvb : f y = vb := by
    change value (B.F ⟨r, y⟩) = vb
    rw [evb]
    rfl
  have up_path : JoinedIn (pathSet J₀ J₁ .redraw x₀ W z y ∩ {w | 0 < w.im}) wb vb := by
    have j : JoinedIn (uIcc h₀ y) h₀ y :=
      ((convex_uIcc h₀ y).isPathConnected ⟨h₀, left_mem_uIcc⟩).joinedIn _ left_mem_uIcc _ right_mem_uIcc
    have m := j.map_continuousOn fcont
    rw [fwb, fvb] at m
    refine m.mono ?_
    rintro _ ⟨h, hh, rfl⟩
    have hb := between h hh
    have e := ptf h hb
    have off : up J₀ .redraw x (pt (f h)) ∉ A ∪ C := e ▸ onF h hb
    obtain ⟨o, i⟩ := mem_open _ off
    exact ⟨⟨o, offsp _ i r h r0 (frr h hb) e⟩, i⟩
  have back : JoinedIn (pathSet J₀ J₁ .redraw x₀ W z y ∩ {w | 0 < w.im}) wq wb := by
    refine JoinedIn.symm ⟨γ, fun u => ?_⟩
    obtain ⟨o, i⟩ := mem_open _ (hγ u)
    refine ⟨⟨o, fun c => ?_⟩, i⟩
    obtain ⟨h, hh, e⟩ := sp _ c
    have mf := inF 0 h (by simp) (near4 h (hh.trans μη))
    refine hd₂ ⟨?_, mf⟩ ⟨γ u, ⟨u, rfl⟩, e⟩
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [z0e]
    change |(0 : ℝ) - 0| + |h - h₀| < d₂
    rw [sub_zero, abs_zero, zero_add]
    exact (hh.trans (min_le_right _ _)).trans_lt (half_lt_self d20)
  have tail : JoinedIn (pathSet J₀ J₁ .redraw x₀ W z y ∩ {w | 0 < w.im}) wq vb := back.trans up_path
  -- the start on the real line
  set θ₁ := if θ t = π then θq else (θ t + π) / 2 with hθ₁
  have θ₁I : θ₁ ∈ Ioo 0 π := by
    rw [hθ₁]
    split_ifs with c
    · exact θqI
    · have : θ t < π := lt_of_le_of_ne θt1 c
      exact ⟨by linarith [(θI t).1, Real.pi_pos], by linarith⟩
  have q3 : θq ≤ θ₁ := by
    rw [hθ₁]
    split_ifs with c
    · exact le_rfl
    · have : θ t < π := lt_of_le_of_ne θt1 c
      linarith
  have away₁ : ∀ s, θ s ≤ θ₁ ∨ π ≤ θ s := by
    intro s
    rcases sides s with e | e
    · rw [e]
      by_cases c : θ t = π
      · exact Or.inr c.ge
      · refine Or.inl ?_
        rw [hθ₁, if_neg c]
        linarith
    · rw [e]
      exact Or.inl (q1.le.trans q3)
  set xr : ℝ := (turnC J₀.e ((-(Real.exp H * s₁) : ℝ) : ℂ)).re with hxr
  have ex : (xr : ℂ) = turnC J₀.e ((-(Real.exp H * s₁) : ℝ) : ℂ) := (turnC_ofReal _ _).symm
  have exw : (xr : ℂ) = wOf ((-s₁ : ℝ) : ℂ) := by
    rw [ex, hwOf]
    change _ = turnC J₀.e (((Real.exp H : ℝ) : ℂ) * ((-s₁ : ℝ) : ℂ))
    congr 1
    push_cast
    ring
  have s0c : ((-s₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (neg_ne_zero.2 s0.ne')
  have sn : ‖((-s₁ : ℝ) : ℂ)‖ = s₁ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos s0]
  have xR : ‖((-s₁ : ℝ) : ℂ)‖ < R := sn.symm ▸ sR
  have xup : up J₀ .redraw x (pt (xr : ℂ)) = J₀.e.turn (pt ((-s₁ : ℝ) : ℂ)) := by
    rw [exw]
    exact lift_w _ s0c
  have xn : up J₀ .redraw x (pt (xr : ℂ)) ∈ J₀.e.near δ := xup.symm ▸ deepQ _ xR
  have xneg : pt (xr : ℂ) ∈ J₀.e.turn '' (realPt '' Iio 0) := by
    have neg : -(Real.exp H * s₁) < 0 := neg_neg_of_pos (mul_pos (Real.exp_pos _) s0)
    refine ⟨_, ⟨_, neg, rfl⟩, ?_⟩
    rw [ex]
    exact turn_coe _ (Complex.ofReal_ne_zero.2 neg.ne)
  -- the half disc about it
  have xball : ∃ d > 0, Metric.ball (xr : ℂ) d ∩ {w | 0 < w.im} ⊆ pathSet J₀ J₁ .redraw x₀ W z y ∧
      ∀ w ∈ Metric.ball (xr : ℂ) d, 0 < w.im → zOf w ∈ Sec R θ₁ π ∧ wOf (zOf w) = w := by
    set O : Set ℂ := {w | w ≠ 0} ∩ zOf ⁻¹' (ball 0 R ∩
      {ζ | 0 < (ζ * Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I)).im}) with hO
    have Oo : IsOpen O := by
      refine zcont.isOpen_inter_preimage isOpen_ne (isOpen_ball.inter ?_)
      exact isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.mul continuous_const))
    have xO : (xr : ℂ) ∈ O := by
      have zx : zOf (xr : ℂ) = ((-s₁ : ℝ) : ℂ) := by rw [exw, zw]
      refine ⟨?_, ?_, ?_⟩
      · rw [exw]
        exact turnC_ne _ (mul_ne_zero Hne s0c)
      · rw [mem_ball_zero_iff, zx]
        exact xR
      · change 0 < (zOf (xr : ℂ) * _).im
        rw [zx, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_mul_neg]
        exact mul_pos s0 (Real.sin_pos_of_pos_of_lt_pi θ₁I.1 θ₁I.2)
    obtain ⟨d, d0, hd⟩ := Metric.isOpen_iff.1 Oo _ xO
    have inSec : ∀ w ∈ Metric.ball (xr : ℂ) d, 0 < w.im → zOf w ∈ Sec R θ₁ π ∧ wOf (zOf w) = w := by
      intro w hw wim
      obtain ⟨-, h1, h2⟩ := hd hw
      rw [mem_ball_zero_iff] at h1
      have nz : zOf w ≠ 0 := by
        intro c
        change 0 < (zOf w * _).im at h2
        rw [c, zero_mul] at h2
        exact lt_irrefl _ h2
      have zim : 0 < (zOf w).im := by
        have e : J₀.e.turn (up J₀ .redraw x (pt w)) = pt (zOf w) := by
          conv_lhs => rw [← wz w]
          rw [lift_w _ nz, OffAProof.turn_turn']
        have h := OffAProof.turn_mem_half J₀.e (half_up _ ⟨w, wim, rfl⟩)
        rw [e] at h
        obtain ⟨v, hv, ev⟩ := h
        rwa [OnePoint.coe_injective ev] at hv
      exact ⟨⟨h1, zim, (rot_pos zim ⟨θ₁I.1.le, θ₁I.2.le⟩).1 h2, (arg_upper zim).2⟩, wz w⟩
    refine ⟨d, d0, ?_, inSec⟩
    rintro w ⟨hw, wim⟩
    obtain ⟨m, e⟩ := inSec w hw wim
    rw [← e]
    refine ((free _ m.1 m.2.1 fun s c => ?_).2 y).1
    rcases away₁ s with h | h
    · exact absurd m.2.2.1 (not_lt.2 (c ▸ h))
    · exact absurd m.2.2.2 (not_lt.2 (c ▸ h))
  obtain ⟨d, d0, dsub, dsec⟩ := xball
  set cc : ℂ := (xr : ℂ) + ((d / 2 : ℝ) : ℂ) * Complex.I with hcc
  have cim : 0 < cc.im := by
    have : cc.im = d / 2 := by simp [hcc]
    rw [this]
    exact half_pos d0
  have cball : cc ∈ Metric.ball (xr : ℂ) d := by
    rw [mem_ball, dist_eq_norm, hcc, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg (half_pos d0).le]
    exact half_lt_self d0
  obtain ⟨cm, ec⟩ := dsec cc cball cim
  have xseg : segment ℝ (xr : ℂ) cc ∩ {w | 0 < w.im} ⊆ pathSet J₀ J₁ .redraw x₀ W z y :=
    fun w hw => dsub ⟨(convex_ball _ _).segment_subset (mem_ball_self d0) cball hw.1, hw.2⟩
  have xroom := room _ xn
  refine ⟨y, abs_le.1 y1, sidep, r, ?_, r1, ?_, xr, cc, vb, xneg, evb.symm, xroom.1, xroom.2 y,
    ⟨d, d0, dsub⟩, xseg, ?_⟩
  · intro c
    rw [c, Rat.cast_zero] at r0
    exact lt_irrefl _ r0
  · intro m hm
    rw [uIcc_of_le r0.le] at hm
    have off := tubeAC m y hm.1 hm.2 (yle.trans μη) fun _ => yne
    have mf : (⟨m, y⟩ : ℂ) ∈ EndBox.frame :=
      inF m y (abs_le.2 ⟨(abs_le.1 r1).1.trans hm.1, hm.2.trans zero_le_one⟩) (near4 y (yle.trans μη))
    obtain ⟨v, -, ev⟩ := finite _ (areaH _ mf)
    refine ⟨v, (mem_open v ?_).1, ev.symm⟩
    rw [← ev]
    exact off
  have θqm : θq ∈ Icc (0 : ℝ) π := ⟨θqI.1.le, θqI.2.le⟩
  have πm : π ∈ Icc (0 : ℝ) π := ⟨Real.pi_pos.le, le_rfl⟩
  have qSec : ∀ a c : ℝ, a < θq → θq < c → ζq ∈ Sec R a c := fun a c h1 h2 =>
    ⟨qR, qim, qarg.symm ▸ h1, qarg.symm ▸ h2⟩
  have cm1 := cm.2.2.1
  by_cases tπ : θ t = π
  · refine Or.inl ?_
    have j := secJoin (θ t.opp) π (θI t.opp) πm (fun s => by
      rcases sides s with e | e <;> rw [e]
      · exact Or.inr tπ.ge
      · exact Or.inl le_rfl) y (zOf cc) ⟨cm.1, cm.2.1, (q1.trans_le q3).trans cm1, cm.2.2.2⟩ ζq
      (qSec _ _ q1 θqI.2)
    rw [ec] at j
    exact j.trans tail
  refine Or.inr ?_
  have tlt : θ t < π := lt_of_le_of_ne θt1 tπ
  have eθ₁ : θ₁ = (θ t + π) / 2 := if_neg tπ
  have t1 : θ t < θ₁ := by rw [eθ₁]; linarith
  have θtI : θ t ∈ Ioo 0 π := ⟨θqI.1.trans q2, tlt⟩
  have flankfree : ∀ s, lift J₀ .redraw z (pt (xr : ℂ)) ∉ flankSet J₀ J₁ .redraw x₀ z s := by
    intro s h
    have h' : up J₀ .redraw x (pt (xr : ℂ)) ∈ flankSet J₀ J₁ .redraw x₀ z s := h
    have dp := deep St ok hs b xn
    rcases h' with (c | c) | c
    · exact dp.beyond s (trim_beyond St.ends St.allows₀ St.allows₁ ok hs s c)
    · rw [xup] at c
      have a := (on_ray s _ xR s0c c).2.1
      rw [Complex.arg_ofReal_of_neg (neg_neg_of_pos s0)] at a
      rcases sides s with e | e <;> rw [e] at a
      · exact tπ a.symm
      · exact (θlt.trans tlt).ne a.symm
    · exact dp.other s c
  refine ⟨flankfree, ?_⟩
  -- the disc about a point of the negative ray
  set ζt := (s₁ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) with hζt
  obtain ⟨tn, tim, targ⟩ := polar s0 θtI
  rw [← hζt] at tn tim targ
  have ζt0 : ζt ≠ 0 := fun c => by simp [c] at tim
  set O : Set ℂ := {w | w ≠ 0} ∩ zOf ⁻¹' (ball 0 R ∩ {ζ | 0 < ζ.im} ∩
    {ζ | 0 < (ζ * Complex.exp (((-θq : ℝ) : ℂ) * Complex.I)).im} ∩
    {ζ | (ζ * Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I)).im < 0}) with hO
  have Oo : IsOpen O := by
    have c : ∀ a : ℝ, Continuous fun ζ : ℂ => (ζ * Complex.exp (((-a : ℝ) : ℂ) * Complex.I)).im := fun a =>
      Complex.continuous_im.comp (continuous_id.mul continuous_const)
    exact zcont.isOpen_inter_preimage isOpen_ne (((isOpen_ball.inter
      (isOpen_lt continuous_const Complex.continuous_im)).inter (isOpen_lt continuous_const (c _))).inter
      (isOpen_lt (c _) continuous_const))
  have wtO : wOf ζt ∈ O := by
    refine ⟨turnC_ne _ (mul_ne_zero Hne ζt0), ?_⟩
    rw [mem_preimage, zw]
    refine ⟨⟨⟨mem_ball_zero_iff.2 (tn.symm ▸ sR), tim⟩, ?_⟩, ?_⟩
    · exact (rot_pos tim θqm).2 (targ.symm ▸ q2)
    · exact (rot_neg tim ⟨θ₁I.1.le, θ₁I.2.le⟩).2 (targ.symm ▸ t1)
  obtain ⟨R₂, R20, hD⟩ := Metric.isOpen_iff.1 Oo _ wtO
  set D := Metric.ball (wOf ζt) R₂ with hDdef
  have inD : ∀ w ∈ D, ‖zOf w‖ < R ∧ 0 < (zOf w).im ∧ θq < (zOf w).arg ∧ (zOf w).arg < θ₁ := by
    intro w hw
    obtain ⟨-, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hD hw
    rw [mem_ball_zero_iff] at h1
    exact ⟨h1, h2, (rot_pos h2 θqm).1 h3, (rot_neg h2 ⟨θ₁I.1.le, θ₁I.2.le⟩).1 h4⟩
  have dlift : ∀ w ∈ D, up J₀ .redraw x (pt w) = J₀.e.turn (pt (zOf w)) := by
    intro w hw
    have nz : zOf w ≠ 0 := fun c => by
      have := (inD w hw).2.1
      rw [c] at this
      simp at this
    conv_lhs => rw [← wz w]
    exact lift_w _ nz
  -- the two points of the disc
  set φ : ℝ → ℂ := fun a => (s₁ : ℂ) * Complex.exp (((θ t + a : ℝ) : ℂ) * Complex.I) with hφ
  have φ0 : φ 0 = ζt := by
    rw [hζt, hφ]
    simp only [add_zero]
  have φne : ∀ a, φ a ≠ 0 := fun a =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 s0.ne') (Complex.exp_ne_zero _)
  have φcont : Continuous fun a => wOf (φ a) := by
    refine wcont.comp_continuous ?_ φne
    rw [hφ]
    fun_prop
  obtain ⟨d₃, d30, hd₃⟩ := Metric.continuousAt_iff.1 (φcont.continuousAt (x := 0)) R₂ R20
  set ν := min (d₃ / 2) (min ((θ₁ - θ t) / 2) ((θ t - θq) / 2)) with hν
  have ν0 : 0 < ν := lt_min (half_pos d30) (lt_min (half_pos (sub_pos.2 t1)) (half_pos (sub_pos.2 q2)))
  have ν1 : ν ≤ (θ₁ - θ t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ν2 : ν ≤ (θ t - θq) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have νπ : ν < π := by
    have := θ₁I.2
    have := θtI.1
    linarith
  have mem : ∀ a : ℝ, |a| = ν → wOf (φ a) ∈ D := by
    intro a ha
    have := hd₃ (x := a) (by
      rw [Real.dist_eq, sub_zero, ha]
      exact (min_le_left _ _).trans_lt (half_lt_self d30))
    rwa [φ0] at this
  have polar' : ∀ a : ℝ, |a| = ν → ‖φ a‖ = s₁ ∧ 0 < (φ a).im ∧ (φ a).arg = θ t + a := by
    intro a ha
    have := abs_le.1 ha.le
    refine polar s0 ⟨?_, ?_⟩
    · have := θqI.1
      linarith
    · have := θ₁I.2
      linarith
  have νa : |ν| = ν := abs_of_pos ν0
  have νb : |-ν| = ν := by rw [abs_neg, νa]
  set w₁ := wOf (φ ν) with hw₁
  set w₂ := wOf (φ (-ν)) with hw₂
  set u := turnC J₀.e (Complex.exp ((θ t : ℂ) * Complex.I)) with hu
  have w1off : (w₁ * conj u).im ≠ 0 := by
    intro c
    have e : w₁ = turnC J₀.e (((Real.exp H * s₁ : ℝ) : ℂ) * Complex.exp (((θ t + ν : ℝ) : ℂ) * Complex.I)) := by
      rw [hw₁, hwOf]
      change turnC J₀.e (((Real.exp H : ℝ) : ℂ) * φ ν) = _
      rw [hφ]
      congr 1
      push_cast
      ring
    rw [e, hu, turnC_line J₀.e (mul_pos (Real.exp_pos _) s0), add_sub_cancel_left] at c
    exact (Real.sin_pos_of_pos_of_lt_pi ν0 νπ).ne' c
  obtain ⟨n1, i1, a1⟩ := polar' ν νa
  obtain ⟨n2, i2, a2⟩ := polar' (-ν) νb
  have Dfree : D ⊆ roomSet J₀ .redraw W z ∩ {w | pt w ∉ sidePiece J₀ .redraw z y} ∩ {w | 0 < w.im} := by
    intro w hw
    obtain ⟨h1, h2, -, -⟩ := inD w hw
    have qn : up J₀ .redraw x (pt w) ∈ J₀.e.near δ := (dlift w hw).symm ▸ deepQ _ h1
    have rm := room w qn
    refine ⟨⟨rm.1, rm.2 y⟩, im_of w ?_⟩
    rw [dlift w hw]
    exact OffAProof.turn_mem_half J₀.e ⟨_, h2, rfl⟩
  have Dclosed : ∀ w ∈ D, lift J₀ .redraw z (pt w) ∈ closings J₀ J₁ .redraw x₀ z →
      lift J₀ .redraw z (pt w) ∈ negRays J₀ .redraw x₀ z ∧ (w * conj u).im = 0 := by
    intro w hw h
    have h' : up J₀ .redraw x (pt w) ∈ closings J₀ J₁ .redraw x₀ z := h
    change up J₀ .redraw x (pt w) ∈ negRays J₀ .redraw x₀ z ∧ _
    obtain ⟨h1, h2, h3, -⟩ := inD w hw
    have qn : up J₀ .redraw x (pt w) ∈ J₀.e.near δ := (dlift w hw).symm ▸ deepQ _ h1
    have nz : zOf w ≠ 0 := fun c => by
      rw [c] at h2
      simp at h2
    obtain ⟨s, hs'⟩ := closed_w w qn h'
    rw [dlift w hw] at hs' ⊢
    obtain ⟨eζ, earg, P, hP, hy'⟩ := on_ray s _ h1 nz hs'
    have st : s = t := by
      rcases sides s with e | e
      · exact e
      · rw [e] at earg
        exact absurd h3 (not_lt.2 (earg.le.trans q1.le))
    rw [st] at eζ hP hy'
    refine ⟨mem_iUnion₂.2 ⟨t, tneg, mem_iUnion₂.2 ⟨P, hP, hy'⟩⟩, ?_⟩
    have n0 : 0 < ‖zOf w‖ := norm_pos_iff.2 nz
    have e : w = turnC J₀.e (((Real.exp H * ‖zOf w‖ : ℝ) : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) := by
      conv_lhs => rw [← wz w, hwOf]
      change turnC J₀.e (((Real.exp H : ℝ) : ℂ) * zOf w) = _
      congr 1
      conv_lhs => rw [eζ]
      push_cast
      ring
    conv_lhs => rw [e]
    rw [hu, turnC_line J₀.e (mul_pos (Real.exp_pos _) n0), sub_self, Real.sin_zero]
  have c_s : JoinedIn (pathSet J₀ J₁ .redraw x₀ W z y ∩ {w | 0 < w.im}) cc w₁ := by
    have j := secJoin (θ t) π (θI t) πm (fun s => by
      rcases sides s with e | e <;> rw [e]
      · exact Or.inl le_rfl
      · exact Or.inl θlt.le) y (zOf cc) ⟨cm.1, cm.2.1, t1.trans cm1, cm.2.2.2⟩ (φ ν)
      ⟨n1.symm ▸ sR, i1, by rw [a1]; linarith, by rw [a1]; linarith [θ₁I.2]⟩
    rwa [ec] at j
  have t_b : JoinedIn (pathSet J₀ J₁ .redraw x₀ W z y ∩ {w | 0 < w.im}) w₂ vb := by
    have j := secJoin (θ t.opp) (θ t) (θI t.opp) (θI t) (fun s => by
      rcases sides s with e | e <;> rw [e]
      · exact Or.inr le_rfl
      · exact Or.inl le_rfl) y (φ (-ν)) ⟨n2.symm ▸ sR, i2, by rw [a2]; linarith, by rw [a2]; linarith⟩
      ζq (qSec _ _ q1 q2)
    exact j.trans tail
  exact ⟨w₁, w₂, u, D, isOpen_ball, convex_ball _ _, Dfree, Dclosed, mem _ νa, mem _ νb, w1off, c_s, t_b⟩

end Choice

end IGBlueprint.Lib.N11_4
