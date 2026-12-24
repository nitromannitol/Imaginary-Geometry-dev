import IGBlueprint.Lib.N11_4TrimOffRay
import IGBlueprint.Lib.N11_4TrimRoomFirst

/-! # Node 11.4: the field `flankOffRay` from the named inputs

`OffRay.flankOffRay` needs one point, deep at the first end, in the region of the base point of the trimmed record.
The argument of `atFirst_of` produces such points from the same inputs; `OffRay.deep_point` below is that argument
(written by the lane of `N11_4TrimRoomFirst`), stopped before the passage to the limit. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
open IGBlueprint.Lib.N11_4BorelChart

namespace Choice

namespace OffRay

private theorem turn_turn_apply (e : End) (p : Sph) : e.turn (e.turn p) = p := by
  cases e
  · rfl
  · exact N3_2.exchange_exchange p

private theorem continuous_turn_end (e : End) : Continuous e.turn := by
  cases e
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

private theorem dil_comp (a b : ℝ) (z : Sph) :
    dilation (a * b) z = dilation a (dilation b z) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show (((((a * b : ℝ) : ℂ) * w : ℂ)) : Sph) = ((((a : ℂ) * ((b : ℂ) * w) : ℂ)) : Sph)
    rw [Complex.ofReal_mul, mul_assoc]

private theorem dil_turn_zero (r : ℝ) (e : End) : dilation r (e.turn (pt 0)) = e.turn (pt 0) := by
  have h0 : dilation r (pt 0) = pt 0 := by
    show ((((r : ℂ) * 0 : ℂ)) : Sph) = ((0 : ℂ) : Sph)
    rw [mul_zero]
  cases e
  · exact h0
  · have h1 : End.turn .top (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      rw [show invert (pt 0) = pole from if_pos rfl]
      rfl
    rw [h1]
    rfl

/-- On one side the turned physical ray is the negative half line. -/
private theorem exists_negative_side (e : End) :
    ∃ t : Side, e.turn '' t.physicalRay = realPt '' Iio 0 := by
  have hl : Side.left.ray = Iio (0 : ℝ) := by
    ext x
    show 0 < (-1 : ℝ) * x ↔ x < 0
    rw [neg_one_mul, neg_pos]
  have hr : Side.right.ray = Ioi (0 : ℝ) := by
    ext x
    show 0 < (1 : ℝ) * x ↔ 0 < x
    rw [one_mul]
  cases e
  · refine ⟨.left, ?_⟩
    show id '' (realPt '' Side.left.ray) = _
    rw [image_id, hl]
  · refine ⟨.right, ?_⟩
    have key : ∀ x : ℝ, x ≠ 0 → End.turn .top (realPt x) = realPt (-x⁻¹) := by
      intro x hx
      have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
      show dilation (-1) (invert (pt (x : ℂ))) = pt (((-x⁻¹ : ℝ)) : ℂ)
      rw [show invert (pt (x : ℂ)) = pt ((x : ℂ)⁻¹) from if_neg hx']
      show ((((((-1 : ℝ)) : ℂ) * (x : ℂ)⁻¹ : ℂ)) : Sph) = _
      congr 1
      push_cast
      ring
    show End.turn .top '' (realPt '' Side.right.ray) = _
    rw [hr, image_image]
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      show End.turn .top (realPt x) ∈ realPt '' Iio 0
      rw [key x (ne_of_gt hx)]
      exact ⟨-x⁻¹, (neg_lt_zero.2 (inv_pos.2 hx) : -x⁻¹ < 0), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy0 : y < 0 := hy
      refine ⟨-y⁻¹, neg_pos.2 (inv_lt_zero.2 hy0), ?_⟩
      show End.turn .top (realPt (-y⁻¹)) = realPt y
      rw [key _ (neg_ne_zero.2 (inv_ne_zero hy0.ne))]
      rw [inv_neg, neg_neg, inv_inv]

/-- The two closing rays at the first end differ. -/
private theorem dirOf_ne {J₀ : Junction} {κ : Shape} {x₀ : MidChord} {D : ℝ}
    (o : ∀ (D : ℝ) (t : Side), J₀.e.turn '' t.physicalRay = realPt '' Iio 0 →
      dirOf J₀ κ x₀ D t.opp < dirOf J₀ κ x₀ D t) :
    dirOf J₀ κ x₀ D .left ≠ dirOf J₀ κ x₀ D .right := by
  obtain ⟨t, ht⟩ := exists_negative_side J₀.e
  have h := o D t ht
  cases t
  · exact ne_of_gt h
  · exact ne_of_lt h

private theorem toV_finish (B : EndBox) (hB : B.valid) (z : Curve) :
    (B.toV z).run 1 = (B.crossing z).start := by
  obtain ⟨T, s, c, -, -⟩ := N11_3Fin.exists_cut hB z
  have hz := N11_3Fin.run_cont z
  have hs : s ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  rw [c.cross, (N11_3Fin.seg_ends hz hs c.T_mem).1, c.toV]
  exact (N11_3Fin.seg_ends hz N11_3Fin.I0 hs).2

theorem deep_point (o : SideOrder .redraw) (w : TailsOffWall .redraw)
    (f : OffB .redraw) (ph : PastHalf .redraw) :
    Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        (∀ t, Disjoint (seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t)
          (seenBox J₀ J₁ (trim J₀ J₁ .redraw x))) →
        (seenBox J₀ J₁ (trim J₀ J₁ .redraw x) ∩ bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)).Nonempty →
        ∃ q, AtDeep J₀ .redraw x₀ x q ∧
          dilation (Real.exp (midS J₁ .redraw (trim J₀ J₁ .redraw x))) q ∈ bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x) := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs boxOff meets
  set κ : Shape := .redraw with hκ
  obtain ⟨b⟩ := bridgeExists .redraw J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs
  have hθ := dirOf_ne (D := x.D₀) (o J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ)
  have hoff := f J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs
    (ph J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok)
    (midMet .redraw J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ)
    (w J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ) b
  set z := trim J₀ J₁ κ x with hz
  set s := midS J₁ κ z with hsdef
  set g : Sph → Sph := dilation (Real.exp s) with hg
  set B := (J₀.box κ).F.box with hBd
  have hB : B.valid := (box_valid st.ends.ok₀ st.allows₀).1
  have h₀ : FlankBoxes J₀ κ := flankBoxes st.ends.ok₀ κ
  have h₁ : FlankBoxes J₁ κ := flankBoxes st.ends.ok₁ κ
  have gpos : 0 < Real.exp s := Real.exp_pos _
  have gcont : Continuous g := N17_2Rev.continuous_dilation gpos
  have ginj : Function.Injective g := (N14_2.dilationHomeo gpos).injective
  have ghalf : ∀ q, g q ∈ half ↔ q ∈ half := fun q => dilation_exp_mem_half s q
  -- the obstacle in the coordinates of the chord
  set F : Set Sph := ⋃ t, flankSet J₀ J₁ κ x₀ z t with hF
  set O : Set Sph := (halfᶜ ∪ F)ᶜ with hO
  have Fclosed : IsClosed F := by
    have : Finite Side := inferInstance
    exact isClosed_iUnion_of_finite fun t =>
      (((isCompact_trace _).union (isCompact_closing h₀ _ _ _ _ _)).union
        (isCompact_closing h₁ _ _ _ _ _)).isClosed
  have Oopen : IsOpen O :=
    ((N17_2Far.isOpen_half : IsOpen (half : Set Sph)).isClosed_compl.union Fclosed).isOpen_compl
  set V : Set Sph := (halfᶜ ∪ ⋃ t, seenFlank J₀ J₁ x₀ z t)ᶜ with hV
  have gO : MapsTo g O V := by
    intro q hq
    rintro (h | h)
    · exact hq (Or.inl fun hh => h ((ghalf q).2 hh))
    · obtain ⟨t, p, hp, e⟩ := mem_iUnion.1 h
      exact hq (Or.inr (mem_iUnion.2 ⟨t, ginj e ▸ hp⟩))
  have ebare : bare J₀ J₁ x₀ z = connectedComponentIn V (pt (midBasePoint J₁ κ)) := rfl
  -- the box in the coordinates of the chord
  set u : Sph → Sph := up J₀ κ x with hu
  have ucont : Continuous u := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have uhalf : ∀ q, u q ∈ half ↔ q ∈ half := fun q => dilation_exp_mem_half _ q
  have eT : midT J₀ J₁ κ z = J₀.e.sign * x.height₀ J₀ κ + s := rfl
  have egu : ∀ q, dilation (Real.exp (midT J₀ J₁ κ z)) q = g (u q) := by
    intro q
    rw [eT, add_comm, Real.exp_add, dil_comp]
    rfl
  have ebox : seenBox J₀ J₁ z = g '' (u '' B.area) := by
    rw [image_image]
    exact image_congr fun q _ => egu q
  have hBhalf : B.area ⊆ half := hB.2.2
  have frameConv : Convex ℝ EndBox.frame := by
    have e : EndBox.frame = Complex.reLm ⁻¹' Icc (-4) 5 ∩ Complex.imLm ⁻¹' Icc (-4) 4 := by
      ext w
      simp only [EndBox.frame, mem_setOf_eq, abs_le, mem_inter_iff, mem_preimage, mem_Icc,
        Complex.reLm_coe, Complex.imLm_coe]
    rw [e]
    exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
  have Aconn : IsPreconnected (u '' B.area) :=
    (frameConv.isPreconnected.image _ hB.1).image _ ucont.continuousOn
  have AO : u '' B.area ⊆ O := by
    rintro q hq
    have hqh : q ∈ half := by
      obtain ⟨p, hp, rfl⟩ := hq
      exact (uhalf p).2 (hBhalf hp)
    rintro (h | h)
    · exact h hqh
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      refine Set.disjoint_left.1 (boxOff t) (show g q ∈ _ from mem_image_of_mem g ht) ?_
      rw [ebox]
      exact mem_image_of_mem g hq
  -- a point of the box in the region of the base point
  obtain ⟨y, hybox, hybare⟩ := meets
  rw [ebox] at hybox
  obtain ⟨w, hwA, rfl⟩ := hybox
  rw [ebare] at hybare
  -- the start of the crossing
  set c₀ : Sph := (x.cross J₀ κ).start with hc₀
  have hcv : c₀ ∈ B.v := by
    have v := (box_data st.ends.ok₀ st.allows₀).1.valid
    exact (v.2.2.2.2.2.2.2.1 _ ok.front.2.2.1).2.1
  have hcA : c₀ ∈ B.area := by
    obtain ⟨a, ha, e⟩ := hcv
    exact ⟨a, ha.1, e⟩
  have hcO : u c₀ ∈ connectedComponentIn O w :=
    Aconn.subset_connectedComponentIn hwA AO (mem_image_of_mem u hcA)
  -- it is not deep
  have hL : 0 < J₀.L := st.ends.ok₀.pos
  have hoffL : (J₀.box κ).off ≤ J₀.L := by
    refine (off_box_le st.ends.ok₀ κ).trans ?_
    have h1 : ((max J₀.a J₀.b : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast max_le st.ends.ok₀.small.1 st.ends.ok₀.small.2.1
    calc ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L ≤ 1 * J₀.L := mul_le_mul_of_nonneg_right h1 hL.le
      _ = J₀.L := one_mul _
  have hoff0 : 0 ≤ (J₀.box κ).off := by
    show (0 : ℝ) ≤ (J₀.a : ℝ) * J₀.L
    exact mul_nonneg (Nat.cast_nonneg _) hL.le
  have hband : c₀ ∈ band 0 (J₀.L / 2) := by
    have v := st.ends.ok₀.valid.1 J₀.i
    have lb := st.ends.ok₀.models.midBox J₀.i
    have e : B = J₀.midPiece.X.B := lb.box
    exact v.2.1 (e ▸ hcA)
  have hc0 : c₀ ≠ pt 0 := fun h => by
    have := hBhalf hcA
    rw [h] at this
    exact N15_6P.realPt_not_half 0 this
  have hcp : c₀ ≠ pole := fun h => by
    have := hBhalf hcA
    rw [h] at this
    exact N15_3Acc.pole_mem_compl_half this
  have hlev : |level c₀| ≤ J₀.L / 2 := by
    have a : ¬ 0 + J₀.L / 2 < level c₀ := fun h => hband.1 (Or.inr ⟨hc0, h⟩)
    have b : ¬ level c₀ < 0 - J₀.L / 2 := fun h => hband.2 (Or.inr ⟨hcp, h⟩)
    rw [abs_le]
    constructor <;> linarith [not_lt.1 a, not_lt.1 b]
  obtain ⟨a₀, ha₀⟩ : ∃ a : ℂ, c₀ = pt a := by
    induction hcc : c₀ using OnePoint.rec with
    | infty => exact absurd hcc hcp
    | coe a => exact ⟨a, rfl⟩
  have ha0 : a₀ ≠ 0 := fun h => hc0 (by rw [ha₀, h])
  have hcdeep : u c₀ ∉ closure (J₀.e.near (x.D₀ + 7 * J₀.L)) := by
    have huc : u c₀ = pt ((Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀) := by
      rw [ha₀]
      rfl
    have hlu : level (u c₀) = J₀.e.sign * x.height₀ J₀ κ + level c₀ := by
      rw [huc, ha₀]
      show Real.log ‖(Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀‖ = _ + Real.log ‖a₀‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 ha0), Real.log_exp]
    have hu0 : u c₀ ≠ pt 0 := fun h => by
      have := (uhalf c₀).2 (hBhalf hcA)
      rw [h] at this
      exact N15_6P.realPt_not_half 0 this
    have hup : u c₀ ≠ pole := by
      rw [huc]
      exact OnePoint.coe_ne_infty _
    have hhigh : high (-(x.D₀ + 7 * J₀.L)) (J₀.e.turn (u c₀)) := by
      have hh : x.height₀ J₀ κ = x.D₀ + (J₀.box κ).off := rfl
      have hlv := abs_le.1 hlev
      cases he : J₀.e with
      | bottom =>
        refine Or.inr ⟨hu0, ?_⟩
        show -(x.D₀ + 7 * J₀.L) < level (u c₀)
        rw [hlu, he, hh]
        simp only [End.sign]
        linarith [hlv.1, hlv.2]
      | top =>
        have hz0 : (Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀ ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') ha0
        have hex : End.turn .top (u c₀) =
            pt (-((Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀)⁻¹) := by
          show exchange (u c₀) = _
          rw [huc]
          exact N6_3.exchange_pt hz0
        have hlex : level (pt (-((Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀)⁻¹))
            = -level (u c₀) := by
          rw [huc]
          show Real.log ‖-((Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀)⁻¹‖
              = -Real.log ‖(Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀‖
          rw [norm_neg, norm_inv, Real.log_inv]
        have hne : (pt (-((Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀)⁻¹) : Sph) ≠ pt 0 :=
          fun h => neg_ne_zero.2 (inv_ne_zero hz0) (OnePoint.coe_injective h)
        rw [hex]
        refine Or.inr ⟨hne, ?_⟩
        rw [hlex, hlu, he, hh]
        simp only [End.sign]
        linarith [hlv.1, hlv.2]
    intro hcl
    have hW : IsOpen (J₀.e.turn ⁻¹' {p | high (-(x.D₀ + 7 * J₀.L)) p}) :=
      (N14_1.isOpen_high _).preimage (continuous_turn_end _)
    obtain ⟨p, hp1, hp2⟩ := mem_closure_iff.1 hcl _ hW hhigh
    have h1 : high (-(x.D₀ + 7 * J₀.L)) (J₀.e.turn p) := hp1
    have h2 : low (-(x.D₀ + 7 * J₀.L)) (J₀.e.turn p) := hp2
    rcases h1 with h1 | ⟨h10, h1⟩ <;> rcases h2 with h2 | ⟨h2p, h2⟩
    · rw [h1] at h2
      exact OnePoint.infty_ne_coe 0 h2
    · exact h2p h1
    · exact h10 h2
    · exact lt_irrefl _ (h1.trans h2)
  -- the point of the past
  set run : ℝ → Sph := fun v => u ((B.toV (x.past J₀ κ)).run v) with hrun
  have runc : Continuous run := ucont.comp (N17_2Window.continuous_run _)
  have run1 : run 1 = u c₀ := by
    show u ((B.toV (x.past J₀ κ)).run 1) = u c₀
    rw [toV_finish B hB]
    rfl
  set N : Set Sph := connectedComponentIn O w ∩ half ∩ (closure (J₀.e.near (x.D₀ + 7 * J₀.L)))ᶜ
    with hN
  have Nopen : IsOpen N :=
    (Oopen.connectedComponentIn.inter (N17_2Far.isOpen_half : IsOpen (half : Set Sph))).inter
      isClosed_closure.isOpen_compl
  have h1N : (1 : ℝ) ∈ run ⁻¹' N := by
    show run 1 ∈ N
    rw [run1]
    exact ⟨⟨hcO, (uhalf c₀).2 (hBhalf hcA)⟩, hcdeep⟩
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (Nopen.preimage runc) 1 h1N
  set v₀ : ℝ := max 0 (1 - ε / 2) with hv₀
  have hv0 : v₀ ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩
  have near1 : ∀ v ∈ Icc v₀ 1, run v ∈ N := by
    intro v hv
    refine hε ?_
    have h1 : 1 - ε / 2 ≤ v := (le_max_right _ _).trans hv.1
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.2]
  set p := run v₀ with hp
  have hpN := near1 v₀ ⟨le_rfl, hv0.2.le⟩
  have atPast : AtPast J₀ κ x p :=
    ⟨v₀, hv0, rfl, hpN.1.2, fun v hv => ⟨(near1 v hv).1.2, (near1 v hv).2⟩⟩
  have epw : connectedComponentIn O p = connectedComponentIn O w :=
    (connectedComponentIn_eq hpN.1.1).symm
  -- what misses the obstacles of the closings misses the obstacle
  have sub : (setB J₀ J₁ κ x₀ x b)ᶜ ⊆ O := by
    refine compl_subset_compl.2 ?_
    rintro q (h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    obtain ⟨t, ht⟩ := mem_iUnion.1 h
    rcases ht with (ht | ht) | ht
    · -- the trimmed flank lies beyond the first cut
      refine Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, ?_⟩))))
      exact trim_flank_beyond st.ends ok.apart hs ok.flanks₀ ok.flanks₁ t ht
    · exact Or.inr (mem_iUnion.2 ⟨t, Or.inl ht⟩)
    · exact Or.inr (mem_iUnion.2 ⟨t, Or.inr ht⟩)
  -- the deep points
  set θ : ℝ := (dirOf J₀ κ x₀ x.D₀ .left + dirOf J₀ κ x₀ x.D₀ .right) / 2 with hθdef
  have θmem : θ ∈ Ioo (min (dirOf J₀ κ x₀ x.D₀ .left) (dirOf J₀ κ x₀ x.D₀ .right))
      (max (dirOf J₀ κ x₀ x.D₀ .left) (dirOf J₀ κ x₀ x.D₀ .right)) := by
    rcases lt_or_gt_of_ne hθ with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      constructor <;> · rw [hθdef]; linarith
    · rw [min_eq_right h.le, max_eq_left h.le]
      constructor <;> · rw [hθdef]; linarith
  set ray : ℝ → Sph := fun r => J₀.e.turn (pt ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    with hray
  have rayc : Continuous ray :=
    (continuous_turn_end _).comp (OnePoint.continuous_coe.comp
      (Complex.continuous_ofReal.mul continuous_const))
  have ray0 : ray 0 = J₀.e.turn (pt 0) := by
    show J₀.e.turn (pt (((0 : ℝ) : ℂ) * _)) = _
    rw [Complex.ofReal_zero, zero_mul]
  have deep : ∀ r ∈ Ioo (0 : ℝ) (Real.exp (-(x.D₀ + 12 * J₀.L))), AtDeep J₀ κ x₀ x (ray r) ∧ g (ray r) ∈ bare J₀ J₁ x₀ z := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have atDeep : AtDeep J₀ κ x₀ x (ray r) := by
      refine ⟨r, θ, hr0, θmem, rfl, ?_⟩
      show low (-(x.D₀ + 12 * J₀.L)) (J₀.e.turn (ray r))
      have e1 : J₀.e.turn (ray r) = pt ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        turn_turn_apply _ _
      rw [e1]
      refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
      show Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.log_lt_iff_lt_exp hr0]
      exact hr.2
    refine ⟨atDeep, ?_⟩
    have h1 : ray r ∈ connectedComponentIn O w := by
      rw [← epw]
      have h2 := hoff p (ray r) atPast atDeep
      have hpB : p ∈ (setB J₀ J₁ κ x₀ x b)ᶜ := by
        by_contra hc
        rw [connectedComponentIn_eq_empty hc] at h2
        exact h2
      exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hpB) ((connectedComponentIn_subset _ _).trans sub)) h2
    have h3 : g '' connectedComponentIn O w ⊆ connectedComponentIn V (g w) :=
      (isPreconnected_connectedComponentIn.image _ gcont.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem g (mem_connectedComponentIn (AO hwA)))
        (image_subset_iff.2 ((connectedComponentIn_subset _ _).trans gO))
    have h4 : connectedComponentIn V (pt (midBasePoint J₁ κ)) = connectedComponentIn V (g w) :=
      connectedComponentIn_eq hybare
    rw [ebare, h4]
    exact h3 (mem_image_of_mem g h1)
  have epos := Real.exp_pos (-(x.D₀ + 12 * J₀.L))
  have mid : Real.exp (-(x.D₀ + 12 * J₀.L)) / 2 ∈ Ioo (0 : ℝ) (Real.exp (-(x.D₀ + 12 * J₀.L))) :=
    ⟨by linarith, by linarith⟩
  exact ⟨_, deep _ mid⟩

end OffRay

/-- **The field `Room.flankOffRay` on the trimmed record**, from the four named inputs which `atFirst_of` uses and,
at the record, from the two other fields which it uses. -/
theorem flankOffRay_of (o : SideOrder .redraw) (w : TailsOffWall .redraw) (f : OffB .redraw)
    (ph : PastHalf .redraw) :
    Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        (∀ t, Disjoint (seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t)
          (seenBox J₀ J₁ (trim J₀ J₁ .redraw x))) →
        (seenBox J₀ J₁ (trim J₀ J₁ .redraw x) ∩ bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)).Nonempty →
        ∀ t : Side, J₀.e.turn '' t.physicalRay = realPt '' Iio 0 → ∀ P ∈ J₀.flank .redraw t,
          (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half →
          closure (bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)) ∩
              dilation (Real.exp (midT J₀ J₁ .redraw (trim J₀ J₁ .redraw x))) ''
                (J₀.e.near (-(5 * J₀.L)) ∩ J₀.e.turn '' (realPt '' Iio 0)) ⊆
            ⋃ t', seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t' := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs boxOff meets
  exact OffRay.flankOffRay o J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs
    (OffRay.deep_point o w f ph J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs boxOff meets)

/-- The same clause is the field of `Room`: a record with the other twelve fields gets it. -/
example (J₀ J₁ : Junction) (x₀ : MidChord) (z : MidRec) (R : Room J₀ J₁ x₀ z)
    (h : ∀ t : Side, J₀.e.turn '' t.physicalRay = realPt '' Iio 0 → ∀ P ∈ J₀.flank .redraw t,
      (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half →
      closure (bare J₀ J₁ x₀ z) ∩ dilation (Real.exp (midT J₀ J₁ .redraw z)) ''
        (J₀.e.near (-(5 * J₀.L)) ∩ J₀.e.turn '' (realPt '' Iio 0)) ⊆ ⋃ t', seenFlank J₀ J₁ x₀ z t') :
    Room J₀ J₁ x₀ z := { R with flankOffRay := h }

end Choice

end IGBlueprint.Lib.N11_4
