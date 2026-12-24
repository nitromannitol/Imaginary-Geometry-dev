import IGBlueprint.Lib.N11_4TrimRegion
import IGBlueprint.Lib.N11_4TrimFirstVisit
import IGBlueprint.Lib.N11_4CompletionArc

/-!
# Node 11.4: the near side of the alternative chord runs along the crossing to its start and never comes back

`near_cross`: the alternative chart takes each half of the line along the moved crossing up to the first visit of the start of the crossing, and after
that visit never on the crossing again.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-! ### The crossed box is off the flanks and off the closings -/

/-- `tip_off_flanks` for any point of the crossed box, at any height. -/
theorem crossbox_off_flank {J₀ : Junction} {κ : Shape} (hJ : J₀.OK) (hκ : J₀.allows κ) (hK : ((J₀.box κ).K).Nonempty)
    {t : Side} {c : Curve} {D : ℝ} (hfl : J₀.flankOK (J₀.flank κ t) t D (D + (J₀.box κ).off) c) {z0 : Sph}
    (hz0B : z0 ∈ (J₀.box κ).X.B.area) : dilation (Real.exp (J₀.e.sign * (D + (J₀.box κ).off))) z0 ∉ c.trace := by
  intro ht
  set pp := dilation (Real.exp (J₀.e.sign * (D + (J₀.box κ).off))) z0 with hback
  obtain ⟨c', hc'K⟩ := hK
  obtain ⟨-, -, hbox, -, hA, hv, -, -⟩ := box_facts hJ hκ
  have hL := hJ.pos
  have hbv : (J₀.box κ).X.B.valid := hbox ▸ hv.1
  have hz0h : z0 ∈ half := hbv.2.2 hz0B
  obtain ⟨d1, d2⟩ := depth_box J₀.e hbv hA hz0B
  have hPh : pp ∈ half := by
    obtain ⟨-, -, -, -, h⟩ := dil_half_pt hz0h (J₀.e.sign * (D + (J₀.box κ).off))
    exact h
  cases hfk : J₀.flank κ t with
  | none =>
    rw [hfk] at hfl
    have hnear : pp ∈ J₀.e.near ((D + (J₀.box κ).off) - 20 * J₀.L) := by
      refine (mem_near_iff _ _ hPh).2 ?_
      have e : J₀.e.sign * level pp = J₀.e.sign * level z0 + (D + (J₀.box κ).off) := by
        rw [hback]
        exact depth_dil _ _ hz0h
      rw [e]
      linarith
    exact N10_9Fin.ray_not_half (hfl ⟨ht, hnear⟩) hPh
  | some P =>
    rw [hfk] at hfl
    obtain ⟨hU, hS⟩ := hfl
    set f := zoomEnd J₀.e (D + P.off) c with hf
    set z1 := dilation (Real.exp (-(J₀.e.sign * (D + P.off)))) pp with hz1
    set μ : ℝ := (J₀.box κ).off - P.off with hμ
    have hz1z0 : z1 = dilation (Real.exp (J₀.e.sign * μ)) z0 := by
      rw [hz1, hback, dil_comp hz0h]
      congr 2
      rw [hμ]
      ring
    have hz1h : z1 ∈ half := by
      rw [hz1z0]
      obtain ⟨-, -, -, -, h⟩ := dil_half_pt hz0h (J₀.e.sign * μ)
      exact h
    have hz1d : J₀.e.sign * level z1 = J₀.e.sign * level z0 + μ := by
      rw [hz1z0]
      exact depth_dil _ _ hz0h
    have ha1 : (J₀.a : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
    have hb1 : (J₀.b : ℝ) ≤ 1 := by exact_mod_cast hJ.small.2.1
    have ha0 : (0 : ℝ) ≤ J₀.a := Nat.cast_nonneg _
    have hmax : ((max J₀.a J₀.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
    have ham : (J₀.a : ℝ) ≤ ((max J₀.a J₀.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have hz1f : z1 ∈ (J₀.e.outward f).trace := by
      have h1 : z1 ∈ f.trace := by
        have e : f.trace = dilation (Real.exp (-(J₀.e.sign * (D + P.off)))) '' c.trace :=
          N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
        rw [e]
        exact ⟨_, ht, rfl⟩
      unfold End.outward
      split
      · exact h1
      · rw [N14_1.trace_rev_eq]; exact h1
    -- the box of the flank
    have flankbox : ∀ A : ArcLabel, A.B.valid → ∀ (K : Set Curve),
        startIn K J₀.e (20 * J₀.L) (15 * J₀.L) (centralPart A J₀.e f) → A.uses J₀.e false f →
        -(3 * J₀.L / 2) ≤ J₀.e.sign * level z1 → J₀.e.sign * level z1 ≤ 3 * J₀.L / 2 →
        A.broad.valid →
        (∀ c ∈ K, z1 ∈ c.trace → False) →
          (∀ i, i < A.broad.n → z1 ∈ A.broad.patch i → False) → False := by
      intro A hAB K hSt hUs l1 l2 hbv hcen hpat
      rcases toV_fromV_cover hAB (J₀.e.outward f) hz1f with h | h
      · have hfol : A.broad.follows (A.B.toV (J₀.e.outward f)).rev := hUs.2.2
        obtain ⟨i, hi, hp⟩ := mem_patch hbv hfol (q := z1) (by rw [N14_1.trace_rev_eq]; exact h)
        exact hpat i hi hp
      · obtain ⟨c, hc, hcz⟩ := mem_start (g := A.B.fromV (J₀.e.outward f)) hSt h hz1h (by linarith)
        exact hcen c hc hcz
    cases κ with
    | free => cases hfk
    | redraw =>
      change (if J₀.e.wallValue (J₀.p.wall t) ≠ 0 then some (J₀.edgePiece t) else none) = some P at hfk
      split_ifs at hfk with hs
      obtain rfl := Option.some.inj hfk
      have eμ : μ = (J₀.a : ℝ) * J₀.L - ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L := rfl
      have μ1 : -J₀.L ≤ μ := by rw [eμ]; nlinarith
      have μ2 : μ ≤ 0 := by rw [eμ]; nlinarith
      have v := hJ.valid.2.1 J₀.h t hs
      have hS' := hS
      obtain ⟨ty, -, hy', -⟩ := hS'
      have mix := hJ.central.mixed J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits t hs c' hc'K
      have apart := (hJ.models.apart J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits t hs).1
      refine flankbox (J₀.A.edge J₀.h t) v.1 (J₀.edgeK J₀.h t) hS hU.2.2
        (by rw [hz1d]; linarith) (by rw [hz1d]; linarith) v.2.2.2.1
        (fun c hc hcz => ?_) (fun i hi hp => ?_)
      · have h := (mix c hc).2.2.2.2.2
        refine Set.disjoint_left.1 h hcz ?_
        rw [hz1z0, eμ]
        exact ⟨z0, hz0B, rfl⟩
      · refine Set.disjoint_left.1 apart.right
          (show dilation (Real.exp (J₀.e.sign * ((J₀.a : ℝ) * J₀.L))) z0 ∈ _ from ⟨z0, hz0B, rfl⟩)
          (subset_closure ?_)
        refine mem_iUnion₂.2 ⟨i, hi, z1, hp, ?_⟩
        rw [hz1z0, dil_comp hz0h]
        congr 2
        rw [eμ]
        ring
    | walk s =>
      change (if t = s then none else some J₀.midPiece) = some P at hfk
      split_ifs at hfk with hts
      obtain rfl := Option.some.inj hfk
      have hs : J₀.e.wallValue (J₀.p.wall s) ≠ 0 := hκ
      set ν : ℝ := (J₀.a : ℝ) * J₀.L - ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L with hν
      have eμ : μ = -ν := by
        show ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L - (J₀.a : ℝ) * J₀.L = -ν
        rw [hν]; ring
      have ν1 : -J₀.L ≤ ν := by rw [hν]; nlinarith
      have ν2 : ν ≤ 0 := by rw [hν]; nlinarith
      have hz01 : dilation (Real.exp (J₀.e.sign * ν)) z1 = z0 := by
        rw [hz1z0, dil_comp hz0h, eμ, show J₀.e.sign * ν + J₀.e.sign * -ν = 0 by ring]
        exact dil_zero hz0h
      have v := hJ.valid.1 J₀.i
      have hS' := hS
      obtain ⟨tx, -, hx', -⟩ := hS'
      have mix := hJ.central.mixed J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits s hs
      have apart := (hJ.models.apart J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits s hs).1
      refine flankbox (J₀.A.mid J₀.i) v.1 (J₀.midK J₀.i) hS hU.2.2
        (by rw [hz1d]; linarith) (by rw [hz1d]; linarith) v.2.2.2.1
        (fun c hc hcz => ?_) (fun i hi hp => ?_)
      · have h := (mix c hc c' hc'K).2.2.2.2.1
        have e : (movedTo J₀.e ν c).trace = dilation (Real.exp (J₀.e.sign * ν)) '' c.trace :=
          N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
        refine Set.disjoint_left.1 h (?_ : z0 ∈ _) ?_
        · rw [← hν, e, ← hz01]
          exact ⟨z1, hcz, rfl⟩
        · refine ⟨z0, ?_, ?_⟩
          · exact hz0B
          · rw [mul_zero]
            exact dil_zero hz0h
      · refine Set.disjoint_left.1 apart.left
          (subset_closure (show dilation (Real.exp (J₀.e.sign * ((J₀.a : ℝ) * J₀.L))) z1 ∈ _ from
            mem_iUnion₂.2 ⟨i, hi, z1, hp, rfl⟩))
          (?_ : _ ∈ boxAt J₀.e (((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L) (J₀.A.edge J₀.h s).B)
        refine ⟨z0, hz0B, ?_⟩
        rw [hz1z0, dil_comp hz0h]
        congr 2
        rw [eμ, hν]
        ring

/-- The points of the ray to the end point are deeper than the point it starts at. -/
theorem endRay_deep {e : End} {d : ℝ} {p q : Sph} (hp : p ∈ extendedLevel e d) (hq : q ∈ endRay e p) (hqh : q ∈ half) :
    d ≤ e.sign * level q := by
  obtain ⟨w, ew, hw⟩ := of_mem_level hp
  obtain ⟨r, rfl⟩ := hq
  change e.turn (dilation (r:ℝ) (e.turn p)) ∈ half at hqh
  change d ≤ e.sign * level (e.turn (dilation (r:ℝ) (e.turn p)))
  rw [ew] at hqh ⊢
  have e1 : dilation (r:ℝ) (pt w) = pt (((r:ℝ) : ℂ) * w) := rfl
  rw [e1] at hqh ⊢
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    exact (Real.exp_pos _).ne hw
  have r0 : (r:ℝ) ≠ 0 := by
    intro h0
    rw [h0, ofReal_zero, zero_mul] at hqh
    have h1 : e.turn (pt 0) ∈ half := hqh
    cases e
    · rw [turn_bottom] at h1
      obtain ⟨v, hv, h⟩ := h1
      obtain rfl : v = 0 := OnePoint.coe_injective h
      exact lt_irrefl (0:ℝ) hv
    · rw [turn_top] at h1
      have h2 : exchange (pt 0) = pole := by
        show dilation (-1) (invert (pt 0)) = pole
        rw [show invert (pt 0) = pole from if_pos rfl]
        rfl
      rw [h2] at h1
      exact pole_notMem_half h1
  have rpos : (0:ℝ) < r := lt_of_le_of_ne r.2.1 r0.symm
  refine le_of_forall_lt_imp_le_of_dense fun d' hd' => ?_
  refine ((mem_near_iff e d' hqh).1 ?_).le
  show low (-d') (e.turn (e.turn (pt (((r:ℝ) : ℂ) * w))))
  rw [turn_turn_end]
  refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
  show Real.log ‖((r:ℝ) : ℂ) * w‖ < -d'
  have h1 : ‖((r:ℝ) : ℂ) * w‖ ≤ Real.exp (-d) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos rpos, ← hw]
    exact mul_le_of_le_one_left (norm_nonneg _) r.2.2
  have h2 : 0 < ‖((r:ℝ) : ℂ) * w‖ := norm_pos_iff.2 (mul_ne_zero (ofReal_ne_zero.2 r0) hw0)
  have h3 := Real.log_le_log h2 h1
  rw [Real.log_exp] at h3
  linarith

/-- An arc from the end point to a point which is not so deep passes the level. -/
theorem meets_level_of_end {e : End} {d : ℝ} {a : Curve} (h0 : e.turn a.start = pt 0) (h1 : a.finish ∈ half)
    (h2 : e.sign * level a.finish < d) : (a.trace ∩ extendedLevel e d).Nonempty := by
  by_contra hn
  have off : ∀ u ∈ unitInterval, a.run u ∉ extendedLevel e d := fun u hu h => hn ⟨_, ⟨u, hu, rfl⟩, h⟩
  have hp : IsPreconnected ((fun u => e.turn (a.run u)) '' unitInterval) :=
    isPreconnected_Icc.image _ ((continuous_turn e).comp_continuousOn (N1_2.continuousOn_run a))
  set U : Set Sph := pt '' ball (0 : ℂ) (Real.exp (-d)) with hU
  set V : Set Sph := (pt '' closedBall (0 : ℂ) (Real.exp (-d)))ᶜ with hV
  have oU : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have oV : IsOpen V := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have dis : Disjoint U V := disjoint_left.2 fun q hq hq' => hq' (image_mono ball_subset_closedBall hq)
  have cov : (fun u => e.turn (a.run u)) '' unitInterval ⊆ U ∪ V := by
    rintro _ ⟨u, hu, rfl⟩
    by_contra h
    rw [mem_union, not_or] at h
    obtain ⟨w, hw, ew⟩ := not_not.1 h.2
    have le : ‖w‖ ≤ Real.exp (-d) := by simpa using hw
    have ge : Real.exp (-d) ≤ ‖w‖ := by
      by_contra hlt
      exact h.1 ⟨w, by simpa using not_le.1 hlt, ew⟩
    have eq : ‖w‖ = Real.exp (-d) := le_antisymm le ge
    refine off u hu ((circle_turn e d _).2 ?_)
    have lv : level (pt w) = -d := by
      show Real.log ‖w‖ = -d
      rw [eq, Real.log_exp]
    have w0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at eq
      exact (Real.exp_pos _).ne eq
    show e.turn (a.run u) ∈ atLevel (-d)
    replace ew : pt w = e.turn (a.run u) := ew
    rw [← ew]
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨-, h⟩)
      · exact pt_ne_pole w h
      · rw [lv] at h
        exact lt_irrefl _ h
    · rintro (h | ⟨-, h⟩)
      · exact w0 (OnePoint.coe_injective h)
      · rw [lv] at h
        exact lt_irrefl _ h
  have m0 : e.turn (a.run 0) ∈ U := by
    rw [show e.turn (a.run 0) = pt 0 from h0]
    exact mem_image_of_mem _ (mem_ball_self (Real.exp_pos _))
  have sub := hp.subset_left_of_subset_union oU oV dis cov ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), m0⟩
  obtain ⟨w, hw, ew⟩ := sub (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
  change pt w = e.turn a.finish at ew
  have w0 : w ≠ 0 ∨ w = 0 := (em _).symm
  have near : a.finish ∈ e.near d := by
    show low (-d) (e.turn a.finish)
    rw [← ew]
    rcases w0 with w0 | rfl
    · refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
      show Real.log ‖w‖ < -d
      have h3 := Real.log_lt_log (norm_pos_iff.2 w0) (show ‖w‖ < Real.exp (-d) by simpa using hw)
      rwa [Real.log_exp] at h3
    · exact Or.inl rfl
  exact lt_asymm h2 ((mem_near_iff e d h1).1 near)

/-- The closings of the first end stay off the crossed box. -/
theorem crossbox_off_closing {J₀ : Junction} {κ : Shape} (hJ : J₀.OK) (hκ : J₀.allows κ) (hK : ((J₀.box κ).K).Nonempty)
    {t : Side} {c₀ c : Curve} {D₀ D : ℝ} (hc₀ : halfChord c₀) (hs₀ : c₀.Simple)
    (f₀ : J₀.flankOK (J₀.flank κ t) t D₀ (D₀ + (J₀.box κ).off) c₀) {z0 : Sph} (hz0B : z0 ∈ (J₀.box κ).X.B.area) :
    dilation (Real.exp (J₀.e.sign * (D + (J₀.box κ).off))) z0 ∉ closing J₀ κ c₀ D₀ D t c := by
  unfold closing
  rcases hP : J₀.flank κ t with _ | P
  · exact id
  dsimp only
  have hL := hJ.pos
  obtain ⟨hPB, hPA, -, -, hPoff, hPoffle⟩ := flank_facts hJ hP
  obtain ⟨-, -, hbox, -, hA, hv, -, -⟩ := box_facts hJ hκ
  have hbv : (J₀.box κ).X.B.valid := hbox ▸ hv.1
  have hz0h : z0 ∈ half := hbv.2.2 hz0B
  obtain ⟨d1, d2⟩ := depth_box J₀.e hbv hA hz0B
  have hoff : (J₀.box κ).off ≤ J₀.L := by
    have ha1 : (J₀.a : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
    have hmax : ((max J₀.a J₀.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
    cases κ with
    | walk s => exact mul_le_of_le_one_left hJ.pos.le hmax
    | redraw => exact mul_le_of_le_one_left hJ.pos.le ha1
    | free => exact mul_le_of_le_one_left hJ.pos.le ha1
  rintro (⟨q, hq, e⟩ | hl)
  · set p0 := dilation (Real.exp (J₀.e.sign * (D₀ + (J₀.box κ).off))) z0 with hp0
    have eq : q = p0 := by
      refine (Lib.N14_2.dilationHomeo (Real.exp_pos (J₀.e.sign * (D - D₀)))).injective ?_
      show dilation _ q = dilation _ p0
      rw [e, hp0, dil_comp hz0h]
      congr 2
      ring
    subst eq
    have hp0h : p0 ∈ half := by
      rw [hp0]
      exact (dilation_exp_mem_half _ _).2 hz0h
    have htr : (c₀.cutTo J₀.e (cutOf J₀ κ t D₀)).rev.trace ⊆ c₀.trace := by
      rw [N14_1.trace_rev_eq]
      unfold Curve.cutTo
      have o : (J₀.e.outward c₀).trace = c₀.trace := by
        unfold End.outward
        split
        · rfl
        · exact N14_1.trace_rev_eq _
      dsimp only
      rw [N14_1.trace_rev_eq]
      refine Subset.trans (subset_union_right.trans (trace_after_through _ _).symm.subset) ?_
      rw [N14_1.trace_rev_eq, o]
    rcases hq with hq | hq
    · refine crossbox_off_flank hJ hκ hK f₀ hz0B (htr ?_)
      exact N46_1.part_trace_subset _ _ _ hq
    · set a := c₀.cutTo J₀.e (cutOf J₀ κ t D₀) with ha
      set d := D₀ + P.off + 10 * J₀.L with hd
      have hcut : cutOf J₀ κ t D₀ = P.X.gate J₀.e (D₀ + P.off) := by
        unfold cutOf
        rw [hP]
      rw [hP] at f₀
      obtain ⟨θ, y, hθ, hy, efin⟩ := used_cut hPB hc₀ hs₀ f₀.1
      have afin : a.finish = dilation (Real.exp (J₀.e.sign * (D₀ + P.off))) (P.X.B.F ⟨0, y⟩) := by
        rw [ha, hcut]
        exact (cutTo_of_last hs₀ J₀.e (isClosed_gate hPB _ _) hθ).1.trans efin
      have wA : P.X.B.F ⟨0, y⟩ ∈ P.X.B.area :=
        mem_image_of_mem _ ⟨⟨by norm_num, by norm_num⟩, hy.le.trans (by norm_num)⟩
      have wh := hPB.2.2 wA
      have afh : a.finish ∈ half := by
        rw [afin]
        exact (dilation_exp_mem_half _ _).2 wh
      have afd : J₀.e.sign * level a.finish < d := by
        rw [afin, depth_dil _ _ wh]
        obtain ⟨-, w2⟩ := depth_box J₀.e hPB hPA wA
        linarith
      have ast : J₀.e.turn a.start = pt 0 := by
        rw [ha, start_cutTo]
        exact (outward_facts hs₀ hc₀ J₀.e).2.1
      have meets : (a.rev.trace ∩ extendedLevel J₀.e d).Nonempty := by
        rw [N14_1.trace_rev_eq]
        exact meets_level_of_end ast afh afd
      have bfin : (a.rev.through (extendedLevel J₀.e d)).finish ∈ extendedLevel J₀.e d := by
        have e1 : (a.rev.through (extendedLevel J₀.e d)).finish = a.rev.run (a.rev.firstTime (extendedLevel J₀.e d)) :=
          Lib.N1_1J.part_finish _ _ _
        rw [e1]
        exact run_firstTime_closed (circle_closed _) meets
      have deep := endRay_deep bfin hq hp0h
      rw [hp0, depth_dil _ _ hz0h] at deep
      linarith
  · have hPh : dilation (Real.exp (J₀.e.sign * (D + (J₀.box κ).off))) z0 ∈
        dilation (Real.exp (J₀.e.sign * (D + P.off))) '' P.X.B.area := by
      obtain ⟨u, -, e⟩ := hl
      rw [← e]
      unfold linkPoint vPoint
      refine mem_image_of_mem _ (mem_image_of_mem _ ⟨⟨by norm_num, by norm_num⟩, ?_⟩)
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    obtain ⟨w, hw, e⟩ := hPh
    have wh := hPB.2.2 hw
    have e' : dilation (Real.exp (J₀.e.sign * P.off)) w = dilation (Real.exp (J₀.e.sign * (J₀.box κ).off)) z0 := by
      refine (Lib.N14_2.dilationHomeo (Real.exp_pos (J₀.e.sign * D))).injective ?_
      show dilation _ (dilation _ w) = dilation _ (dilation _ z0)
      rw [dil_comp wh, dil_comp hz0h, ← mul_add, ← mul_add]
      exact e
    have box : Disjoint (boxAt J₀.e (J₀.box κ).off (J₀.box κ).X.B) (boxAt J₀.e P.off P.X.B) := by
      cases κ with
      | free => cases hP
      | redraw =>
        change (if J₀.e.wallValue (J₀.p.wall t) ≠ 0 then some (J₀.edgePiece t) else none) = some P at hP
        split_ifs at hP with hs
        obtain rfl := Option.some.inj hP
        exact (hJ.models.apart J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits t hs).1.boxes
      | walk s =>
        change (if t = s then none else some J₀.midPiece) = some P at hP
        split_ifs at hP with hts
        obtain rfl := Option.some.inj hP
        have hs : J₀.e.wallValue (J₀.p.wall s) ≠ 0 := hκ
        exact (hJ.models.apart J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits s hs).1.boxes.symm
    exact disjoint_left.1 box ⟨z0, hz0B, rfl⟩ ⟨w, hw, e'⟩

/-! ### The arc up to the start of the crossing -/

theorem exists_arc {B : EndBox} (hB : B.valid) {R : Curve} (hR : R.Simple) {q0 : Sph} (h1 : R.finish ∈ B.v) (h2 : q0 ∈ B.v)
    (hj : R.trace ∩ vSeg B (vHeight B R.finish) (vHeight B q0) ⊆ {R.finish}) :
    ∃ γ : ℝ → Sph, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 1 = q0 ∧
      R.trace ∪ vSeg B (vHeight B R.finish) (vHeight B q0) ⊆ γ '' Icc 0 1 := by
  have height : ∀ p ∈ B.v, ∃ y : ℝ, |y| ≤ 4 ∧ p = B.F ⟨0, y⟩ ∧ vHeight B p = y := by
    rintro p ⟨z, ⟨hz, h0⟩, rfl⟩
    have ez : z = ⟨0, z.im⟩ := Complex.ext h0 rfl
    refine ⟨z.im, hz.2, by rw [← ez], ?_⟩
    have hA : B.F z ∈ B.area := mem_image_of_mem _ hz
    unfold vHeight
    rw [if_pos hA, hB.2.1.leftInvOn_invFunOn hz]
  obtain ⟨y1, b1, e1, v1⟩ := height _ h1
  obtain ⟨y2, b2, e2, v2⟩ := height _ h2
  rw [v1, v2] at hj ⊢
  have mem : ∀ u ∈ Icc (0:ℝ) 1, |(1 - u) * y1 + u * y2| ≤ 4 := fun u hu => by
    have a := abs_le.1 b1
    have b := abs_le.1 b2
    have u1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a.1 u1, mul_le_mul_of_nonneg_left a.2 u1,
      mul_le_mul_of_nonneg_left b.1 hu.1, mul_le_mul_of_nonneg_left b.2 hu.1]
  have vp : ∀ u ∈ Icc (0:ℝ) 1, vPoint B y1 y2 u = B.F ⟨0, (1 - u) * y1 + u * y2⟩ := fun u hu => by
    have h := abs_le.1 (mem u hu)
    unfold vPoint
    rw [min_eq_right h.2, max_eq_right h.1]
  have v0 : vPoint B y1 y2 0 = R.finish := by
    rw [vp 0 (left_mem_Icc.2 zero_le_one), e1]
    congr 2
    ring
  have vv : vPoint B y1 y2 1 = q0 := by
    rw [vp 1 (right_mem_Icc.2 zero_le_one), e2]
    congr 2
    ring
  by_cases hy : y1 = y2
  · have eq : R.finish = q0 := by rw [e1, e2, hy]
    refine ⟨R.run, N1_2.continuousOn_run R, hR, eq, union_subset Subset.rfl ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
    show R.finish = vPoint B y1 y2 u
    rw [vp u hu, e1, ← hy]
    congr 2
    ring
  have vinj : InjOn (vPoint B y1 y2) (Icc 0 1) := by
    intro a ha b hb h
    rw [vp a ha, vp b hb] at h
    have fr : ∀ u ∈ Icc (0:ℝ) 1, (⟨0, (1 - u) * y1 + u * y2⟩ : ℂ) ∈ EndBox.frame := fun u hu =>
      ⟨⟨by norm_num, by norm_num⟩, mem u hu⟩
    have h' := congrArg Complex.im (hB.2.1 (fr a ha) (fr b hb) h)
    change (1 - a) * y1 + a * y2 = (1 - b) * y1 + b * y2 at h'
    have : (a - b) * (y2 - y1) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h).symm hy
  set γ : ℝ → Sph := fun u => if u ≤ 1/2 then R.run (2 * u) else vPoint B y1 y2 (2 * u - 1) with hγ
  have left : ∀ u ≤ (1/2 : ℝ), γ u = R.run (2 * u) := fun u hu => if_pos hu
  have right : ∀ u : ℝ, ¬ u ≤ (1/2 : ℝ) → γ u = vPoint B y1 y2 (2 * u - 1) := fun u hu => if_neg hu
  have vc : Continuous fun u : ℝ => vPoint B y1 y2 (2 * u - 1) :=
    (continuous_vPoint hB).comp (by fun_prop : Continuous fun u : ℝ => ((y1, y2), 2 * u - 1))
  have γc : ContinuousOn γ (Icc 0 1) := by
    have e : Icc (0:ℝ) 1 = Icc 0 (1/2) ∪ Icc (1/2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ((N1_2.continuousOn_run R).comp (by fun_prop : Continuous fun u : ℝ => 2 * u).continuousOn
        (fun u hu => ?_)).congr fun u hu => left u hu.2
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · refine vc.continuousOn.congr fun u hu => ?_
      rcases hu.1.lt_or_eq with h | rfl
      · exact right u (not_le.2 h)
      · rw [left _ le_rfl]
        norm_num
        rw [v0]
        rfl
  have cross : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a ≤ 1/2 → ¬ b ≤ 1/2 → γ a ≠ γ b := by
    intro a ha b hb h1' h2' h
    rw [left a h1', right b h2'] at h
    have bI : 2 * b - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [not_le.1 h2'], by linarith [hb.2]⟩
    have m : R.run (2 * a) ∈ R.trace ∩ vSeg B y1 y2 :=
      ⟨⟨2 * a, ⟨by linarith [ha.1], by linarith⟩, rfl⟩, h ▸ mem_image_of_mem _ bI⟩
    have e : vPoint B y1 y2 (2 * b - 1) = vPoint B y1 y2 0 := by
      rw [v0, ← h]
      exact hj m
    have := vinj bI (left_mem_Icc.2 zero_le_one) e
    exact h2' (by linarith)
  refine ⟨γ, γc, ?_, ?_, ?_⟩
  · intro a ha b hb h
    by_cases h1' : a ≤ 1/2 <;> by_cases h2' : b ≤ 1/2
    · rw [left a h1', left b h2'] at h
      have := hR (show 2 * a ∈ unitInterval from ⟨by linarith [ha.1], by linarith⟩)
        (show 2 * b ∈ unitInterval from ⟨by linarith [hb.1], by linarith⟩) h
      linarith
    · exact absurd h (cross a ha b hb h1' h2')
    · exact absurd h.symm (cross b hb a ha h2' h1')
    · rw [right a h1', right b h2'] at h
      have := vinj (show 2 * a - 1 ∈ Icc (0:ℝ) 1 from ⟨by linarith [not_le.1 h1'], by linarith [ha.2]⟩)
        (show 2 * b - 1 ∈ Icc (0:ℝ) 1 from ⟨by linarith [not_le.1 h2'], by linarith [hb.2]⟩) h
      linarith
  · rw [right 1 (by norm_num), show (2:ℝ) * 1 - 1 = 1 by norm_num]
    exact vv
  · rintro p (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      rw [left _ (by linarith [hu.2])]
      congr 1
      ring
    · rcases hu.1.lt_or_eq with h | rfl
      · refine ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        rw [right _ (not_le.2 (by linarith))]
        congr 1
        ring
      · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [left _ le_rfl, v0]
        norm_num
        rfl

/-! ### The crossing on the alternative chord -/

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap}

/-- The closings of the far end of the trimmed chord lie in the hull of that end. -/
theorem far_closing_hull (E : MidChord.Ends J₀ J₁) (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ κ x).2.1 t) ⊆ hull J₁ κ x.D₁ := by
  have f₀ := h.base.flanks₁ t
  have f := ok.flanks₁ t
  have hBf := flankBoxes E.ok₁ κ
  cases hfk : J₁.flank κ t with
  | none =>
    unfold closing
    rw [hfk]
    exact empty_subset _
  | some P =>
    have har : ∀ Q, J₁.flank κ t = some Q → Q.X.B.area ⊆ band 0 (J₁.L / 2) ∧ 0 ≤ Q.off := by
      intro Q hQ
      obtain ⟨-, hA', -, -, h0, -⟩ := flank_facts E.ok₁ hQ
      exact ⟨hA', h0⟩
    refine closing_hull E.ok₁ hBf har (h.simple t).1 (h.simple t).2 f₀ (hs t).1 (hs t).2 f ?_
    have hf := f
    rw [hfk] at hf
    obtain ⟨hPB, -⟩ := flank_facts E.ok₁ hfk
    obtain ⟨θ, y, hθ, -, -⟩ := used_cut hPB (hs t).1 (hs t).2 hf.1
    have e : cutOf J₁ κ t x.D₁ = P.X.gate J₁.e (x.D₁ + P.off) := by
      unfold cutOf
      rw [hfk]
    have hZ : IsClosed (cutOf J₁ κ t x.D₁) := e ▸ isClosed_gate hPB _ _
    have hne : ((x.c t).trace ∩ cutOf J₁ κ t x.D₁).Nonempty := by
      have htr : (J₁.e.outward (x.c t)).trace = (x.c t).trace := by
        unfold End.outward
        split
        · rfl
        · exact N14_1.trace_rev_eq _
      refine ⟨(J₁.e.outward (x.c t)).run θ, ?_, e ▸ hθ.hit⟩
      rw [← htr]
      exact ⟨θ, Ioo_subset_Icc_self hθ.mem, rfl⟩
    have h1 := finish_cutTo J₁.e hZ hne
    change cutPoint J₁.e ((x.c t).betweenCuts fun e => if e = J₀.e then cutOf J₀ κ t x.D₀
      else cutOf J₁ κ t x.D₁) = _
    generalize hZ' : (fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁) = Z
    have eZ : Z J₁.e = cutOf J₁ κ t x.D₁ := by
      rw [← hZ']
      simp [Ne.symm E.other]
    rw [← eZ] at h1 ⊢
    exact cutPoint_betweenCuts J₁.e (x.c t) Z h1.2

/-- `near_cross`, with the fact that the start of the crossing is visited once by each half of the line. -/
theorem near_cross_once (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (arc : CompletionArc J₀ J₁ κ R x) (s : Side) :
    let z := trim J₀ J₁ κ x
    let p := fun r : ℝ => midF J₁ κ Φ z (realPt (s.sign * r))
    ∃ rc : ℝ, 0 < rc ∧ p rc = dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) z.2.2.start ∧
      (∀ r, 0 ≤ r → p r = dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) z.2.2.start → r = rc) ∧
      (∀ r, 0 ≤ r → r < rc → p r ∈ movedCross J₀ κ z ∧ p r ∈ nearWin J₀ κ z ∧ p r ∉ farWin J₁ z ∧
        p r ∉ ⋃ t, (z.2.1 t).trace) ∧
      (∀ r, rc < r → p r ∉ movedCross J₀ κ z) := by
  intro z p
  set D := dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) with hD
  set c := x.cross J₀ κ with hc
  set B := (J₀.box κ).F.box with hB
  obtain ⟨-, -, hbox, -, hA, hv, -, -⟩ := box_facts E.ok₀ hκ₀
  have hBv : B.valid := hv.1
  have hBX : (J₀.box κ).X.B.valid := hbox ▸ hv.1
  have hL := E.ok₀.pos
  have hcr := cross_crosses E.ok₀ hκ₀ ok
  have carea : c.trace ⊆ (J₀.box κ).X.B.area := by
    refine hcr.2.2.2.trans ?_
    rw [← hbox]
    exact image_mono fun w hw => hw.1.1
  have chalf : c.trace ⊆ half := carea.trans hBX.2.2
  have Dc : Continuous D := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have Di : Function.Injective D := (Lib.N14_2.dilationHomeo (Real.exp_pos _)).injective
  have Dh : ∀ w, D w ∈ half ↔ w ∈ half := fun w => dilation_exp_mem_half _ _
  have hK : ((J₀.box κ).K).Nonempty := by
    obtain ⟨c', hc', -⟩ := hroom.1
    exact ⟨c', hc'⟩
  set T : Set Sph := D '' c.trace with hT
  set F : Set Sph := ⋃ t, (z.2.1 t).trace with hF
  set Γ : Set Sph := (R z).trace ∪ vSeg B (vHeight B (R z).finish) (vHeight B c.start) with hΓ
  set C : Set Sph := closings J₀ J₁ κ x₀ z with hC
  set A : Set Sph := halfᶜ ∪ F ∪ D '' Γ ∪ C with hAdef
  set q : Sph := D c.start with hq
  have cs : c.start ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have cf : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have done := h.done x ok hs
  have mT : movedCross J₀ κ z = T := rfl
  -- the flanks and the closings stay off the crossing
  have depth : ∀ w ∈ c.trace, J₀.e.sign * level (D w) = J₀.e.sign * level w + x.height₀ J₀ κ :=
    fun w hw => depth_dil _ _ (chalf hw)
  have offF : ∀ w ∈ c.trace, D w ∉ F := by
    intro w hw hf
    obtain ⟨t, ht⟩ := mem_iUnion.1 hf
    exact crossbox_off_flank E.ok₀ hκ₀ hK (ok.flanks₀ t) (carea hw) (trim_flank_subset t ht)
  have w1 : ∀ w ∈ c.trace, J₁.e.sign * level (D w) = -(J₀.e.sign * level w + x.height₀ J₀ κ) := by
    intro w hw
    have hsign : J₁.e.sign = -J₀.e.sign := by
      have ho := E.other
      cases h0 : J₀.e <;> cases h1 : J₁.e <;> rw [h0, h1] at ho <;>
        first
          | exact absurd rfl ho
          | simp [End.sign]
    rw [hsign, neg_mul, depth w hw]
  have far : ∀ w ∈ c.trace, J₁.e.sign * level (D w) < x.D₁ - 12 * J₁.L := by
    intro w hw
    obtain ⟨d1, -⟩ := depth_box J₀.e hBX hA (carea hw)
    have hoff : (J₁.box κ).off ≤ J₁.L := by
      have ha1 : (J₁.a : ℝ) ≤ 1 := by exact_mod_cast E.ok₁.small.1
      have hmax : ((max J₁.a J₁.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le E.ok₁.small.1 E.ok₁.small.2.1
      cases κ with
      | walk s => exact mul_le_of_le_one_left E.ok₁.pos.le hmax
      | redraw => exact mul_le_of_le_one_left E.ok₁.pos.le ha1
      | free => exact mul_le_of_le_one_left E.ok₁.pos.le ha1
    have hapart := ok.apart
    have hh1 : x.height₁ J₁ κ = x.D₁ + (J₁.box κ).off := rfl
    have es := E.scale
    rw [es] at hapart d1
    rw [w1 w hw]
    have := E.ok₁.pos
    linarith
  have offC : ∀ w ∈ c.trace, D w ∉ C := by
    intro w hw hcl
    obtain ⟨t, ht⟩ := mem_iUnion.1 hcl
    rcases ht with ht | ht
    · exact crossbox_off_closing E.ok₀ hκ₀ hK (h.simple t).1 (h.simple t).2 (h.base.flanks₀ t) (carea hw) ht
    · have sub : closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t (z.2.1 t) ⊆ hull J₁ κ x.D₁ := far_closing_hull E h ok hs t
      refine notMem_hull E.ok₁ ((Dh w).2 (chalf hw)) ?_ (sub ht)
      have := far w hw
      have := E.ok₁.pos
      linarith
  -- the chart
  have hn := h.normal x ok hs
  have hU := trimU_subset J₀ J₁ κ x₀ (R z) z
  set f : SphereMap := midF J₁ κ Φ z with hf
  have hE : Extended f half (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z) :=
    extended_dilation (Real.exp_pos _) hU hn.1 (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1)
  have base := trimRegion_base E hκ₀ hroom h ok hs 0
  have haU : (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ z).region = dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z :=
    hE.1.2.2.1.image_eq
  have eTA : T ∪ A = regionCut J₀ J₁ κ x₀ R x := by
    have em : D '' midBase B (R z) c = D '' Γ ∪ T := image_union _ _ _
    show T ∪ (halfᶜ ∪ F ∪ D '' Γ ∪ C) = halfᶜ ∪ F ∪ D '' midBase B (R z) c ∪ C
    rw [em]
    ac_rfl
  have hfc : Extended f half (connectedComponentIn (half \ (T ∪ A)) (basePt J₀ J₁ κ phys x)) := by
    rw [eTA, ← base.1, haU]
    exact hE
  have Tc : IsClosed T := ((isCompact_trace c).image Dc).isClosed
  have Fc : IsClosed F := by
    have : Finite Side := Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
    exact isClosed_iUnion_of_finite fun t => (isCompact_trace _).isClosed
  have Γc : IsCompact Γ := by
    refine (isCompact_trace _).union ?_
    exact isCompact_Icc.image_of_continuousOn ((continuous_vPoint hBv).comp
      (by fun_prop : Continuous fun u : ℝ => ((vHeight B (R z).finish, vHeight B c.start), u))).continuousOn
  have Cc : IsClosed C := (isCompact_closings (flankBoxes E.ok₀ κ) (flankBoxes E.ok₁ κ) x₀ z).isClosed
  have hc' : IsClosed (halfᶜ : Set Sph) := N17_2Far.isOpen_half.isClosed_compl
  have Ac : IsClosed A := ((hc'.union Fc).union (Γc.image Dc).isClosed).union Cc
  have Th : T ⊆ half := by
    rintro _ ⟨w, hw, rfl⟩
    exact (Dh w).2 (chalf hw)
  have TA : T ∩ A ⊆ {q} := by
    rintro y ⟨⟨w, hw, rfl⟩, ((hh | hFw) | hΓw) | hCw⟩
    · exact absurd ((Dh w).2 (chalf hw)) hh
    · exact absurd hFw (offF w hw)
    · obtain ⟨w', hw', e⟩ := hΓw
      rw [Di e] at hw'
      have := done.cross ⟨hw', hw⟩
      show D w = D c.start
      rw [mem_singleton_iff.1 this]
    · exact absurd hCw (offC w hw)
  have Tq : IsPreconnected (T \ {q}) := by
    have e : T \ {q} = (fun t => D (c.run t)) '' Ioc 0 1 := by
      ext y
      constructor
      · rintro ⟨⟨w, ⟨t, ht, rfl⟩, rfl⟩, hne⟩
        refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 => hne ?_, ht.2⟩, rfl⟩
        rw [← h0]
        rfl
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨_, ⟨t, Ioc_subset_Icc_self ht, rfl⟩, rfl⟩, fun h0 => ?_⟩
        have := hcr.1 (Ioc_subset_Icc_self ht) (show (0:ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩) (Di h0)
        exact ht.1.ne' this
    rw [e]
    exact isPreconnected_Ioc.image _ (Dc.comp_continuousOn ((N1_2.continuousOn_run c).mono Ioc_subset_Icc_self))
  have h0 : f (pt 0) = D c.finish := by
    have hlaunch : f (pt 0) = x.d.launch :=
      (farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := 0) (Φ := Φ)
        (x₀ := x₀) (R := R z) ok hn).1
    obtain ⟨-, -, hback, -⟩ := tip_facts E.ok₀ hκ₀ ok
    rw [hlaunch, ok.tip]
    exact hback
  have h0T : f (pt 0) ∈ T := h0 ▸ mem_image_of_mem _ cf
  have h0A : f (pt 0) ∉ A := by
    intro ha
    have e : D c.finish = D c.start := h0 ▸ TA ⟨h0T, ha⟩
    have e' := Di e
    obtain ⟨a, ⟨ha1, ha2⟩, ea⟩ := hcr.2.1
    obtain ⟨b, ⟨hb1, hb2⟩, eb⟩ := hcr.2.2.1
    have ab : b = a := hBv.2.1 hb1 ha1 (by rw [eb, ea, e'])
    rw [ab, ha2] at hb2
    norm_num at hb2
  have hinf : f pole ∉ T := by
    intro ht
    have h1 : f pole ∈ half := Th ht
    have h2 : Φ z pole = J₁.e.turn (pt 0) := hn.2.2.2
    change dilation (Real.exp (-midS J₁ κ z)) (Φ z pole) ∈ half at h1
    rw [h2, dilation_exp_mem_half] at h1
    cases e : J₁.e
    · rw [e, turn_bottom] at h1
      obtain ⟨v, hv', h'⟩ := h1
      obtain rfl : v = 0 := OnePoint.coe_injective h'
      exact lt_irrefl (0:ℝ) hv'
    · rw [e, turn_top] at h1
      have h3 : exchange (pt 0) = pole := by
        show dilation (-1) (invert (pt 0)) = pole
        rw [show invert (pt 0) = pole from if_pos rfl]
        rfl
      rw [h3] at h1
      exact pole_notMem_half h1
  -- the arc and the neighbourhood of the start
  have jR : (R z).finish ∈ B.v := done.fit.joinR
  have jx : c.start ∈ B.v := done.fit.joinx
  obtain ⟨γ, γc, γi, γ1, γs⟩ := exists_arc hBv arc.simple jR jx arc.joint
  have qh : q ∈ half := (Dh _).2 (chalf cs)
  set U : Set Sph := (halfᶜ ∪ F ∪ C)ᶜ with hUd
  have Uo : IsOpen U := ((hc'.union Fc).union Cc).isOpen_compl
  have qU : q ∈ U := by
    rintro ((h' | h') | h')
    · exact h' qh
    · exact offF _ cs h'
    · exact offC _ cs h'
  have UA : U ∩ A ⊆ (fun u => D (γ u)) '' Icc 0 1 := by
    rintro y ⟨hy, (h' | h') | h'⟩
    · rcases h' with h' | h'
      · exact absurd (Or.inl (Or.inl h')) hy
      · exact absurd (Or.inl (Or.inr h')) hy
    · obtain ⟨w, hw, rfl⟩ := h'
      obtain ⟨u, hu, e⟩ := γs hw
      exact ⟨u, hu, congrArg D e⟩
    · exact absurd (Or.inr h') hy
  have side : s.sign = 1 ∨ s.sign = -1 := by
    cases s
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨rc, rc0, hrc, before, after⟩ := first_visit (b := basePt J₀ J₁ κ phys x) Tc Ac Th TA
    (subset_union_left.trans (subset_union_left.trans subset_union_left)) hfc Tq h0T h0A hinf
    (Dc.comp_continuousOn γc) (fun a ha b hb e => γi ha hb (Di e)) (congrArg D γ1) Uo qU UA s.sign side
  have pcont : Continuous (fun r : ℝ => f (realPt (s.sign * r))) :=
    hfc.2.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
      fun r => N2_9.pt_mem_closure_half (by simp)
  have qA : q ∈ A := by
    have lim : Tendsto (fun r : ℝ => f (realPt (s.sign * r))) (𝓝[>] rc) (𝓝 q) := by
      rw [← hrc]; exact (pcont.tendsto rc).mono_left nhdsWithin_le_nhds
    exact Ac.mem_of_tendsto lim (eventually_nhdsWithin_of_forall fun r rr => (after r rr).1)
  have once : ∀ r, 0 ≤ r → p r = q → r = rc := by
    intro r r0 e
    rcases lt_trichotomy r rc with rr | rr | rr
    · have eq : f (realPt (s.sign * r)) = q := e
      exact absurd (show f (realPt (s.sign * r)) ∈ A by rw [eq]; exact qA) (before r r0 rr).2
    · exact rr
    · have eq : f (realPt (s.sign * r)) = q := e
      exact absurd (show f (realPt (s.sign * r)) ∈ T by rw [eq]; exact mem_image_of_mem D cs) (after r rr).2
  refine ⟨rc, rc0, hrc, once, fun r r0 rr => ?_, fun r rr => (after r rr).2⟩
  obtain ⟨hpT, -⟩ := before r r0 rr
  obtain ⟨w, hw, e⟩ := hpT
  have pe : p r = D w := e.symm
  have ph : D w ∈ half := (Dh w).2 (chalf hw)
  refine ⟨pe ▸ mem_image_of_mem _ hw, ?_, ?_, pe ▸ offF w hw⟩
  · rw [pe]
    refine (mem_near_iff _ _ ph).2 ?_
    obtain ⟨d1, -⟩ := depth_box J₀.e hBX hA (carea hw)
    rw [depth w hw]
    show x.D₀ + (J₀.box κ).off - 20 * J₀.L < _
    have e0 : x.height₀ J₀ κ = x.D₀ + (J₀.box κ).off := rfl
    linarith
  · rw [pe]
    intro hfar
    have h1 := (mem_near_iff _ _ ph).1 hfar
    exact lt_asymm h1 (far w hw)

/-- **Each half of the line of the alternative chord runs along the moved crossing up to its start, and never comes back to it.** -/
theorem near_cross (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (arc : CompletionArc J₀ J₁ κ R x) (s : Side) :
    let z := trim J₀ J₁ κ x
    let p := fun r : ℝ => midF J₁ κ Φ z (realPt (s.sign * r))
    ∃ rc : ℝ, 0 < rc ∧ p rc = dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) z.2.2.start ∧
      (∀ r, 0 ≤ r → r < rc → p r ∈ movedCross J₀ κ z ∧ p r ∈ nearWin J₀ κ z ∧ p r ∉ farWin J₁ z ∧
        p r ∉ ⋃ t, (z.2.1 t).trace) ∧
      (∀ r, rc < r → p r ∉ movedCross J₀ κ z) := by
  intro z p
  obtain ⟨rc, rc0, hq, -, before, after⟩ := near_cross_once E hκ₀ hroom h ok hs arc s
  exact ⟨rc, rc0, hq, before, after⟩

end IGBlueprint.Lib.N11_4
