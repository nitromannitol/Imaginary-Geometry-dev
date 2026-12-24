import IGBlueprint.Lib.N11_4TrimRegion
import IGBlueprint.Lib.N11_4TrimCommonChart
import IGBlueprint.Lib.N11_4Access

/-! # Node 11.4: where the alternative chord lands on the closure of the cap part

A boundary point of the alternative chord whose image lies on the closure of `capPart`, off the gates,
off the cap and off the moved crossing, sends a half disc around it into `capPart`.  The alternative
region touches such a point from one side only: the set cut out, without that point, is still connected,
so the point has a single preimage. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

theorem near_anti (e : End) {d d' : ℝ} (h : d ≤ d') : e.near d' ⊆ e.near d :=
  fun _ hz => low_mono (neg_le_neg h) hz

theorem image_dil_near (e : End) (d m : ℝ) :
    dilation (Real.exp (e.sign * m)) '' e.near d ⊆ e.near (d + m) := by
  rintro _ ⟨z, hz, rfl⟩
  change low (-d) (e.turn z) at hz
  show low (-(d + m)) (e.turn (dilation (Real.exp (e.sign * m)) z))
  rw [turn_dil]
  generalize e.turn z = u at hz ⊢
  rcases hz with h | ⟨h1, h2⟩
  · left
    rw [h, dil_pt, mul_zero]
  · induction u using OnePoint.rec with
    | infty => exact absurd rfl h1
    | coe w =>
      by_cases hw : w = 0
      · left
        show dilation _ (pt w) = pt 0
        rw [hw, dil_pt, mul_zero]
      · right
        refine ⟨pt_ne_pole _, ?_⟩
        show Real.log ‖(Real.exp (-m) : ℂ) * w‖ < -(d + m)
        change Real.log ‖w‖ < -d at h2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 hw), Real.log_exp]
        linarith

/-- The hull lies within the cap. -/
theorem hull_subset_closure_near {J : Junction} (hJ : J.OK) (κ : Shape) (D : ℝ) :
    hull J κ D ⊆ closure (J.e.near (D - 9 / 2 * J.L)) := by
  have hL := hJ.pos
  refine union_subset (closure_mono (near_anti _ (by linarith))) (iUnion_subset fun t => ?_)
  unfold behind
  cases hfl : J.flank κ t with
  | none =>
    have : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
    exact inter_subset_right.trans (closure_mono (near_anti _ (by linarith)))
  | some P =>
    obtain ⟨hB, hA, hbv, ⟨n, hT⟩, h0, -⟩ := flank_facts hJ hfl
    have base : P.X.B.F '' {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1} ∪
        closure (⋃ r ∈ {r | Way P.X J.e r}, r.trace) ⊆ closure (J.e.near (-(9 / 2 * J.L))) := by
      refine union_subset ?_ (closure_minimal ?_ isClosed_closure)
      · rintro q ⟨z, hz, rfl⟩
        have hqa : P.X.B.F z ∈ P.X.B.area := ⟨z, hz.1, rfl⟩
        refine subset_closure ((mem_near_iff _ _ (hB.2.2 hqa)).2 ?_)
        have := (depth_box J.e hB hA hqa).1
        linarith
      · refine iUnion₂_subset fun r hr s hs => subset_closure ?_
        obtain ⟨i, hi, hsi⟩ := mem_patch hbv hr.2.2.2.1 hs
        have h4 := hT.banks i hi ⟨hsi, hr.1 hs⟩
        have h5 : s ∈ J.e.near (-(4 * J.L)) := h4
        exact near_anti _ (by linarith) h5
    refine (image_mono base).trans ?_
    refine (image_closure_subset_closure_image
      (N17_2Rev.continuous_dilation (Real.exp_pos _))).trans (closure_mono ?_)
    exact (image_dil_near J.e _ (D + P.off)).trans (near_anti _ (by linarith))

private theorem dil_comp (a b : ℝ) (w : Sph) : dilation a (dilation b w) = dilation (a * b) w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show ((((a : ℂ) * ((b : ℂ) * z) : ℂ)) : Sph) = ((((a * b : ℝ) : ℂ) * z : ℂ) : Sph)
    rw [Complex.ofReal_mul, mul_assoc]

/-- The closing alone is connected. -/
theorem closing_preconnected {J : Junction} {κ : Shape} (h : FlankBoxes J κ) {c₀ : Curve}
    {D₀ D : ℝ} {t : Side} {c : Curve} (hg : OnGates J κ c₀ D₀ D t c) :
    IsPreconnected (closing J κ c₀ D₀ D t c) := by
  unfold closing
  cases e : J.flank κ t with
  | none => exact isPreconnected_empty
  | some P =>
    have hB := h t P e
    obtain ⟨h0, h1⟩ := hg P e
    set a := c₀.cutTo J.e (cutOf J κ t D₀) with ha
    set m := dilation (Real.exp (J.e.sign * (D - D₀))) with hm
    have hfin : m a.finish ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' P.X.B.v := by
      obtain ⟨w, hw, ew⟩ := h0
      refine ⟨w, hw, ?_⟩
      rw [← ew, hm, dil_comp, ← Real.exp_add]
      congr 2
      ring_nf
    have hlink : Clump (link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c)) := by
      have : link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c) =
          range fun u : unitInterval =>
            linkPoint P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c) u := image_eq_range _ _
      rw [this]
      exact clump_range ((continuous_linkPoint hB _ _ _ _).comp continuous_subtype_val)
    have hmc : Continuous m := N17_2Rev.continuous_dilation (Real.exp_pos _)
    set b := a.rev.through (extendedLevel J.e (D₀ + P.off + 10 * J.L)) with hb
    have hbs : b.start = a.finish := by
      rw [hb, N27_4.start_through_eq]
      exact Lib.N1_1J.part_start _ 1 0
    have hT : tailSet J κ c₀ D₀ t P = b.trace ∪ endRay J.e b.finish := rfl
    have htr : Clump (m '' b.trace) := by
      rw [trace_eq_range, ← range_comp]
      exact clump_range (hmc.comp (continuous_run_unit b))
    have hray : Clump (m '' endRay J.e b.finish) := by
      unfold endRay
      rw [← range_comp]
      exact clump_range (hmc.comp (continuous_endRay _ _))
    have hfinray : b.finish ∈ endRay J.e b.finish :=
      ⟨1, by
        show J.e.turn (dilation (1 : ℝ) (J.e.turn b.finish)) = b.finish
        rw [dil_one, turn_turn_end]⟩
    have hbf : b.finish ∈ b.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hpre : Clump (m '' tailSet J κ c₀ D₀ t P) := by
      rw [hT, image_union]
      exact htr.union hray ⟨m b.finish, mem_image_of_mem _ hbf, mem_image_of_mem _ hfinray⟩
    have haf : a.finish ∈ tailSet J κ c₀ D₀ t P :=
      Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, hbs⟩
    have hjoin : (m '' tailSet J κ c₀ D₀ t P ∩
        link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c)).Nonempty :=
      ⟨m a.finish, mem_image_of_mem _ haf,
        ⟨0, ⟨le_rfl, zero_le_one⟩, linkPoint_zero hB _ _ _ hfin⟩⟩
    exact (hpre.union hlink hjoin).connected.isPreconnected

theorem closing_meets_wall {J : Junction} {κ : Shape} {c₀ : Curve} {D₀ D : ℝ} {t : Side} {c : Curve}
    {P : Piece} (e : J.flank κ t = some P) : (closing J κ c₀ D₀ D t c \ half).Nonempty := by
  obtain ⟨q, hq, hqh⟩ := endRay_meets_compl J.e (farTail J κ c₀ D₀ t P).finish
  refine ⟨dilation (Real.exp (J.e.sign * (D - D₀))) q, ?_, fun h => hqh ((dilation_exp_mem_half _ q).1 h)⟩
  unfold closing
  rw [e]
  exact Or.inl (mem_image_of_mem _ (Or.inr hq))

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
  {x₀ : MidChord} {R : MidRec → Curve} {Φ : MidRec → SphereMap} {x : MidChord}

theorem betweenCuts_trace (c : Curve) (g : PairOfCuts) :
    (c.betweenCuts g).trace = c.run '' uIcc (c.firstTime {(c.cutTo .bottom (g .bottom)).finish})
      (c.firstTime {(c.cutTo .top (g .top)).finish}) := by
  have e : c.betweenCuts g = N11_3Fin.seg c.run (c.firstTime {(c.cutTo .bottom (g .bottom)).finish})
      (c.firstTime {(c.cutTo .top (g .top)).finish}) := rfl
  rw [e, N11_3Fin.seg_trace (N11_3Fin.run_cont c) (N4_1.firstTime_mem _ _) (N4_1.firstTime_mem _ _)]

theorem cut_mem_betweenCuts (c : Curve) (g : PairOfCuts) (e : End)
    (h : (c.cutTo e (g e)).finish ∈ c.trace) : (c.cutTo e (g e)).finish ∈ (c.betweenCuts g).trace := by
  rw [betweenCuts_trace]
  refine ⟨c.firstTime {(c.cutTo e (g e)).finish}, ?_,
    run_firstTime_closed isClosed_singleton ⟨_, h, rfl⟩⟩
  cases e
  · exact left_mem_uIcc
  · exact right_mem_uIcc

theorem box_off_le {J : Junction} (hJ : J.OK) (κ : Shape) : (J.box κ).off ≤ J.L := by
  have hL := hJ.pos
  have ha : (J.a : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
  have hm : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  cases κ with
  | walk s => exact mul_le_of_le_one_left hL.le hm
  | free => exact mul_le_of_le_one_left hL.le ha
  | redraw => exact mul_le_of_le_one_left hL.le ha

/-- Where the cut of a flank ends: on the wall, or on the closing at that end. -/
theorem end_fact {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {c₀ c d : Curve} {D₀ D H : ℝ}
    (hc : halfChord c) (f : J.flankOK (J.flank κ t) t D H c) (hh : H ≤ D + J.L)
    (hg : OnGates J κ c₀ D₀ D t d) {g : PairOfCuts} (hge : g J.e = cutOf J κ t D)
    (hd : d = c.betweenCuts g) :
    (c.cutTo J.e (g J.e)).finish ∈ c.trace ∧
      ((c.cutTo J.e (g J.e)).finish ∉ half ∨
        (c.cutTo J.e (g J.e)).finish ∈ closing J κ c₀ D₀ D t d) := by
  have hL := hJ.pos
  have h1 := finish_cutTo J.e (Z := g J.e) (c := c) (hge ▸ isClosed_cutOf (flankBoxes hJ κ) t D)
    (hge ▸ meets_cutOf hc f)
  refine ⟨h1.2, ?_⟩
  cases e : J.flank κ t with
  | none =>
    refine Or.inl fun hh' => ?_
    have hl : (c.cutTo J.e (g J.e)).finish ∈ extendedLevel J.e (J.deep D) := by
      have := h1.1
      rw [hge] at this ⊢
      unfold cutOf at this ⊢
      rwa [e] at this ⊢
    rw [e] at f
    have hsub : closure t.physicalRay ⊆ halfᶜ := by
      refine closure_minimal ?_ N17_2Far.isOpen_half.isClosed_compl
      rintro _ ⟨y, -, rfl⟩ ⟨w, hw, e'⟩
      obtain rfl := OnePoint.coe_injective e'
      exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hw)
    refine hsub (f ⟨h1.2, (mem_near_iff _ _ hh').2 ?_⟩) hh'
    have hlv : level (c.cutTo J.e (g J.e)).finish = J.e.sign * J.deep D := by
      obtain ⟨u, hu, eu⟩ := hh'
      have hn0 : (c.cutTo J.e (g J.e)).finish ≠ pt 0 := fun k => by
        have : u = 0 := OnePoint.coe_injective (eu.trans k)
        rw [this] at hu
        exact lt_irrefl (0 : ℝ) hu
      have hnp : (c.cutTo J.e (g J.e)).finish ≠ pole := fun k => pt_ne_pole u (eu.trans k)
      exact le_antisymm (not_lt.1 fun k => hl.1 (Or.inr ⟨hn0, k⟩)) (not_lt.1 fun k => hl.2 (Or.inr ⟨hnp, k⟩))
    have s2 : J.e.sign * J.e.sign = 1 := by
      cases J.e <;> simp [End.sign]
    have : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
    rw [hlv, ← mul_assoc, s2, one_mul]
    linarith
  | some P =>
    refine Or.inr ?_
    have hcp : cutPoint J.e d = (c.cutTo J.e (g J.e)).finish := by
      rw [hd]
      exact cutPoint_betweenCuts J.e c g h1.2
    unfold closing
    rw [e]
    refine Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [← hcp]
    exact linkPoint_one (flankBoxes hJ κ t P e) _ _ _ (hg P e).2

set_option maxHeartbeats 1000000 in
/-- The chart of the alternative chord, and what may be added to the cap part. -/
theorem cap_facts (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (hne : (capPart J₀ J₁ κ phys x).Nonempty) :
    Extended (midF J₁ κ Φ (trim J₀ J₁ κ x)) half (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).region ∧
      (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).region = connectedComponentIn (half \ regionCut J₀ J₁ κ x₀ R x) (basePt J₀ J₁ κ phys x) ∧
      basePt J₀ J₁ κ phys x ∈ (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).region ∧
      capPart J₀ J₁ κ phys x ⊆ firstPart J₀ J₁ κ phys x ∧
      firstPart J₀ J₁ κ phys x ⊆ (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).region ∧
      ∀ M : Set Sph, IsPreconnected M → M ⊆ (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).region →
        (∀ q ∈ M, q ∉ (⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) ∪ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))) →
        (M ∩ capPart J₀ J₁ κ phys x).Nonempty → M ⊆ capPart J₀ J₁ κ phys x := by
  set z := trim J₀ J₁ κ x with hz
  set b : Sph := basePt J₀ J₁ κ phys x with hb
  set cap : Set Sph := closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) with hcap
  set T₀ : Set Sph := ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse with hT₀
  set G : Set Sph := regionCut J₀ J₁ κ x₀ R x with hG
  set a := farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ z with ha
  have haf : a.f = midF J₁ κ Φ z := rfl
  have g := h.gates x ok hs
  have hd := h.done x ok hs
  have hn := h.normal x ok hs
  have hF₀ := flankBoxes E.ok₀ κ
  have hF₁ := flankBoxes E.ok₁ κ
  have : Finite Side :=
    Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  obtain ⟨haG, hbase, hsame, -⟩ := trimRegion_base E hκ₀ hroom h ok hs 0
  rw [← hz, ← ha, ← hG, ← hb] at haG
  rw [← hz, ← ha, ← hb] at hbase hsame
  have hU := trimU_subset J₀ J₁ κ x₀ (R z) z
  have hE₀ : Extended a.f half (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z) :=
    extended_dilation (Real.exp_pos _) hU hn.1 (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1)
  have hE : Extended a.f half a.region := by
    have e : a.region = dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z :=
      hE₀.1.2.2.1.image_eq
    rw [e]
    exact hE₀
  have hregh : a.region ⊆ half := by
    rw [haG]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  -- the cap part and what may be added to it
  have hhull : hull J₁ κ x.D₁ ⊆ cap := hull_subset_closure_near E.ok₁ κ _
  have hcpdef : capPart J₀ J₁ κ phys x = connectedComponentIn (x.d.region \ (T₀ ∪ cap)) b := rfl
  have hbcp : b ∈ x.d.region \ (T₀ ∪ cap) := by
    have := hne
    rw [hcpdef] at this
    exact connectedComponentIn_nonempty_iff.1 this
  have hbC : b ∈ capPart J₀ J₁ κ phys x := by
    rw [hcpdef]
    exact mem_connectedComponentIn hbcp
  have hCsub : capPart J₀ J₁ κ phys x ⊆ x.d.region \ (T₀ ∪ cap) := connectedComponentIn_subset _ _
  have hCpre : IsPreconnected (capPart J₀ J₁ κ phys x) := isPreconnected_connectedComponentIn
  have offFirst : ∀ q : Sph, q ∉ T₀ ∪ cap → q ∉ firstCut J₀ J₁ κ phys x := by
    rintro q hq (k | k)
    · exact hq (Or.inl k)
    · exact hq (Or.inr (hhull k))
  have hCfirst : capPart J₀ J₁ κ phys x ⊆ firstPart J₀ J₁ κ phys x :=
    hCpre.subset_connectedComponentIn hbC fun q hq => ⟨(hCsub hq).1, offFirst q (hCsub hq).2⟩
  have hfirstreg : firstPart J₀ J₁ κ phys x ⊆ a.region := by
    rw [← hsame]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have grow : ∀ M : Set Sph, IsPreconnected M → M ⊆ a.region → (∀ q ∈ M, q ∉ T₀ ∪ cap) →
      (M ∩ capPart J₀ J₁ κ phys x).Nonempty → M ⊆ capPart J₀ J₁ κ phys x := by
    intro M hM hMr hMo hMC
    have pre : IsPreconnected (capPart J₀ J₁ κ phys x ∪ M) := by
      obtain ⟨q, hqM, hqC⟩ := hMC
      exact IsPreconnected.union q hqC hqM hCpre hM
    have s1 : capPart J₀ J₁ κ phys x ∪ M ⊆ firstPart J₀ J₁ κ phys x := by
      rw [← hsame]
      refine pre.subset_connectedComponentIn (Or.inl hbC) (union_subset (fun q hq => ?_) fun q hq => ?_)
      · exact ⟨hfirstreg (hCfirst hq), offFirst q (hCsub hq).2⟩
      · exact ⟨hMr hq, offFirst q (hMo q hq)⟩
    have s2 : capPart J₀ J₁ κ phys x ∪ M ⊆ capPart J₀ J₁ κ phys x := by
      conv_rhs => rw [hcpdef]
      refine pre.subset_connectedComponentIn (Or.inl hbC) fun q hq => ?_
      refine ⟨(connectedComponentIn_subset _ _ (s1 hq)).1, ?_⟩
      rcases hq with hq | hq
      · exact (hCsub hq).2
      · exact hMo q hq
    exact subset_union_right.trans s2
  exact ⟨hE, haG, hbase, hCfirst, hfirstreg, grow⟩

set_option maxHeartbeats 1000000 in
/-- **One preimage.**  A boundary value of the alternative chord on the closure of the cap part, off the cap
and off the moved crossing, is taken only once: the region does not touch it from two sides. -/
theorem single_preimage_of_cap (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (y : ℝ)
    (hm : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt y) ∉ movedCross J₀ κ (trim J₀ J₁ κ x))
    (hc : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt y) ∈ closure (capPart J₀ J₁ κ phys x))
    (hK : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt y) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))) :
    ∀ v ∈ closure half, midF J₁ κ Φ (trim J₀ J₁ κ x) v = midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt y) → v = realPt y := by
  obtain ⟨hE₁, haG, hbase, hCfirst, hfirstreg, -⟩ := cap_facts E hκ₀ hroom h ok hs
    (closure_nonempty_iff.1 ⟨_, hc⟩)
  set z := trim J₀ J₁ κ x with hz
  set p : Sph := midF J₁ κ Φ z (realPt y) with hp
  set b : Sph := basePt J₀ J₁ κ phys x with hb
  set cap : Set Sph := closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) with hcap
  set T₀ : Set Sph := ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse with hT₀
  set G : Set Sph := regionCut J₀ J₁ κ x₀ R x with hG
  set a := farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ z with ha
  have haf : a.f = midF J₁ κ Φ z := rfl
  have hE : Extended a.f half a.region := hE₁
  have g := h.gates x ok hs
  have hF₀ := flankBoxes E.ok₀ κ
  have hF₁ := flankBoxes E.ok₁ κ
  have : Finite Side :=
    Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  have hregh : a.region ⊆ half := by
    rw [haG]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hhull : hull J₁ κ x.D₁ ⊆ cap := hull_subset_closure_near E.ok₁ κ _
  have hyc : realPt y ∈ closure half := N2_9.pt_mem_closure_half (by simp)
  -- the point is on the set cut out
  have hpfirst : p ∈ closure (firstPart J₀ J₁ κ phys x) := closure_mono hCfirst hc
  have hpreg : p ∈ closure a.region := by
    have := (hE.2.image_closure) (mem_image_of_mem a.f hyc)
    rwa [hE.1.2.2.1.image_eq] at this
  have hpa : p ∉ a.region := by
    by_cases hpp : p = pole
    · intro k
      obtain ⟨w, -, e⟩ := hregh k
      exact pt_ne_pole w (e.trans hpp)
    · refine N14_2Fin.boundary_notMem (fun k => ?_) hE hpp
      obtain ⟨w, -, e⟩ := hregh k
      exact pt_ne_pole w e
  have hGeq : G = halfᶜ ∪ (⋃ t, (z.2.1 t).trace) ∪
      dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' midBase (J₀.box κ).F.box (R z) (x.cross J₀ κ) ∪
      closings J₀ J₁ κ x₀ z := rfl
  have hd := h.done x ok hs
  have hbox : (J₀.box κ).F.box.valid := (box_data E.ok₀ hκ₀).1.valid.1
  have hfit := hd.fit
  have hmidH := hangs_midBase hbox hfit.first hfit.joinR hfit.joinx
  have hGc : IsClosed G := by
    rw [hGeq]
    refine ((N15_3Acc.isClosed_compl_half.union ?_).union ?_).union
      (isCompact_closings hF₀ hF₁ x₀ z).isClosed
    · exact isClosed_iUnion_of_finite fun t => (isCompact_trace _).isClosed
    · exact (hmidH.compact.image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed
  have hpG : p ∈ G := by
    by_contra hpG
    have hph : p ∈ half := by
      by_contra k
      exact hpG (Or.inl (Or.inl (Or.inl k)))
    obtain ⟨w, hw, ew⟩ := hph
    have hO : IsOpen (pt ⁻¹' (half \ G)) :=
      (N17_2Far.isOpen_half.sdiff hGc).preimage OnePoint.continuous_coe
    have hwO : w ∈ pt ⁻¹' (half \ G) := ⟨⟨w, hw, rfl⟩, fun k => hpG (ew ▸ k)⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO w hwO
    have hBo : IsOpen (pt '' Metric.ball w ε) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hpB : p ∈ pt '' Metric.ball w ε := ⟨w, mem_ball_self hε, ew⟩
    obtain ⟨q, hqB, hqr⟩ := mem_closure_iff.1 hpreg _ hBo hpB
    have hBpre : IsPreconnected (pt '' Metric.ball w ε) :=
      (convex_ball w ε).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have hBsub : pt '' Metric.ball w ε ⊆ half \ G := image_subset_iff.2 hball
    have h1 : pt '' Metric.ball w ε ⊆ connectedComponentIn (half \ G) q :=
      hBpre.subset_connectedComponentIn hqB hBsub
    have h2 : connectedComponentIn (half \ G) q = a.region := by
      rw [haG] at hqr ⊢
      exact (connectedComponentIn_eq hqr).symm
    exact hpa (h2 ▸ h1 hpB)
  have hpJ₁ : p ∉ hull J₁ κ x.D₁ := fun k => hK (hhull k)
  have hpJ₀ : p ∉ hull J₀ κ x.D₀ := fun k => disjoint_left.1 g.behind hpfirst (Or.inl k)
  have hpcl : p ∉ closings J₀ J₁ κ x₀ z := fun k =>
    (closings_subset_hulls E h ok hs k).elim hpJ₀ hpJ₁
  set mid : Set Sph := dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
    midBase (J₀.box κ).F.box (R z) (x.cross J₀ κ) with hmid
  have hpmid : p ∉ mid := by
    rintro ⟨q, (hq | hq), e⟩
    · exact disjoint_left.1 hd.off hpfirst ⟨q, hq, e⟩
    · exact hm ⟨q, hq, e⟩
  -- the pieces of the set cut out
  set piece : Option Side → Set Sph := fun o => o.elim mid fun t => flankSet J₀ J₁ κ x₀ z t with hpiece
  have hGU : G = halfᶜ ∪ ⋃ o, piece o := by
    have e : (⋃ t, flankSet J₀ J₁ κ x₀ z t) =
        (⋃ t, (z.2.1 t).trace) ∪ closings J₀ J₁ κ x₀ z := by
      unfold closings flankSet
      simp only [iUnion_union_distrib, union_assoc]
    have e' : (⋃ o, piece o) = mid ∪ ⋃ t, flankSet J₀ J₁ κ x₀ z t := iUnion_option _
    rw [e', e, hGeq]
    simp only [union_assoc, union_comm, union_left_comm]
  have hlower : p ∉ pt '' {w : ℂ | w.im < 0} := by
    intro k
    have hLo : IsOpen (pt '' {w : ℂ | w.im < 0}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
    have hdis : Disjoint (pt '' {w : ℂ | w.im < 0}) half := by
      refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
      obtain rfl := OnePoint.coe_injective e
      exact lt_asymm (show w'.im < 0 from hw) (show 0 < w'.im from hw')
    obtain ⟨q, hqL, hqh⟩ := mem_closure_iff.1 (closure_mono hregh hpreg) _ hLo k
    exact disjoint_left.1 hdis hqL hqh
  have hreach : ∀ o, Reach p (piece o) := by
    rintro (_ | t)
    · intro q hq _
      have hmidpre : IsPreconnected mid :=
        hmidH.connected.isPreconnected.image _
          (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
      refine ⟨mid, fun u hu => ⟨hu, fun k => hpmid (k ▸ hu)⟩, hmidpre, hq,
        ⟨dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) (R z).start,
          mem_image_of_mem _ (Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)),
          fun k => hfit.first ((dilation_exp_mem_half _ _).1 k)⟩⟩
    · intro q hq hqp
      set c := x.c t with hcdef
      set d := z.2.1 t with hddef
      set g : PairOfCuts := fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁ with hgdef
      have hdc : d = c.betweenCuts g := rfl
      have hpc : piece (some t) = d.trace ∪ closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t d ∪
          closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t d := rfl
      -- one closing
      have one : ∀ (J : Junction), J.OK → ∀ (D₀ D H : ℝ), J.flankOK (J.flank κ t) t D H c →
          H ≤ D + J.L → OnGates J κ (x₀.c t) D₀ D t d → g J.e = cutOf J κ t D →
          closing J κ (x₀.c t) D₀ D t d ⊆ piece (some t) → closing J κ (x₀.c t) D₀ D t d ⊆ closings J₀ J₁ κ x₀ z →
          (∀ q ∈ closing J κ (x₀.c t) D₀ D t d, ∃ C ⊆ piece (some t) \ {p},
              IsPreconnected C ∧ q ∈ C ∧ (C \ half).Nonempty) ∧
          ((c.cutTo J.e (g J.e)).finish ∈ c.trace ∧ ((c.cutTo J.e (g J.e)).finish ≠ p →
            ∃ C ⊆ piece (some t) \ {p}, IsPreconnected C ∧ (c.cutTo J.e (g J.e)).finish ∈ C ∧
              (C \ half).Nonempty)) := by
        intro J hJ D₀ D H f hH hog hge hsub hcl
        have reachK : ∀ q ∈ closing J κ (x₀.c t) D₀ D t d, ∃ C ⊆ piece (some t) \ {p},
            IsPreconnected C ∧ q ∈ C ∧ (C \ half).Nonempty := by
          intro q hq
          have hw : (closing J κ (x₀.c t) D₀ D t d \ half).Nonempty := by
            cases e : J.flank κ t with
            | none =>
              unfold closing at hq
              rw [e] at hq
              exact absurd hq (notMem_empty q)
            | some P => exact closing_meets_wall e
          exact ⟨_, fun u hu => ⟨hsub hu, fun k => hpcl (k ▸ hcl hu)⟩,
            closing_preconnected (flankBoxes hJ κ) hog, hq, hw⟩
        obtain ⟨hmem, hA⟩ := end_fact hJ (hs t).1 f hH hog hge hdc
        refine ⟨reachK, hmem, fun hne => ?_⟩
        rcases hA with hA | hA
        · refine ⟨{(c.cutTo J.e (g J.e)).finish}, ?_, isPreconnected_singleton, rfl, _, rfl, hA⟩
          refine singleton_subset_iff.2 ⟨?_, hne⟩
          have htr : (c.cutTo J.e (g J.e)).finish ∈ d.trace := by
            rw [hdc]
            exact cut_mem_betweenCuts c g J.e hmem
          rw [hpc]
          exact Or.inl (Or.inl htr)
        · exact reachK _ hA
      have off₀ : x.height₀ J₀ κ ≤ x.D₀ + J₀.L := by
        show x.D₀ + (J₀.box κ).off ≤ x.D₀ + J₀.L
        linarith [box_off_le E.ok₀ κ]
      have off₁ : x.height₁ J₁ κ ≤ x.D₁ + J₁.L := by
        show x.D₁ + (J₁.box κ).off ≤ x.D₁ + J₁.L
        linarith [box_off_le E.ok₁ κ]
      have o₀ := one J₀ E.ok₀ x₀.D₀ x.D₀ _ (ok.flanks₀ t) off₀ (hfit.gates₀ t) (if_pos rfl)
        (by rw [hpc]; exact fun u hu => Or.inl (Or.inr hu))
        (fun u hu => mem_iUnion.2 ⟨t, Or.inl hu⟩)
      have o₁ := one J₁ E.ok₁ x₀.D₁ x.D₁ _ (ok.flanks₁ t) off₁ (hfit.gates₁ t)
        (if_neg (by first | exact E.other | exact E.other.symm))
        (by rw [hpc]; exact fun u hu => Or.inr hu)
        (fun u hu => mem_iUnion.2 ⟨t, Or.inr hu⟩)
      have two : ∀ e : End, e = J₀.e ∨ e = J₁.e := by
        intro e
        have ne := E.other
        revert ne
        cases e <;> cases J₀.e <;> cases J₁.e <;> simp
      have ends : ∀ e : End, (c.cutTo e (g e)).finish ∈ c.trace ∧ ((c.cutTo e (g e)).finish ≠ p →
          ∃ C ⊆ piece (some t) \ {p}, IsPreconnected C ∧ (c.cutTo e (g e)).finish ∈ C ∧
            (C \ half).Nonempty) := by
        intro e
        rcases two e with rfl | rfl
        · exact o₀.2
        · exact o₁.2
      rw [hpc] at hq
      rcases hq with (hq | hq) | hq
      rotate_left
      · exact o₀.1 q hq
      · exact o₁.1 q hq
      set aT : End → ℝ := fun e => c.firstTime {(c.cutTo e (g e)).finish} with haT
      have htrace : d.trace = c.run '' uIcc (aT .bottom) (aT .top) := betweenCuts_trace c g
      have aTI : ∀ e, aT e ∈ Icc (0:ℝ) 1 := fun e => N4_1.firstTime_mem _ _
      have aTm : ∀ e, aT e ∈ uIcc (aT .bottom) (aT .top) := by
        intro e
        cases e
        · exact left_mem_uIcc
        · exact right_mem_uIcc
      rw [htrace] at hq
      obtain ⟨σ, hσ, rfl⟩ := hq
      have inI : ∀ e, uIcc σ (aT e) ⊆ Icc (0:ℝ) 1 := fun e =>
        uIcc_subset_Icc (uIcc_subset_Icc (aTI _) (aTI _) hσ) (aTI e)
      have arm : ∀ e, p ∉ c.run '' uIcc σ (aT e) → ∃ C ⊆ piece (some t) \ {p},
          IsPreconnected C ∧ c.run σ ∈ C ∧ (C \ half).Nonempty := by
        intro e hpn
        obtain ⟨hmem, hA⟩ := ends e
        have eA : c.run (aT e) = (c.cutTo e (g e)).finish :=
          run_firstTime_closed isClosed_singleton ⟨_, hmem, rfl⟩
        obtain ⟨C, hC, hCpre, hAC, hCw⟩ := hA fun k => hpn ⟨aT e, right_mem_uIcc, eA.trans k⟩
        refine ⟨c.run '' uIcc σ (aT e) ∪ C, union_subset ?_ hC, ?_, Or.inl ⟨σ, left_mem_uIcc, rfl⟩,
          hCw.mono (sdiff_subset_sdiff_left subset_union_right)⟩
        · rintro _ ⟨u, hu, rfl⟩
          refine ⟨?_, fun k => hpn ⟨u, hu, k⟩⟩
          rw [hpc]
          refine Or.inl (Or.inl ?_)
          rw [htrace]
          exact ⟨u, uIcc_subset_uIcc hσ (aTm e) hu, rfl⟩
        · exact IsPreconnected.union _ ⟨aT e, right_mem_uIcc, eA⟩ hAC
            (isPreconnected_uIcc.image _
              ((show ContinuousOn c.run (Icc (0:ℝ) 1) from N11_3Fin.run_cont c).mono (inI e))) hCpre
      by_cases hb0 : p ∈ c.run '' uIcc σ (aT .bottom)
      swap
      · exact arm _ hb0
      refine arm .top fun ht => hqp ?_
      obtain ⟨s1, h1, e1⟩ := hb0
      obtain ⟨s2, h2, e2⟩ := ht
      have e12 : s1 = s2 := (hs t).2 (inI _ h1) (inI _ h2) (e1.trans e2.symm)
      rw [← e12] at h2
      have : s1 = σ := by
        rw [mem_uIcc] at hσ h1 h2
        rcases hσ with k | k <;> rcases h1 with k1 | k1 <;> rcases h2 with k2 | k2 <;>
          apply le_antisymm <;> linarith [k.1, k.2, k1.1, k1.2, k2.1, k2.2]
      rw [← this]
      exact e1
  have hconn : IsPreconnected (G \ {p}) := by
    rw [hGU]
    exact punctured_preconnected hlower piece hreach
  have hcomp : IsComp Gᶜ a.region := by
    have e : half \ G = Gᶜ := by
      ext q
      refine ⟨fun k => k.2, fun k => ⟨?_, k⟩⟩
      by_contra c
      exact k (Or.inl (Or.inl (Or.inl c)))
    refine ⟨b, e ▸ ?_, e ▸ haG⟩
    exact connectedComponentIn_subset _ _ (haG ▸ hbase)
  exact fun v hv hfv =>
    preimage_unique hGc hcomp hE hpG hconn hv hyc hfv (by rw [haf])

/-- **The landing lemma.**  Near such a boundary point, off the gates, the alternative chord lies in the cap part. -/
theorem mem_capPart_of_closure (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (y : ℝ)
    (hm : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt y) ∉ movedCross J₀ κ (trim J₀ J₁ κ x))
    (hc : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt y) ∈ closure (capPart J₀ J₁ κ phys x))
    (hg : ∀ i, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt y) ∉ phys (x.key J₀ J₁ κ) i '' transverse)
    (hK : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt y) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))) :
    ∀ᶠ w in 𝓝[half] (realPt y), midF J₁ κ Φ (trim J₀ J₁ κ x) w ∈ capPart J₀ J₁ κ phys x := by
  have single := single_preimage_of_cap E hκ₀ hroom h ok hs y hm hc hK
  obtain ⟨hE₁, haG, hbase, hCfirst, hfirstreg, grow⟩ := cap_facts E hκ₀ hroom h ok hs
    (closure_nonempty_iff.1 ⟨_, hc⟩)
  set z := trim J₀ J₁ κ x with hz
  set p : Sph := midF J₁ κ Φ z (realPt y) with hp
  set b : Sph := basePt J₀ J₁ κ phys x with hb
  set cap : Set Sph := closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) with hcap
  set T₀ : Set Sph := ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse with hT₀
  set a := farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ z with ha
  have haf : a.f = midF J₁ κ Φ z := rfl
  have hE : Extended a.f half a.region := hE₁
  have g := h.gates x ok hs
  have hF₀ := flankBoxes E.ok₀ κ
  have hF₁ := flankBoxes E.ok₁ κ
  have : Finite Side :=
    Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  have hregh : a.region ⊆ half := by
    rw [haG]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hhull : hull J₁ κ x.D₁ ⊆ cap := hull_subset_closure_near E.ok₁ κ _
  have hyc : realPt y ∈ closure half := N2_9.pt_mem_closure_half (by simp)
  -- a half disc around the point is sent into the cap part
  have hoff : ∀ᶠ q in 𝓝 p, q ∉ T₀ ∪ cap := by
    have hTc : IsClosed T₀ :=
      isClosed_iUnion_of_finite fun i => (isCompact_transverse.image_of_continuousOn
        ((g.clear i).cont.mono fun w hw => hw.1)).isClosed
    refine (hTc.union isClosed_closure).isOpen_compl.mem_nhds fun k => ?_
    rcases k with k | k
    · obtain ⟨i, hi⟩ := mem_iUnion.1 k
      exact hg i hi
    · exact hK k
  have hct : ContinuousWithinAt a.f (closure half) (realPt y) := hE.2 _ hyc
  have hev := hct.eventually hoff
  rw [eventually_nhdsWithin_iff] at hev
  have hev' := (OnePoint.continuous_coe.tendsto (y : ℂ)).eventually hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev'
  set B : Set Sph := pt '' ({v : ℂ | 0 < v.im} ∩ Metric.ball (y : ℂ) ε) with hBdef
  have hBh : B ⊆ half := image_mono inter_subset_left
  have hBpre : IsPreconnected B :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn
  have hMpre : IsPreconnected (a.f '' B) := hBpre.image _ (hE.2.mono (hBh.trans subset_closure))
  have hMreg : a.f '' B ⊆ a.region := (image_mono hBh).trans hE.1.2.2.1.mapsTo.image_subset
  have hMoff : ∀ q ∈ a.f '' B, q ∉ T₀ ∪ cap := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact hball v hv.2 (N2_9.pt_mem_closure_half (le_of_lt hv.1))
  have hDo : IsOpen (pt '' Metric.ball (y : ℂ) ε) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hyD : realPt y ∈ pt '' Metric.ball (y : ℂ) ε := ⟨y, mem_ball_self hε, rfl⟩
  have hMmeet : (a.f '' B ∩ capPart J₀ J₁ κ phys x).Nonempty := by
    have hKc : IsCompact (a.f '' (closure half \ pt '' Metric.ball (y : ℂ) ε)) :=
      (isClosed_closure.sdiff hDo).isCompact.image_of_continuousOn (hE.2.mono sdiff_subset)
    have hpK : p ∉ a.f '' (closure half \ pt '' Metric.ball (y : ℂ) ε) := by
      rintro ⟨v, hv, e⟩
      exact hv.2 (single v hv.1 e ▸ hyD)
    obtain ⟨q, hqK, hqC⟩ := mem_closure_iff_nhds.1 hc _ (hKc.isClosed.isOpen_compl.mem_nhds hpK)
    obtain ⟨w, hw, e⟩ := hE.1.2.2.1.surjOn (hfirstreg (hCfirst hqC))
    refine ⟨q, ⟨w, ?_, e⟩, hqC⟩
    have hwD : w ∈ pt '' Metric.ball (y : ℂ) ε := by
      by_contra k
      exact hqK ⟨w, ⟨subset_closure hw, k⟩, e⟩
    obtain ⟨v, hv, rfl⟩ := hwD
    obtain ⟨v', hv', e'⟩ := hw
    obtain rfl := OnePoint.coe_injective e'
    exact ⟨_, ⟨hv', hv⟩, rfl⟩
  have hM := grow _ hMpre hMreg hMoff hMmeet
  filter_upwards [inter_mem_nhdsWithin half (hDo.mem_nhds hyD)] with w hw
  obtain ⟨⟨v, hv, ev⟩, hwh⟩ := And.intro hw.2 hw.1
  refine hM ⟨w, ?_, rfl⟩
  obtain ⟨v', hv', e'⟩ := hwh
  have : v' = v := OnePoint.coe_injective (e'.trans ev.symm)
  exact ⟨v, ⟨this ▸ hv', hv⟩, ev⟩

end IGBlueprint.Lib.N11_4
