import IGBlueprint.Lib.N11_4TgnBnk
import IGBlueprint.Lib.N11_4TgnSlt
import IGBlueprint.Lib.N14_2FinReturn
import IGBlueprint.Lib.N11_4TrimCommon
import IGBlueprint.Lib.N11_4RflPath

/-! # Node 11.4: `TrimBankStep` from two parts

* `TrimSetsStep`: the sets which are cut out for the alternative chord (levels, arcs in them); no chart;
* `TrimSeeStep`: on each side the alternative chord sees a late point of the trimmed flank of that side.

`trimBankStep_of_parts` is the assembly, over the plane theorem of `N11_4TgnBnk`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tgb

/-- The late part of the trimmed flank `c'` of `c`: what is not on `c` before its first hit of the level `10 L`. -/
def lateSet (J₀ : Junction) (D : ℝ) (c c' : Curve) : Set Sph := c'.trace \ lowPart J₀ D c

/-- The late part of a trimmed flank, closed up at the other end. -/
def farSet (J₀ J₁ : Junction) (κ : Shape) (x₀ x : MidChord) (t : Side) : Set Sph :=
  lateSet J₀ x.D₀ (x.c t) ((trim J₀ J₁ κ x).2.1 t) ∪ closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ κ x).2.1 t)

/-- The wall at the other end on a side without a label. -/
def wallFar (J₁ : Junction) (κ : Shape) (x : MidChord) (t : Side) : Set Sph :=
  {p | J₁.flank κ t = none ∧ p ∈ closure t.physicalRay ∧ p ∈ J₁.e.near (J₁.deep x.D₁ - J₁.L)}

/-- What hangs together at the first end: closings, trimmed flanks and the wall up to the height of the shields. -/
def firstEnd (J₀ J₁ : Junction) (κ : Shape) (x₀ x : MidChord) : Set Sph :=
  (⋃ t, (closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ κ x).2.1 t) ∪ ((trim J₀ J₁ κ x).2.1 t).trace)) ∪
    (closure half \ half) ∩ J₀.e.near (J₀.deep x.D₀ - J₀.L)

/-- The facts on the sets which are cut out. The end point of the other end is `J₁.e.turn (pt 0)`, that of the first end `J₁.e.turn pole`. -/
structure SetsAt (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (R : Curve) (x : MidChord) : Prop where
  goalS : J₁.e.turn (pt 0) ∉ slitSet J₀ κ R x
  goalY : J₁.e.turn (pt 0) ∉ firstEnd J₀ J₁ κ x₀ x
  half₀ : ∀ t, closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ κ x).2.1 t) ⊆ closure half
  half₁ : ∀ t, closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ κ x).2.1 t) ⊆ closure half
  ends : ∀ t, J₁.flank κ t ≠ none → J₁.e.turn (pt 0) ∈ closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ κ x).2.1 t)
  slitZ : ∀ t, Disjoint (farSet J₀ J₁ κ x₀ x t \ {J₁.e.turn (pt 0)}) (slitSet J₀ κ R x)
  slitW : ∀ t, Disjoint (wallFar J₁ κ x t) (slitSet J₀ κ R x)
  farZ : ∀ t, J₁.e.turn pole ∉ farSet J₀ J₁ κ x₀ x t ∪ wallFar J₁ κ x t
  arcY : ∀ p ∈ firstEnd J₀ J₁ κ x₀ x, ∀ q ∈ firstEnd J₀ J₁ κ x₀ x, Wj (firstEnd J₀ J₁ κ x₀ x) p q
  arcZ : ∀ t, ∀ p ∈ farSet J₀ J₁ κ x₀ x t \ {J₁.e.turn (pt 0)}, ∀ q ∈ farSet J₀ J₁ κ x₀ x t \ {J₁.e.turn (pt 0)},
    Wj (farSet J₀ J₁ κ x₀ x t \ {J₁.e.turn (pt 0)}) p q
  arcW : ∀ t, ∀ y ∈ lateSet J₀ x.D₀ (x.c t) ((trim J₀ J₁ κ x).2.1 t), Jn (farSet J₀ J₁ κ x₀ x t ∪ wallFar J₁ κ x t) (J₁.e.turn (pt 0)) y

/-- **The sets which are cut out** (no chart, no gates). -/
def TrimSetsStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ x₀ x : MidChord, x₀.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x₀ → x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    ∀ (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (R : MidRec → Curve), NearCompleted J₀ J₁ κ phys x₀ R x →
      SetsAt J₀ J₁ κ x₀ (R (trim J₀ J₁ κ x)) x

/-- **Each side sees its own flank late.** -/
def TrimSeeStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ (N : ℕ) (B : ℝ) phys W x₀ R Φ, NearSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x) →
      TrimRegionAt J₀ J₁ κ phys (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x →
      ∀ s : Side, ∃ v : ℝ, 0 < v ∧ (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)).f (realPt (s.sign * v)) ∈
        lateSet J₀ x.D₀ (x.c (departSide J₀.e s)) ((trim J₀ J₁ κ x).2.1 (departSide J₀.e s))

theorem turn_other {J₀ J₁ : Junction} (h : J₀.e ≠ J₁.e) : J₁.e.turn pole = J₀.e.turn (pt 0) := by
  have h1 : exchange pole = pt 0 := N7_4.exchange_pole
  have h2 : exchange (pt 0) = pole := N33_1Fin.exchange_zero
  cases h0 : J₀.e <;> cases h3 : J₁.e
  · exact absurd (h0.trans h3.symm) h
  · exact h1
  · exact h2.symm
  · exact absurd (h0.trans h3.symm) h

/-- The end points lie on both rays. -/
theorem end_ray (e : End) (t : Side) : e.turn (pt 0) ∈ closure t.physicalRay := by
  have h0 : pt 0 ∈ closure t.physicalRay := by
    have h1 : Tendsto (fun r : ℝ => realPt (t.sign * r)) (𝓝[>] 0) (𝓝 (pt 0)) := by
      have h2 : Continuous fun r : ℝ => realPt (t.sign * r) :=
        OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      have h3 := h2.tendsto 0
      rw [mul_zero, N7_3Fin.realPt_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine ⟨_, ?_, rfl⟩
    show 0 < t.sign * (t.sign * r)
    have hr' : 0 < r := hr
    cases t <;> simpa [Side.sign] using hr'
  cases e
  · exact h0
  · rw [show End.top.turn (pt 0) = pole from N33_1Fin.exchange_zero]
    exact N14_1.pole_mem_closure_ray t

theorem depart_opp (e : End) (s : Side) : departSide e s.opp = (departSide e s).opp := by unfold departSide; split <;> rfl

/-- **`TrimBankStep` from the two parts.** -/
theorem trimBankStep_of_parts {κ : Shape} (hA : TrimSetsStep κ) (hB : TrimSeeStep κ) : TrimBankStep κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B phys W x₀ R Φ S x ok hx hw hreg
  have near : NearCompleted J₀ J₁ κ phys x₀ R x := S.done x ok hx
  have A := hA J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x₀ x S.base S.simple ok hx phys R near
  have see := hB J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B phys W x₀ R Φ S x ok hx hw hreg
  have hn := S.normal x ok hx
  have hv : (J₀.box κ).F.box.valid := (box_data hE.ok₀ hκ₀).1.valid.1
  have good := farAlt_good (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) hn
    (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1) hw.ready
  have hsg := farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) (x₀ := x₀) ok hn
  obtain ⟨S₁, hS₁, Sc, Scl, Sr, St⟩ := exists_slit (x := x) (J₀ := J₀) (κ := κ) hv near.fit.first near.fit.joinR near.fit.joinx (by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := (N11_4F.cross_crosses (κ := κ) hE.ok₀ hκ₀ ok).2.2.2 hp
    exact mem_image_of_mem _ hz.1.1)
  obtain ⟨cut, eG⟩ := trimAlt_cut J₀ J₁ κ x₀ (R (trim J₀ J₁ κ x)) x
  have cl := isClosed_trimK (flankBoxes hE.ok₀ κ) (flankBoxes hE.ok₁ κ) hv x₀ (R (trim J₀ J₁ κ x)) (trim J₀ J₁ κ x)
  set z := trim J₀ J₁ κ x with hz
  set a := farAlt J₀ J₁ κ ρ r₀ r₁ N Φ z with ha
  set G := dilation (Real.exp (-midS J₁ κ z)) '' trimK J₀ J₁ κ x₀ (R z) z with hG
  have clG : IsClosed G := (N14_2.dilationHomeo (Real.exp_pos (-midS J₁ κ z))).isClosedMap _ cl
  rw [← good.2] at cut
  have offG : Disjoint G a.region := disjoint_left.2 fun p h1 h2 => by
    rw [cut] at h2; exact (connectedComponentIn_subset _ _ h2).2 h1
  have slitG : slitSet J₀ κ (R z) x ⊆ G := fun p hp => by rw [eG]; exact Or.inl (Or.inr hp)
  have flG : ∀ t, (z.2.1 t).trace ⊆ G := fun t p hp => by rw [eG]; exact Or.inl (Or.inl (Or.inr (mem_iUnion_of_mem t hp)))
  have k₀G : ∀ t, closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t (z.2.1 t) ⊆ G := fun t p hp => by
    rw [eG]; exact Or.inr (mem_iUnion_of_mem t (Or.inl hp))
  have k₁G : ∀ t, closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t (z.2.1 t) ⊆ G := fun t p hp => by
    rw [eG]; exact Or.inr (mem_iUnion_of_mem t (Or.inr hp))
  have lnG : closure half \ half ⊆ G := fun p hp => by rw [eG]; exact Or.inl (Or.inl (Or.inl hp.2))
  have flc : ∀ t, (z.2.1 t).trace ⊆ closure half := fun t => (trim_flank_sub J₀ J₁ κ x t).trans (hx t).1.2.2
  have hr0 : ∀ t : Side, closure t.physicalRay ⊆ halfᶜ := fun t => by
    refine closure_minimal ?_ N15_3Acc.isClosed_compl_half
    rintro _ ⟨y, -, rfl⟩
    exact N15_6P.realPt_not_half y
  have hr1 : ∀ t : Side, closure t.physicalRay ⊆ closure half := fun t => by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨y, -, rfl⟩
    exact N2_9.realPt_mem_closure_half y
  have shore : Shore J₁.e a.f a.region S₁ (firstEnd J₀ J₁ κ x₀ x) (fun s => lateSet J₀ x.D₀ (x.c (departSide J₀.e s)) (z.2.1 (departSide J₀.e s)))
      (fun s => farSet J₀ J₁ κ x₀ x (departSide J₀.e s)) (fun s => wallFar J₁ κ x (departSide J₀.e s)) := by
    refine
      { chart := good.1.2.1
        sub := good.1.2.2
        goal := hsg.2
        slit := Sc
        clS := Scl
        tip := ?_
        root := Sr
        offS := offG.mono_left (hS₁.trans slitG)
        offY := offG.mono_left ?_
        offZ := fun s => offG.mono_left ?_
        goalS := fun h => A.goalS (hS₁ h)
        goalY := A.goalY
        first := ?_
        clY := ?_
        clZ := fun s => ?_
        lateZ := fun s => subset_union_left
        lateY := fun s p hp => Or.inl (mem_iUnion_of_mem _ (Or.inr hp.1))
        slitZ := fun s => (A.slitZ _).mono_right hS₁
        arcZ := fun s => A.arcZ _
        arcY := A.arcY
        arcW := fun s => A.arcW _
        wall := fun s p hp => ⟨hr1 _ hp.2.1, hr0 _ hp.2.1⟩
        slitW := fun s => (A.slitW _).mono_right hS₁
        farZ := fun s => A.farZ _
        see := see }
    · have e1 : a.f (pt 0) = dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) (x.cross J₀ κ).finish := by
        have e2 : a.f (pt 0) = x.d.launch := hsg.1
        have hc : (x.cross J₀ κ).finish = (x.past J₀ κ).finish := by
          show ((J₀.box κ).F.box.crossing (x.past J₀ κ)).finish = _
          rw [finish_crossing]
          exact congrArg Curve.finish ok.front.1.symm
        have hp : (x.past J₀ κ).finish = dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) x.P.finish :=
          N62_6Fin.finish_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
        rw [e2, hc, hp, dilation_dilation, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ok.tip]
        generalize x.P.finish = q
        induction q using OnePoint.rec with
        | infty => rfl
        | coe v =>
          show (v : Sph) = (((1 : ℝ) : ℂ) * v : ℂ)
          rw [Complex.ofReal_one, one_mul]
      rw [e1]; exact St
    · refine union_subset (iUnion_subset fun t => union_subset (k₀G t) (flG t)) fun p hp => lnG hp.1
    · exact union_subset (sdiff_subset.trans (flG _)) (k₁G _)
    · refine Or.inr ⟨⟨turn_cl _ N17_2Chart.pole_mem, fun h => ?_⟩, ?_⟩
      · exact N17_2Comp.pole_not_mem_half ((turn_mem_half _ _).1 h)
      · rw [turn_other hE.other]; exact N11_4Rfl.end_near _ _
    · refine union_subset (iUnion_subset fun t => union_subset (A.half₀ t) (flc t)) fun p hp => hp.1.1
    · exact union_subset (sdiff_subset.trans (flc _)) (A.half₁ _)
  intro s t c
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 < u ∧ s.sign * u = y := ⟨s.sign * y, hy, by cases s <;> simp [Side.sign]⟩
  -- the point lies in what is cut out
  have h1 : a.f (realPt (s.sign * u)) ∈ closure a.region := by
    have h2 : realPt (s.sign * u) ∈ closure half := N2_9.realPt_mem_closure_half _
    exact shore.chart.2.image_closure.trans (closure_mono shore.chart.1.2.2.1.image_eq.subset) (mem_image_of_mem _ h2)
  have hpole : pole ∉ a.region := fun h => N17_2Comp.pole_not_mem_half (shore.sub h)
  have h3 : a.f (realPt (s.sign * u)) ∉ a.region := fun h => N14_2Fin.boundary_notMem hpole shore.chart (fun k => hpole (k ▸ h)) h
  have h4 : a.f (realPt (s.sign * u)) ∈ closure half := closure_mono shore.sub h1
  have h5 : a.f (realPt (s.sign * u)) ∈ G := by
    by_contra h5
    have h6 : a.f (realPt (s.sign * u)) ∈ (closure half \ half) ∪ half := by
      by_cases k : a.f (realPt (s.sign * u)) ∈ half
      exacts [Or.inr k, Or.inl ⟨h4, k⟩]
    rcases h6 with h6 | h6
    · exact h5 (lnG h6)
    · have op : IsOpen (half \ G) := N17_2Far.isOpen_half.sdiff clG
      have h7 := mem_connectedComponentIn (show a.f (realPt (s.sign * u)) ∈ half \ G from ⟨h6, h5⟩)
      obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h1 _ op.connectedComponentIn h7
      rw [cut] at hq' h3
      rw [connectedComponentIn_eq hq', ← connectedComponentIn_eq hq] at h3
      exact h3 h7
  have sides : ∀ t', t' = t ∨ t' = departSide J₀.e s.opp := fun t' => by
    rw [depart_opp]
    show t' = departSide J₀.e s ∨ _
    generalize departSide J₀.e s = q
    cases t' <;> cases q <;> simp [Side.opp]
  -- the end point
  have goal : a.f (realPt (s.sign * u)) = J₁.e.turn (pt 0) → a.f (realPt (s.sign * u)) ∈ ((c t).trace ∪ closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t (c t)) ∪
      {p | J₁.flank κ t = none ∧ p ∈ closure t.physicalRay ∧ p ∈ J₁.e.near (J₁.deep x.D₁ - J₁.L)} := fun e => by
    rw [e]
    by_cases k : J₁.flank κ t = none
    · exact Or.inr ⟨k, end_ray _ _, N11_4Rfl.end_near _ _⟩
    · exact Or.inl (Or.inr (A.ends t k))
  -- a point of a flank or a far closing
  have fl : ∀ t', a.f (realPt (s.sign * u)) ∈ (c t').trace ∪ closing J₁ κ (x₀.c t') x₀.D₁ x.D₁ t' (c t') →
      a.f (realPt (s.sign * u)) ∈ (slitSet J₀ κ (R z) x ∪ (⋃ t', (closing J₀ κ (x₀.c t') x₀.D₀ x.D₀ t' (c t') ∪ lowPart J₀ x.D₀ (x.c t'))) ∪
        halfᶜ ∩ J₀.e.near (J₀.deep x.D₀ - J₀.L)) ∪ ((c t).trace ∪ closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t (c t)) ∪
        {p | J₁.flank κ t = none ∧ p ∈ closure t.physicalRay ∧ p ∈ J₁.e.near (J₁.deep x.D₁ - J₁.L)} := fun t' hp => by
    rcases sides t' with rfl | rfl
    · exact Or.inl (Or.inr hp)
    · by_cases low : a.f (realPt (s.sign * u)) ∈ lowPart J₀ x.D₀ (x.c (departSide J₀.e s.opp))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion_of_mem _ (Or.inr low)))))
      · have := goal (shore.other_side hu (hp.imp (fun h => ⟨h, low⟩) id))
        exact this.elim (fun h => Or.inl (Or.inr h)) Or.inr
  have k₀ : ∀ t', a.f (realPt (s.sign * u)) ∈ closing J₀ κ (x₀.c t') x₀.D₀ x.D₀ t' (c t') → a.f (realPt (s.sign * u)) ∈ ⋃ t', (closing J₀ κ (x₀.c t') x₀.D₀ x.D₀ t' (c t') ∪ lowPart J₀ x.D₀ (x.c t')) :=
    fun t' h => mem_iUnion_of_mem t' (Or.inl h)
  rw [eG] at h5
  rcases h5 with ((h5 | h5) | h5) | h5
  · have := shore.wall_seen hu ⟨h4, h5⟩
    rcases this with (((h | (h | h)) | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hS₁ h))))
    · obtain ⟨t', h | h⟩ := mem_iUnion.1 h
      · exact Or.inl (Or.inl (Or.inl (Or.inr (k₀ t' h))))
      · exact fl t' (Or.inl h)
    · exact Or.inl (Or.inl (Or.inr ⟨h.1.2, h.2⟩))
    · exact Or.inl (Or.inr (h.imp (fun h => h.1) id))
    · exact Or.inr h
    · exact (goal h).elim (fun h => Or.inl (Or.inr h)) Or.inr
  · obtain ⟨t', h⟩ := mem_iUnion.1 h5
    exact fl t' (Or.inl h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h5)))
  · obtain ⟨t', h | h⟩ := mem_iUnion.1 h5
    · exact Or.inl (Or.inl (Or.inl (Or.inr (k₀ t' h))))
    · exact fl t' (Or.inr h)

end IGBlueprint.Lib.N11_4Tgn
