import IGBlueprint.Lib.N77_1FinPairGeo
import IGBlueprint.Lib.N29_8PlaneFix
import IGBlueprint.Lib.N29_8PlaneHas

/-!
# Node 77.1, mixtures: the lenses of two ordered lines and their codes

The lemmas of 29.8 (`N29_8PlaneHasChart`, `N29_8PlaneImg`, `N29_8GeoLens`) for two ordered lines instead of two regular rays:
`trip`, `dense`: the stretch of the second line in a lens. `chart_ok`: the map of a scaled lens is a chart. `image_eq`: the image of a
chart is the domain of the lens. The second line is the logarithm of some ray `e` (`b.pos = e.tipLog`); only its values are used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N77_1Fin.Lin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo
open IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N77_2Fin (Core noShare_of proper_deck)

variable {a b : Passage} {l : Lens} {e : PlaneRay} {n j : ℕ} {F : C(Hs,ℂ)}

theorem part (h : Core a.pos b.pos) : logPartition a b (a.translate 1) :=
  logPartition_of (a := a) (b := b) (c := a.translate 1) h.lf h.lg rfl h.lo h.hi (noShare_of h.n1)
    fun x y x' y' _ hxy' he => h.n2 x' y' hxy' (he ▸ image_subset_range _ _)

theorem below (h : Core a.pos b.pos) : Below a.pos (deck 1 ∘ a.pos) := h.lo.trans h.hi

theorem lift_ok (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) : LiftOK l :=
  (exists_walls (a := a) (c := a.translate 1) h.lf (proper_deck h.lf 1) hl.1 hl.2.2).1

theorem dom_sub (hl : l.incident a (a.translate 1)) : points l.dom ⊆ Gap a.pos (deck 1 ∘ a.pos) := by
  obtain ⟨z,-,hz⟩ := hl.2.1
  rw [hz]; exact connectedComponentIn_subset _ _

/-- The projection is one to one on a lens. -/
theorem proj_inj (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) : BijOn l.project H l.physical := by
  have hL := lift_ok h hl
  refine ⟨fun z hz => mem_image_of_mem _ (hL.maps hz),?_,?_⟩
  · intro x hx y hy hxy
    exact hL.inj (H_sub hx) (H_sub hy) ((bijOn_gap h.lf (below h)).injOn (dom_sub hl (hL.maps hx)) (dom_sub hl (hL.maps hy)) hxy)
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hL.surj hw
    exact ⟨x,hx,rfl⟩

/-- **The stretch of the second line in a lens.** -/
theorem trip (h : Core a.pos b.pos) (he : b.pos = e.tipLog) (hl : l.incident a (a.translate 1)) : ∃ t₀ t₁ χ,
    Trip e l b t₀ t₁ χ (value ∘ (l.traversal b.packedLine).run) := by
  have hpart := part h
  have hb := h.lg
  obtain ⟨s₀, s₁, t₀', t₁', hcell, hen, hex, hroom⟩ := cell_of_incident (c := a.translate 1) h.lf rfl (below h) hl
  obtain ⟨t₀, ht₀, t₁, ht₁, ht, -, -, hen', hex', hback⟩ := middle_times hb hpart hl hen hex (entry_ne_exit hl.1)
  have hcr := (hpart.2.2.2.2.2.1 l hl).2.1
  have hin : ∀ t ∈ Icc t₀ t₁, pt (lineArc b.pos t) ∈ closure l.room := by
    intro t ht'
    have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [hen', hex', (between_eq hb ht₀ ht₁ ht).1]; exact ⟨_, ⟨t, ht', rfl⟩, rfl⟩
    rw [hcr] at h1; exact h1.2
  obtain ⟨χ, hχ⟩ := exists_trav hl.1 hb ht₀ ht₁ ht hen' hex' hin
  exact ⟨t₀, t₁, χ, hb, he, lift_ok h hl, hl.1, ht₀.1, ht₁.2, hen', hex', hback, hχ⟩

/-- **The stretch does not run along the walls.** -/
theorem dense (hc : Core a.pos b.pos) (he : b.pos = e.tipLog) (hl : l.incident a (a.translate 1)) {t₀ t₁ : ℝ} {χ : ℝ → ℝ}
    {ρ : ℝ → ℂ} {b' : Passage} (h : Trip e l b' t₀ t₁ χ ρ) (s t : ℝ) (hst : s < t) (hsub : Icc s t ⊆ timesIn l e) :
    ∃ r ∈ Ioo s t, posIn l e r ∈ H := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, τ, σ, hW⟩ := exists_walls (a := a) (c := a.translate 1) hc.lf (proper_deck hc.lf 1) hl.1 hl.2.2
  obtain ⟨s', hs, hs'⟩ := exists_between hst
  obtain ⟨t', ht, ht'⟩ := exists_between hs'
  have hIo : ∀ r ∈ Icc s' t', r ∈ Ioo s t := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht'⟩
  have hI : Icc s' t' ⊆ timesIn l e := fun r hr => hsub (Ioo_subset_Icc_self (hIo r hr))
  have hre : ∀ r ∈ Icc s' t', ∃ x : ℝ, posIn l e r = x ∧ (0 < x ∨ x < 0) := fun r hr =>
    (real_cases (Trip.pos_spec (hI hr)).1).resolve_left (hcon r (hIo r hr))
  have hcts : ContinuousOn (fun r => (posIn l e r).re) (Icc s' t') :=
    Complex.continuous_re.comp_continuousOn (h.pos_cont.mono hI)
  have hpre := isPreconnected_Icc.image _ hcts
  have hsides : (fun r => (posIn l e r).re) '' Icc s' t' ⊆ Ioi 0 ∪ Iio 0 := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx, h1⟩ := hre r hr
    show (posIn l e r).re ∈ _
    rw [hx, Complex.ofReal_re]; exact h1
  have hdis : Disjoint (Ioi (0 : ℝ)) (Iio 0) := Set.disjoint_left.2 fun x h1 h2 => lt_asymm (show (0 : ℝ) < x from h1) h2
  have hr₀ : s' ∈ Icc s' t' := ⟨le_rfl, ht.le⟩
  rcases hsides (mem_image_of_mem _ hr₀) with h0 | h0
  · have h1 := hpre.subset_left_of_subset_union isOpen_Ioi isOpen_Iio hdis hsides ⟨_, mem_image_of_mem _ hr₀, h0⟩
    have h2 : b.pos '' Icc s' t' ⊆ range a.pos := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨x, hx, -⟩ := hre r hr
      have h2 : (0 : ℝ) < x := by
        have := h1 (mem_image_of_mem _ hr)
        simp only [hx, Complex.ofReal_re] at this; exact this
      exact ⟨τ x, by rw [← hW.right x h2, ← hx, (Trip.pos_spec (hI hr)).2, he]⟩
    obtain ⟨x, y, h3, h4⟩ := N77_2Fin.sub_symm hc.lf hc.lg ht h2
    exact hc.n1 x y h3 h4
  · have h1 := hpre.subset_right_of_subset_union isOpen_Ioi isOpen_Iio hdis hsides ⟨_, mem_image_of_mem _ hr₀, h0⟩
    refine hc.n2 s' t' ht ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx, -⟩ := hre r hr
    have h2 : x < (0 : ℝ) := by
      have := h1 (mem_image_of_mem _ hr)
      simp only [hx, Complex.ofReal_re] at this; exact this
    exact ⟨σ x, by
      rw [he, ← (Trip.pos_spec (hI hr)).2, hx]; exact (hW.left x h2).symm⟩

/-- The domain of a lens does not meet the two lines. -/
theorem dom_off (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) {w : ℂ}
    (hw : w ∈ points l.dom) (t : ℝ) : w ≠ a.pos t ∧ w ≠ deck 1 (a.pos t) := by
  obtain ⟨h1, h2⟩ := dom_sub hl hw
  have x : w ∈ (range a.pos)ᶜ := by rw [← h.lf.sides.2.2.2.1]; exact Or.inl h1
  have y : w ∈ (range (deck 1 ∘ a.pos))ᶜ := by rw [← (proper_deck h.lf 1).sides.2.2.2.1]; exact Or.inr h2
  exact ⟨fun h => x ⟨t, h.symm⟩, fun h => y ⟨t, h.symm⟩⟩

/-- **The domain of a lens is closed off the two lines.** -/
theorem dom_closed (hc : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) {w : ℂ}
    (hw : w ∈ closure (points l.dom)) (h : ∀ t, w ≠ a.pos t ∧ w ≠ deck 1 (a.pos t)) : w ∈ points l.dom := by
  have hsub := dom_sub hl
  obtain ⟨x, hx, hU⟩ := hl.2.1
  obtain ⟨-, a2, a3, a4, -⟩ := hc.lf.sides
  obtain ⟨b1, -, b3, b4, -⟩ := (proper_deck hc.lf 1).sides
  have hup : w ∈ upSet a.pos := by
    have h1 : w ∈ upSet a.pos ∪ downSet a.pos := by rw [a4]; rintro ⟨t, ht⟩; exact (h t).1 ht.symm
    refine h1.resolve_right fun h2 => ?_
    obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 hw _ a2 h2
    exact Set.disjoint_left.1 a3 (hsub hy').1 hy
  have hdn : w ∈ downSet (deck 1 ∘ a.pos) := by
    have h1 : w ∈ upSet (deck 1 ∘ a.pos) ∪ downSet (deck 1 ∘ a.pos) := by
      rw [b4]; rintro ⟨t, ht⟩; exact (h t).2 ht.symm
    refine h1.resolve_left fun h2 => ?_
    obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 hw _ b1 h2
    exact Set.disjoint_left.1 b3 hy (hsub hy').2
  have hpre : IsPreconnected (points l.dom) := by rw [hU]; exact isPreconnected_connectedComponentIn
  have h3 : IsPreconnected (insert w (points l.dom)) :=
    hpre.subset_closure (subset_insert _ _) (insert_subset hw subset_closure)
  have hxd : x ∈ points l.dom := by rw [hU]; exact mem_connectedComponentIn hx
  have h4 := h3.subset_connectedComponentIn (mem_insert_of_mem _ hxd) (insert_subset
    (show w ∈ Gap a.pos (deck 1 ∘ a.pos) from ⟨hup, hdn⟩) hsub) (mem_insert _ _)
  rw [hU]; exact h4

/-- The map of the lens leaves the compact sets only near the lines or near infinity. -/
theorem lens_prop (hc : Core a.pos b.pos) (hl : l.incident a (a.translate 1))
    (hL : LiftOK l) (R m : ℕ) : ∃ N : ℕ, ∀ i : ℕ, denseSeq Hs i ∈ CompactExhaustion.choice Hs N ∨
      (R : ℝ) ≤ ‖l.liftMap (denseSeq Hs i)‖ ∨ ∃ t : ℚ, ‖l.liftMap (denseSeq Hs i) - a.pos t‖ < 1 / ((m : ℝ) + 1) ∨
        ‖l.liftMap (denseSeq Hs i) - deck 1 (a.pos t)‖ < 1 / ((m : ℝ) + 1) := by
  set d : ℝ := 1 / ((m : ℝ) + 1) with hd
  have hd0 : 0 < d := by positivity
  have hL1 : Continuous a.pos := hc.lf.cont
  have hL2 : Continuous (deck 1 ∘ a.pos) := (proper_deck hc.lf 1).cont
  let S : Set ℂ := closure (points l.dom) ∩ ({w | ‖w‖ ≤ R} ∩ ⋂ t : ℝ, {w | d ≤ ‖w - a.pos t‖ ∧
    d ≤ ‖w - deck 1 (a.pos t)‖})
  have hfar : ∀ a : ℂ, IsClosed {w : ℂ | d ≤ ‖w - a‖} := fun a =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hScl : IsClosed S := by
    refine isClosed_closure.inter ((isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun t => ?_))
    exact (hfar _).inter (hfar _)
  have hSb : S ⊆ closedBall 0 R := fun w hw => mem_closedBall_zero_iff.2 hw.2.1
  have hSc : IsCompact S := (isCompact_closedBall (0 : ℂ) (R : ℝ)).of_isClosed_subset hScl hSb
  have hSd : S ⊆ points l.dom := fun w hw => dom_closed hc hl hw.1 fun t => by
    obtain ⟨h1, h2⟩ := mem_iInter.1 hw.2.2 t
    constructor
    · rintro rfl; rw [sub_self, norm_zero] at h1; exact absurd h1 (not_le.2 hd0)
    · rintro rfl; rw [sub_self, norm_zero] at h2; exact absurd h2 (not_le.2 hd0)
  obtain ⟨N, hN⟩ := exists_level hL hSc hSd
  refine ⟨N, fun i => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  refine c1 (hN _ ⟨subset_closure (hL.maps (denseSeq Hs i).2), c2.le, mem_iInter.2 fun t => ?_⟩)
  refine Rat.denseRange_cast.induction_on (p := fun t : ℝ => d ≤ ‖l.liftMap (denseSeq Hs i) - a.pos t‖ ∧
    d ≤ ‖l.liftMap (denseSeq Hs i) - deck 1 (a.pos t)‖) t ?_ fun q => c3 q
  exact (isClosed_le continuous_const (continuous_const.sub hL1).norm).inter
    (isClosed_le continuous_const (continuous_const.sub hL2).norm)

/-- The first point of the dense sequence in the projection of a lens. -/
def idx (l : Lens) : ℕ := sInf {i | planeList i ∈ l.physical}

/-- **The map of a scaled lens is a chart.** -/
theorem chart_ok (hc : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (hs : l.scaled) (hL : LiftOK l)
    (hn : denseSeq ℂ n ∈ points l.dom) : ChartOK n (idx l) a.pos (lensF hL) := by
  have hb := proj_inj hc hl
  refine ⟨hL.diff.congr fun z hz => lensF_ext hL hz, fun z w hzw h => ?_, fun z t => dom_off hc hl (hL.maps z.2) t,
    lens_prop hc hl hL, ?_, fun i hi z h => ?_, ?_⟩
  · exact hzw (Subtype.ext (hb.injOn z.2 w.2 h))
  · obtain ⟨z, hz, h⟩ := hL.surj hn
    exact ⟨⟨z, hz⟩, h⟩
  · exact Nat.notMem_of_lt_sInf hi (h ▸ hb.mapsTo z.2 : planeList i ∈ l.physical)
  · obtain ⟨z, hz, h1, h2⟩ := hs
    exact ⟨⟨z, hz⟩, h1, h2⟩

/-- **The image of a chart is the domain of the lens.** -/
theorem image_eq (hc : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (h : ChartOK n j a.pos F)
    (hn : denseSeq ℂ n ∈ points l.dom) : range F = points l.dom := by
  have hsub := dom_sub hl
  obtain ⟨x, hx, hU⟩ := hl.2.1
  have hn' : denseSeq ℂ n ∈ range F := h.base
  have ho1 : range F ⊆ (range a.pos)ᶜ := by
    rintro _ ⟨z, rfl⟩ ⟨t, ht⟩; exact (h.off z t).1 ht.symm
  have ho2 : range F ⊆ (range (deck 1 ∘ a.pos))ᶜ := by
    rintro _ ⟨z, rfl⟩ ⟨t, ht⟩; exact (h.off z t).2 ht.symm
  refine Subset.antisymm ?_ ?_
  · have h1 : range F ⊆ Gap a.pos (deck 1 ∘ a.pos) := fun v hv =>
      ⟨(up_of_conn (range_conn F) ho1 hn').1 (hsub hn).1 hv, (up_of_conn (range_conn F) ho2 hn').2 (hsub hn).2 hv⟩
    rw [hU] at hn ⊢
    rw [connectedComponentIn_eq hn]
    exact (range_conn F).subset_connectedComponentIn hn' h1
  · have hcon : IsPreconnected (points l.dom) := by rw [hU]; exact isPreconnected_connectedComponentIn
    refine hcon.subset_of_closure_inter_subset h.open ⟨_, hn, hn'⟩ ?_
    rintro w ⟨hw, hwd⟩
    have h1 : w ∉ range a.pos := fun ⟨t, ht⟩ => (dom_off hc hl hwd t).1 ht.symm
    have h2 : w ∉ range (deck 1 ∘ a.pos) := fun ⟨t, ht⟩ => (dom_off hc hl hwd t).2 ht.symm
    obtain ⟨ε₁, he1, h1⟩ := line_far hc.lf h1
    obtain ⟨ε₂, he2, h2⟩ := line_far (proper_deck hc.lf 1) h2
    exact h.closed (lt_min he1 he2) (fun t => ⟨(min_le_left _ _).trans (h1 t), (min_le_right _ _).trans (h2 t)⟩) hw

end IGBlueprint.Lib.N77_1Fin.Lin
