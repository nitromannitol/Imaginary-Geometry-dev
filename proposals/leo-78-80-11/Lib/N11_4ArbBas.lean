import IGBlueprint.Lib.N11_4ArbDefs
import IGBlueprint.Lib.N11_4ArwLft
import IGBlueprint.Lib.N11_4ArwLst

/-!
# Node 11.4, the arrival in the new words: first facts about `ChartB` and `DomB`

Copies of the lemmas of `N11_4ArwRoot` and `N11_4ArwLft` about `ChartA`; new is `ChartB.tail`, for the use of `SidesA`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arb

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit twin)

variable {J : Junction} {Z P S : Set Sph} {r : Side → ℝ} {k : Key} {U : Set Sph} {a : ChordData} {b ℓ m : Side → ℝ}

theorem ChartB.pos (C : ChartB J Z r k U a b ℓ m) (s : Side) : 0 < b s := (C.order s).1.trans_le (C.order s).2.1

theorem ChartB.abs_mark (C : ChartB J Z r k U a b ℓ m) (s : Side) : |s.sign * b s| = b s := by
  have := C.pos s
  cases s <;> simp [Side.sign, abs_of_pos this]

/-- From its mark on a side reads the weight. -/
theorem ChartB.read (C : ChartB J Z r k U a b ℓ m) {s : Side} {y : ℝ} (h : b s ≤ y) : a.w.cum s y = r s := by
  rw [cum_eq, C.word s]
  simp [C.abs_mark s, h]

/-- Before its mark a side reads nothing. -/
theorem ChartB.read_zero (C : ChartB J Z r k U a b ℓ m) {s : Side} {y : ℝ} (h : y < b s) : a.w.cum s y = 0 := by
  rw [cum_eq, C.word s]
  simp [C.abs_mark s, not_le.2 h]

theorem ChartB.bounded (C : ChartB J Z r k U a b ℓ m) : a.bounded 1 (|r .left| + |r .right| + 1) := by
  intro s
  have h1 : |r s| ≤ |r .left| + |r .right| + 1 := by
    cases s
    · linarith [abs_nonneg (r .right)]
    · linarith [abs_nonneg (r .left)]
  refine ⟨by rw [C.word s]; simp, fun y _ => ?_⟩
  rcases lt_or_ge y (b s) with h | h
  · rw [C.read_zero h, abs_zero]; positivity
  · rwa [C.read h]

theorem ChartB.legal (C : ChartB J Z r k U a b ℓ m) (hr : ∀ s, -2 < r s) : a.w.legal := by
  refine ⟨C.good.1.1, fun s y _ => ?_⟩
  rcases lt_or_ge y (b s) with h | h
  · rw [C.read_zero h]; norm_num
  · rw [C.read h]; exact hr s

theorem ChartB.one (C : ChartB J Z r k U a b ℓ m) : a.w.atMostOne := by
  rintro s x ⟨⟨w, hw⟩, -⟩ y ⟨⟨w', hw'⟩, -⟩
  rw [C.word s] at hw hw'
  simp only [List.mem_singleton, Prod.mk.injEq] at hw hw'
  exact hw.1.trans hw'.1.symm

theorem ChartB.cl (C : ChartB J Z r k U a b ℓ m) {u : Sph} (hu : u ∈ closure half) : a.f u ∈ closure half :=
  closure_mono (show a.f '' half ⊆ half from C.good.2.2) (C.good.2.1.2.image_closure (mem_image_of_mem _ hu))

theorem ChartB.clU (C : ChartB J Z r k U a b ℓ m) {u : Sph} (hu : u ∈ closure half) : a.f u ∈ closure U := by
  have h := C.good.2.1.2.image_closure (mem_image_of_mem a.f hu)
  rwa [show a.f '' half = U from C.region] at h

/-- The end is over the pole only. -/
theorem ChartB.end_once (hk : SlitA J k) (C : ChartB J Z r k U a b ℓ m) {u : Sph} (hu : u ∈ closure half)
    (h : a.f u = J.e.turn (pt 0)) : u = pole := by
  have h0 : a.f pole = J.e.turn (pt 0) := C.goal
  refine C.inj pole pole_mem_closure_half u hu (h0 ▸ point_near J _) (h0 ▸ fun h' => ?_) (h.trans h0.symm)
  exact disjoint_left.1 hk.low h' (subset_closure (point_near J _))

theorem ChartB.cont (C : ChartB J Z r k U a b ℓ m) : ContinuousOn a.f (closure half) := C.good.2.1.2

theorem ChartB.maps (C : ChartB J Z r k U a b ℓ m) {w : Sph} (hw : w ∈ half) : a.f w ∈ U :=
  (show a.f '' half = U from C.region) ▸ mem_image_of_mem _ hw

theorem domB_sub (D : DomB J S k U) : U ⊆ (gcut J k)ᶜ := by
  obtain ⟨z, -, e⟩ := D.comp
  exact e ▸ connectedComponentIn_subset _ _

theorem startB_win (hJ : Fit J) (hk : SlitA J k) : k.2.start ∈ J.e.near (-(6 * J.L)) :=
  near_sub J.e (by linarith [hJ.pos]) (hk.start_win hJ)

theorem ChartB.ext (C : ChartB J Z r k U a b ℓ m) : Extended a.f half U := by
  have := C.good.2.1
  rwa [show a.region = U from C.region] at this

/-- The line goes to the cut. -/
theorem ChartB.line_cut (D : DomB J S k U) (C : ChartB J Z r k U a b ℓ m) {w : Sph} (hw : w ∈ closure half) (hn : w ∉ half) :
    a.f w ∈ gcut J k := by
  refine boundary_mem_cut (isClosed_gcut J k) (fun p hp => low_gcut hp) D.comp C.ext ?_ hw hn
  rw [show a.f pole = _ from C.goal]
  exact low_gcut (turn_line J.e)

/-- The inverse of the chart. -/
theorem ChartB.exists_inv (D : DomB J S k U) (C : ChartB J Z r k U a b ℓ m) : ∃ g : Sph → Sph, ContinuousOn g U ∧
    ∀ p ∈ U, g p ∈ half ∧ a.f (g p) = p ∧ ∀ v ∈ closure half, a.f v = p → v = g p := by
  have hs : ∀ p ∈ U, ∃ v ∈ half, a.f v = p := fun p hp => by
    rwa [← show a.f '' half = U from C.region] at hp
  choose! g hg using hs
  have h1 : ∀ p ∈ U, ∀ v ∈ closure half, a.f v = p → v = g p := fun p hp v hv e => by
    have hvh : v ∈ half := by
      by_contra h
      exact (domB_sub D) hp (e ▸ C.line_cut D hv h)
    exact C.ext.1.2.2.1.injOn hvh (hg p hp).1 (e.trans (hg p hp).2.symm)
  refine ⟨g, continuousOn_iff_isClosed.2 fun S hS => ⟨a.f '' (closure half ∩ S), ?_, ?_⟩, fun p hp => ⟨(hg p hp).1, (hg p hp).2, h1 p hp⟩⟩
  · exact ((isClosed_closure.inter hS).isCompact.image_of_continuousOn (C.cont.mono inter_subset_left)).isClosed
  · ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g p, ⟨subset_closure (hg p h2).1, h1⟩, (hg p h2).2⟩, h2⟩
    · rintro ⟨⟨v, ⟨hv, hvS⟩, e⟩, h2⟩
      exact ⟨show g p ∈ S from h1 p h2 v hv e ▸ hvS, h2⟩

theorem isClosed_shoreOf (J : Junction) (k : Key) (t : Side) : IsClosed (shoreOf J k t) := by
  unfold shoreOf
  split_ifs
  · exact isClosed_closure
  · exact (N11_4Rdg.shiftH J).isClosedMap _ (isClosed_trace _)

theorem side_tail (s : Side) (y : ℝ) : pole ∈ closure ((fun u : ℝ => realPt (s.sign * u)) '' Ici y) := by
  have h1 : Tendsto (fun u : ℝ => ((s.sign * u : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_abs_atTop_atTop.congr fun u => ?_
    rw [norm_real, Real.norm_eq_abs, abs_mul]
    cases s <;> simp [Side.sign]
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
  exact mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp h1)
    ((eventually_ge_atTop y).mono fun u hu => mem_image_of_mem (fun u : ℝ => realPt (s.sign * u)) hu)

/-- Beyond `m s` the line runs along the shore to the end, off the slit. -/
theorem ChartB.tail (hk : SlitA J k) (C : ChartB J Z r k U a b ℓ m) (s : Side) {y : ℝ} (hy : m s < y) :
    ∃ T : Set Sph, IsPreconnected T ∧ T ⊆ shoreOf J k (arriveSide J.e s) ∧ T ⊆ J.e.near (-(6 * J.L)) ∧ Disjoint T k.2.trace ∧
      J.e.turn (pt 0) ∈ T ∧ a.f (realPt (s.sign * y)) ∈ T := by
  set Y : Set Sph := (fun u : ℝ => realPt (s.sign * u)) '' Ici y with hY
  have hYc : Y ⊆ closure half := by rintro _ ⟨u, -, rfl⟩; exact N2_9.realPt_mem_closure_half _
  have hpY : pole ∈ closure Y := side_tail s y
  have hp : a.f pole = J.e.turn (pt 0) := C.goal
  have hYp : IsPreconnected (insert pole Y) := (isPreconnected_Ici.image _ (continuous_realPt.comp
    (continuous_const.mul continuous_id)).continuousOn).subset_closure (subset_insert _ _) (insert_subset hpY subset_closure)
  have hc : insert pole Y ⊆ closure half := insert_subset pole_mem_closure_half hYc
  have hm : ∀ u ∈ Ici y, m s < u := fun u hu => hy.trans_le hu
  have h1 : a.f '' Y ⊆ shoreOf J k (arriveSide J.e s) := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact (C.outer s u ((C.order s).2.2.trans_lt (hm u hu))).1
  have h2 : a.f pole ∈ shoreOf J k (arriveSide J.e s) := closure_minimal h1 (isClosed_shoreOf J k _)
    (((C.cont pole pole_mem_closure_half).mono hYc).mem_closure_image hpY)
  refine ⟨a.f '' insert pole Y, hYp.image _ (C.cont.mono hc), ?_, ?_, ?_, ⟨pole, mem_insert _ _, hp⟩,
    mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem _ self_mem_Ici))⟩
  · rw [image_insert_eq]; exact insert_subset h2 h1
  · rw [image_insert_eq, hp]
    refine insert_subset (point_near J _) ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact C.low s u (hm u hu)
  · rw [image_insert_eq, hp, disjoint_insert_left]
    refine ⟨fun h => disjoint_left.1 hk.low h (subset_closure (point_near J _)), disjoint_left.2 ?_⟩
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact (C.outer s u ((C.order s).2.2.trans_lt (hm u hu))).2.1

end Lib.N11_4Arb
end IGBlueprint
