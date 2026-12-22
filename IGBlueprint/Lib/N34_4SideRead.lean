import IGBlueprint.S34CellsData
import IGBlueprint.S32WallsData
import IGBlueprint.ContourCells
import IGBlueprint.Lib.N2_3Write
import IGBlueprint.Lib.N34_3_Future

/-!
# Reading the left side from the walls and the field off a right disk

Shared piece of `wideNoise` (node 34.3) and `bandNoise` (node 34.4). If the closure
of the window of the lens `l x` misses the left open side, then the left side curve
of the contour is one measurable function of the walls and of the field off that
window: `wallSplit` reads it from the walls and the field on the left open side, and
the latter is the restriction of the field off the window.

For `bandNoise` the separation holds: the window of the disk chosen at `w` lies in
the right open side (`onDisks`), and the two open sides are disjoint because the
contour is parametrised by area (`right_disk_sep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

/-- Restricting to `U` after restricting to a larger window `B` is restricting to `U`. -/
theorem resP_restrict (B U : Window) (hU : U ≤ B) (h : PlaneField) :
    N2_3.resP ⟨B, restrictField B h⟩ U = ⟨U, restrictField U h⟩ := by
  have key : ∀ V : Window, V = U →
      (⟨V, restrictField V (restrictField B h)⟩ : Patch) = ⟨U, restrictField U h⟩ := by
    intro V hV
    subst hV
    have e : restrictField V (restrictField B h) = restrictField V h := by
      refine DFunLike.ext _ _ fun φ => ?_
      rw [N2_3R.restrictField_apply hU, N2_3R.restrictField_apply le_top,
        N2_3R.restrictField_apply le_top]
      refine congrArg h (DFunLike.ext _ _ fun z => ?_)
      rw [N4_7.asTest_apply le_top, N4_7.asTest_apply hU, N4_7.asTest_apply le_top]
    rw [e]
  exact key (B ⊓ U) (inf_eq_right.2 hU)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The left side is read from the walls and the field off the disk. -/
theorem side_off (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (J : Measure Ω) (hJ : J ≪ P) (l : Ω → Lens)
    (hsep : ∀ᵐ x ∂J, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
      (closure (points ((l x).window z)))) :
    ∃ f : Walls × Patch → Curve, Measurable f ∧
      (fun x => (ordinaryContour k (h x)).side z .left) =ᵐ[J]
        (fun x => f (wallData L R x, offDisk (l x) z (wallSection k L h x))) := by
  obtain ⟨hA, M, _, _, hside⟩ := hs
  obtain ⟨_, a, ha, haA⟩ := hA .left
  obtain ⟨_, g, hg, hgS⟩ := (hside .left).1
  refine ⟨fun q => g (q.1, N2_3.resP q.2 (a q.1)), ?_, ?_⟩
  · exact hg.comp (measurable_fst.prodMk
      (N2_3.measurable_resP.comp (measurable_snd.prodMk (ha.comp measurable_fst))))
  · filter_upwards [hJ.ae_le haA, hJ.ae_le hgS, hsep] with x h1 h2 h3
    have hsub : (ordinaryContour k (h x)).openSide z .left ≤
        win (closure (points ((l x).window z)))ᶜ := by
      intro w hw
      show w ∈ interior (closure (points ((l x).window z)))ᶜ
      rw [isClosed_closure.isOpen_compl.interior_eq]
      exact fun hc => Set.disjoint_left.1 h3 hw hc
    have hres : N2_3.resP (offDisk (l x) z (wallSection k L h x))
        (a (wallData L R x)) =
        ⟨(ordinaryContour k (h x)).openSide z .left,
          restrictField ((ordinaryContour k (h x)).openSide z .left)
            (wallSection k L h x)⟩ := by
      have e : a (wallData L R x) = (ordinaryContour k (h x)).openSide z .left := h1
      rw [e]
      exact resP_restrict _ _ hsub _
    change _ = g (_, _)
    rw [hres]
    exact h2.symm

/-- The two open sides of an area parametrised contour are disjoint. -/
theorem openSides_disjoint {c : Contour} (hc : c.atArea) (z : ℂ) :
    Disjoint (points (c.openSide z .left)) (points (c.openSide z .right)) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  set W := points (c.openSide z .left) ∩ points (c.openSide z .right) with hW
  have hopen : IsOpen W := (c.openSide z .left).isOpen.inter (c.openSide z .right).isOpen
  set τ := c.through z with hτ
  have hsub : W ⊆ ⋃ n : ℕ, ⋃ m : ℕ, c.interval (τ-n) τ ∩ c.interval τ (τ+m) := by
    intro p hp
    have hl : pt p ∈ (c.side z .left).trace :=
      (interior_subset hp.1 : p ∈ (c.side z .left).finiteTrace)
    have hr : pt p ∈ (c.side z .right).trace :=
      (interior_subset hp.2 : p ∈ (c.side z .right).finiteTrace)
    rw [N34_3.side_trace hc.1 z .left] at hl
    rw [N34_3.side_trace hc.1 z .right] at hr
    have hl' : p ∈ c.η '' Iic τ := by
      rcases N34_3.sideRun_left c z hl with h | ⟨q, hq, e⟩
      · exact absurd h (OnePoint.coe_ne_infty p)
      · exact OnePoint.coe_injective e ▸ hq
    have hr' : p ∈ c.η '' Ici τ := by
      rcases N34_3.sideRun_right c z hr with h | ⟨q, hq, e⟩
      · exact absurd h (OnePoint.coe_ne_infty p)
      · exact OnePoint.coe_injective e ▸ hq
    obtain ⟨s, hs, rfl⟩ := hl'
    obtain ⟨t, ht, e⟩ := hr'
    obtain ⟨n, hn⟩ := exists_nat_ge (τ - s)
    obtain ⟨m, hm⟩ := exists_nat_ge (t - τ)
    have h1 : c.η s ∈ c.η '' Icc (τ-n) τ := ⟨s, ⟨by linarith, hs⟩, rfl⟩
    have h2 : c.η s ∈ c.η '' Icc τ (τ+m) := ⟨t, ⟨ht, by linarith⟩, e⟩
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, h1, h2⟩⟩
  have hnull : volume W = 0 := by
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun n => measure_iUnion_null fun m => ?_
    exact N34_3.volume_past_future hc (sub_le_self τ (Nat.cast_nonneg n))
      (le_add_of_nonneg_right (Nat.cast_nonneg m))
  exact hopen.measure_eq_zero_iff volume |>.1 hnull

/-- Containing a given point is a measurable property of a window. -/
theorem measurableSet_mem_window (w : ℂ) : MeasurableSet {V : Window | w ∈ points V} := by
  have e : {V : Window | w ∈ points V} =
      ⋃ n : ℕ, {V : Window | (Metric.ball w (1/((n:ℝ)+1)) \ points V).Nonempty}ᶜ := by
    ext V
    simp only [mem_iUnion, mem_compl_iff, mem_setOf_eq, Set.diff_nonempty, not_not]
    constructor
    · intro h
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 V.isOpen w h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n, (Metric.ball_subset_ball hn.le).trans hb⟩
    · rintro ⟨n, hn⟩
      exact hn (Metric.mem_ball_self (by positivity))
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.compl ?_
  exact MeasurableSpace.measurableSet_generateFrom
    (s := {B : Set Window | ∃ U : Set ℂ, IsOpen U ∧
      B = {V : Window | (U \ points V).Nonempty}})
    ⟨Metric.ball w (1/((n:ℝ)+1)), Metric.isOpen_ball, rfl⟩

/-- The window of the disk chosen at a point of an open side lies in that side. -/
theorem diskAt_window {c : Contour} {k : ℝ} {d : Walls} {z w : ℂ} {e : Side}
    (hg : c.onDisks k d z e) (hw : w ∈ points (c.openSide z e)) :
    points ((diskAt k d e (w-z)).window z) ⊆ points (c.openSide z e) := by
  obtain ⟨l, h1, h2, h3⟩ := hg.2.1 _ ⟨w, hw, rfl⟩
  have hwl : w ∈ points (l.window z) := by
    rw [h3]
    exact mem_connectedComponentIn hw
  obtain ⟨a, ha, haw⟩ :=
    (interior_subset hwl : w ∈ (fun x => x+z) '' l.physical)
  have hex : ∃ l : Lens, l.atWalls k d e ∧ l.scaled ∧ w-z ∈ l.physical :=
    ⟨l, h1, h2, by rw [← haw]; simpa using ha⟩
  have hspec := Classical.epsilon_spec hex
  obtain ⟨p, _, hp⟩ := (hg.2.2 _ hspec.1).2.2.1
  change points ((diskAt k d e (w-z)).window z) = _ at hp
  rw [hp]
  exact connectedComponentIn_subset _ _

/-- The area parametrisation holds almost surely. -/
theorem ae_atArea (k : ℝ) (hk : flowing k) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
    (L : Ω → Ray) (θ : ℝ)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (hl : ordinarySample P (.plane (period k)) k z θ h L) :
    ∀ᵐ x ∂P, (ordinaryContour k (h x)).atArea := by
  have hper : (Seed.flow k 0 0).r = period k := by
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ k = r^2 :=
      ⟨Real.sqrt k, Real.sqrt_pos.2 hk.1, (Real.sq_sqrt hk.1.le).symm⟩
    have hs : Real.sqrt (r^2) = r := Real.sqrt_sq hr.le
    have hlam : lam (r^2) = π / r := by
      show π / Real.sqrt (r^2) = π / r
      rw [hs]
    show (2 - r^2 + fullTurn*0/lam (r^2) + 2) * lam (r^2)
      = 2 * π * (2 / Real.sqrt (r^2) - Real.sqrt (r^2) / 2)
    rw [hlam, hs]
    field_simp
    ring
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hk
  have hrpos : 0 < period k := by
    have := N21_2.seed_r_pos hgood
    rwa [hper] at this
  have hlaw : HasLawOn P h (Background.plane (period k)).law := hl.2.1
  have hbg : (Background.plane (period k)).law = (wpField (period k)).map (fun x => x.rep) := by
    rw [← hper]
    exact N28_3.plane_background_law hgood
  have hrep : Measurable (fun x : WPField (period k) => x.rep) := N21_2.measurable_rep hrpos
  have hred : Measurable (reduceField (period k)) := N21_2.measurable_reduce _
  have hm : AEMeasurable (fun x => reduceField (period k) (h x)) P :=
    hred.comp_aemeasurable hlaw.1
  have hY : P.map (fun x => reduceField (period k) (h x)) = wpField (period k) := by
    have h1 : (P.map h).map (reduceField (period k)) =
        P.map (fun x => reduceField (period k) (h x)) :=
      AEMeasurable.map_map_of_aemeasurable hred.aemeasurable hlaw.1
    have h2 : P.map h = (wpField (period k)).map (fun x => x.rep) := hlaw.2.trans hbg
    have h3 : ((wpField (period k)).map (fun x => x.rep)).map (reduceField (period k)) =
        wpField (period k) := by
      rw [Measure.map_map hred hrep]
      conv_rhs => rw [← Measure.map_id (μ := wpField (period k))]
      congr 1
      funext x
      exact N21_2.reduce_rep hrpos x
    exact h1.symm.trans ((congrArg (Measure.map (reduceField (period k))) h2).trans h3)
  obtain ⟨hver, hae⟩ := h32_2 k hk
  have h1 : ∀ᵐ c ∂(wpField (period k)).map (planeContour k), c.atArea ∧ c.centered := hae
  have h2 := ae_of_ae_map hver.1.aemeasurable h1
  rw [← hY] at h2
  filter_upwards [ae_of_ae_map hm h2] with x hx
  exact hx.1

/-- On the event that `w` is in the right open side, the window of the right disk at
`w` has closure off the left open side. -/
theorem right_disk_sep (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
    (L R : Ω → Ray)
    (harea : ∀ᵐ x ∂P, (ordinaryContour k (h x)).atArea)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hA : Recovers P (wallData L R)
      (fun x => (ordinaryContour k (h x)).openSide z .right))
    (w : ℂ) :
    ∀ᵐ x ∂P.restrict {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)},
      Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
        (closure (points ((diskAt k (wallData L R x) .right (w-z)).window z))) := by
  obtain ⟨hZ, a, ha, haA⟩ := hA
  have hY : AEMeasurable (fun x => (ordinaryContour k (h x)).openSide z .right) P :=
    (ha.comp_aemeasurable hZ).congr haA
  have hS : NullMeasurableSet
      {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)} P :=
    hY.nullMeasurable (measurableSet_mem_window w)
  have hJ := (Measure.restrict_le_self (μ := P)
    (s := {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)})).absolutelyContinuous
  filter_upwards [ae_restrict_mem₀ hS, hJ.ae_le harea, hJ.ae_le hg] with x h1 h2 h3
  have hd := openSides_disjoint h2 z
  exact (hd.mono_right (diskAt_window (h3 .right) h1)).closure_right
    ((ordinaryContour k (h x)).openSide z .left).isOpen

end IGBlueprint.Lib.N34_4
