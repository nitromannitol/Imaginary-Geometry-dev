import IGBlueprint.Lib.N11_4ArvSlt
import IGBlueprint.Lib.S2_N11_4LineValues

/-!
# Node 11.4, the arrival: lifting a path to the chart of the cut

* `SlitChart.exists_inv`: the chart has a continuous inverse on the alternative domain;
* `SlitChart.line_cases`: a point of the line over a point off the far levels is the end, the tip, on a bank, or beyond a mark;
* `SlitChart.rail_back`: a point of the line beyond its mark is joined to the mark along the line, over levels not nearer to the end;
* `late_off`: a path which starts on the far levels and does not come back within `5L` is not seen in the fit domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N12_2Fin (level_iff near_iff ray_unique)

variable {J : Junction} {r : Side → ℝ} {k : Key} {a : ChordData} {b ℓ : Side → ℝ}

theorem mem_dom {p : Sph} : p ∈ (acut J k)ᶜ ↔ p ∈ half ∧ p ∉ far J ∧ p ∉ k.2.trace := by
  simp only [acut, mem_compl_iff, mem_union, not_or, not_not, and_assoc]

theorem finish_mem (c : Curve) : c.finish ∈ c.trace := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
theorem start_mem (c : Curve) : c.start ∈ c.trace := mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩

theorem SlitChart.maps (C : SlitChart J r k a b ℓ) {w : Sph} (hw : w ∈ half) : a.f w ∈ (acut J k)ᶜ :=
  (show a.f '' half = (acut J k)ᶜ from C.region) ▸ mem_image_of_mem _ hw

theorem SlitChart.cont (C : SlitChart J r k a b ℓ) : ContinuousOn a.f (closure half) := C.good.2.1.2

/-- A point of the domain is seen once. -/
theorem SlitChart.dom_once (C : SlitChart J r k a b ℓ) {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half)
    (h : a.f u ∈ (acut J k)ᶜ) (e : a.f v = a.f u) : v = u :=
  C.inj u hu v hv (mem_dom.1 h).2.1 (mem_dom.1 h).2.2 e

/-- The inverse of the chart. -/
theorem SlitChart.exists_inv (C : SlitChart J r k a b ℓ) : ∃ g : Sph → Sph, ContinuousOn g (acut J k)ᶜ ∧
    ∀ p ∈ (acut J k)ᶜ, g p ∈ half ∧ a.f (g p) = p := by
  have hs : ∀ p ∈ (acut J k)ᶜ, ∃ v ∈ half, a.f v = p := fun p hp => by
    rwa [← show a.f '' half = (acut J k)ᶜ from C.region] at hp
  choose! g hg using hs
  refine ⟨g, continuousOn_iff_isClosed.2 fun S hS => ⟨a.f '' (closure half ∩ S), ?_, ?_⟩, hg⟩
  · exact ((isClosed_closure.inter hS).isCompact.image_of_continuousOn (C.cont.mono inter_subset_left)).isClosed
  · ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g p, ⟨subset_closure (hg p h2).1, h1⟩, (hg p h2).2⟩, h2⟩
    · rintro ⟨⟨v, ⟨hv, hvS⟩, e⟩, h2⟩
      refine ⟨?_, h2⟩
      have h3 : v = g p := C.dom_once (subset_closure (hg p h2).1) hv ((hg p h2).2.symm ▸ h2) (e.trans (hg p h2).2.symm)
      show g p ∈ S
      exact h3 ▸ hvS

/-! ### The line -/

theorem turn_level (e : End) {v : ℝ} (hv : v ≠ 0) : e.turn (realPt v) ∈ extendedLevel e (-Real.log |v|) := by
  have hv' : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 hv
  cases e with
  | bottom =>
    refine level_iff.2 ⟨fun h => hv' (OnePoint.coe_injective h), OnePoint.coe_ne_infty _, ?_⟩
    show (-1 : ℝ) * Real.log ‖(v : ℂ)‖ = _
    rw [norm_real, Real.norm_eq_abs, neg_one_mul]
  | top =>
    have h : End.turn .top (realPt v) = pt (-(v : ℂ)⁻¹) := exchange_pt hv'
    rw [h]
    refine level_iff.2 ⟨fun h => ?_, OnePoint.coe_ne_infty _, ?_⟩
    · exact neg_ne_zero.2 (inv_ne_zero hv') (OnePoint.coe_injective h)
    · show (1 : ℝ) * Real.log ‖-(v : ℂ)⁻¹‖ = _
      rw [norm_neg, norm_inv, norm_real, Real.norm_eq_abs, Real.log_inv, one_mul]

theorem corner_level (J : Junction) (t : Side) : corner J t ∈ extendedLevel J.e (-(20 * J.L)) := by
  have h1 : (departSide J.e t).sign * Real.exp (20 * J.L) ≠ 0 :=
    mul_ne_zero (by cases departSide J.e t <;> simp [Side.sign]) (Real.exp_pos _).ne'
  have h := turn_level J.e h1
  have h2 : |(departSide J.e t).sign * Real.exp (20 * J.L)| = Real.exp (20 * J.L) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    cases departSide J.e t <;> simp [Side.sign]
  rwa [h2, Real.log_exp] at h

/-- What a point of the line can be, if its image is not on the far levels. -/
theorem SlitChart.line_cases (hk : SlitKey J k) (C : SlitChart J r k a b ℓ) {w : Sph} (hw : w ∈ closure half) (hn : w ∉ half)
    (hf : a.f w ∉ far J) : w = pole ∨ a.f w ∈ k.2.trace ∨
      ∃ s : Side, ∃ y > b s, w = realPt (s.sign * y) ∧ a.f w ∈ (arriveSide J.e s).physicalRay := by
  rcases boundary_cases hw hn with rfl | rfl | ⟨s, y, hy, rfl⟩
  · exact Or.inr (Or.inl ((show a.f (pt 0) = k.2.start from C.launch) ▸ start_mem _))
  · exact Or.inl rfl
  · rw [ray_abs hy] at hf ⊢
    have hy0 : 0 ≤ |y| := abs_nonneg y
    rcases lt_or_ge |y| (ℓ s) with h1 | h1
    · obtain ⟨t, ht, e, -⟩ := C.bank s |y| ⟨hy0, h1⟩
      exact Or.inr (Or.inl (e ▸ mem_image_of_mem _ (Ico_subset_Icc_self ht)))
    rcases le_or_gt |y| (b s) with h2 | h2
    · exact absurd (C.middle s |y| ⟨h1, h2⟩) hf
    · exact Or.inr (Or.inr ⟨s, |y|, h2, rfl, (C.outer s |y| h2).1⟩)

theorem side_line (s : Side) : Continuous fun y : ℝ => realPt (s.sign * y) := by
  have h : Continuous fun y : ℝ => ((s.sign * y : ℝ) : ℂ) := by fun_prop
  exact OnePoint.continuous_coe.comp h

theorem side_inj {s : Side} {y y' : ℝ} (h : realPt (s.sign * y) = realPt (s.sign * y')) : y = y' := by
  have h1 : s.sign * y = s.sign * y' := ofReal_injective (OnePoint.coe_injective h)
  exact mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h1

/-- **Back to the mark along the line.** -/
theorem SlitChart.rail_back (hJ : J.OK) (hk : SlitKey J k) (C : SlitChart J r k a b ℓ) {s : Side} {y : ℝ} (hy : b s < y)
    (hf : a.f (realPt (s.sign * y)) ∉ J.e.near (-(5 * J.L))) :
    ∃ W : Set Sph, IsPreconnected W ∧ W ⊆ closure half ∧ realPt (s.sign * y) ∈ W ∧ (∃ u ∈ W, a.f u ∈ far J) ∧
      a.f '' W ⊆ (J.e.near (-(5 * J.L)))ᶜ := by
  have hL := hJ.pos
  set G : ℝ → Sph := fun y' => a.f (realPt (s.sign * y')) with hG
  have hGc : Continuous G := C.cont.comp_continuous (side_line s) fun _ => N2_9.realPt_mem_closure_half _
  set R := closure (arriveSide J.e s).physicalRay with hR
  have hray : ∀ y' ≥ b s, G y' ∈ R := fun y' hy' => by
    rcases hy'.lt_or_eq with h | h
    · exact subset_closure (C.outer s y' h).1
    · have h1 : b s ∈ closure (Ioi (b s)) := by rw [closure_Ioi]; exact self_mem_Ici
      have h2 : G (b s) ∈ closure (G '' Ioi (b s)) := hGc.continuousWithinAt.mem_closure_image h1
      rw [← h]
      exact closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact (C.outer s v hv).1) h2
  obtain ⟨h1, h2⟩ := C.outer s y hy
  -- the level of the point
  obtain ⟨D, hD, hD5⟩ : ∃ D, G y ∈ extendedLevel J.e (-D) ∧ 5 * J.L ≤ D := by
    have h0 : G y ≠ pt 0 ∧ G y ≠ pole := by
      obtain ⟨v, hv, e⟩ := h1
      have hv0 : v ≠ 0 := by rintro rfl; simp [Side.ray] at hv
      rw [show G y = realPt v from e.symm]
      exact ⟨fun h => hv0 (ofReal_injective (OnePoint.coe_injective h)), OnePoint.coe_ne_infty _⟩
    refine ⟨-(J.e.sign * level (G y)), level_iff.2 ⟨h0.1, h0.2, (neg_neg _).symm⟩, ?_⟩
    by_contra h
    exact hf (near_iff.2 (Or.inr ⟨h0.1, h0.2, by linarith [show level (a.f (realPt (s.sign * y))) = level (G y) from rfl]⟩))
  have hD20 : D ≤ 20 * J.L := by
    by_contra h
    exact level_off hD (near_sub J.e (by linarith) (not_not.1 h2))
  refine ⟨(fun y' => realPt (s.sign * y')) '' Icc (b s) y, isPreconnected_Icc.image _ (side_line s).continuousOn, ?_,
    mem_image_of_mem _ ⟨hy.le, le_rfl⟩, ⟨_, mem_image_of_mem _ ⟨le_rfl, hy.le⟩, C.middle s (b s) ⟨(C.short s).2.le, le_rfl⟩⟩, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact N2_9.realPt_mem_closure_half _
  rintro _ ⟨_, ⟨y1, hy1, rfl⟩, rfl⟩ hn
  have hb : G (b s) ∉ J.e.near (-D) := fun h => by
    have h3 : G (b s) = corner J (arriveSide J.e s) := C.mark s
    rw [h3] at h
    exact level_off (corner_level J _) (near_sub J.e (by linarith) h)
  obtain ⟨v, hv, hvD⟩ := meets_level (e := J.e) (D := D) (F := fun v => G (y1 - v)) (s := y1 - b s) (by linarith [hy1.1])
    (hGc.comp (continuous_const.sub continuous_id)).continuousOn
    (by rw [sub_zero]; exact near_sub J.e (by linarith) hn) (by rw [sub_sub_cancel]; exact hb)
  have h4 : G (y1 - v) = G y := ray_unique (hray _ (by linarith [hv.2])) (hray y hy.le) hvD hD
  have h5 := side_inj (C.inj _ (N2_9.realPt_mem_closure_half _) _ (N2_9.realPt_mem_closure_half _) h2
    (fun h => ray_line h1 (hk.half h)) h4)
  have h6 : y1 = y := le_antisymm hy1.2 (by linarith [hv.1])
  exact hf (h6 ▸ hn)

/-! ### A path from the far levels -/

/-- A set on which the fit domain does not lie. -/
def Joined (J : Junction) (a : ChordData) (w : Sph) (W : Set Sph) : Prop :=
  IsPreconnected W ∧ W ⊆ closure half ∧ w ∈ W ∧ (∃ u ∈ W, a.f u ∈ far J) ∧ a.f '' W ⊆ (J.e.near (-(5 * J.L)))ᶜ

variable {h : ℝ → Sph}

/-- Over a point of the cut on the later path. -/
theorem joined_cut (hJ : J.OK) (hk : SlitKey J k) (C : SlitChart J r k a b ℓ) {p w : Sph} (hw : w ∈ closure half) (e : a.f w = p)
    (hp : p ∈ acut J k) (h6 : p ∉ J.e.near (-(6 * J.L))) (h1 : p ∈ k.2.trace → p = k.2.finish) : ∃ W, Joined J a w W := by
  have h5 : p ∉ J.e.near (-(5 * J.L)) := fun h => h6 (near_sub J.e (by linarith [hJ.pos]) h)
  have hfar : p ∈ far J → ∃ W, Joined J a w W := fun h =>
    ⟨{w}, isPreconnected_singleton, singleton_subset_iff.2 hw, rfl, ⟨w, rfl, e ▸ h⟩, by rw [image_singleton, e]; exact singleton_subset_iff.2 h5⟩
  by_cases hF : p ∈ far J
  · exact hfar hF
  by_cases hT : p ∈ k.2.trace
  · exact hfar (h1 hT ▸ hk.finish)
  have hn : w ∉ half := fun hh => C.maps hh (e ▸ hp)
  rcases C.line_cases hk hw hn (e ▸ hF) with rfl | h | ⟨s, y, hy, rfl, -⟩
  · have h2 : p = J.e.turn (pt 0) := e.symm.trans (C.goal.trans (point_eq hJ))
    exact absurd (h2.symm ▸ point_near J _) h6
  · exact absurd (e ▸ h) hT
  · exact C.rail_back hJ hk hy (e ▸ h5)

/-- **The later path is not seen in the fit domain.** -/
theorem joined_path (hJ : J.OK) (hk : SlitKey J k) (C : SlitChart J r k a b ℓ) (hc : ContinuousOn h (Icc 0 1))
    (h0 : h 0 = k.2.finish) (h6 : ∀ u ∈ Icc (0 : ℝ) 1, h u ∉ J.e.near (-(6 * J.L)))
    (h1 : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ k.2.trace → h u = k.2.finish) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {q : Sph}
    (hq : q ∈ closure half) (e : a.f q = h u) : ∃ W, Joined J a q W := by
  by_cases hK : h u ∈ acut J k
  · exact joined_cut hJ hk C hq e hK (h6 u hu) (h1 u hu)
  have hsub : Icc 0 u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hu.2
  -- the last time on the cut
  have hS : IsCompact {v ∈ Icc 0 u | h v ∈ acut J k} := by
    have := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_acut J k)
    exact isCompact_Icc.of_isClosed_subset this fun v hv => hv.1
  obtain ⟨v₀, ⟨hv₀, hv₀K⟩, hmax⟩ := hS.exists_isGreatest
    ⟨0, ⟨le_rfl, hu.1⟩, by rw [h0]; exact Or.inr (finish_mem _)⟩
  have hlt : v₀ < u := hv₀.2.lt_of_ne fun h' => hK (h' ▸ hv₀K)
  have hfree : ∀ v ∈ Ioc v₀ u, h v ∈ (acut J k)ᶜ := fun v hv hvK =>
    absurd (hmax ⟨⟨hv₀.1.trans hv.1.le, hv.2⟩, hvK⟩) (not_le.2 hv.1)
  have hIoc : Ioc v₀ u ⊆ Icc 0 1 := fun v hv => hsub ⟨hv₀.1.trans hv.1.le, hv.2⟩
  obtain ⟨g, hgc, hg⟩ := C.exists_inv
  set W₀ := g '' (h '' Ioc v₀ u) with hW₀
  have hpre : IsPreconnected W₀ := by
    refine (isPreconnected_Ioc.image _ (hc.mono hIoc)).image _ (hgc.mono ?_)
    rintro _ ⟨v, hv, rfl⟩
    exact hfree v hv
  have hW₀h : W₀ ⊆ half := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact (hg _ (hfree v hv)).1
  have hfW : a.f '' W₀ = h '' Ioc v₀ u := by
    rw [hW₀, image_image]
    refine (image_congr fun p hp => ?_).trans (image_id' _)
    obtain ⟨v, hv, rfl⟩ := hp
    exact (hg _ (hfree v hv)).2
  have hcl : closure W₀ ⊆ closure half := closure_mono hW₀h
  have himg : a.f '' closure W₀ ⊆ h '' Icc v₀ u := by
    refine (C.cont.mono hcl).image_closure.trans (closure_minimal ?_ ?_)
    · rw [hfW]; exact image_mono Ioc_subset_Icc_self
    · exact (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc hv₀.1 hu.2))).isClosed
  obtain ⟨w, hw, hwe⟩ : h v₀ ∈ a.f '' closure W₀ := by
    have h2 : IsClosed (a.f '' closure W₀) := (isClosed_closure.isCompact.image_of_continuousOn (C.cont.mono hcl)).isClosed
    have h3 : h v₀ ∈ closure (h '' Ioc v₀ u) := by
      refine ((hc v₀ (hsub hv₀)).mono hIoc).mem_closure_image ?_
      rw [closure_Ioc hlt.ne]
      exact ⟨le_rfl, hlt.le⟩
    exact closure_minimal (hfW ▸ image_mono subset_closure) h2 h3
  obtain ⟨W, w1, w2, w3, ⟨z, hz, w4⟩, w5⟩ := joined_cut hJ hk C (hcl hw) hwe hv₀K (h6 v₀ (hsub hv₀)) (h1 v₀ (hsub hv₀))
  have hqW : q ∈ W₀ := by
    have h2 := hfree u ⟨hlt, le_rfl⟩
    have h3 := hg _ h2
    rw [C.dom_once (subset_closure h3.1) hq (h3.2.symm ▸ h2) (e.trans h3.2.symm)]
    exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hlt, le_rfl⟩)
  refine ⟨closure W₀ ∪ W, hpre.closure.union w hw w3 w1, union_subset hcl w2, Or.inl (subset_closure hqW), ⟨z, Or.inr hz, w4⟩, ?_⟩
  rw [image_union]
  refine union_subset (himg.trans ?_) w5
  rintro _ ⟨v, hv, rfl⟩ hn
  exact h6 v ⟨hv₀.1.trans hv.1, hv.2.trans hu.2⟩ (near_sub J.e (by linarith [hJ.pos]) hn)

theorem Placed.off {Q : Partition 2} (P : Placed J b Q) {w : Sph} (hw : ∃ W, Joined J Q.d w W) : w ∉ fitDom Q := by
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := hw
  exact disjoint_left.1 (P.keeps W w1 w2 w4 w5) w3

end Lib.N11_4Arv
end IGBlueprint
