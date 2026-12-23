import IGBlueprint.Lib.N44_3FinDsk

/-!
# Node 44.3, DiskStep: the side of the opening

`chord`: the two arms as one arc across the unit disc. `side_eq`: inside the unit disc the side of the opening is the inside of the
Jordan curve of this arc and the circle arc through `-1`. `diskStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N44_3Fin

open IGBlueprint
open IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N44_1Fin
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn)

variable {z : SeedList} {a : Side → ℕ → Curve} {m : ℕ}

/-- The two arms in the disc. -/
def arms' (a : Side → ℕ → Curve) (m : ℕ) : Set ℂ := IGBlueprint.cayley '' (a .left m).trace ∪ IGBlueprint.cayley '' (a .right m).trace

theorem low_half (L : Legs z a) (hin : ∀ s, (a s m).openTrace ⊆ half) (s : Side) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (a s m).run t ∈ half := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, show (a s m).run 0 = pt (z m) from L.start s m]; exact L.seed_half m
  · exact hin s ⟨t, ⟨h, ht.2⟩, rfl⟩

/-- **The two arms as one arc across the unit disc.** -/
theorem chord (L : Legs z a) (hin : ∀ s, (a s m).openTrace ⊆ half) : ∃ w : ℝ → ℂ,
    IsArcFrom w (IGBlueprint.cayley (a .left m).finish) (IGBlueprint.cayley (a .right m).finish) ∧ arc w = arms' a m ∧
      arcInt w ⊆ ball 0 1 := by
  have hc := L.continuous_pro
  let w : ℝ → ℂ := fun t => if t ≤ 1 / 2 then pro (a .left m) (1 - 2 * t) else pro (a .right m) (2 * t - 1)
  have hl : ∀ {t : ℝ}, t ≤ 1 / 2 → w t = pro (a .left m) (1 - 2 * t) := fun ht => ite_eq_left ht
  have hr : ∀ {t : ℝ}, 1 / 2 ≤ t → w t = pro (a .right m) (2 * t - 1) := fun {t} ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hl le_rfl]; norm_num
      rw [L.pro_zero, L.pro_zero]
    · exact ite_eq_right (not_le.2 h)
  have hw : Continuous w := by
    refine Continuous.if_le ((hc _ _).comp (by fun_prop)) ((hc _ _).comp (by fun_prop)) continuous_id continuous_const fun t ht => ?_
    subst ht; norm_num
    rw [L.pro_zero, L.pro_zero]
  have mixed : ∀ {t u : ℝ}, 0 ≤ t → t ≤ 1 / 2 → 1 / 2 ≤ u → u ≤ 1 → w t = w u → t = u := by
    intro t u h0 h1 h2 h3 h
    rw [hl h1, hr h2] at h
    obtain ⟨-, h4, h5⟩ := L.cross' .left m m (t := 1 - 2 * t) (u := 2 * u - 1) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ h
    linarith
  refine ⟨w, ⟨hw.continuousOn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht u hu h
    rcases le_total t (1 / 2) with h1 | h1 <;> rcases le_total u (1 / 2) with h2 | h2
    · rw [hl h1, hl h2] at h
      have := L.inj_pro .left m (x₁ := 1 - 2 * t) (x₂ := 1 - 2 * u) ⟨by linarith, by linarith [ht.1]⟩
        ⟨by linarith, by linarith [hu.1]⟩ h
      linarith
    · exact mixed ht.1 h1 h2 hu.2 h
    · exact (mixed hu.1 h2 h1 ht.2 h.symm).symm
    · rw [hr h1, hr h2] at h
      have := L.inj_pro .right m (x₁ := 2 * t - 1) (x₂ := 2 * u - 1) ⟨by linarith, by linarith [ht.2]⟩
        ⟨by linarith, by linarith [hu.2]⟩ h
      linarith
  · rw [hl (by norm_num), pro_low _ (by norm_num)]; norm_num; rfl
  · rw [hr (by norm_num), pro_low _ (by norm_num)]; norm_num; rfl
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_total t (1 / 2) with h1 | h1
      · left; rw [hl h1, pro_low _ (by linarith [ht.1])]; exact ⟨_, ⟨_, ⟨by linarith, by linarith [ht.1]⟩, rfl⟩, rfl⟩
      · right; rw [hr h1, pro_low _ (by linarith [ht.2])]; exact ⟨_, ⟨_, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · refine ⟨(1 - t) / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
        rw [hl (by linarith [ht.1]), show 1 - 2 * ((1 - t) / 2) = t by ring, pro_low _ ht.2]
      · refine ⟨(1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [hr (by linarith [ht.1]), show 2 * ((1 + t) / 2) - 1 = t by ring, pro_low _ ht.2]
  · rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball_zero_iff]
    rcases le_total t (1 / 2) with h1 | h1
    · rw [hl h1, pro_low _ (by linarith [ht.1])]
      exact norm_half (low_half L hin .left ⟨by linarith, by linarith [ht.1]⟩)
    · rw [hr h1, pro_low _ (by linarith [ht.2])]
      exact norm_half (low_half L hin .right ⟨by linarith, by linarith [ht.2]⟩)

theorem cutX_ball (L : Legs z a) : cutX a m ∩ ball 0 1 ⊆ arms' a m := by
  have key : ∀ s : Side, ext (a s m) ∩ ball 0 1 ⊆ IGBlueprint.cayley '' (a s m).trace := by
    rintro s _ ⟨h | ⟨r, hr, rfl⟩, h2⟩
    · exact h
    · have h3 := mem_ball_zero_iff.1 h2
      have h4 : ‖(r : ℂ) * IGBlueprint.cayley (a s m).finish‖ = r := by
        rw [norm_mul, norm_shore (L.finish s m), Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1]), mul_one]
      have h5 : ‖(r : ℂ) * IGBlueprint.cayley (a s m).finish‖ < 1 := h3
      rw [h4] at h5
      exact absurd hr.1 (not_le.2 h5)
  rintro x ⟨h | h, h2⟩
  · exact Or.inl (key .left ⟨h, h2⟩)
  · exact Or.inr (key .right ⟨h, h2⟩)

theorem left_end (L : Legs z a) (m : ℕ) : ∃ x < 0, (a .left m).finish = realPt x := by
  obtain ⟨x, hx, h⟩ := L.finish .left m
  refine ⟨x, ?_, h.symm⟩
  have : 0 < Side.left.sign * x := hx
  simp only [Side.sign] at this; linarith

theorem right_end (L : Legs z a) (m : ℕ) : ∃ y > 0, (a .right m).finish = realPt y := by
  obtain ⟨x, hx, h⟩ := L.finish .right m
  refine ⟨x, ?_, h.symm⟩
  have : 0 < Side.right.sign * x := hx
  simp only [Side.sign] at this; linarith

/-- **The side of the opening** in the disc. -/
theorem side_eq (L : Legs z a) (hin : ∀ s, (a s m).openTrace ⊆ half) {x y : ℝ} (hx : x < 0) (hy : 0 < y)
    (hl : (a .left m).finish = realPt x) (hr : (a .right m).finish = realPt y) :
    let Γ := rp '' Icc x y ∪ arms' a m
    IsJordanCurve Γ ∧ bef a m ∩ ball 0 1 = jordanIn Γ ∧ (1 : ℂ) ∉ closure (jordanIn Γ) := by
  obtain ⟨w, hw, hwe, hwi⟩ := chord L hin
  rw [hl, hr] at hw
  change IsArcFrom w (rp x) (rp y) at hw
  obtain ⟨u, v, hu, hv, huv, hcirc, hue, h1v, h1u⟩ := circle_arcs hx hy
  have hball : jordanIn (arc u ∪ arc v) = ball 0 1 := by rw [hcirc]; exact N30_1Disk.jordanIn_sphere
  have hi' : arcInt w ⊆ jordanIn (arc u ∪ arc v) := hball.symm ▸ hwi
  obtain ⟨f1, f2, -⟩ := N30_1Disk.crosscut_faces hu hv hw huv hi'
  rw [hball] at f1
  have hJu : IsJordanCurve (arc u ∪ arc w) := isJordanCurve_arc_union hu hw (N30_1Disk.crosscut_inter hw subset_union_left hi')
  have hJv : IsJordanCurve (arc v ∪ arc w) := isJordanCurve_arc_union hv hw (N30_1Disk.crosscut_inter hw subset_union_right hi')
  have cu := InteractingSLE.WangWu.closure_jordanIn hJu
  have cv := InteractingSLE.WangWu.closure_jordanIn hJv
  obtain ⟨S, m1, m2⟩ := L.split_all m
  have b12 : ball (0 : ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  have sub : ∀ c : ℝ → ℂ, jordanIn (arc c ∪ arc w) ⊆ ball 0 1 \ arc w → jordanIn (arc c ∪ arc w) ⊆ ball 0 2 ∧
      Disjoint (jordanIn (arc c ∪ arc w)) (cutX a m) := fun c hc =>
    ⟨fun q hq => b12 (hc hq).1, disjoint_left.2 fun q hq hq' => (hc hq).2 (hwe ▸ cutX_ball L ⟨hq', (hc hq).1⟩)⟩
  have su := sub u (f1 ▸ subset_union_left)
  have sv := sub v (f1 ▸ subset_union_right)
  have e1 : jordanIn (arc u ∪ arc w) ⊆ bef a m := by
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 (show (-1 : ℂ) ∈ closure (jordanIn (arc u ∪ arc w)) from cu ▸ Or.inr (Or.inl h1u)) _ S.openB m1
    exact S.sideB (InteractingSLE.WangWu.isPreconnected_jordanIn hJu) su.1 su.2 hq' hq
  have e2 : jordanIn (arc v ∪ arc w) ⊆ aft a m := by
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 (show (1 : ℂ) ∈ closure (jordanIn (arc v ∪ arc w)) from cv ▸ Or.inr (Or.inl h1v)) _ S.openC m2
    exact S.symm.sideB (InteractingSLE.WangWu.isPreconnected_jordanIn hJv) sv.1 sv.2 hq' hq
  have harms : arms' a m ⊆ cutX a m := union_subset_union subset_union_left subset_union_left
  have hΓ : rp '' Icc x y ∪ arms' a m = arc u ∪ arc w := by rw [hue, hwe]
  show IsJordanCurve (rp '' Icc x y ∪ arms' a m) ∧ bef a m ∩ ball 0 1 = jordanIn (rp '' Icc x y ∪ arms' a m) ∧ _ ∉ closure (jordanIn (rp '' Icc x y ∪ arms' a m))
  rw [hΓ]
  refine ⟨hJu, Subset.antisymm ?_ fun q hq => ⟨e1 hq, ?_⟩, fun h => ?_⟩
  · rintro q ⟨h1, h2⟩
    have h3 : q ∉ cutX a m := by
      have : q ∈ ball (0 : ℂ) 2 \ cutX a m := S.cover ▸ Or.inl h1
      exact this.2
    have h4 : q ∈ ball (0 : ℂ) 1 \ arc w := ⟨h2, fun h => h3 (harms (hwe ▸ h))⟩
    rw [f1] at h4
    exact h4.resolve_right fun h5 => disjoint_left.1 S.disj h1 (e2 h5)
  · have : q ∈ ball (0 : ℂ) 1 \ arc w := f1 ▸ Or.inl hq
    exact this.1
  · obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h _ S.openC m2
    exact disjoint_left.1 S.disj (e1 hq') hq

/-- **DiskStep.** -/
theorem diskStep : DiskStep := by
  intro z a m L hin
  obtain ⟨x, hx, hl⟩ := left_end L m
  obtain ⟨y, hy, hr⟩ := right_end L m
  obtain ⟨hJ, hside, h1⟩ := side_eq L hin hx hy hl hr
  set Γ := rp '' Icc x y ∪ arms' a m with hΓ
  have hE : (linePiece (value (a .left m).finish).re (value (a .right m).finish).re).trace = realPt '' Icc x y := by
    rw [hl, hr]
    show (linePiece x y).trace = _
    exact (N43_3Fin.line_facts (hx.trans hy)).2.2.2
  have hcl := InteractingSLE.WangWu.closure_jordanIn hJ
  have hbd : closure (jordanIn Γ) ⊆ closedBall 0 1 :=
    closure_minimal (hside ▸ inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hA : opening (a .left m) (a .right m) = ofRound '' jordanIn Γ := by
    ext p
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨_, hside ▸ ⟨h3, mem_ball_zero_iff.2 (norm_half h2)⟩, ofRound_toRound (subset_closure h2)⟩
    · rintro ⟨q, hq, rfl⟩
      rw [← hside] at hq
      exact ⟨ofRound_mem_half hq.2, show toRound (ofRound q) ∈ _ from (toRound_ofRound q).symm ▸ hq.1⟩
  have hcA : closure (opening (a .left m) (a .right m)) = ofRound '' closure (jordanIn Γ) := by
    rw [hA]
    have hK : IsCompact (closure (jordanIn Γ)) := (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
    have hc := continuousOn_ofRound.mono hbd
    exact (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hc).isClosed).antisymm hc.image_closure
  have hinj : Function.Injective ofRound := fun p q h => by rw [← toRound_ofRound p, h, toRound_ofRound]
  have hoA : IsOpen (opening (a .left m) (a .right m)) :=
    (continuousOn_toRound.mono subset_closure).isOpen_inter_preimage N1_1.isOpen_half (L.split m).openB
  constructor
  · let G : ℂ → ℂ := QuantumZipper.CA.cayleyInv
    have hne : ∀ q ∈ closure (jordanIn Γ), q ≠ 1 := fun q hq h => h1 (h ▸ hq)
    have hpt : ∀ q ∈ closure (jordanIn Γ), pt (G q) = ofRound q := fun q hq => (ite_eq_right (hne q hq)).symm
    have hG : ContinuousOn G (closure (jordanIn Γ)) := fun q hq =>
      (QuantumZipper.CA.differentiableAt_cayleyInv (hne q hq)).continuousAt.continuousWithinAt
    have hGi : InjOn G (closure (jordanIn Γ)) := fun p hp q hq h => hinj (by rw [← hpt p hp, ← hpt q hq, h])
    have hAG : opening (a .left m) (a .right m) = pt '' (G '' jordanIn Γ) := by
      rw [hA, image_image]
      exact image_congr fun q hq => (hpt q (subset_closure hq)).symm
    have hGo : IsOpen (G '' jordanIn Γ) := by
      have : G '' jordanIn Γ = pt ⁻¹' opening (a .left m) (a .right m) := by
        rw [hAG]; exact (preimage_image_eq _ OnePoint.coe_injective).symm
      rw [this]; exact hoA.preimage OnePoint.continuous_coe
    obtain ⟨p, hp⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
    obtain ⟨i1, i2, i3⟩ := N29_5Fin.image_jordanIn hJ hG hGi hGo hp
    have h4 := N39_2Fin.jordanDisk_of i1 i2 (by
      rw [i3]
      exact (((InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure.image_of_continuousOn hG).isBounded).subset
        (image_mono subset_closure))
    rw [i3, ← hAG] at h4
    exact h4
  · have back : ∀ s : Side, ofRound '' (IGBlueprint.cayley '' (a s m).trace) = (a s m).trace := fun s => by
      rw [image_image]
      refine (image_congr fun p hp => ?_).trans (image_id _)
      exact ofRound_toRound (L.trace_cl s m hp)
    have backE : ofRound '' (rp '' Icc x y) = realPt '' Icc x y := by
      rw [image_image]
      exact image_congr fun r _ => ofRound_toRound (mem_cl r)
    rw [hoA.frontier_eq, hcA, hA, ← image_sdiff hinj, hcl, union_sdiff_left, sdiff_eq_left.2 ?_, hΓ, hE]
    · unfold arms'
      rw [image_union, image_union, backE, back, back, union_assoc]
    · exact disjoint_left.2 fun q hq hq' => hq'.1 hq

end IGBlueprint.Lib.N44_3Fin
