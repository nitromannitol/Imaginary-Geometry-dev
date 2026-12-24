import IGBlueprint.Lib.N11_4RotBad
import IGBlueprint.Lib.N11_4FitChart
import IGBlueprint.Lib.N10_7Weights

/-!
# Node 11.4, `TrackStep`: the chord at its tip

`cut_cases`: what bounds the region of the chord is the crossing of the box and bad points. `tip_inj`: the tip has one preimage.
`tip_read`: near the tip nothing is read. `tip_arc`: a short simple arc from the tip into the region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Rot

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fix IGBlueprint.Lib.N11_4FrW IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_3Fin (I0 I1)
open IGBlueprint.Lib.N11_4F (turn_zero arrShift arrCut arrBase isComp_arrCut isClosed_arrBase arrChord_localAt_launch)

variable {J : Junction} {κ : Shape} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

/-- The crossing of the box, read from the tip backwards. -/
def crs (J : Junction) (κ : Shape) (x : ArrChord) : Curve := (x.back J κ).through (J.box κ).F.box.w

theorem back_trace (x : ArrChord) : (x.back J κ).trace = arrShift J κ x '' x.P.trace := by
  show (x.P.rev.map (arrShift J κ x)).trace = _
  rw [N6_3Fin.map_trace_of (arrShift J κ x).continuous, N14_1.trace_rev_eq]

theorem back_start (ok : x.OK J κ r N₀ B₀) : (x.back J κ).start = (x.zoomed J κ).f (pt 0) := by
  show (x.P.rev.map (arrShift J κ x)).start = _
  rw [N6_3Fin.map_start_of (arrShift J κ x).continuous, N31_6.start_rev, ← ok.tip]
  rfl

theorem crs_start (hs : R11w.Rom.Site J κ) (ok : x.OK J κ r N₀ B₀) : (crs J κ x).run 0 = (x.zoomed J κ).f (pt 0) := by
  have hE := (site_box hs).1.valid.1
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hE (x.back J κ)
  rw [← back_start ok]
  show ((J.box κ).F.box.toW (x.back J κ)).start = _
  rw [k.toW]
  exact (N11_3Fin.seg_ends (N11_3Fin.run_cont _) I0 k.T_mem).1

theorem crs_sub (hs : R11w.Rom.Site J κ) : (crs J κ x).trace ⊆ (x.back J κ).trace := by
  have hE := (site_box hs).1.valid.1
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hE (x.back J κ)
  show ((J.box κ).F.box.toW (x.back J κ)).trace ⊆ _
  rw [k.toW, N11_3Fin.seg_trace (N11_3Fin.run_cont _) I0 k.T_mem, uIcc_of_le k.T_mem.1]
  exact image_mono (Icc_subset_Icc le_rfl k.T_mem.2)

theorem cut_closed (x : ArrChord) : IsClosed (arrCut J κ x) := (arrShift J κ x).isClosedMap _ (isClosed_arrBase x)

/-- **What bounds the region.** -/
theorem cut_cases (hs : R11w.Rom.Site J κ) (ok : x.OK J κ r N₀ B₀) (hlong : LongFlanks J κ x) {p : Sph} (hp : p ∈ arrCut J κ x) :
    p ∈ (crs J κ x).trace ∨ Bad J κ p := by
  obtain ⟨w, h | h | h, rfl⟩ := hp
  · exact Or.inr (Or.inl fun h1 => h ((dilationHomeo_mem_half (Real.exp_pos _) w).1 h1))
  · obtain ⟨t, h⟩ := mem_iUnion.1 h
    exact Or.inr (flank_bad hs ok hlong t (mem_image_of_mem _ h))
  · by_cases hk : arrShift J κ x w ∈ (crs J κ x).trace
    · exact Or.inl hk
    · exact Or.inr (path_bad hs ok (by rw [back_trace]; exact mem_image_of_mem _ h) hk)

theorem crs_cut (hs : R11w.Rom.Site J κ) : (crs J κ x).trace ⊆ arrCut J κ x := by
  refine (crs_sub hs).trans ?_
  rw [back_trace]
  exact image_mono fun p hp => Or.inr (Or.inr hp)

/-- The region is off the cut. -/
theorem region_off (ok : x.OK J κ r N₀ B₀) : (x.zoomed J κ).region ⊆ (arrCut J κ x)ᶜ := by
  obtain ⟨z, -, e⟩ := isComp_arrCut ok
  rw [e]
  exact connectedComponentIn_subset _ _

/-- What is connected, off the cut, and meets the region, is in it. -/
theorem absorb (ok : x.OK J κ r N₀ B₀) {A : Set Sph} (hA : IsPreconnected A) (h : A ⊆ (arrCut J κ x)ᶜ)
    (hm : (A ∩ (x.zoomed J κ).region).Nonempty) : A ⊆ (x.zoomed J κ).region := by
  obtain ⟨z, hz, e⟩ := isComp_arrCut ok
  obtain ⟨p, hp, hpU⟩ := hm
  rw [e] at hpU ⊢
  rw [connectedComponentIn_eq hpU]
  exact hA.subset_connectedComponentIn hp h

/-- **The tip has one preimage.** -/
theorem tip_inj (ok : x.OK J κ r N₀ B₀) : ∀ v ∈ closure half, (x.zoomed J κ).f v = (x.zoomed J κ).f (pt 0) → v = pt 0 :=
  fun _ hv h => chord_unique ok.good (arrChord_localAt_launch ok) zero_mem_closure_half hv h

theorem goal_bad (ok : x.OK J κ r N₀ B₀) : Bad J κ ((x.zoomed J κ).f pole) := by
  rw [show (x.zoomed J κ).f pole = J.e.turn (pt 0) from ok.goal]
  refine Or.inl ?_
  rcases turn_zero J.e with e | e <;> rw [e]
  · rintro ⟨w, hw, e'⟩
    obtain rfl := OnePoint.coe_injective e'
    exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  · rintro ⟨w, -, e'⟩
    exact OnePoint.coe_ne_infty w e'

/-- **Near the tip nothing is read**: where a boundary value is not bad, the reading is zero. -/
theorem tip_read (hs : R11w.Rom.Site J κ) (ok : x.OK J κ r N₀ B₀) (hlong : LongFlanks J κ x)
    {ε : ℝ} (hε : 0 < ε) (hb : ∀ p ∈ closure half, ‖mob I ((x.zoomed J κ).f (pt 0)) - mob I p‖ ≤ ε → ¬ Bad J κ p) (s : Side) (y : ℝ)
    (hy : 0 ≤ y) (h : ‖mob I ((x.zoomed J κ).f (pt 0)) - mob I ((x.zoomed J κ).f (realPt (s.sign * y)))‖ ≤ ε) :
    (x.zoomed J κ).w.cum s y = 0 := by
  have hL := hs.ok.pos
  have hline : ∀ y : ℝ, realPt y ∈ closure half := N2_9.realPt_mem_closure_half
  have key : ∀ y : ℝ, 0 < y → ‖mob I ((x.zoomed J κ).f (pt 0)) - mob I ((x.zoomed J κ).f (realPt (s.sign * y)))‖ ≤ ε →
      (x.zoomed J κ).w.cum s y = 0 := by
    intro y hy h
    have h1 := hb _ (f_closure ok.good (hline _)) h
    have h2 : (x.zoomed J κ).f (realPt (s.sign * y)) ∈ J.e.near (-(20 * J.L)) := by
      by_contra h3
      exact h1 (Or.inr (Or.inl fun h4 => h3 (near_sub J.e (by linarith) h4)))
    have hray : s.sign * y ∈ s.ray := by
      show 0 < s.sign * (s.sign * y)
      cases s <;> simpa [Side.sign] using hy
    have h3 := (ok.readings s _ hray h2).2 fun h4 => by
      obtain ⟨t, h4⟩ := mem_iUnion.1 h4
      exact h1 (flank_bad hs ok hlong t ⟨_, h4, rfl⟩)
    have h4 : |s.sign * y| = y := by cases s <;> simp [Side.sign, abs_of_pos hy]
    rw [h4] at h3
    exact h3
  rcases hy.eq_or_lt with rfl | hy
  swap
  · exact key y hy h
  have h1 : ContinuousWithinAt (fun y : ℝ => mob I ((x.zoomed J κ).f (realPt (s.sign * y)))) (Ioi 0) 0 := by
    have hc : ContinuousOn (fun p => mob I ((x.zoomed J κ).f p)) (closure half) :=
      dsc_cont.comp ok.good.2.1.2 fun p hp => f_closure ok.good hp
    have h2 : Continuous fun y : ℝ => realPt (s.sign * y) := by
      show Continuous fun y : ℝ => pt ((s.sign * y : ℝ) : ℂ)
      exact OnePoint.continuous_coe.comp (by fun_prop)
    exact (hc.comp_continuous h2 fun y => hline _).continuousWithinAt
  have h2 : (fun y : ℝ => mob I ((x.zoomed J κ).f (realPt (s.sign * y)))) 0 = mob I ((x.zoomed J κ).f (pt 0)) := by
    show mob I ((x.zoomed J κ).f (pt ((s.sign * 0 : ℝ) : ℂ))) = _
    rw [mul_zero, Complex.ofReal_zero]
  have h3 := Metric.tendsto_nhdsWithin_nhds.1 h1 ε hε
  obtain ⟨δ, hδ, h3⟩ := h3
  have h4 : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨y, h5, h6⟩ := (h4.and (N10_7.eventually_cum_right (x.zoomed J κ).w s 0)).exists
  rw [← h6]
  refine key y h5.1 ?_
  have h7 := h3 (x := y) h5.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos h5.1]; exact h5.2)
  rw [h2, dist_eq_norm, norm_sub_rev] at h7
  exact h7.le

/-- **A short arc from the tip.** -/
theorem tip_arc (ok : x.OK J κ r N₀ B₀) {κ₁ : ℝ} (hκ : 0 < κ₁) :
    ∃ α : ℝ → ℂ, ContinuousOn α (Icc 0 1) ∧ InjOn α (Icc 0 1) ∧ α 0 = mob I ((x.zoomed J κ).f (pt 0)) ∧
      (∀ u ∈ Ioc (0:ℝ) 1, α u ∈ mob I '' (x.zoomed J κ).region) ∧ ∀ u ∈ Icc (0:ℝ) 1, α u ∈ ball (α 0) κ₁ := by
  set d := x.zoomed J κ with hdd
  have hd : d.good := ok.good
  set F : ℝ → ℂ := fun u => mob I (d.f (pt ((u : ℂ) * I))) with hF
  have m : ∀ u : ℝ, 0 ≤ u → pt ((u : ℂ) * I) ∈ closure half := fun u hu => mem_closure_pt.2 (by simpa using hu)
  have mi : ∀ u : ℝ, 0 < u → pt ((u : ℂ) * I) ∈ half := fun u hu => mem_half.2 (by simpa using hu)
  have hFc : ContinuousOn F (Ici 0) := by
    refine (dsc_cont.comp hd.2.1.2 fun p hp => f_closure hd hp).comp ?_ fun u hu => m u hu
    exact (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun u : ℝ => (u : ℂ) * I)).continuousOn
  have hF0 : F 0 = mob I (d.f (pt 0)) := by
    show mob I (d.f (pt (((0:ℝ) : ℂ) * I))) = _
    rw [Complex.ofReal_zero, zero_mul]
  have hFd : ∀ u : ℝ, 0 < u → F u ∈ mob I '' d.region := fun u hu => ⟨_, ⟨_, mi u hu, rfl⟩, rfl⟩
  have hzero : pt 0 ∉ half := fun h => by have := mem_half.1 h; simp at this
  have hFn : F 0 ∉ mob I '' d.region := by
    rintro ⟨p, hp, e⟩
    rw [hF0] at e
    have h2 := dsc_inj (subset_closure (hd.2.2 hp)) (f_closure hd zero_mem_closure_half) e
    exact bd_off hd zero_mem_closure_half hzero (h2 ▸ hp)
  have hFi : InjOn F (Ici 0) := by
    intro a ha b hb e
    rcases (show (0:ℝ) ≤ a from ha).eq_or_lt with ha0 | ha0 <;> rcases (show (0:ℝ) ≤ b from hb).eq_or_lt with hb0 | hb0
    · rw [← ha0, ← hb0]
    · exact (hFn (by rw [ha0, e]; exact hFd b hb0)).elim
    · exact (hFn (by rw [hb0, ← e]; exact hFd a ha0)).elim
    · have e1 := dsc_inj (f_closure hd (m a ha)) (f_closure hd (m b hb)) e
      have e2 := hd.2.1.1.2.2.1.injOn (mi a ha0) (mi b hb0) e1
      have e3 := mul_right_cancel₀ Complex.I_ne_zero (pt_inj e2)
      exact Complex.ofReal_injective e3
  obtain ⟨τ, hτ, hτb⟩ := Metric.continuousWithinAt_iff.1 (hFc 0 (mem_Ici.2 le_rfl)) κ₁ hκ
  have hτ2 : 0 < τ / 2 := by positivity
  have mt : ∀ u ∈ Icc (0:ℝ) 1, u * (τ / 2) ∈ Ici (0:ℝ) := fun u hu => mul_nonneg hu.1 hτ2.le
  refine ⟨fun u => F (u * (τ / 2)), hFc.comp (by fun_prop) mt,
    fun a ha b hb e => mul_right_cancel₀ hτ2.ne' (hFi (mt a ha) (mt b hb) e), ?_,
    fun u hu => hFd _ (mul_pos hu.1 hτ2), fun u hu => ?_⟩
  · simpa using hF0
  · have := hτb (mt u hu) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mt u hu)]
      nlinarith [hu.2])
    simpa using this

end IGBlueprint.Lib.N11_4Rot
