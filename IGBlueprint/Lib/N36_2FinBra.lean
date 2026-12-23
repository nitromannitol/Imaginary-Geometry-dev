import IGBlueprint.Lib.N36_2FinRun
import IGBlueprint.Lib.N36_2FinMch
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N20_1Interior

/-!
# Node 36.2, step `MarkStep`: the branch to a point of the half-plane

`branch_clock`: the branch is the image of the tip, with an increasing clock, and the component of the target off the past of the branch
is the image of the radial domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N33_1Fin (dh hd)

local notation "I" => unitInterval

/-- The radial path converges to its target. -/
def Good (r : Radial) : Prop := r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0) ∧ Continuous r.W

/-- The tip in the clock of the unit interval. -/
def pth (r : Radial) (u : ℝ) : Sph := if u < 1 then pt (r.tip (u/(1-u)).toNNReal) else pt 0

variable {r : Radial} {y : ℂ}

theorem Good.gen (h : Good r) (t : ℝ≥0) : diskGenerated r.W t := h.2.1.2 t (by rw [h.1]; exact ENNReal.coe_lt_top)

theorem Good.tip (h : Good r) : Continuous r.tip := by
  rw [← continuousOn_univ]
  exact h.2.1.1.mono fun t _ => by show (t : ℝ≥0∞) < r.life; rw [h.1]; exact ENNReal.coe_lt_top

theorem Good.dom (h : Good r) (t : ℝ≥0) : r.dom t = connectedComponentIn (D \ r.tip '' Icc 0 t) 0 := (h.gen t).2.2.2.2.2

theorem Good.zero (h : Good r) (t : ℝ≥0) : (0:ℂ) ∈ r.dom t := by
  have hn : (connectedComponentIn (D \ r.tip '' Icc 0 t) 0).Nonempty := by
    rw [← h.dom t]
    exact ⟨_, (h.gen t).2.2.1.mapsTo (Metric.mem_ball_self one_pos)⟩
  rw [h.dom t]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hn)

theorem Good.sub (h : Good r) (t : ℝ≥0) : r.dom t ⊆ D \ r.tip '' Icc 0 t := h.dom t ▸ connectedComponentIn_subset _ _

theorem pth_lt {u : ℝ} (h : u < 1) : pth r u = pt (r.tip (u/(1-u)).toNNReal) := ite_eq_left h

theorem pth_usr (t : ℝ≥0) : pth r (usr t) = pt (r.tip t) := by
  have h1 : usr (t:ℝ) / (1 - usr (t:ℝ)) = t := usr_inv t.2
  have h2 : usr (t:ℝ) < 1 := (usr_mem t.2).2
  rw [pth_lt h2, h1, Real.toNNReal_coe]

theorem pth_one : pth r 1 = pt 0 := ite_eq_right (lt_irrefl _)

theorem Good.cont (h : Good r) : ContinuousOn (pth r) I := by
  intro u hu
  rcases hu.2.lt_or_eq with h1 | h1
  · have hev : pth r =ᶠ[𝓝 u] fun v => pt (r.tip (v/(1-v)).toNNReal) := by
      filter_upwards [Iio_mem_nhds h1] with v hv using pth_lt hv
    refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
    have hr : ContinuousAt (fun v : ℝ => v/(1-v)) u :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (ne_of_gt h1))
    exact (OnePoint.continuous_coe.comp h.tip).continuousAt.comp (continuous_real_toNNReal.continuousAt.comp hr)
  · subst h1
    have hsub : I ⊆ Iic (1:ℝ) := fun x hx => hx.2
    refine ContinuousWithinAt.mono ?_ hsub
    rw [← continuousWithinAt_Iio_iff_Iic]
    show Tendsto (pth r) (𝓝[<] 1) (𝓝 (pth r 1))
    rw [pth_one]
    have hev : pth r =ᶠ[𝓝[<] 1] fun v => pt (r.tip (v/(1-v)).toNNReal) := eventually_nhdsWithin_of_forall fun v hv => pth_lt hv
    refine Tendsto.congr' hev.symm ?_
    have hr : Tendsto (fun v : ℝ => (v/(1-v)).toNNReal) (𝓝[<] 1) atTop := tendsto_real_toNNReal_atTop.comp IGBlueprint.Lib.N1_2.tendsto_ratio
    exact ((OnePoint.continuous_coe.tendsto (0:ℂ)).comp h.2.2.1).comp hr

/-- The domains decrease strictly. -/
theorem Good.strict (h : Good r) {s t : ℝ≥0} (hst : s < t) : r.dom s ≠ r.dom t := by
  intro e
  have h1 : s + (t - s) = t := add_tsub_cancel_of_le hst.le
  have hW : Continuous (RadSew.shiftW r.W s) := h.2.2.2.comp (by fun_prop)
  refine N20_1.radialDomain_ne_D hW (tsub_pos_of_lt hst) (Subset.antisymm (fun z hz => RadSew.radialDomain_subset_D hz) fun x hx => ?_)
  have h2 := radialInv_spec (W := r.W) (T := s) (h.2.2.2.comp continuous_real_toNNReal).continuousOn hx
  have h3 : radialInv r.W s x ∈ radialDomain r.W (s + (t - s)) := by
    rw [h1]
    show _ ∈ r.dom t
    rw [← e]; exact h2.1
  have h4 := (RadSew.mem_radialDomain_add_iff.1 h3).2
  rwa [h2.2] at h4

theorem Good.nc (h : Good r) : NC (pth r) := by
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  set m := (a+b)/2 with hm
  have m1 : m < 1 := by linarith [hb.2]
  have a1 : a < 1 := by linarith [hb.2]
  have am : a < m := by linarith
  have h0 := inv_nonneg ha.1 a1
  have h1 := inv_lt am m1
  have h2 : ∀ t : ℝ≥0, a/(1-a) ≤ t → (t:ℝ) ≤ m/(1-m) → r.tip t = r.tip (a/(1-a)).toNNReal := fun t t1 t2 => by
    have h3 := usr_mem t.2
    have h4 : a ≤ usr t := by
      rcases t1.lt_or_eq with h5 | h5
      · rw [← inv_usr a1]; exact (usr_lt h0 h5).le
      · rw [← inv_usr a1, h5]
    have h5 : usr t ≤ m := by
      rcases t2.lt_or_eq with h5 | h5
      · rw [← inv_usr m1]; exact (usr_lt t.2 h5).le
      · rw [h5, inv_usr m1]
    have h6 := hn (usr t) ⟨h4, h5.trans (by linarith)⟩
    exact OnePoint.coe_injective ((pth_usr t).symm.trans (h6.trans (pth_lt a1)))
  have h3 : (a/(1-a)).toNNReal < (m/(1-m)).toNNReal := (Real.toNNReal_lt_toNNReal_iff (h0.trans_lt h1)).2 h1
  refine h.strict h3 ?_
  rw [h.dom, h.dom]
  have h4 : r.tip '' Icc 0 (a/(1-a)).toNNReal = r.tip '' Icc 0 (m/(1-m)).toNNReal := by
    refine Subset.antisymm (image_mono (Icc_subset_Icc_right h3.le)) ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t (a/(1-a)).toNNReal with h5 | h5
    · exact ⟨t, ⟨ht.1, h5⟩, rfl⟩
    · refine ⟨_, ⟨bot_le, le_rfl⟩, (h2 t (Real.toNNReal_le_iff_le_coe.1 h5) ?_).symm⟩
      have h6 : (t:ℝ) ≤ ((m/(1-m)).toNNReal : ℝ) := NNReal.coe_le_coe.2 ht.2
      rwa [Real.coe_toNNReal _ (h0.trans h1.le)] at h6
  rw [h4]

/-- **The branch in its clock.** -/
theorem branch_clock (h : Good r) (hy : y ∈ H) : ∃ E : I ≃o I, ∀ v : I, (r.path.map (diskToHalf y)).run (E v) = diskToHalf y (pth r v) := by
  have hc := N59_2Fin.continuous_diskToHalf y hy
  have hi := inj_toHalf hy
  obtain ⟨e, he⟩ := run_iso h.cont h.nc
  have he : ∀ v : I, r.path.run (e v) = pth r v := he
  have hne : r.path.start ≠ r.path.finish := (radial_end h.1 h.2.1 h.2.2.1).ne
  have n2 : NC (diskToHalf y ∘ r.path.run) := fun a ha b hb hab => by
    obtain ⟨t, ht, h1⟩ := rep_nc hne a ha b hb hab
    exact ⟨t, ht, fun h2 => h1 (hi h2)⟩
  obtain ⟨e', he'⟩ := run_iso (hc.comp (N36_2Fin.cont _)).continuousOn n2
  refine ⟨e.trans e', fun v => ?_⟩
  exact (he' (e v)).trans (congrArg _ (he v))

/-- The past of the branch. -/
theorem branch_past {E : I ≃o I} (hE : ∀ v : I, (r.path.map (diskToHalf y)).run (E v) = diskToHalf y (pth r v))
    {v : I} (hv : (v:ℝ) < 1) : Past (r.path.map (diskToHalf y)) (E v) = (fun ζ => diskToHalf y (pt ζ)) '' (r.tip '' Icc 0 ((v:ℝ)/(1-v)).toNNReal) := by
  have h0 := inv_nonneg v.2.1 hv
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpI : p ∈ I := ⟨hp.1, hp.2.trans (E v).2.2⟩
    set w := E.symm ⟨p, hpI⟩ with hw
    have h1 : w ≤ v := by rw [hw, OrderIso.symm_apply_le]; exact hp.2
    have h2 : (w:ℝ) < 1 := lt_of_le_of_lt h1 hv
    have h3 := hE w
    rw [hw, OrderIso.apply_symm_apply, ← hw, pth_lt h2] at h3
    refine ⟨_, ⟨((w:ℝ)/(1-w)).toNNReal, ⟨bot_le, Real.toNNReal_le_toNNReal ?_⟩, rfl⟩, h3.symm⟩
    rcases (show (w:ℝ) ≤ v from h1).lt_or_eq with h4 | h4
    · exact (inv_lt h4 hv).le
    · rw [h4]
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have h3 := usr_mem t.2
    have h4 : (t:ℝ) ≤ (v:ℝ)/(1-v) := by
      have : (t:ℝ) ≤ (((v:ℝ)/(1-v)).toNNReal : ℝ) := NNReal.coe_le_coe.2 ht.2
      rwa [Real.coe_toNNReal _ h0] at this
    have h5 : usr t ≤ v := by
      rcases h4.lt_or_eq with h5 | h5
      · rw [← inv_usr hv]; exact (usr_lt t.2 h5).le
      · rw [h5, inv_usr hv]
    refine ⟨E ⟨_, h3.1⟩, ⟨(E _).2.1, E.monotone (show (⟨_, h3.1⟩ : I) ≤ v from h5)⟩, ?_⟩
    exact (hE _).trans (congrArg _ (pth_usr t))

theorem toHalf_zero : diskToHalf y (pt 0) = pt y := by simp [diskToHalf, pt]

theorem toHalf_mem (hy : y ∈ H) {ζ : ℂ} (hζ : ζ ∈ D) : diskToHalf y (pt ζ) = pt (dh y ζ) ∧ dh y ζ ∈ H := by
  have h1 := N33_1Fin.one_sub_ne hζ
  exact ⟨N33_1Fin.diskToHalf_pt (fun h => h1 (by rw [h, sub_self])), N33_1Fin.dh_mem hy hζ⟩

/-- **The component of the target off the past of the branch.** -/
theorem branch_sv (h : Good r) (hy : y ∈ H) {E : I ≃o I} (hE : ∀ v : I, (r.path.map (diskToHalf y)).run (E v) = diskToHalf y (pth r v))
    {v : I} (hv : (v:ℝ) < 1) : Sv (Past (r.path.map (diskToHalf y)) (E v)) (pt y) =
      (fun ζ => diskToHalf y (pt ζ)) '' r.dom ((v:ℝ)/(1-v)).toNNReal := by
  set t := ((v:ℝ)/(1-v)).toNNReal with ht
  set b := r.path.map (diskToHalf y) with hb
  have hP := branch_past hE hv
  have hi := inj_toHalf hy
  have hoff : ∀ ζ ∈ r.dom t, diskToHalf y (pt ζ) ∈ half \ Past b (E v) := fun ζ hζ => by
    obtain ⟨h1, h2⟩ := h.sub t hζ
    obtain ⟨h3, h4⟩ := toHalf_mem hy h1
    refine ⟨h3 ▸ ⟨_, h4, rfl⟩, ?_⟩
    rw [hP]
    rintro ⟨ζ', h5, h6⟩
    exact h2 (OnePoint.coe_injective (hi h6) ▸ h5)
  have h0 : pt y ∈ half \ Past b (E v) := toHalf_zero ▸ hoff 0 (h.zero t)
  have hC := isClosed_past b (E v)
  have c := exists_cell hC (subset_closure h0.1) h0.2
  obtain ⟨N, n1, n2, n3⟩ := c.near
  rw [c.comp_eq (n3 ⟨n2, h0.1⟩)]
  refine Subset.antisymm (fun x hx => ?_) ?_
  · set C := connectedComponentIn (half \ Past b (E v)) (pt y) with hCd
    have hCs : C ⊆ half \ Past b (E v) := connectedComponentIn_subset _ _
    have h1 : IsPreconnected (pt ⁻¹' C) := isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective
      OnePoint.isOpenEmbedding_coe.isOpenMap fun x hx => by obtain ⟨w, -, e⟩ := (hCs hx).1; exact ⟨w, e⟩
    have hCH : pt ⁻¹' C ⊆ H := fun w hw => half_mem.1 (hCs hw).1
    have hne : ∀ w ∈ H, w - star y ≠ 0 := fun w hw => N33_1Fin.sub_star_ne' hy (subset_closure hw)
    have h2 : ContinuousOn (hd y) (pt ⁻¹' C) := by
      unfold N33_1Fin.hd
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => hne w (hCH hw)
    have hval : ∀ w ∈ H, hd y w ∈ D ∧ diskToHalf y (pt (hd y w)) = pt w := fun w hw => by
      have h3 := N33_1Fin.hd_mem hy hw
      exact ⟨h3, by rw [(toHalf_mem hy h3).1, N33_1Fin.dh_hd hy (hne w hw)]⟩
    have h3 : hd y '' (pt ⁻¹' C) ⊆ r.dom t := by
      rw [h.dom t]
      refine (h1.image _ h2).subset_connectedComponentIn ⟨y, mem_connectedComponentIn h0, by simp [N33_1Fin.hd]⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h4, h5⟩ := hval w (hCH hw)
      refine ⟨h4, fun h6 => (hCs hw).2 ?_⟩
      rw [hP]
      exact ⟨_, h6, h5⟩
    obtain ⟨w, hw, e⟩ := (hCs hx).1
    refine ⟨hd y w, h3 ⟨w, ?_, rfl⟩, (hval w hw).2.trans e⟩
    show pt w ∈ C
    rw [show pt w = x from e]; exact hx
  · have h1 : IsPreconnected (r.dom t) := h.dom t ▸ isPreconnected_connectedComponentIn
    have h2 : Continuous fun ζ : ℂ => diskToHalf y (pt ζ) := (N59_2Fin.continuous_diskToHalf y hy).comp OnePoint.continuous_coe
    refine (h1.image _ h2.continuousOn).subset_connectedComponentIn ⟨0, h.zero t, toHalf_zero⟩ ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hoff ζ hζ

end IGBlueprint.Lib.N36_2Fin
