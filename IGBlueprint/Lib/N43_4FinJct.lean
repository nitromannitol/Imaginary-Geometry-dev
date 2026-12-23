import IGBlueprint.Lib.N43_4FinJmw
import IGBlueprint.Lib.N42_1FinMWord
import InteractingSLE.Spec.Supplement.SB4RSymState

/-!
# Node 43.4: the jumps of the cut word at the images of earlier contacts

`jump_cut`: let a stage of the word `w` have a contact `c` at a time up to `t`, and let the inverse chart at the time `t` have the value
`c` at the real point `x`. Then the jump of the cut word at `x` is above `-2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N15_1M
open QuantumZipper (H fwdMapInv)

/-- A visited real point is swallowed. -/
theorem dead_of_visit {U : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0) {T t r : ℝ} {η : ℝ → ℂ} (hη : IsLoewnerTraceLT U T η)
    (hr : 0 ≤ r) (hrt : r ≤ t) (htT : t < T) (hi : InjOn η (Icc 0 r)) {c : ℝ} (hc : η r = c) : ¬ Alive U c t := by
  intro ha
  have hc0 : 0 < c := by
    have := alive_zero_iff.1 (ha.mono (hr.trans hrt))
    rwa [hU0, sub_zero] at this
  have hr0 : 0 < r := hr.lt_of_ne fun e => by
    rw [← e, hη.1] at hc
    exact hc0.ne (by exact_mod_cast hc)
  have h1 := (Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hU hU0 hη hr0 (hrt.trans_lt htT) hc0 hc
    (fun s hs h => hs.2.ne (hi ⟨hs.1, hs.2.le⟩ ⟨hr, le_rfl⟩ (h.trans hc.symm))) c).2 le_rfl
  exact dead_of_collision hU hr h1 (ha.mono hrt)

/-- The inverse chart of the reflected driver. -/
theorem lim_reflect {U : ℝ → ℝ} {t x c : ℝ} (ht : 0 ≤ t) (h : Tendsto (fwdMapInv U t) (𝓝[H] (x : ℂ)) (𝓝 (c : ℂ))) :
    Tendsto (fwdMapInv (-U) t) (𝓝[H] ((-x : ℝ) : ℂ)) (𝓝 ((-c : ℝ) : ℂ)) := by
  have hm : Tendsto LP.reflectC (𝓝[H] ((-x : ℝ) : ℂ)) (𝓝[H] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (LP.continuous_reflectC.tendsto ((-x : ℝ) : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
      rwa [N2_8.reflectC_ofReal, neg_neg] at this
    · filter_upwards [self_mem_nhdsWithin] with z hz
      show 0 < (LP.reflectC z).im
      rw [LP.im_reflectC]; exact hz
  have h1 := (LP.continuous_reflectC.tendsto (c : ℂ)).comp (h.comp hm)
  rw [N2_8.reflectC_ofReal] at h1
  refine h1.congr fun z => ?_
  show LP.reflectC (fwdMapInv U t (LP.reflectC z)) = fwdMapInv (-U) t z
  have h2 : fwdMapInv (-U) t (LP.reflectC (LP.reflectC z)) = LP.reflectC (fwdMapInv U t (LP.reflectC z)) :=
    Theorem14.SB.Lf.fwdMapInv_neg_all U ht (LP.reflectC z)
  rw [LP.reflectC_reflectC] at h2
  exact h2.symm

variable {a : Stage} {w : Word} {k k' : ℝ} {B : ℝ≥0 → ℝ}

/-- **The jumps of the cut word.** -/
theorem jump_cut (hk' : 0 < k') (hw : w.ordered) (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life)
    (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) {t r : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hr : r ≤ t) {x c : ℝ}
    (hc : a.η r = c) (hF : Tendsto (a.unzip t) (𝓝[H] (x : ℂ)) (𝓝 (c : ℂ))) (e : ℝ) : -2 < jmp k' (a.reword w t) e x := by
  obtain ⟨T, hT, hTL⟩ := exists_real_btwn_of_lt ht
  set U := frozenDrive a.W T with hUdef
  have hT0 : 0 ≤ T := t.coe_nonneg.trans hT.le
  have hU : Continuous U := continuous_frozenDrive_of_lt hp.2.2.2.1 hTL
  have hU0 : U 0 = 0 := by rw [show U 0 = a.W 0 from frozenDrive_zero hT0, hp.1]
  have hUr : ∀ s : ℝ≥0, (s : ℝ) ≤ T → U s = a.W s := fun s hs => by
    rw [show U s = a.W (s : ℝ).toNNReal from frozenDrive_eq ⟨s.coe_nonneg, hs⟩, Real.toNNReal_coe]
  have hη : IsLoewnerTraceLT U T (fun s => a.η s.toNNReal) := hg.1.isLoewnerTraceLT hTL
  have hinv : fwdMapInv U t = a.unzip t := fwdMapInv_eq_of_eqOn t.coe_nonneg hT fun s hs => frozenDrive_eq hs
  have hR : ∀ s : ℝ≥0, (s : ℝ) ≤ T → ∀ j, a.toDrive.right w j s = rightImg U (w.xR j) s :=
    fun s hs => Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp hTL hs
  have hL : ∀ s : ℝ≥0, (s : ℝ) ≤ T → ∀ i, a.toDrive.left w i s = -rightImg (-U) (-w.xL i) s :=
    fun s hs => Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp hTL hs
  have hready : ∀ s : ℝ≥0, s ≤ t → ∀ c : Side, -2 < (a.reword w s).cum c 0 := fun s hs =>
    (N42_1Fin.ready_iff.1 (ready_reword_of_path hp ((ENNReal.coe_le_coe.2 hs).trans_lt ht))).2
  have ho : (a.reword w t).ordered := (ready_reword_of_path hp ht).1
  have hinj : InjOn (fun s : ℝ => a.η s.toNNReal) (Icc 0 (r : ℝ)) := fun s hs s' hs' h => by
    have hl : ∀ {u : ℝ}, u ∈ Icc 0 (r : ℝ) → ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun hu =>
      (ENNReal.coe_le_coe.2 ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans hr)).trans_lt ht
    have h1 := congrArg ((↑) : ℝ≥0 → ℝ) (hi (hl hs) (hl hs') h)
    rwa [Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ hs'.1] at h1
  have hcl : ∀ y : ℝ, ((y : ℝ) : ℂ) ∈ closure H := fun y => by
    show _ ∈ closure QuantumZipper.H
    rw [closure_H]; show (0 : ℝ) ≤ ((y : ℝ) : ℂ).im; simp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · -- the left side, by reflection
    have hU' : Continuous (-U) := hU.neg
    have hU0' : (-U) 0 = 0 := by simp [hU0]
    have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
    have hB := hη'.hasBdryLimits hU' hU0' t.coe_nonneg hT
    have hF' : extendFrom H (fwdMapInv (-U) t) ((-x : ℝ) : ℂ) = ((-c : ℝ) : ℂ) :=
      extendFrom_eq (hcl _) (lim_reflect t.coe_nonneg (by rw [hinv]; exact hF))
    have hd : ¬ Alive (-U) (-c) t := dead_of_visit hU' hU0' hη' r.coe_nonneg (NNReal.coe_le_coe.2 hr) hT
      (fun s hs s' hs' h => hinj hs hs' (by
        have := congrArg LP.reflectC h
        simpa only [LP.reflectC_reflectC] using this)) (by
        show LP.reflectC (a.η (r : ℝ).toNNReal) = _
        rw [Real.toNNReal_coe, hc, N2_8.reflectC_ofReal])
    have hval : ∀ i, |a.toDrive.left w i t - a.W t| = rightImg (-U) (-w.xL i) t - (-U) t := fun i => by
      have h1 := le_rightImg hU' (-w.xL i) t.coe_nonneg
      have h2 : (-U) t = -U t := rfl
      rw [hL t hT.le i, ← hUr t hT.le, abs_of_nonpos (by linarith)]
      linarith
    have hge : ∀ i, -x ≤ rightImg (-U) (-w.xL i) t - (-U) t := fun i => not_lt.1 fun h =>
      none_below hU' hU0' t.coe_nonneg hB (neg_nonneg.2 (hw.2.1 i)) hF' hd h
    refine jump_left hk' ho hx (fun m hm => ?_) ?_
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
      have h1 := hge (Fin.cast length_left_rw i)
      show (a.reword w t).xL i ≤ x
      have h2 := hval (Fin.cast length_left_rw i)
      rw [← xL_rw, abs_of_nonpos (ho.2.1 i)] at h2
      linarith
    · have h1 := mass_right (ρ := w.ρL) hU' hU0' t.coe_nonneg hB (fun i => neg_nonneg.2 (hw.2.1 i)) hF' hd fun s hs => by
        have h2 := hready ⟨s, hs.1⟩ hs.2 .left
        refine h2.trans_eq ((N4_6TipClass.cum_left_open a w ⟨s, hs.1⟩).trans ?_)
        refine (Finset.sum_congr rfl fun i _ => ?_)
        have h3 := hL ⟨s, hs.1⟩ (hs.2.trans hT.le) i
        have h4 := hUr ⟨s, hs.1⟩ (hs.2.trans hT.le)
        refine if_congr ?_ rfl rfl
        rw [h3, ← h4]
        show -rightImg (-U) (-w.xL i) s = U s ↔ rightImg (-U) (-w.xL i) s = -U s
        exact neg_eq_iff_eq_neg
      rw [N15_3H.cum_reword_left]
      refine h1.trans_eq (Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl)
      rw [hval i, abs_of_neg hx]
      exact ⟨fun h => h.le, fun h => le_antisymm h (hge i)⟩
  · exact jump_open hk' ho (hready t le_rfl .left) (hready t le_rfl .right)
  · have hB := hη.hasBdryLimits hU hU0 t.coe_nonneg hT
    have hF' : extendFrom H (fwdMapInv U t) (x : ℂ) = (c : ℂ) := extendFrom_eq (hcl _) (by rw [hinv]; exact hF)
    have hd : ¬ Alive U c t := dead_of_visit hU hU0 hη r.coe_nonneg (NNReal.coe_le_coe.2 hr) hT hinj (by
      show a.η (r : ℝ).toNNReal = _; rw [Real.toNNReal_coe, hc])
    have hR0 : ∀ j, a.W t ≤ a.toDrive.right w j t := fun j => by
      rw [hR t hT.le j, ← hUr t hT.le]; exact le_rightImg hU _ t.coe_nonneg
    have hval : ∀ j, a.toDrive.right w j t - a.W t = rightImg U (w.xR j) t - U t := fun j => by rw [hR t hT.le j, ← hUr t hT.le]
    have hge : ∀ j, x ≤ rightImg U (w.xR j) t - U t := fun j => not_lt.1 fun h =>
      none_below hU hU0 t.coe_nonneg hB (hw.2.2.2 j) hF' hd h
    refine jump_right hk' ho hx (fun m hm => ?_) ?_
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hm
      show x ≤ (a.reword w t).xR j
      rw [xR_rw, hval]; exact hge _
    · have h1 := mass_right (ρ := w.ρR) hU hU0 t.coe_nonneg hB hw.2.2.2 hF' hd fun s hs => by
        have h2 := hready ⟨s, hs.1⟩ hs.2 .right
        refine h2.trans_eq ((N4_6TipClass.cum_right_open a w ⟨s, hs.1⟩).trans ?_)
        refine (Finset.sum_congr rfl fun j _ => ?_)
        rw [hR ⟨s, hs.1⟩ (hs.2.trans hT.le) j, ← hUr ⟨s, hs.1⟩ (hs.2.trans hT.le)]
        rfl
      rw [N15_3.cum_reword_right a w t hR0]
      refine h1.trans_eq (Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl)
      rw [hval j]
      exact ⟨fun h => h.le, fun h => le_antisymm h (hge j)⟩

end IGBlueprint.Lib.N43_4Fin
