import IGBlueprint.Lib.N37_4FinCht
import IGBlueprint.Lib.N37_4FinDec

/-!
# Node 37.4: the charts of two times

`tau`: the backward flow from a later time to an earlier time. `Cht.step`: it takes the position `p` at the later time to the position `p` at the
earlier time. `Cht.same`: the positions do not depend on the ray of the plane. `Mate.trans`: both together.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N29_6Fin
  IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis Psi_tip Psi_period inv_exp exp_Psi vis_val vis_of_pos inv_tip exp_mem_cl)

variable {e e' : PlaneRay} {T T' s₀ t₀ p : ℝ} {Y Y' : ℝ → ℝ}

/-- The backward flow. -/
def tau (e : PlaneRay) (T T' : ℝ) : ℂ → ℂ := coverStep (drv e T) 0 (T' - T).toNNReal

theorem tau_spec (hg : e.generated) (T T' : ℝ) : ContinuousOn (tau e T T') {z | 0 ≤ z.im} ∧ MapsTo (tau e T T') H H := by
  have hA := drv_allGen hg T
  have h1 := N23_1.radialCoverInv_spec (continuous_shiftW hA.cont 0) (hA.gen 0 ((T' - T).toNNReal - 0))
  exact ⟨h1.1, h1.2.2.2.1⟩

theorem tau_exp (hg : e.generated) (hT : T ≤ T') {z : ℂ} (hz : 0 ≤ z.im) :
    e.inv T' (pt (Complex.exp (Complex.I * z))) = e.inv T (pt (Complex.exp (Complex.I * tau e T T' z))) := by
  have h := (step_at hg T (T' - T).toNNReal).2.2 (Complex.exp (Complex.I * z)) (exp_mem_cl hz)
  rw [Real.coe_toNNReal _ (sub_nonneg.2 hT), add_sub_cancel] at h
  rw [h]
  congr 2
  unfold tau
  rw [coverStep_exp (drv_allGen hg T) hz, tsub_zero, shift_drv, NNReal.coe_zero, add_zero, ← inv_drv]
  rfl

theorem tau_psi (hg : e.generated) (hT : T ≤ T') {z : ℂ} (hz : z ∈ H) :
    Complex.exp (Psi e T (tau e T T' z)) = Complex.exp (Psi e T' z) := by
  have h1 := tau_exp hg hT (z := z) (le_of_lt hz)
  rw [inv_exp hg (vis_of_pos hg T' hz), inv_exp hg (vis_of_pos hg T ((tau_spec hg T T').2 hz))] at h1
  exact (OnePoint.coe_injective h1).symm

namespace Cht

theorem val_rgt (C : Cht e T s₀ t₀ Y) (h : Ln e) (hp : p ∈ Ioo 0 (ik s₀ T)) : e.inv T (cpt (Y p)) = pt (e.η (ck s₀ p)) := by
  obtain ⟨h1, h2, -⟩ := C.rgt p hp
  rw [← cexp_cpt, inv_exp h.fine.gen h1, h2]
  exact congrArg pt (h.exp (-1) _)

theorem val_lft (C : Cht e T s₀ t₀ Y) (h : Ln e) (hp : p ∈ Ioo (-ik t₀ T) 0) : e.inv T (cpt (Y p)) = pt (e.η (ck t₀ (-p))) := by
  obtain ⟨h1, h2, -⟩ := C.lft p hp
  rw [← cexp_cpt, inv_exp h.fine.gen h1, h2, h.fine.exp]

theorem val_zero (C : Cht e T s₀ t₀ Y) (h : Ln e) (h0 : 0 < s₀) : e.inv T (cpt (Y 0)) = pt (e.η (lt s₀)) := by
  obtain ⟨h1, h2⟩ := C.f1 h0
  rw [← cexp_cpt, inv_exp h.fine.gen h1, h2]
  exact congrArg pt (h.exp (-1) _)

theorem step (C : Cht e T s₀ t₀ Y) (C' : Cht e T' s₀ t₀ Y') (h : Ln e) (hT : T ≤ T') (hp : p ∈ pst s₀ t₀ T) (hp0 : p ≠ 0) :
    tau e T T' (Y' p) = Y p := by
  have hG := h.fine.good
  have hz0 := C.zero_mem
  have hz0' := C'.zero_mem
  -- a real point in the window with a given value
  have key : ∀ (r : ℝ), r < T → e.inv T' (cpt (Y' p)) = pt (e.η r) → (tau e T T' (Y' p)).im = 0 ∧
      e.inv T (cpt (tau e T T' (Y' p)).re) = pt (e.η r) := fun r hr hz => by
    have h1 : e.η r ∈ e.trace (T + 0) := by rw [add_zero]; exact mem_trace e hr.le
    have h2 : (tau e T T' (Y' p)).im = 0 := by
      have := bk_real hT h.fine.gen hz (u := 0) ⟨le_rfl, sub_nonneg.2 hT⟩ h1
      unfold bk at this; rwa [Real.toNNReal_zero] at this
    refine ⟨h2, ?_⟩
    have h3 := tau_exp h.fine.gen hT (z := (Y' p : ℂ)) (by simp)
    rw [cexp_cpt, hz] at h3
    rw [h3, ← cexp_cpt]
    congr 4
    exact Complex.ext (by simp) (by simp [h2])
  rcases lt_or_gt_of_ne hp0 with h0 | h0
  · have hpT := (ck_lt_iff (s := t₀) (show 0 < -p by linarith)).2 (show -p < ik t₀ T by linarith [hp.1])
    have hp' : p ∈ Ioo (-ik t₀ T') 0 := ⟨(neg_le_neg ((ik_mono t₀).monotone hT)).trans_lt hp.1, h0⟩
    have hpp : p ∈ pst s₀ t₀ T' := ⟨hp'.1, h0.trans C'.k1⟩
    obtain ⟨-, -, hl⟩ := C'.lft p hp'
    have hv := C'.val_lft h hp'
    obtain ⟨him, hin⟩ := key _ hpT hv
    have hθ : Y' p + e.U T' ∈ Ioo 0 (2 * π - e.X T') := by
      have h1 := C'.mono hpp hz0' h0
      rw [C'.force] at h1
      exact ⟨by linarith [(C'.win hpp).1], by linarith⟩
    have hzc := mem_trace e hpT.le
    have h1 := hit_lower hG hT hv hzc (fun s hs hs' => hl s (hpT.trans hs) hs') hθ
    have h2 : gapAt (drv e T) (T' - T).toNNReal (Y' p) 0 = (tau e T T' (Y' p)).re + e.U T := by
      unfold gapAt tau drv; simp
    have h3 : gapAt (drv e T) (T' - T).toNNReal (Y' p) 0 ≠ 0 := fun h3 => by
      refine hl T hpT hT ((hit_iff hG hT hv hzc).1 ⟨0, by rw [h3]; simp⟩)
    rw [h2] at h1 h3
    have h4 := h1.1.lt_of_ne h3.symm
    have h5 : (tau e T T' (Y' p)).re ∈ Ioo (-e.U T) (-e.U T + 2 * π) := ⟨by linarith, by linarith [h1.2, (X_mem h.fine.gen T).1]⟩
    rw [← C.img] at h5
    obtain ⟨q, hq, hqe⟩ := h5
    have hq0 : q < 0 := by
      refine (C.mono.lt_iff_lt hq hz0).1 ?_
      rw [hqe, C.force]; linarith [h1.2]
    have hq' : q ∈ Ioo (-ik t₀ T) 0 := ⟨hq.1, hq0⟩
    have hqT := (ck_lt_iff (s := t₀) (show 0 < -q by linarith)).2 (show -q < ik t₀ T by linarith [hq.1])
    rw [← hqe, C.val_lft h hq'] at hin
    have h6 := OnePoint.coe_injective hin
    have h7 : ck t₀ (-q) = ck t₀ (-p) := by
      rcases lt_trichotomy (ck t₀ (-q)) (ck t₀ (-p)) with h8 | h8 | h8
      · exact absurd h6.symm ((C.lft q hq').2.2 _ h8 hpT.le)
      · exact h8
      · exact absurd h6 ((C.lft p ⟨hp.1, h0⟩).2.2 _ h8 hqT.le)
    have h8 := neg_injective ((ck_mono t₀).injOn (show -q ∈ Ioi 0 by simpa using hq0) (show -p ∈ Ioi 0 by simpa using h0) h7)
    have h9 : ((tau e T T' (Y' p)).re : ℂ) = Y p := by rw [← hqe, h8]
    rw [← h9]; exact Complex.ext (by simp) (by simp [him])
  · have hpT := (ck_lt_iff (s := s₀) h0).2 hp.2
    have hp' : p ∈ Ioo 0 (ik s₀ T') := ⟨h0, hp.2.trans_le ((ik_mono s₀).monotone hT)⟩
    have hpp : p ∈ pst s₀ t₀ T' := ⟨by linarith [C'.k2], hp'.2⟩
    obtain ⟨-, -, hl⟩ := C'.rgt p hp'
    have hv := C'.val_rgt h hp'
    obtain ⟨him, hin⟩ := key _ hpT hv
    have hθ : Y' p + e.U T' ∈ Ioo (2 * π - e.X T') (2 * π) := by
      have h1 := C'.mono hz0' hpp h0
      rw [C'.force] at h1
      exact ⟨by linarith, by linarith [(C'.win hpp).2]⟩
    have hzc := mem_trace e hpT.le
    have h1 := hit_upper hG hT hv hzc (fun s hs hs' => hl s (hpT.trans hs) hs') hθ
    have h2 : gapAt (drv e T) (T' - T).toNNReal (Y' p) 0 = (tau e T T' (Y' p)).re + e.U T := by
      unfold gapAt tau drv; simp
    have h3 : gapAt (drv e T) (T' - T).toNNReal (Y' p) 0 ≠ 2 * π := fun h3 => by
      refine hl T hpT hT ((hit_iff hG hT hv hzc).1 ⟨1, by rw [h3]; simp⟩)
    rw [h2] at h1 h3
    have h4 := h1.2.lt_of_ne h3
    have h5 : (tau e T T' (Y' p)).re ∈ Ioo (-e.U T) (-e.U T + 2 * π) := ⟨by linarith [h1.1, (X_mem h.fine.gen T).2], by linarith⟩
    rw [← C.img] at h5
    obtain ⟨q, hq, hqe⟩ := h5
    have hq0 : 0 < q := by
      refine (C.mono.lt_iff_lt hz0 hq).1 ?_
      rw [hqe, C.force]; linarith [h1.1]
    have hq' : q ∈ Ioo 0 (ik s₀ T) := ⟨hq0, hq.2⟩
    have hqT := (ck_lt_iff (s := s₀) hq0).2 hq.2
    rw [← hqe, C.val_rgt h hq'] at hin
    have h6 := OnePoint.coe_injective hin
    have h7 : ck s₀ q = ck s₀ p := by
      rcases lt_trichotomy (ck s₀ q) (ck s₀ p) with h8 | h8 | h8
      · exact absurd h6.symm ((C.rgt q hq').2.2 _ h8 hpT.le)
      · exact h8
      · exact absurd h6 ((C.rgt p ⟨h0, hp.2⟩).2.2 _ h8 hqT.le)
    have h9 : ((tau e T T' (Y' p)).re : ℂ) = Y p := by rw [← hqe, (ck_mono s₀).injOn hq0 h0 h7]
    rw [← h9]; exact Complex.ext (by simp) (by simp [him])

/-- **The positions do not depend on the ray of the plane.** -/
theorem same (C : Cht e T s₀ t₀ Y) (C' : Cht e' T s₀ t₀ Y') (h : Ln e) (h' : Ln e') (La : Lst e T s₀ t₀) (hi : e.inv T = e'.inv T)
    (hF : ∀ t ≤ T, e.tipLog t = e'.tipLog t) (hp : p ∈ pst s₀ t₀ T) (hp0 : p ≠ 0) : Y' p = Y p := by
  have hP : Psi e T = Psi e' T := by funext y; unfold Psi; rw [hi]
  have hη : e.η T = e'.η T := by rw [← h.fine.exp, ← h'.fine.exp, hF T le_rfl]
  have hU : e'.U T = e.U T := by
    have h1 := inv_tip h'.fine.gen T
    rw [← hi, ← hη] at h1
    have h2 := access_unique h.fine.good T (cis_mem_circle _) h1
    rw [cis_w] at h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : ((-e'.U T : ℝ) : ℂ) = ((-e.U T : ℝ) : ℂ) + 2 * π * (k : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero ?_
      rw [hk]; ring
    have h4 := Psi_tip e' T
    rw [h3, ← hP, Psi_period, Psi_tip, ← hF T le_rfl, sub_eq_self] at h4
    have h5 : (k : ℂ) = 0 := by
      have : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact (mul_eq_zero.1 h5).resolve_left this
      · exact absurd h5 Complex.I_ne_zero
    rw [h5, mul_zero, add_zero] at h3
    exact neg_injective (Complex.ofReal_injective h3)
  have hw := C'.win hp
  rw [hU] at hw
  rcases lt_or_gt_of_ne hp0 with h0 | h0
  · have hp' : p ∈ Ioo (-ik t₀ T) 0 := ⟨hp.1, h0⟩
    have hpT := (ck_lt_iff (s := t₀) (show 0 < -p by linarith)).2 (show -p < ik t₀ T by linarith [hp.1])
    obtain ⟨h1, h2, -⟩ := C'.lft p hp'
    refine C.uniq_lft h La hp' hw (fun h3 => h'.fine.ne _ (OnePoint.coe_injective ((C'.val_lft h' hp').symm.trans (hi ▸ h3)))) ?_
    rw [hP, h2, hF _ hpT.le]
  · have hp' : p ∈ Ioo 0 (ik s₀ T) := ⟨h0, hp.2⟩
    have hpT := (ck_lt_iff (s := s₀) h0).2 hp.2
    obtain ⟨h1, h2, -⟩ := C'.rgt p hp'
    refine C.uniq_rgt h La hp' hw (fun h3 => h'.fine.ne _ (OnePoint.coe_injective ((C'.val_rgt h' hp').symm.trans (hi ▸ h3)))) ?_
    rw [hP, h2, hF _ hpT.le]

end Cht
end IGBlueprint.Lib.N37_4Fin
