import IGBlueprint.Lib.N8_4FinTurn
import IGBlueprint.Lib.N8_4FinMir
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N8_1FinHit
import IGBlueprint.Lib.N5_2FinR

/-!
# Node 8.4: the first piece dies

`cum_land`: a piece that dies lands where the partial sum is at most `-2`. `die`: the first piece of
the word with bottom weight `-2 - β` and weight `2 β` at `1` lands beyond `1`, when `β < 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit sign_ne sign_opp valid_iff val_eq change_steps heights_cum cum_right_cont
  not_spot spots lam_pos pushed)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {β : ℝ}

/-! ### Words of passes -/

theorem pw_side (s : Side) {u : Wall} (hu : u.valid) :
    (passWord k s u).atSide s = (0, -2 + u.bottom) :: u.steps.map (fun x => (s.sign * x.1, x.2)) ∧
      (passWord k s u).atSide s.opp = [(0, avoid k)] := by
  unfold passWord
  rw [change_steps hu]
  cases s <;> exact ⟨rfl, rfl⟩

theorem pw_cum (s : Side) {u : Wall} (hu : u.valid) {r : ℝ} (hr : 0 ≤ r) :
    (passWord k s u).cum s r = -2 + u.val r ∧ (passWord k s u).cum s.opp r = avoid k := by
  obtain ⟨h1, h2⟩ := pw_side (k := k) s hu
  rw [N14_1.cum_list', N14_1.cum_list', h1, h2, val_eq]
  constructor
  · simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, abs_zero, hr, ite_true]
    rw [add_assoc]
    congr 3
    refine List.map_congr_left fun m hm => ?_
    rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul,
      abs_of_pos (((valid_iff u).1 hu).2 m hm)]
  · simp [hr]

theorem pw_ready (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) :
    (passWord k s u).ready ↔ 0 < u.bottom := by
  constructor
  · intro h
    have := cum_of_ready h s
    rw [(pw_cum s hu le_rfl).1, val_zero hu] at this
    linarith
  · intro h
    refine N5_2Fin.ready_of_cum (N7_3Fin.passWord_ordered hu) fun σ => ?_
    have h1 := pw_cum (k := k) s hu (le_refl (0 : ℝ))
    have h2 : -2 < (passWord k s u).cum s 0 := by rw [h1.1, val_zero hu]; linarith
    have h3 : -2 < (passWord k s u).cum s.opp 0 := by
      rw [h1.2]; unfold avoid; linarith [hk.1]
    cases s <;> cases σ <;> assumption

theorem cb_valid {u : Wall} (hu : u.valid) {a : ℝ} (h0 : 0 < a) (h : ∀ m ∈ u.steps, a < m.1) :
    (u.changeBottom a).valid := by
  rw [valid_iff] at hu ⊢
  refine ⟨List.pairwise_cons.2 ⟨fun m hm => h m hm, hu.1⟩, fun m hm => ?_⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact h0
  · exact hu.2 m hm

theorem cb_val {u : Wall} {a : ℝ} (h : ∀ m ∈ u.steps, a < m.1) (x : ℝ) :
    (x < a → (u.changeBottom a).val x = -u.bottom) ∧ (a ≤ x → (u.changeBottom a).val x = u.val x) := by
  rw [val_eq, val_eq]
  simp only [Wall.changeBottom, List.map_cons, List.sum_cons]
  constructor
  · intro hx
    have : (u.steps.map fun m => if m.1 ≤ x then m.2 else 0) = u.steps.map fun _ => (0 : ℝ) :=
      List.map_congr_left fun m hm => ite_eq_right (not_le.2 (hx.trans (h m hm)))
    rw [this, ite_eq_right (not_le.2 hx)]
    simp
  · intro hx
    rw [ite_eq_left hx]
    ring

/-! ### Partial sums at the root -/

theorem cum_root (hk : 0 < k) {w : Word} (hw : w.ordered) (s : Side) {c : ℝ}
    (h : ∃ᶠ r in 𝓝[>] (0 : ℝ), w.heights k (s.sign * r) = s.sign * lam k * (1 + c)) : w.cum s 0 = c := by
  have h5 : ((fun r : ℝ => s.sign * r) ⁻¹' (spots w s : Set ℝ)).Finite :=
    (Finset.finite_toSet _).preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne s) e
  obtain ⟨z, h1, h2, h3, h4⟩ := (h.and_eventually ((cum_right_cont hw s 0).and
    (((off_finite h5 0).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
  have h6 : (0 : ℝ) < z := h4
  have h8 : 0 < s.sign * (s.sign * z) := by rw [ss]; exact h6
  rw [heights_cum hw s h8 (not_spot (h3 h6.ne')), ss, h2] at h1
  linarith [mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk).ne') h1]

/-- **A piece that dies lands beyond the allowed partial sums.** -/
theorem cum_land (hk : ordinary k) {w : Word} (hw : w.ordered) {a : Stage} (ha : Fit s w a)
    (hl : a.life ≠ ⊤) {x : ℝ} {A : ℝ ≃o ℝ} (hA : Ax s (a.zipChart a.life.toNNReal) x a.path A) :
    w.cum s (s.sign * x) ≤ -2 := by
  obtain ⟨x', Sa, wa, ho⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  have hx : x' = x := by
    have h1 := hA.real 0 (.inl (by simp))
    rw [show realPt 0 = pt 0 from rfl, Sa.zero, hA.zero] at h1
    exact N7_3Fin.realPt_inj h1
  subst hx
  by_contra hc
  rw [not_le] at hc
  refine (ha.dies (lt_top_iff_ne_top.2 hl)).thr (N5_2Fin.ready_of_cum (ho hw) fun σ => ?_)
  obtain ⟨S, hS, h1⟩ := heights_ax Sa hA k hw
  have ho' := ho hw
  rw [wa] at ho' ⊢
  have hAc : Tendsto (fun r : ℝ => A (σ.sign * r)) (𝓝[>] 0) (𝓝 x') := by
    have h2 : Tendsto (fun r : ℝ => A (σ.sign * r)) (𝓝 0) (𝓝 (A (σ.sign * 0))) :=
      (A.continuous.comp (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, hA.zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hSf : ∀ᶠ r in 𝓝[>] (0 : ℝ), σ.sign * r ∉ S := by
    have h5 : ((fun r : ℝ => σ.sign * r) ⁻¹' S).Finite :=
      hS.preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne σ) e
    filter_upwards [(off_finite h5 0).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h1 h2
    exact h1 (ne_of_gt h2)
  by_cases hσ : σ = s
  · subst hσ
    rw [cum_root hk.1 ho' σ (c := w.cum σ (σ.sign * x'))]
    · exact hc
    · have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), w.cum σ (σ.sign * A (σ.sign * r)) = w.cum σ (σ.sign * x') ∧
          A (σ.sign * r) ∉ (spots w σ : Set ℝ) := by
        have h4 : Tendsto (fun r : ℝ => σ.sign * A (σ.sign * r)) (𝓝[>] 0) (𝓝[>] (σ.sign * x')) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hAc.const_mul _, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with r hr
          have := (sign_mv (T := A) σ (σ.sign * r) 0).not.2 (by rw [ss, mul_zero]; exact not_le.2 hr)
          rw [hA.zero, not_le] at this
          exact this
        have h5 : ((fun r : ℝ => σ.sign * r) ⁻¹' (spots w σ : Set ℝ)).Finite :=
          (Finset.finite_toSet _).preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne σ) e
        have h6 : ∀ᶠ z in 𝓝[>] (σ.sign * x'), w.cum σ z = w.cum σ (σ.sign * x') ∧
            σ.sign * z ∉ (spots w σ : Set ℝ) := by
          filter_upwards [cum_right_cont hw σ (σ.sign * x'),
            (off_finite h5 (σ.sign * x')).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h1 h2 h3
          exact ⟨h1, h2 (ne_of_gt h3)⟩
        filter_upwards [h4.eventually h6] with r hr
        rw [ss] at hr
        exact hr
      refine Eventually.frequently ?_
      filter_upwards [h3, hSf, self_mem_nhdsWithin, (hAc.const_mul σ.sign).eventually
        (lt_mem_nhds hA.pos)] with r h4 h5 h6 h7
      rw [(h1 _ h5).1 (.inl (by rw [ss]; exact h6)), heights_cum hw σ h7 (not_spot h4.2), h4.1]
  · have hσs : σ.sign = -s.sign := by cases σ <;> cases s <;> simp_all [Side.sign]
    rw [cum_root hk.1 ho' σ (c := 0)]
    · norm_num
    · refine Eventually.frequently ?_
      filter_upwards [hSf, self_mem_nhdsWithin, (hAc.const_mul s.sign).eventually
        (lt_mem_nhds hA.pos)] with r h5 h6 h7
      have h8 : (0 : ℝ) < r := h6
      rw [(h1 _ h5).2 (by rw [hσs, neg_mul, mul_neg, ss]; linarith) h7.le, hσs]
      ring

end IGBlueprint.Lib.N8_4Fin
