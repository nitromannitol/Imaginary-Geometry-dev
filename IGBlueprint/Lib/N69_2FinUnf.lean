import IGBlueprint.Lib.N69_2FinHol
import IGBlueprint.Lib.N64_5FinLap
import IGBlueprint.Lib.N15_1Same

/-!
# Node 69.2: `UnfoldStep`

`lm_time`, `lm_between`: times and final parts of the lifts of the stem. `unfoldStep`: the chart of the slit lifts to a chart of the region between the stem and its
translate by one lap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N59_2Fin

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ} {Λ : ℂ → ℂ} {τ : Side → ℝ} {σ : Side → ℝ → ℝ} {N : ℤ}

theorem outer_notin (S : Slit A z x e p) {y : ℝ} (hy : y ∈ Ioo (yc p e .right) (yc p e .left)) (h0 : y ≠ 0) :
    -y⁻¹ + p ∉ Icc (e .left) (e .right) := by
  have hl : 0 < p - e .left := sub_pos.2 S.mid.1
  have hr : 0 < e .right - p := sub_pos.2 S.mid.2
  intro hv
  rcases lt_or_gt_of_ne h0 with h | h
  · have h1 : -(e .right - p)⁻¹ < y := hy.1
    have h2 : e .right - p < (-y)⁻¹ := (lt_inv_comm₀ (by linarith) hr).1 (by linarith)
    rw [inv_neg] at h2; linarith [hv.2]
  · have h1 : y < (p - e .left)⁻¹ := by
      have := hy.2
      unfold yc at this
      rwa [← inv_neg, neg_sub] at this
    have h2 : p - e .left < y⁻¹ := by rw [lt_inv_comm₀ hl h]; exact h1
    linarith [hv.1]

/-- The times of the points of a lift of the stem. -/
theorem lm_time (S : Slit A z x e p) (hT : LogLift z A T) (m : ℤ) : ∃ φ, Clocked (lm T m) φ ∧ StrictMonoOn φ (Icc 0 1) ∧
    ∀ r ∈ Icc (0:ℝ) 1, (Curve.ofFun (lm T m)).firstTime {lm T m r} = φ r := by
  obtain ⟨φ, hφ⟩ := exists_clocked (lm_cont S hT m)
  have hs : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb =>
    ⟨b, ⟨hab.le, le_rfl⟩, fun h => hab.ne' (lm_inj hT m ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ h)⟩
  refine ⟨φ, hφ, hs, fun r hr => ?_⟩
  have h1 := N15_1.firstTime_run (hφ.simple (lm_inj hT m)) (hφ.maps hr)
  rwa [hφ.run r hr] at h1

theorem lm_prec (S : Slit A z x e p) (hT : LogLift z A T) (m : ℤ) {r r' : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hr' : r' ∈ Icc (0:ℝ) 1) :
    (Curve.ofFun (lm T m)).precedes (lm T m r) (lm T m r') ↔ r ≤ r' := by
  obtain ⟨φ, h1, h2, h3⟩ := lm_time S hT m
  unfold Curve.precedes
  rw [h3 r hr, h3 r' hr', h1.trace, h2.le_iff_le hr hr']
  exact ⟨fun h => h.2.2, fun h => ⟨⟨r, hr, rfl⟩, ⟨r', hr', rfl⟩, h⟩⟩

theorem lm_between (S : Slit A z x e p) (hT : LogLift z A T) (m : ℤ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    (Curve.ofFun (lm T m)).between (lm T m t) (lm T m 1) = Curve.ofFun fun r => lm T m (t + (1 - t) * r) := by
  obtain ⟨φ, h1, h2, h3⟩ := lm_time S hT m
  unfold Curve.between
  rw [h3 t ⟨ht.1, ht.2.le⟩, h3 1 ⟨zero_le_one, le_rfl⟩, h1.one]
  exact (part_ofFun h1 h2 ht).2

namespace Shs

variable (h : Shs A z x e p T Λ τ σ N)
include h

/-- **The banks of the slit are lifted to the last parts of the lifts of the stem.** -/
theorem psi_line (s : Side) : (linePiece p (e s)).map (psi T Λ τ p) = (Curve.ofFun (lm T (shOf s))).between (lm T (shOf s) (τ s)) (lm T (shOf s) 1) := by
  have S := h.slit
  have hk := h.clk s
  have hl : ContinuousOn (fun θ : ℝ => realPt (p + θ * (e s - p))) (Icc 0 1) :=
    (N43_3Fin.continuous_realPt.comp (by fun_prop)).continuousOn
  have h1 : (linePiece p (e s)).map (psi T Λ τ p) = Curve.ofFun fun θ => psi T Λ τ p (realPt (p + θ * (e s - p))) :=
    map_ofFun hl (h.psi_cont.comp hl fun θ _ => Slit.realPt_closure _)
  rw [h1, lm_between S h.log _ hk.tau]
  have hd : 0 < 1 - τ s := by linarith [hk.tau.2]
  refine ofFun_reparam (φ := fun θ => (σ s θ - τ s)/(1 - τ s)) ?_ ⟨?_, ?_, ?_⟩ fun θ hθ => ?_
  · exact (lm_cont S h.log _).comp (f := fun r => τ s + (1 - τ s) * r) (by fun_prop) fun r hr =>
      ⟨by nlinarith [hr.1, hk.tau.1], by nlinarith [hr.2]⟩
  · intro a ha b hb hab
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hk.mono ha hb hab) _) hd.le
  · intro θ hθ
    have h2 := hk.maps hθ
    exact ⟨div_nonneg (sub_nonneg.2 h2.1) hd.le, (div_le_one hd).2 (by linarith [h2.2])⟩
  · intro r hr
    obtain ⟨θ, hθ, h2⟩ := hk.surj (show τ s + (1 - τ s) * r ∈ Icc (τ s) 1 from ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩)
    exact ⟨θ, hθ, by simp only; rw [h2, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']⟩
  · rw [h.psi_bank s hθ, mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem seam_val (s : Side) : psi T Λ τ p (realPt p) = lm T (shOf s) (τ s) := by
  rw [psi_seam]; cases s
  · exact h.seam_eq.symm
  · rfl

/-- **The seam is the last common point of the stem and its translate.** -/
theorem seam_last (ho : ∀ x ∈ (Curve.ofFun (lm T 0)).trace ∩ (Curve.ofFun (lm T 1)).trace, ∀ y ∈ (Curve.ofFun (lm T 0)).trace ∩ (Curve.ofFun (lm T 1)).trace,
      (Curve.ofFun (lm T 0)).precedes x y ↔ (Curve.ofFun (lm T 1)).precedes x y) :
    psi T Λ τ p (realPt p) ∈ (Curve.ofFun (lm T 0)).trace ∩ (Curve.ofFun (lm T 1)).trace ∧
    ∀ z ∈ (Curve.ofFun (lm T 0)).trace ∩ (Curve.ofFun (lm T 1)).trace,
      (Curve.ofFun (lm T 0)).precedes z (psi T Λ τ p (realPt p)) ∧ (Curve.ofFun (lm T 1)).precedes z (psi T Λ τ p (realPt p)) := by
  have S := h.slit
  have htr : ∀ m, (Curve.ofFun (lm T m)).trace = lm T m '' Icc 0 1 := fun m => by
    obtain ⟨φ, h1, -⟩ := lm_time S h.log m; exact h1.trace
  have tl : τ .left ∈ Icc (0:ℝ) 1 := ⟨(h.clk _).tau.1, (h.clk _).tau.2.le⟩
  have tr : τ .right ∈ Icc (0:ℝ) 1 := ⟨(h.clk _).tau.1, (h.clk _).tau.2.le⟩
  have hsr : psi T Λ τ p (realPt p) = lm T 0 (τ .right) := h.seam_val .right
  have hsl : psi T Λ τ p (realPt p) = lm T 1 (τ .left) := h.seam_val .left
  have hm : psi T Λ τ p (realPt p) ∈ (Curve.ofFun (lm T 0)).trace ∩ (Curve.ofFun (lm T 1)).trace :=
    ⟨by rw [htr, hsr]; exact ⟨_, tr, rfl⟩, by rw [htr, hsl]; exact ⟨_, tl, rfl⟩⟩
  refine ⟨hm, fun q hq => ?_⟩
  have hq' := hq
  rw [htr, htr] at hq'
  obtain ⟨⟨r, hr, h1⟩, r', hr', h2⟩ := hq'
  have key := ho q hq _ hm
  have e1 : (Curve.ofFun (lm T 0)).precedes q (psi T Λ τ p (realPt p)) ↔ r ≤ τ .right := by rw [← h1, hsr]; exact lm_prec S h.log 0 hr tr
  have e2 : (Curve.ofFun (lm T 1)).precedes q (psi T Λ τ p (realPt p)) ↔ r' ≤ τ .left := by rw [← h2, hsl]; exact lm_prec S h.log 1 hr' tl
  have h3 : r ≤ τ .right := by
    by_contra hn
    have hn' : ¬ r' ≤ τ .left := fun h4 => hn (e1.1 (key.2 (e2.2 h4)))
    obtain ⟨θ, hθ, rfl⟩ := (h.clk .left).surj ⟨(not_le.1 hn').le, hr'.2⟩
    obtain ⟨θ', hθ', rfl⟩ := (h.clk .right).surj ⟨(not_le.1 hn).le, hr.2⟩
    obtain ⟨-, h5⟩ := h.bank_meet hθ hθ' (h2.trans h1.symm)
    rw [h5, (h.clk _).zero] at hn
    exact hn le_rfl
  exact ⟨e1.2 h3, key.1 (e1.2 h3)⟩

end Shs

/-- **The lift of the chart of the slit.** -/
theorem unfoldStep : UnfoldStep := by
  intro u a S l hu hS
  obtain ⟨T, hT, hST⟩ := hS.exists_log hu
  obtain ⟨Λ, τ, σ, N, h⟩ := exists_shs hS.slit hT
  have h1T := hS.log_one hT hST
  have hS1 : S.map (coverShift 1) = Curve.ofFun (lm T 1) := by rw [hST, lift_shift hS.slit hT, zero_add]
  have h2π : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
  have hft : (fullTurn : ℝ) = 2 * π := rfl
  have hend : ∀ s, lm T (shOf s) 1 = lapAt (l + shOf s) := fun s => by
    rw [lm_pos _ one_pos, h1T, ← up_lap]; congr 1; rw [hft]; push_cast; ring
  have hcor : ∀ s, psi T Λ τ a.seam (realPt (a.port s)) = lapAt (l + shOf s) := fun s => by
    have h1 := h.psi_bank s (θ := 1) ⟨zero_le_one, le_rfl⟩
    rw [(h.clk s).one, one_mul, add_sub_cancel] at h1
    rw [h1, hend]
  have hr0 : l + shOf .right = l := by unfold shOf; simp
  have hl0 : l + shOf .left = l + 1 := by unfold shOf; simp
  set c := yc a.seam a.port .right
  set d := yc a.seam a.port .left
  have hcd : c < 0 ∧ 0 < d := yc_sign hS.slit
  have hcd' : c < d := hcd.1.trans hcd.2
  let t : ℝ → ℝ := fun y => (Λ (y:ℂ)).im / fullTurn
  have ht : StrictMonoOn t (Icc c d) := fun y hy y' hy' hlt => div_lt_div_of_pos_right (h.turn.mono hy hy' hlt) h2π
  have hc : ContinuousOn t (Icc c d) := (Complex.continuous_im.comp_continuousOn
    (h.cont.comp Complex.continuous_ofReal.continuousOn fun y _ => ofReal_mem_Hc y)).div_const _
  have hΨ : ∀ y ∈ Icc c d, psi T Λ τ a.seam (qm a.seam y) = lapAt (t y) := fun y hy => h.outer_im hy
  have htc : t c = l := by
    have h1 := hΨ c ⟨le_rfl, hcd'.le⟩
    rw [qm_yc hS.slit, hcor, hr0] at h1
    exact (N64_5Fin.lapAt_inj h1).symm
  have htd : t d = l + 1 := by
    have h1 := hΨ d ⟨hcd'.le, le_rfl⟩
    rw [qm_yc hS.slit, hcor, hl0] at h1
    exact (N64_5Fin.lapAt_inj h1).symm
  have h0m : (0:ℝ) ∈ Ioo c d := hcd
  have ht0 : t 0 = N := by
    show (Λ ((0:ℝ):ℂ)).im / fullTurn = N
    rw [Complex.ofReal_zero, h.turn.mid, hft]; field_simp
  have hmaps : ∀ y ∈ Ioo c d, t y ∈ Ioo l (l+1) := fun y hy =>
    ⟨htc ▸ ht ⟨le_rfl, hcd'.le⟩ (Ioo_subset_Icc_self hy) hy.1, htd ▸ ht (Ioo_subset_Icc_self hy) ⟨hcd'.le, le_rfl⟩ hy.2⟩
  have hN : N = a.index := by
    have h1 := hmaps 0 h0m
    rw [ht0] at h1
    have h2 := hS.lap
    have h3 : (N:ℝ) < a.index + 1 := by linarith [h1.2, h2.2]
    have h4 : (a.index:ℝ) < N + 1 := by linarith [h1.1, h2.1]
    have h5 : N < a.index + 1 := by exact_mod_cast h3
    have h6 : a.index < N + 1 := by exact_mod_cast h4
    omega
  have hpole : psi T Λ τ a.seam pole = lapAt a.index := by
    have h1 := hΨ 0 (Ioo_subset_Icc_self h0m)
    rw [Complex.ofReal_zero, qm_zero] at h1
    rw [h1, ht0, hN]
  have hlast := h.seam_last (by have := hS.order; rwa [hS1, hST] at this)
  refine ⟨psi T Λ τ a.seam, ?_⟩
  refine ⟨h.psi_ext, h.psi_inj, h.psi_sub, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpole, ?_, ?_⟩
  · have := h.psi_cover hq
    rwa [hS.u_eq] at this
  · rw [hcor, hr0]
  · rw [hcor, hl0]
  · rw [h.psi_line .right, h.seam_val .right, hend, hr0, hST]; rfl
  · rw [h.psi_line .left, h.seam_val .left, hend, hl0, hS1]; rfl
  · rw [hS1, hST]; exact hlast.1
  · rw [hS1, hST]; exact hlast.2
  · ext q
    constructor
    · rintro ⟨_, hq | ⟨v, hv, rfl⟩, rfl⟩
      · rw [hq, hpole, ← hN, ← ht0]; exact ⟨_, hmaps 0 h0m, rfl⟩
      · obtain ⟨y, hy, -, h2, -⟩ := (outer_iff hS.slit v).1 hv
        rw [h2, hΨ y (Ioo_subset_Icc_self hy)]; exact ⟨_, hmaps y hy, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨y, hy, h2⟩ := intermediate_value_Ioo hcd'.le hc (show r ∈ Ioo (t c) (t d) by rw [htc, htd]; exact hr)
      refine ⟨qm a.seam y, ?_, by rw [hΨ y (Ioo_subset_Icc_self hy), h2]⟩
      by_cases h0 : y = 0
      · left; rw [h0, Complex.ofReal_zero, qm_zero]
      · right
        exact ⟨-y⁻¹ + a.seam, outer_notin hS.slit hy h0, (qm_real _ h0).symm⟩
  · intro v hv r hr h1
    have hv' : v ∉ Icc (a.port .left) (a.port .right) := fun h => absurd h.2 (not_le.2 hv)
    obtain ⟨y, hy, -, h2, h3, -⟩ := (outer_iff hS.slit v).1 hv'
    rw [h2, hΨ y (Ioo_subset_Icc_self hy)] at h1
    rw [← N64_5Fin.lapAt_inj h1, ← hN, ← ht0]
    exact ht (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self h0m) (h3.2 hv)
  · intro v hv r hr h1
    have hv' : v ∉ Icc (a.port .left) (a.port .right) := fun h => absurd h.1 (not_le.2 hv)
    obtain ⟨y, hy, -, h2, -, h3⟩ := (outer_iff hS.slit v).1 hv'
    rw [h2, hΨ y (Ioo_subset_Icc_self hy)] at h1
    rw [← N64_5Fin.lapAt_inj h1, ← hN, ← ht0]
    exact ht (Ioo_subset_Icc_self h0m) (Ioo_subset_Icc_self hy) (h3.2 hv)

end IGBlueprint.Lib.N69_2Fin
