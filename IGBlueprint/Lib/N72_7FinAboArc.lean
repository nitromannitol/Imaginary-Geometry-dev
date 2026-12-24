import IGBlueprint.Lib.N72_7FinAboDom
import IGBlueprint.Lib.N72_7FinAboWal
import IGBlueprint.Lib.N72_7FinAboPoc

/-!
# Node 72.7, `AbkOld`: the arc through the pocket

`exists_pl`: from the point `α` there is an arc in the half-plane to a free point between the marks, off the later path; its image and the left wall make the wall `Pl`.
`picture`: the part of the domain below this wall is connected, is off all copies of the lifted path, comes to each point of the left wall and to a real point between the marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_3Fin (T Good lg old)
open IGBlueprint.Lib.N72_3Fin.Lap (gm gm_loop Loop wal wal_gm wal_zero wal_mem cl_ne cl_mem fl_im cu_cont cu_inj cu_pole)
open IGBlueprint.Lib.N49_3Fin (Free)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N28_1Fin (allGen_shift)
open IGBlueprint.Lib.N72_7Fin.Ccb (Lw lwl)

variable {p : ConeProfile} {r : Radial} {v : ℝ≥0} {α : ℝ} {W : BankPair}

/-- A point of the half-disc with its image on the path lies over the path from `v`. -/
theorem Lt.over (h : Lt p r v α) {ζ : ℂ} (hζ : 0 < ζ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {n : ℤ} (e : radialCoverInv r.W v ζ = gm p r t + 2 * π * n) :
    ∃ u ≤ T p r - v, Complex.exp (Complex.I * ζ) = radialTip (shiftW r.W v) u := by
  have hA := h.gen
  have hT : (0 : ℝ) < T p r := h.good.sound.pos
  obtain ⟨-, -, -, -, -, s6, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  have e1 : radialInv r.W v (Complex.exp (Complex.I * ζ)) = r.tip ((T p r : ℝ) * t).toNNReal := by rw [← s6 ζ hζ.le, e, gm_exp h.good]
  set u := ((T p r : ℝ) * t).toNNReal with hu
  have huT : u ≤ T p r := by rw [hu, Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right hT.le ht.2
  have hD := exp_D.2 hζ
  have hdom := (hA.gen0 v).2.2.1.mapsTo hD
  rcases le_total u v with h1 | h1
  · exact absurd ⟨u, ⟨zero_le, h1⟩, e1.symm⟩ ((N64_1Fin.dom_facts hA v).2.1 hdom).2
  · refine ⟨u - v, tsub_le_tsub_right huT v, ?_⟩
    have h2 := h.step (u := u - v)
    rw [add_tsub_cancel_of_le h1, ← e1] at h2
    set w := radialTip (shiftW r.W v) (u - v) with hw
    have hwc : ‖w‖ ≤ 1 := N49_3Fin.norm_tip (allGen_shift hA v) (u - v)
    rcases hwc.lt_or_eq with h3 | h3
    · exact (hA.gen0 v).2.2.1.injOn hD (mem_ball_zero_iff.2 h3) h2
    · exfalso
      have h4 := N23_1.radialInv_circle_mem_frontier hA.cont (hA.gen0 v) (show w ∈ circle by rw [circle, mem_sphere_zero_iff_norm]; exact h3)
      rw [(RadGen.isOpen_radialDomain (RadSew.contW hA.cont v)).frontier_eq] at h4
      exact h4.2 (by rw [show radialInv r.W v w = r.inv v w from rfl, ← h2]; exact hdom)

/-- **The wall through the pocket exists.** -/
theorem exists_pl (h : Lt p r v α) (hW : W.encloses (old p r)) (hα : radialCoverInv r.W v α = gm p r 1) (hup : 0 < (gm p r 1).im)
    {x₀ b : ℝ} (hx₀ : x₀ ∈ Ioo (r.V 0 v) (r.V (lst p) v)) (hb : b ∈ Ioo 0 (2 * π)) (eb : radialCoverInv r.W v x₀ = b) (hbn : ∀ u ≤ T p r, r.tip u ≠ cis b) :
    ∃ B : ℝ → ℂ, Pl p r W b B ∧ ∀ s ∈ Ioo (0 : ℝ) (1 / 2), 0 < (B s).im := by
  have hA := h.gen
  have hg := h.good
  have hT : (0 : ℝ) < T p r := hg.sound.pos
  obtain ⟨q, L⟩ := gm_loop hg
  obtain ⟨s1, -, s3, s4, s5, s6, s7⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  have hx1 : x₀ < α := hx₀.2.trans h.mark
  set W' := shiftW r.W v with hW'
  have hA' : AllGen W' := allGen_shift hA v
  set S : Set ℂ := (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) ⁻¹' (radialTip W' '' Icc 0 (T p r - v)) with hS
  have cS : IsClosed S := (isCompact_Icc.image hA'.tip0).isClosed.preimage (Complex.continuous_exp.comp (continuous_const.mul continuous_id))
  have αS : (α : ℂ) ∈ S := ⟨T p r - v, ⟨zero_le, le_rfl⟩, by rw [h.tip]; exact (N64_1Fin.cis_I α).symm⟩
  have nS : S.Nonempty := ⟨_, αS⟩
  have pos : ∀ θ ∈ Ico x₀ α, 0 < infDist (θ : ℂ) S := fun θ hθ => (cS.notMem_iff_infDist_pos nS).1 (by
    rintro ⟨u, hu, e⟩
    exact h.no_touch hu.2 ⟨hx₀.1.trans_le hθ.1, hθ.2⟩ (e.trans (N64_1Fin.cis_I θ)))
  set θ : ℝ → ℝ := fun s => x₀ + 2 * s * (α - x₀) with hθ
  set m : ℝ → ℝ := fun s => min (infDist (θ s : ℂ) S) (θ s - x₀) / 2 with hm
  set k : ℝ → ℂ := fun s => (θ s : ℂ) + (m s : ℂ) * Complex.I with hk
  have cθ : Continuous θ := by rw [hθ]; fun_prop
  have cm : Continuous m := (((continuous_infDist_pt S).comp (Complex.continuous_ofReal.comp cθ)).min (cθ.sub continuous_const)).div_const 2
  have ck : Continuous k := (Complex.continuous_ofReal.comp cθ).add ((Complex.continuous_ofReal.comp cm).mul continuous_const)
  have kre : ∀ s, (k s).re = θ s := fun s => by simp [hk]
  have kim : ∀ s, (k s).im = m s := fun s => by simp [hk]
  have θm : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), θ s ∈ Ioo x₀ α := fun s hs => by
    have h1 : 0 < α - x₀ := by linarith
    refine ⟨?_, ?_⟩
    · show x₀ < x₀ + 2 * s * (α - x₀); nlinarith [hs.1]
    · show x₀ + 2 * s * (α - x₀) < α; nlinarith [hs.2]
  have m0 : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ m s := fun s hs => by
    have h1 : 0 ≤ θ s - x₀ := by show 0 ≤ x₀ + 2 * s * (α - x₀) - x₀; nlinarith [hs.1]
    exact div_nonneg (le_min infDist_nonneg h1) (by norm_num)
  have m1 : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), 0 < m s := fun s hs => half_pos (lt_min (pos _ (Ioo_subset_Ico_self (θm s hs))) (by linarith [(θm s hs).1]))
  have kS : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), k s ∉ S := fun s hs hks => by
    have h1 := infDist_le_dist_of_mem (x := (θ s : ℂ)) hks
    have h2 : dist (θ s : ℂ) (k s) = m s := by
      rw [dist_comm, dist_eq_norm, hk]
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (m1 s hs)]
    have h3 : m s ≤ infDist (θ s : ℂ) S / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h4 := pos _ (Ioo_subset_Ico_self (θm s hs))
    rw [h2] at h1; linarith
  have k0 : k 0 = x₀ := by
    have h1 : θ 0 = x₀ := by simp [hθ]
    have h2 : m 0 = 0 := by simp only [hm, h1, sub_self, min_eq_right infDist_nonneg, zero_div]
    simp only [hk, h1, h2, Complex.ofReal_zero, zero_mul, add_zero]
  have k1 : k (1 / 2) = α := by
    have h1 : θ (1 / 2) = α := by simp only [hθ]; ring
    have h2 : m (1 / 2) = 0 := by simp only [hm, h1, infDist_zero_of_mem αS, min_eq_left (sub_nonneg.2 hx1.le), zero_div]
    simp only [hk, h1, h2, Complex.ofReal_zero, zero_mul, add_zero]
  -- the wall
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (W .left).run t ≠ pt 0 := fun t ht => cl_ne hg hW L (wal_mem t ht)
  have cw : ContinuousOn (wal W .left) (Icc 0 1) := fun t ht =>
    ((cu_cont (hne t ht)).comp (N17_2Window.continuous_run (W .left)).continuousAt).continuousWithinAt
  have iw : InjOn (wal W .left) (Icc 0 1) := fun t ht t' ht' e => (hW.1.1 .left).1 ht ht' (cu_inj (hne t ht) (hne t' ht') e)
  set B : ℝ → ℂ := fun s => if s ≤ 1 / 2 then radialCoverInv r.W v (k s) else wal W .left (2 * s - 1) with hB
  have B1 : ∀ s ≤ 1 / 2, B s = radialCoverInv r.W v (k s) := fun s hs => ite_eq_left hs
  have B2 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, B s = wal W .left (2 * s - 1) := fun s hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, B1 _ le_rfl, k1, hα, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, wal_zero hg hW L]
    · exact ite_eq_right (not_le.2 h1)
  have khb : ∀ s ∈ Icc (0 : ℝ) (1 / 2), k s ∈ {z : ℂ | 0 ≤ z.im} := fun s hs => by show 0 ≤ (k s).im; rw [kim]; exact m0 s hs
  have B0 : B 0 = b := by rw [B1 0 (by norm_num), k0, eb]
  have Bim : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), 0 < (B s).im := fun s hs => by
    rw [B1 s hs.2.le]; exact s4 (show 0 < (k s).im by rw [kim]; exact m1 s hs)
  have lo : ∀ s ∈ Ico (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, B s ≠ gm p r t + 2 * π * n := fun s hs t ht n e => by
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, B0] at e
      refine hbn ((T p r : ℝ) * t).toNNReal ?_ ?_
      · rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right hT.le ht.2
      · rw [← gm_exp hg t n, ← e, N64_1Fin.cis_I]
    · have hs' : s ∈ Ioo (0 : ℝ) (1 / 2) := ⟨h1, hs.2⟩
      rw [B1 s hs.2.le] at e
      obtain ⟨u, hu, e2⟩ := h.over (by rw [kim]; exact m1 s hs') ht e
      exact kS s hs' ⟨u, ⟨zero_le, hu⟩, e2.symm⟩
  have cB : ContinuousOn B (Icc 0 1) := by
    have c1 : ContinuousOn B (Icc 0 (1 / 2)) := (s1.comp ck.continuousOn khb).congr fun s hs => B1 s hs.2
    have c2 : ContinuousOn B (Icc (1 / 2) 1) :=
      (cw.comp (f := fun s : ℝ => 2 * s - 1) (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr fun s hs => B2 s hs
    have := c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  have mix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, B s = B s' → s < 1 / 2 → 1 / 2 ≤ s' → False := fun s hs s' hs' e h1 h2 => by
    obtain ⟨t, ht, e2⟩ := wal_gm hg hW L .left (u := 2 * s' - 1) ⟨by linarith, by linarith [hs'.2]⟩
    refine lo s ⟨hs.1, h1⟩ t ht 0 ?_
    rw [e, B2 s' ⟨h2, hs'.2⟩, e2]; simp
  have iB : InjOn B (Icc 0 1) := fun s hs s' hs' e => by
    rcases lt_or_ge s (1 / 2) with h1 | h1 <;> rcases lt_or_ge s' (1 / 2) with h2 | h2
    · rcases hs.1.eq_or_lt with h3 | h3 <;> rcases hs'.1.eq_or_lt with h4 | h4
      · rw [← h3, ← h4]
      · have := Bim s' ⟨h4, h2⟩
        rw [← e, ← h3, B0] at this; simp at this
      · have := Bim s ⟨h3, h1⟩
        rw [e, ← h4, B0] at this; simp at this
      · rw [B1 s h1.le, B1 s' h2.le] at e
        have h5 := s5 (show 0 < (k s).im by rw [kim]; exact m1 s ⟨h3, h1⟩) (show 0 < (k s').im by rw [kim]; exact m1 s' ⟨h4, h2⟩) e
        have h6 : θ s = θ s' := by rw [← kre, ← kre, h5]
        have h7 : (s - s') * (α - x₀) = 0 := by simp only [hθ] at h6; linarith
        have h8 := (mul_eq_zero.1 h7).resolve_right (by linarith)
        linarith
    · exact (mix s hs s' hs' e h1 h2).elim
    · exact (mix s' hs' s hs e.symm h2 h1).elim
    · rw [B2 s ⟨h1, hs.2⟩, B2 s' ⟨h2, hs'.2⟩] at e
      have := iw ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [hs'.2]⟩ e
      linarith
  have wone : wal W .left 1 = 0 := by
    unfold wal
    rw [show (W .left).run 1 = _ from (hW.1.1 .left).2.2, hg.old_lift.start, cu_pole]
  refine ⟨B, ⟨hg, hW, hup, ⟨cB, iB, hb.1, B0, ?_, fun s hs => ?_⟩, hb.2, B2, lo⟩, Bim⟩
  · rw [B2 1 ⟨by norm_num, le_rfl⟩, show (2 : ℝ) * 1 - 1 = 1 by norm_num, wone]
  · rcases le_total s (1 / 2) with h1 | h1
    · rw [B1 s h1]; exact s3 (khb s ⟨hs.1, h1⟩)
    · rw [B2 s ⟨h1, hs.2⟩]
      exact fl_im L.im_ge (cl_mem hg hW L (wal_mem _ ⟨by linarith, by linarith [hs.2]⟩))

/-- **The pocket on the left of the left wall.** -/
theorem picture (h : Lt p r v α) (hW : W.encloses (old p r)) (hα : radialCoverInv r.W v α = gm p r 1) (hup : 0 < (gm p r 1).im) :
    ∃ R ⊆ EE r v, IsPreconnected R ∧ (∀ z ∈ R, ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, z ≠ gm p r t + 2 * π * n) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ O ⊆ EE r v, IsOpen O → wal W .left s ∈ O → (O ∩ R).Nonempty) ∧
      ∃ θ ∈ Ioo (r.V 0 v) (r.V (lst p) v), ∃ ρ > 0, (radialCoverInv r.W v θ).im = 0 ∧ ball (radialCoverInv r.W v θ) ρ ∩ QuantumZipper.H ⊆ R := by
  have hA := h.gen
  have hg := h.good
  have hT : (0 : ℝ) < T p r := hg.sound.pos
  have h0 : r.W 0 = 0 := hg.sound.seed
  obtain ⟨q, L⟩ := gm_loop hg
  obtain ⟨x₀, hx₀⟩ : (Ioo (r.V 0 v) (r.V (lst p) v)).Nonempty := (h.unt v h.lt).1
  obtain ⟨b, hb, eb, -, fb, hbn⟩ := h.span hx₀
  obtain ⟨B, P, Bim⟩ := exists_pl h hW hα hup hx₀ hb eb hbn
  have WB := P.wall
  set t₀ : ℝ := (v : ℝ) / T p r with ht₀
  have t0 : 0 ≤ t₀ := div_nonneg v.2 hT.le
  have t1 : t₀ < 1 := (div_lt_one hT).2 (NNReal.coe_lt_coe.2 h.lt)
  have hsub : Icc (0 : ℝ) t₀ ⊆ Icc 0 1 := Icc_subset_Icc_right t1.le
  -- a real point of the path in `(0, b)` is on the old path
  have freeY : ∀ y ∈ Ioo 0 b, ((y : ℝ) : ℂ) ∈ closure (EE r v) → (y : ℂ) ∉ TT p r t₀ → Free r.W v y := fun y hy h1 h2 =>
    ⟨fun u hu e => h2 (tt_of hg hu (by rw [N64_1Fin.cis_I]; exact e)), by rw [← N64_1Fin.cis_I]; exact ee_exp_cl hA h1⟩
  obtain ⟨c1, c2⟩ := pocket WB (E := EE r v) (Tr := TT p r t₀) (P := (fun t => gm p r t + 2 * π * (1 : ℤ)) '' Icc 0 t₀) (ee_open hA) (ee_pre hA) (fun z hz => hz.1)
    (disjoint_left.2 fun z hz hzT => by
      obtain ⟨u, hu, e⟩ := tt_exp hg hzT
      exact ((N64_1Fin.dom_facts hA v).2.1 hz.2).2 ⟨u, ⟨zero_le, hu⟩, e⟩)
    (fun z hz hi hn => ⟨hi, dom_cl hA (exp_D.2 hi) (fun u hu e => hn (tt_of hg hu e)) (ee_exp_cl hA hz)⟩)
    (ee_free hA h0 hb fb).choose_spec.2
    (fun hc => by
      obtain ⟨u, hu, e⟩ := tt_exp hg hc
      exact hbn u (hu.trans h.lt.le) (by rw [← N64_1Fin.cis_I]; exact e))
    (by rintro _ ⟨t, -, n, rfl⟩; have := L.im t; simpa using this)
    (isCompact_Icc.image (L.cont.add continuous_const)) (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht, 1, rfl⟩)
    (by
      rintro _ ⟨⟨t, ht, rfl⟩, h1⟩ _ ⟨⟨t', ht', rfl⟩, h2⟩
      exact ((P.copies (hsub ht) 1).2 rfl h1).trans ((P.copies (hsub ht') 1).2 rfl h2).symm)
    (by
      rintro _ ⟨t, ht, n, rfl⟩ h1
      have := (P.copies (hsub ht) n).1 h1
      subst this; exact ⟨t, ht, rfl⟩)
    (fun y hy hr => by
      obtain ⟨s, hs, e⟩ := WB.mem_wall (by simp) hr
      rcases lt_or_ge s (1 / 2) with h3 | h3
      · exfalso
        rcases hs.1.eq_or_lt with h4 | h4
        · rw [← h4, WB.zero] at e
          exact hy.2.ne (Complex.ofReal_injective e)
        · have := Bim s ⟨h4, h3⟩
          rw [← e] at this; simp at this
      · obtain ⟨t', ht', e2⟩ := wal_gm hg hW L .left (u := 2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
        rw [P.hi s ⟨h3, hs.2⟩, e2] at e
        refine ⟨t', ⟨ht'.1, not_lt.1 fun h4 => ?_⟩, 0, by rw [e]; simp⟩
        have h5 : v ≤ ((T p r : ℝ) * t').toNNReal := by
          refine NNReal.le_toNNReal_of_coe_le ?_
          have := (div_lt_iff₀ hT).1 h4; linarith
        have h6 := h.inn _ h5 (by rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right hT.le ht'.2)
        rw [← gm_exp hg t' 0, exp_D] at h6
        simp [← e] at h6)
    (fun y hy h1 h2 y' hy' => by
      have hy2 : y ∈ Ioo 0 (2 * π) := ⟨hy.1, hy.2.trans hb.2⟩
      obtain ⟨f1, f2⟩ := h.free_up hy2 hb (freeY y hy h1 h2) fb ⟨hy'.1, hy'.2.le⟩
      refine ⟨(ee_free hA h0 ⟨hy.1.trans_le hy'.1, hy'.2.trans hb.2⟩ f1).choose_spec.2, fun hc => ?_⟩
      obtain ⟨u, hu, e⟩ := tt_exp hg hc
      exact f1.1 u hu (by rw [← N64_1Fin.cis_I]; exact e))
  refine ⟨downSet (lwl B b) ∩ EE r v, inter_subset_right, c1, fun z hz t ht n e => ?_, fun s hs O hO oO hsO => ?_, ?_⟩
  · -- off all copies
    rcases le_total t t₀ with h1 | h1
    · obtain ⟨u, hu, e2⟩ := tt_exp hg (z := z) (u₀ := v) ⟨t, ⟨ht.1, h1⟩, n, e⟩
      exact ((N64_1Fin.dom_facts hA v).2.1 hz.2.2).2 ⟨u, ⟨zero_le, hu⟩, e2⟩
    · refine P.late t0 (fun t' ht' e3 => ?_) ⟨h1, ht.2⟩ n (e ▸ hz.1)
      have h5 : v ≤ ((T p r : ℝ) * t').toNNReal := by
        refine NNReal.le_toNNReal_of_coe_le ?_
        have := (div_le_iff₀ hT).1 ht'.1; linarith
      refine h.new _ h5 ?_ ?_
      · rw [Real.toNNReal_lt_iff_lt_coe (mul_nonneg hT.le (t0.trans ht'.1))]
        exact mul_lt_of_lt_one_right hT ht'.2
      · have e4 := gm_exp hg t' 1
        rw [Int.cast_one, mul_one, e3] at e4
        have e5 := gm_exp hg 1 0
        rw [mul_one, Real.toNNReal_coe, Int.cast_zero, mul_zero, add_zero] at e5
        rw [← e4, e5]
  · obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 (WB.line.subset_closure_sides (P.left_mem hs)).2 O oO hsO
    exact ⟨z, z1, z2, hO z1⟩
  · obtain ⟨θ, h1, h2⟩ := exists_between hx₀.1
    have hθ : θ ∈ Ioo (r.V 0 v) (r.V (lst p) v) := ⟨h1, h2.trans hx₀.2⟩
    obtain ⟨b₁, hb₁, e1, -, fb₁, hn₁⟩ := h.span hθ
    have hin : ∀ {x : ℝ}, x ∈ Ioo (r.V 0 v) (r.V (lst p) v) → x ∈ Ioo (r.W v) (r.W v + 2 * π) := fun {x} hx =>
      ⟨h.low.trans hx.1, hx.2.trans (h.mark.trans h.mem.2)⟩
    have hlt : b₁ < b := Ccb.line_mono hA (hin hθ) (hin hx₀) fb₁.1 fb.1 e1 eb h2
    obtain ⟨ρ, hρ, h3⟩ := c2 b₁ ⟨hb₁.1, hlt⟩ (ee_free hA h0 hb₁ fb₁).choose_spec.2 fun hc => by
      obtain ⟨u, hu, e⟩ := tt_exp hg hc
      exact fb₁.1 u hu (by rw [← N64_1Fin.cis_I]; exact e)
    exact ⟨θ, hθ, ρ, hρ, by rw [e1]; simp, by rw [e1]; exact h3⟩

end IGBlueprint.Lib.N72_7Fin.Abo
