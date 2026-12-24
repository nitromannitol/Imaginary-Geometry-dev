import IGBlueprint.Lib.N79_1FedRwlFlt
import IGBlueprint.Lib.N79_1RulBasShf
import IGBlueprint.Lib.N79_1CovPai
import IGBlueprint.Lib.N79_1FedPtdStp
import IGBlueprint.Lib.N29_12FinLoc
import IGBlueprint.Lib.N79_1FedStyLin
import IGBlueprint.Lib.N80_3FinGrwClk

/-!
# `StayRule` of node 79.1: both curves are stopped lines of one field

`flat_shift`: the line of angle 0 of the field lowered by `d` is the line of angle `-d/χ` of the field. `go_on`: the plane part for two lines of one angle:
the stopped line `L'` which is on the stopped line `L` before its end goes on along it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPds

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedPsd (flat flatLine)
open IGBlueprint.Lib.N79_1FedRwl (flat_valid flat_spec)
open IGBlueprint.Lib.N79_1RulBas (Shifted shiftField shift_law shift_line shift_ready)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1FedCon (mem_disc disc_le)
open IGBlueprint.AnnularCut (halfDisc)

variable {q : ℝ}

theorem shift_zero (h : HField) (e : ℝ) : shiftField 0 e h = shift h e := by
  have h1 := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) (f := fun z => z + ((0:ℝ) : ℂ)) (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
    (fun z hz => by simpa using hz) (g := fun _ => 0) (g' := fun _ => e) continuousOn_const 0 (-e) (fun z _ => by ring) h
  have h0 : shift h 0 = h := by
    ext φ; rw [N21_2Fin.shift_apply, zero_mul, add_zero]
  rw [h0, zero_sub, neg_neg] at h1
  have h2 : pullAdd hWin (fun z => z + ((0:ℝ) : ℂ)) (fun _ => 0) h = h := by
    simp only [Complex.ofReal_zero, add_zero]
    exact (N27_3Fin.pullAdd_self le_rfl h).trans (N43_6Fin.restrict_self h)
  rw [h2] at h1
  exact h1

theorem flat_shifted (v d : ℝ) : Shifted (flat v) (flat (v - d)) 0 (-d) := fun _ _ _ => sub_eq_add_neg v d

/-- Lowering the field by `d` is a change of the angle. -/
theorem flat_ready (hq : flowing q) {v d y : ℝ} (hr : ((flat (v - d)).word q y 0).ready) : ((flat v).word q y (-d / chi q)).ready := by
  have := (shift_ready hq (flat_valid v) (flat_valid _) (flat_shifted v d)).1 hr
  rwa [add_zero, zero_add] at this

theorem flat_shift (hq : flowing q) (v d : ℝ) {c ε y : ℚ} (hy : |(y : ℝ) - c| < ε) (hr : ((flat (v - d)).word q (-(y : ℝ)) 0).ready) :
    ∀ᵐ h ∂(flat v).law, flatLine q (v - d) c ε y (shift (restrictField (halfDisc c ε) h) (-d)) =
      ((flat v).line q (-(y : ℝ)) (-d / chi q) h).through (halfD c ε)ᶜ := by
  have hS := flat_shifted v d
  have hl := shift_law (flat_valid v) (flat_valid _) hS
  have h1 := (flat_spec hq (v - d) hy hr).2
  rw [← hl.2] at h1
  have h2 := shift_line hq (flat_valid v) (flat_valid _) hS hr
  filter_upwards [ae_of_ae_map hl.1 h1, h2] with h h1 h2
  rw [h2, shift_zero, N29_12Fin.restrict_shift (disc_le _ _), neg_zero, add_zero, zero_add] at h1
  rw [h1, N15_8Fin.map_ident _ fun _ => ?_]
  · rfl
  · rename_i q
    induction q using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (z + ((0 : ℝ) : ℂ)) = pt z; rw [Complex.ofReal_zero, add_zero]

/-- Two equal arcs, point by point and in the same order. -/
theorem part_match {A B : Curve} (hB : B.Simple) {r r' t t' : ℝ} (hr : r < r') (ht0 : 0 ≤ t) (ht : t < t') (ht' : t' ≤ 1)
    (e : A.part r r' = B.part t t') {x : ℝ} (hx : x ∈ Icc r r') : ∃ s ∈ Icc t t', A.run x = B.run s ∧ ∀ s' ∈ Icc t s, ∃ x' ∈ Icc r x, A.run x' = B.run s' := by
  have cA := N17_2Window.continuous_run A
  have cB := N17_2Window.continuous_run B
  have p1 : 0 < r' - r := sub_pos.2 hr
  have p2 : 0 < t' - t := sub_pos.2 ht
  have loc : ∀ u ∈ Icc (0:ℝ) 1, t + (t' - t) * u ∈ Icc t t' := fun u hu =>
    ⟨by nlinarith [mul_nonneg p2.le hu.1], by nlinarith [mul_le_mul_of_nonneg_left hu.2 p2.le]⟩
  obtain ⟨σ, hσ, h⟩ := N80_3Fin.Grw.clk_between (f := fun u => A.run (r + (r' - r) * u)) (g := fun u => B.run (t + (t' - t) * u))
    (cA.comp (by fun_prop)).continuousOn (cB.comp (by fun_prop)).continuousOn e fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun h => by
      have h1 := loc a ⟨ha, hab.le.trans hb⟩
      have h2 := loc b ⟨ha.trans hab.le, hb⟩
      have := hB ⟨ht0.trans h2.1, h2.2.trans ht'⟩ ⟨ht0.trans h1.1, h1.2.trans ht'⟩ h
      nlinarith [mul_lt_mul_of_pos_left hab p2]⟩
  have hu : (x - r) / (r' - r) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hx.1) p1.le, (div_le_one p1).2 (by linarith [hx.2])⟩
  have eu : r + (r' - r) * ((x - r) / (r' - r)) = x := by rw [mul_div_cancel₀ _ p1.ne']; ring
  have h1 := h _ hu
  simp only [eu] at h1
  refine ⟨_, loc _ (hσ.maps hu), h1.symm, fun s' hs' => ?_⟩
  have hv0 : 0 ≤ (s' - t) / (t' - t) := div_nonneg (sub_nonneg.2 hs'.1) p2.le
  have hv1 : (s' - t) / (t' - t) ≤ σ ((x - r) / (r' - r)) := (div_le_iff₀ p2).2 (by linarith [hs'.2])
  have ev : t + (t' - t) * ((s' - t) / (t' - t)) = s' := by rw [mul_div_cancel₀ _ p2.ne']; ring
  obtain ⟨w, hw, ew⟩ := hσ.surj ⟨hv0, hv1.trans (hσ.maps hu).2⟩
  rcases le_total w ((x - r) / (r' - r)) with hwu | hwu
  · have h2 := h w hw
    simp only [ew, ev] at h2
    refine ⟨r + (r' - r) * w, ⟨by nlinarith [mul_nonneg p1.le hw.1], ?_⟩, h2.symm⟩
    have := mul_le_mul_of_nonneg_left hwu p1.le
    linarith
  · refine ⟨x, ⟨hx.1, le_rfl⟩, ?_⟩
    rw [← h1, le_antisymm (hσ.mono hu hw hwu) (ew ▸ hv1), ew, ev]

/-- **The plane part for two lines of one angle.** -/
theorem go_on {v k θ : ℝ} {A B : Curve} {c ε c' ε' : ℝ} (hJ : N79_1Cov.Joins (flat v) k θ A B) (hθ : |v + θ * chi k| < lam k)
    (hA : A.Simple) (hB : B.Simple) (hA1 : A.run 1 = pole) (hB1 : B.run 1 = pole) (hBh : B.trace ⊆ closure half) (hS : halfD c' ε' ⊆ halfD c ε)
    (hT' : 0 < A.firstTime (halfD c' ε')ᶜ) {σ₁ σ₂ : ℝ} (h0 : 0 ≤ σ₁) (h1 : σ₁ < σ₂) (h2 : σ₂ < 1)
    (hon : ∀ σ ∈ Icc σ₁ σ₂, (A.through (halfD c' ε')ᶜ).run σ ∈ (B.through (halfD c ε)ᶜ).trace) :
    ∃ σ₃, σ₂ < σ₃ ∧ σ₃ ≤ 1 ∧ ∀ σ ∈ Icc σ₂ σ₃, (A.through (halfD c' ε')ᶜ).run σ ∈ (B.through (halfD c ε)ᶜ).trace := by
  have hT := N37_3.firstTime_mem B (halfD c ε)ᶜ
  have hTA := N37_3.firstTime_mem A (halfD c' ε')ᶜ
  have rA : ∀ s ∈ unitInterval, (A.through (halfD c' ε')ᶜ).run s = A.run (A.firstTime (halfD c' ε')ᶜ * s) := fun s hs => N1_1.part_run A hTA hs
  have rB : ∀ s ∈ unitInterval, (B.through (halfD c ε)ᶜ).run s = B.run (B.firstTime (halfD c ε)ᶜ * s) := fun s hs => N1_1.part_run B hT hs
  have hexit : B.run (B.firstTime (halfD c ε)ᶜ) ∈ halfD c ε → B.firstTime (halfD c ε)ᶜ = 1 := fun h => N79_1Fed.exit_end hBh (by
    rw [rB 1 ⟨zero_le_one, le_rfl⟩, mul_one]; exact h)
  have hlive : ∀ s, 0 ≤ s → s < A.firstTime (halfD c' ε')ᶜ → A.run s ∈ halfD c' ε' := fun s hs hs' => by
    by_contra h
    exact absurd (csInf_le (N37_3.firstTime_bdd A _) (mem_insert_of_mem _ ⟨⟨hs, hs'.le.trans hTA.2⟩, h⟩)) (not_le.2 hs')
  set T := B.firstTime (halfD c ε)ᶜ with hTd
  set T' := A.firstTime (halfD c' ε')ᶜ with hTd'
  have hAp : ∀ s ∈ Ico (0:ℝ) 1, A.run s ≠ pole := fun s hs e => hs.2.ne (hA ⟨hs.1, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hA1.symm))
  have m1 : T' * σ₁ < T' * σ₂ := mul_lt_mul_of_pos_left h1 hT'
  have m2 : T' * σ₂ < T' := by simpa using mul_lt_mul_of_pos_left h2 hT'
  have m0 : 0 ≤ T' * σ₁ := mul_nonneg hT'.le h0
  obtain ⟨s, hs, e⟩ := hon σ₁ ⟨le_rfl, h1.le⟩
  rw [rA σ₁ ⟨h0, h1.le.trans h2.le⟩, rB s hs] at e
  have ht0 : 0 ≤ T * s := mul_nonneg hT.1 hs.1
  have htT : T * s ≤ T := by simpa using mul_le_mul_of_nonneg_left hs.2 hT.1
  have ht1 : T * s < 1 := (htT.trans hT.2).lt_of_ne fun h => hAp _ ⟨m0, m1.trans (m2.trans_le hTA.2)⟩ (by rw [← e, h, hB1])
  obtain ⟨ρ, hρ, H⟩ := hJ (T' * σ₁) (T * s) (T' * σ₂) m0 m1 (m2.trans_le hTA.2) ht0 ht1 e.symm fun _ _ y _ =>
    ⟨v, hθ, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨r', hr1, hr2⟩ := exists_between (lt_min hρ.1 m2)
  have hr3 : r' < T' := hr2.trans_le (min_le_right _ _)
  obtain ⟨t', ht', E⟩ := H r' ⟨hr1, hr2.trans_le (min_le_left _ _)⟩
  refine ⟨r' / T', by rw [lt_div_iff₀ hT', mul_comm]; exact hr1, (div_le_one hT').2 hr3.le, fun σ hσ => ?_⟩
  have i0 : 0 ≤ σ := h0.trans (h1.le.trans hσ.1)
  have i1 : T' * σ ≤ r' := by have := (le_div_iff₀ hT').1 hσ.2; linarith
  have i2 : T' * σ₂ ≤ T' * σ := mul_le_mul_of_nonneg_left hσ.1 hT'.le
  have i3 : σ ≤ 1 := hσ.2.trans ((div_le_one hT').2 hr3.le)
  rw [rA σ ⟨i0, i3⟩]
  obtain ⟨w, hw, e1, e2⟩ := part_match hB (m1.trans hr1) ht0 ht'.1 ht'.2.le E (x := T' * σ) ⟨m1.le.trans i2, i1⟩
  have hwT : w ≤ T := by
    by_contra h
    obtain ⟨x', hx', e3⟩ := e2 T ⟨htT, (not_le.1 h).le⟩
    have h3 := hexit (e3 ▸ hS (hlive x' (m0.trans hx'.1) ((hx'.2.trans i1).trans_lt hr3)))
    exact h (hw.2.trans (ht'.2.le.trans h3.ge))
  rw [e1]
  rcases hT.1.eq_or_lt with h | h
  · have hw0 : w = 0 := le_antisymm (h ▸ hwT) (ht0.trans hw.1)
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [rB 0 ⟨le_rfl, zero_le_one⟩, mul_zero, hw0]⟩
  · have hw2 : w / T ∈ unitInterval := ⟨div_nonneg (ht0.trans hw.1) h.le, (div_le_one h).2 hwT⟩
    exact ⟨w / T, hw2, by rw [rB _ hw2, mul_div_cancel₀ _ h.ne']⟩

end IGBlueprint.Lib.N79_1FedPds
