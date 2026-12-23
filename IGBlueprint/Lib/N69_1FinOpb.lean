import IGBlueprint.Lib.N69_1FinOpa
import IGBlueprint.Lib.N69_1FinGeo
import IGBlueprint.Lib.N64_5FinWek

/-!
# Node 69.1: contacts tend to the opening

`Opn.contacts`: the contacts tend to the opening, for one field. `openStep_of`: the step `OpenStep` from 66.3 and 35.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_1 (EarlyIn realClosure)
open IGBlueprint.Lib.N4_3Rep (Phi Phi_surj Phi_mono Phi_zero Phi_one Phi_continuous)
open IGBlueprint.Lib.N5_2 (rawOf run_Phi)

local notation "𝕀" => unitInterval

variable {Z : BankPair} {X c : Curve} {u : ℂ}

namespace Opn

variable (h : Opn u Z X c)
include h

/-- The projected lift in the half-plane, on the clock of the lift. -/
theorem cts : ContinuousOn (coverIn u ∘ X.run) 𝕀 :=
  (N59_2Fin.continuous_diskToHalf u h.hu).comp_continuousOn (h.cont.comp (run_cts X).continuousOn fun t ht => ⟨t, ht, rfl⟩)

theorem img : (X.map (coverDisk u)).map (diskToHalf u) = Curve.ofFun (coverIn u ∘ X.run) := by
  have h1 : ContinuousOn (coverDisk u ∘ X.run) 𝕀 := h.cont.comp (run_cts X).continuousOn fun t ht => ⟨t, ht, rfl⟩
  have h2 : X.map (coverDisk u) = Curve.ofFun (coverDisk u ∘ X.run) := rfl
  rw [h2, N5_2.map_ofFun h1 (N59_2Fin.continuous_diskToHalf u h.hu)]; rfl

theorem inj {x y : Sph} (e : coverIn u x = coverIn u y) : coverDisk u x = coverDisk u y := N36_2Fin.inj_toHalf h.hu e

theorem back0 {t : ℝ} (ht : t ∈ 𝕀) (e : X.run t = pole) : t = 0 := by
  have hc : pole ∈ Z.contacts := by
    have := (N64_5Fin.weak_of h.enc.1).finish_con (s := .left)
    rwa [(h.enc.1.1 .left).2.2, h.start] at this
  exact (ord_once h.enc.1 hc ht e).trans (ord_once h.enc.1 hc ⟨le_rfl, zero_le_one⟩ h.start).symm

theorem back1 {t : ℝ} (ht : t ∈ 𝕀) (e : X.run t = pt 0) : t = 1 := by
  have : t ∈ X.times (pt 0) := ⟨ht, e⟩
  rw [h.last] at this; exact this

/-- The lift stays off the boundary. -/
theorem inside {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : X.run t ∈ half := by
  have htI : t ∈ 𝕀 := ⟨ht.1.le, ht.2.le⟩
  by_contra hn
  have h1 : X.run t ∈ frontier half := by
    rw [N1_1.isOpen_half.frontier_eq]; exact ⟨h.inh ⟨t, htI, rfl⟩, hn⟩
  rcases h.cov ⟨t, htI, rfl⟩ with h2 | h2
  · obtain ⟨C, hC, h3⟩ := mem_iUnion₂.1 h2
    exact hn (h.enc.2.2.2 C hC h3)
  · obtain ⟨s, r, hr, e⟩ := N57_2Fin.of_rim h2
    refine disjoint_left.1 (h.free s) ⟨r, ⟨lt_of_le_of_ne hr.1 fun h0 => ?_, lt_of_le_of_ne hr.2 fun h0 => ?_⟩, e⟩ h1
    · rw [← h0] at e
      exact ht.2.ne (h.back1 htI (e.symm.trans ((h.enc.1.1 s).2.1.trans h.finish)))
    · rw [h0] at e
      exact ht.1.ne' (h.back0 htI (e.symm.trans ((h.enc.1.1 s).2.2.trans h.start)))

/-- **The contacts tend to the opening.** -/
theorem contacts {t₀ : ℝ} (ht₀ : t₀ < 1) : ∃ r ∈ Ioo t₀ 1, (Z .left).run r ∈ Z.contacts := by
  set F : ℝ → Sph := coverIn u ∘ X.run with hF
  set Y := (X.map (coverDisk u)).map (diskToHalf u) with hY
  have hFc := h.cts
  have eY : Y = Curve.ofFun F := h.img
  obtain ⟨hY0, σ, hσ, τ, hτ, he, -⟩ := N57_1Fin.split_pos h.hu h.root h.same
  have hp0 : F 1 = coverIn u (pt 0) := by show coverIn u (X.run 1) = _; rw [show X.run 1 = pt 0 from h.finish]
  obtain ⟨V, hV, hVi⟩ := inj_pole u
  have e0 : ∀ᶠ t in 𝓝 (0 : ℝ), X.run t ∈ V := (run_cts X).continuousAt.eventually (by rw [show X.run 0 = pole from h.start]; exact hV)
  obtain ⟨W₁, hW₁, hV1⟩ := Metric.eventually_nhds_iff.1 e0
  have hV2 : ∀ t ∈ Ico (0 : ℝ) W₁, X.run t ∈ V := fun t ht => hV1 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2)
  have hdiff : ∀ S ∈ Ico (0 : ℝ) W₁, ∀ R ∈ Ico (0 : ℝ) W₁, F S = F R → X.run S = X.run R := fun S hS R hR e => hVi _ (hV2 S hS) _ (hV2 R hR) (h.inj e)
  have hsm : ∀ {t : ℝ}, 0 < t → t ≤ 1 → t < W₁ → F t ≠ F 0 := fun {t} h1 h2 h3 e =>
    h1.ne' (h.back0 ⟨h1.le, h2⟩ ((hdiff t ⟨h1.le, h3⟩ 0 ⟨le_rfl, hW₁⟩ e).trans h.start))
  have hL : 0 < Curve.clock (rawOf F) 1 := by
    have h1 : 0 < min (W₁ / 2) 1 := lt_min (by linarith) one_pos
    exact N16_1Fin.clock_of_ne hFc (s := min (W₁ / 2) 1) (t := 0) ⟨h1.le, min_le_right _ _⟩ ⟨le_rfl, zero_le_one⟩
      (hsm h1 (min_le_right _ _) ((min_le_left _ _).trans_lt (by linarith)))
  have hrun : ∀ U : 𝕀, Y.run (Phi (rawOf F) U) = F U := fun U => by rw [eY]; exact run_Phi hFc hL U
  have hpos : ∀ {η : 𝕀}, 0 < (η : ℝ) → (η : ℝ) < W₁ → 0 < (Phi (rawOf F) η : ℝ) := fun {η} h1 h2 => by
    refine lt_of_le_of_ne (Phi _ η).2.1 fun h3 => hsm h1 η.2.2 h2 ?_
    have h4 := hrun η
    have h5 := hrun 0
    rw [Phi_zero _ hL] at h5
    rw [← h3] at h4
    exact h4.symm.trans h5
  rcases h.near with ⟨σ₁, hσ₁, hth⟩ | hre
  swap
  · -- the line is not visited
    exfalso
    obtain ⟨t, ht, h1⟩ := hre σ hσ.1
    have h2 : t / σ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht.1 hσ.1, (div_lt_one hσ.1).2 ht.2⟩
    have h3 := he (t / σ) ⟨h2.1.le, h2.2.le⟩
    rw [mul_div_cancel₀ _ hσ.1.ne'] at h3
    have h4 : τ * (t / σ) ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hτ.1 h2.1, (mul_lt_of_lt_one_right hτ.1 h2.2).trans_le hτ.2⟩
    obtain ⟨U, hU⟩ := Phi_surj (rawOf F) hL ⟨_, h4.1.le, h4.2.le⟩
    have h5 : F U = c.run t := by rw [← hrun, hU]; exact h3.symm
    have hU0 : 0 < (U : ℝ) := lt_of_le_of_ne U.2.1 fun h6 => h4.1.ne' (by
      rw [show U = 0 from Subtype.ext h6.symm, Phi_zero _ hL] at hU; exact (congrArg Subtype.val hU).symm)
    have hU1 : (U : ℝ) < 1 := lt_of_le_of_ne U.2.2 fun h6 => h4.2.ne (by
      rw [show U = 1 from Subtype.ext h6, Phi_one _ hL] at hU; exact (congrArg Subtype.val hU).symm)
    obtain ⟨z, hz, h7⟩ := N57_2Fin.cov_disc u (h.inside ⟨hU0, hU1⟩)
    refine real_not_half h1 (h5 ▸ ?_)
    show diskToHalf u (coverDisk u (X.run U)) ∈ half
    rw [← h7]; exact N57_1Fin.inner_half h.hu hz
  -- the end of the comparison
  set ω := τ * (min σ₁ σ / σ) with hω
  have hm : 0 < min σ₁ σ := lt_min hσ₁.1 hσ.1
  have hω0 : 0 < ω := mul_pos hτ.1 (div_pos hm hσ.1)
  have e1 : ∀ᶠ t : 𝕀 in 𝓝 0, (Phi (rawOf F) t : ℝ) < ω :=
    (continuous_subtype_val.comp (Phi_continuous _)).continuousAt.eventually (gt_mem_nhds (show (Phi (rawOf F) 0 : ℝ) < ω by rw [Phi_zero _ hL]; exact hω0))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 e1
  obtain ⟨W, hW0, hW1, hWω⟩ : ∃ W : 𝕀, 0 < (W : ℝ) ∧ (W : ℝ) < W₁ ∧ (Phi (rawOf F) W : ℝ) < ω := by
    have h2 : 0 < min (min (δ / 2) (W₁ / 2)) 1 := lt_min (lt_min (by linarith) (by linarith)) one_pos
    refine ⟨⟨_, h2.le, min_le_right _ _⟩, h2, ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith), h1 ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    show |min (min (δ / 2) (W₁ / 2)) 1 - 0| < δ
    rw [sub_zero, abs_of_pos h2]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  -- a time before which the lift is off its later part and off the start of the bank
  set B : Set Sph := X.run '' Icc W 1 ∪ (Z .left).run '' Icc 0 t₀ with hB
  have hBc : IsClosed B := (isCompact_Icc.image (run_cts X)).isClosed.union (isCompact_Icc.image (run_cts _)).isClosed
  have hB0 : pole ∉ B := by
    rintro (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
    · have := h.back0 ⟨hW0.le.trans ht.1, ht.2⟩ e
      linarith [ht.1]
    · have h2 : (Z .left).run t = (Z .left).run 1 := e.trans (h.start.symm.trans (h.enc.1.1 .left).2.2.symm)
      have := (h.enc.1.1 .left).1 ⟨ht.1, ht.2.trans ht₀.le⟩ ⟨zero_le_one, le_rfl⟩ h2
      linarith [ht.2]
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), X.run t ∈ Bᶜ := (run_cts X).continuousAt.eventually (by
    rw [show X.run 0 = pole from h.start]; exact hBc.isOpen_compl.mem_nhds hB0)
  obtain ⟨δ', hδ', h2⟩ := Metric.eventually_nhds_iff.1 e2
  obtain ⟨η, hη0, hηδ, hηW⟩ : ∃ η : 𝕀, 0 < (η : ℝ) ∧ (η : ℝ) < δ' ∧ η ≤ W := by
    have h3 : 0 < min (δ' / 2) (W : ℝ) := lt_min (by linarith) hW0
    exact ⟨⟨_, h3.le, (min_le_right _ _).trans W.2.2⟩, h3, (min_le_left _ _).trans_lt (by linarith), Subtype.coe_le_coe.1 (show min (δ' / 2) (W : ℝ) ≤ W from min_le_right _ _)⟩
  have hηp := hpos hη0 ((show (η : ℝ) ≤ W from hηW).trans_lt hW1)
  -- the cut
  obtain ⟨v, hv, hv1, hv2⟩ := hth (min (Phi (rawOf F) η * σ / τ) (min σ₁ σ) / σ₁) (by
    refine div_pos (lt_min (div_pos (mul_pos hηp hσ.1) hτ.1) hm) hσ₁.1)
  have hv3 : σ₁ * v < min (Phi (rawOf F) η * σ / τ) (min σ₁ σ) := by
    have := (lt_div_iff₀ hσ₁.1).1 hv.2; linarith
  have hv0 : 0 < σ₁ * v := mul_pos hσ₁.1 hv.1
  have hvσ : σ₁ * v < σ := hv3.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set t' := τ * (σ₁ * v / σ) with ht'
  have ht'0 : 0 < t' := mul_pos hτ.1 (div_pos hv0 hσ.1)
  have ht'1 : t' < τ := mul_lt_of_lt_one_right hτ.1 ((div_lt_one hσ.1).2 hvσ)
  have ht'η : t' < Phi (rawOf F) η := by
    have h3 := (lt_div_iff₀ hτ.1).1 (hv3.trans_le (min_le_left _ _))
    rw [ht', ← mul_div_assoc, div_lt_iff₀ hσ.1]; linarith
  have hcut : ∀ S' ∈ Ico (0 : ℝ) t', ∀ R' ∈ Ioc t' ω, Y.run S' ≠ Y.run R' := fun S' hS R' hR e => by
    have hR1 : R' ≤ τ := hR.2.trans (mul_le_of_le_one_right hτ.1.le ((div_le_one hσ.1).2 (min_le_right _ _)))
    have hS1 : S' / τ ∈ 𝕀 := ⟨div_nonneg hS.1 hτ.1.le, (div_le_one hτ.1).2 (hS.2.le.trans ht'1.le)⟩
    have hR2 : R' / τ ∈ 𝕀 := ⟨div_nonneg (ht'0.trans hR.1).le hτ.1.le, (div_le_one hτ.1).2 hR1⟩
    have a1 := he _ hS1
    have a2 := he _ hR2
    rw [mul_div_cancel₀ _ hτ.1.ne'] at a1 a2
    have hσ' := hσ.1.ne'
    have hσ₁' := hσ₁.1.ne'
    have hτ' := hτ.1.ne'
    refine hv2 (σ * (S' / τ) / σ₁) ⟨div_nonneg (mul_nonneg hσ.1.le hS1.1) hσ₁.1.le, ?_⟩ (σ * (R' / τ) / σ₁) ⟨?_, ?_⟩ ?_
    · rw [div_lt_iff₀ hσ₁.1]
      have b1 : S' / τ < σ₁ * v / σ := (div_lt_iff₀ hτ.1).2 (by have := hS.2; rw [ht'] at this; linarith)
      have := (lt_div_iff₀ hσ.1).1 b1; linarith
    · rw [lt_div_iff₀ hσ₁.1]
      have b1 : σ₁ * v / σ < R' / τ := (lt_div_iff₀ hτ.1).2 (by have := hR.1; rw [ht'] at this; linarith)
      have := (div_lt_iff₀ hσ.1).1 b1; linarith
    · rw [div_le_one hσ₁.1]
      have b1 : R' / τ ≤ min σ₁ σ / σ := (div_le_iff₀ hτ.1).2 (by have := hR.2; rw [hω] at this; linarith)
      have := (le_div_iff₀ hσ.1).1 b1
      linarith [min_le_left σ₁ σ]
    · show c.run (σ₁ * _) = c.run (σ₁ * _)
      rw [mul_div_cancel₀ _ hσ₁', mul_div_cancel₀ _ hσ₁', a1, a2]; exact e
  obtain ⟨U, hU⟩ := Phi_surj (rawOf F) hL ⟨t', ht'0.le, ht'1.le.trans hτ.2⟩
  have hU' : (Phi (rawOf F) U : ℝ) = t' := by rw [hU]
  have hUη : U < η := not_le.1 fun h3 => absurd (show (Phi (rawOf F) η : ℝ) ≤ Phi (rawOf F) U from Phi_mono _ h3) (not_le.2 (hU' ▸ ht'η))
  have hUη' : (U : ℝ) < η := hUη
  have hU0 : 0 < (U : ℝ) := lt_of_le_of_ne U.2.1 fun h6 => ht'0.ne' (by
    rw [show U = 0 from Subtype.ext h6.symm, Phi_zero _ hL] at hU'; exact hU'.symm)
  have hηW' : (η : ℝ) ≤ W := hηW
  have hoff : ∀ S ∈ Icc (0 : ℝ) U, X.run S ∉ B := fun S hS => h2 (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hS.1]; linarith [hS.2])
  have hcon : X.run U ∈ Z.contacts := by
    refine cut_contact h.enc.1 U.2 fun S hS R hR e => ?_
    rcases lt_or_ge (W : ℝ) R with h3 | h3
    · exact absurd (Or.inl ⟨R, ⟨h3.le, hR.2⟩, e.symm⟩) (hoff S hS)
    · have hS' : S ∈ 𝕀 := ⟨hS.1, hS.2.trans U.2.2⟩
      have hR' : R ∈ 𝕀 := ⟨U.2.1.trans hR.1, hR.2⟩
      have p1 : (Phi (rawOf F) ⟨S, hS'⟩ : ℝ) ≤ t' := hU' ▸ (Phi_mono (rawOf F) (show (⟨S, hS'⟩ : 𝕀) ≤ U from hS.2))
      have p2 : t' ≤ (Phi (rawOf F) ⟨R, hR'⟩ : ℝ) := hU' ▸ (Phi_mono (rawOf F) (show U ≤ (⟨R, hR'⟩ : 𝕀) from hR.1))
      have p3 : (Phi (rawOf F) ⟨R, hR'⟩ : ℝ) ≤ ω := (show (Phi (rawOf F) ⟨R, hR'⟩ : ℝ) ≤ Phi (rawOf F) W from Phi_mono _ h3).trans hWω.le
      have e3 : F S = F R := congrArg (coverIn u) e
      have hSW : S ∈ Ico (0 : ℝ) W₁ := ⟨hS.1, by linarith [hS.2]⟩
      have hRW : R ∈ Ico (0 : ℝ) W₁ := ⟨hR'.1, h3.trans_lt hW1⟩
      have hUW : (U : ℝ) ∈ Ico (0 : ℝ) W₁ := ⟨U.2.1, by linarith⟩
      rcases p1.lt_or_eq with q1 | q1
      · rcases p2.lt_or_eq with q2 | q2
        · refine absurd ?_ (hcut _ ⟨(Phi _ _).2.1, q1⟩ _ ⟨q2, p3⟩)
          rw [hrun, hrun]; exact e3
        · have e4 := hrun ⟨R, hR'⟩
          rw [← q2, ← hU', hrun] at e4
          exact e.trans (hdiff R hRW U hUW e4.symm)
      · have e4 := hrun ⟨S, hS'⟩
        rw [q1, ← hU', hrun] at e4
        exact hdiff S hSW U hUW e4.symm
  obtain ⟨r, hr, er⟩ := hcon.1
  refine ⟨r, ⟨not_le.1 fun h3 => hoff U ⟨U.2.1, le_rfl⟩ (Or.inr ⟨r, ⟨hr.1, h3⟩, er⟩), lt_of_le_of_ne hr.2 fun h3 => ?_⟩, er ▸ hcon⟩
  rw [h3] at er
  exact hU0.ne' (h.back0 U.2 (er.symm.trans ((h.enc.1.1 .left).2.2.trans h.start)))

end Opn

end IGBlueprint.Lib.N69_1Fin
