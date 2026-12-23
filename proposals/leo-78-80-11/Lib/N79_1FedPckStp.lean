import IGBlueprint.Lib.N79_1FedPckCsg

/-!
# Node 79.1, the pocket theorem: gates of stopped lines

`Loc S M N`: at each real point of the curve `S`, strictly between its ends, the excursions which begin and end there have gates by the curves `M i`. `loc_stop`: gates of whole
lines give gates of the lines stopped at the exit from a half disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- Gates at all contacts of `S`, without the side of the foot. -/
def Loc {ι : Type} (S : Curve) (M : ι → Curve) (N : Set ℝ) : Prop :=
  ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, S.run τ = realPt Y → ∀ ρ > 0,
    (∀ τ₂ ∈ Ioc τ 1, (∀ u ∈ Ioo τ τ₂, S.run u ∈ half) → ∃ i f, f ∉ N ∧ HasGate S.trace (S.run '' Ioo τ τ₂) (M i).run Y ρ f) ∧
    (∀ τ₁ ∈ Ico 0 τ, (∀ u ∈ Ioo τ₁ τ, S.run u ∈ half) → ∃ i f, f ∉ N ∧ HasGate S.trace (S.run '' Ioo τ₁ τ) (M i).run Y ρ f)

/-- The outside of a half disc. -/
def outD (c ε : ℝ) : Set Sph := (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ

variable {c ε : ℝ} {L : Curve}

theorem run_firstTime {K : Set Sph} (hK : IsClosed K) (h : L.firstTime K < 1) : L.run (L.firstTime K) ∈ K := by
  have hn : (insert 1 {t ∈ I | L.run t ∈ K}).Nonempty := ⟨1, mem_insert _ _⟩
  have hc : IsClosed (insert 1 {t ∈ I | L.run t ∈ K} : Set ℝ) := by
    rw [insert_eq]; exact isClosed_singleton.union (isClosed_Icc.inter (hK.preimage (N62_6Fin.run_c L)))
  rcases hc.csInf_mem hn ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩ with h1 | h1
  · exact absurd h1 h.ne
  · exact h1.2

theorem not_mem_before {K : Set Sph} {t : ℝ} (h0 : 0 ≤ t) (h : t < L.firstTime K) : L.run t ∉ K := fun hK =>
  absurd (csInf_le ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩ (.inr ⟨⟨h0, (h.trans_le (N37_3.firstTime_mem L K).2).le⟩, hK⟩)) (not_le.2 h)

theorem isClosed_outD (hL : L.trace ⊆ closure half) (h : L.firstTime (outD c ε) < 1) : L.run (L.firstTime (outD c ε)) ∈ outD c ε := by
  -- the closed set `outside of the ball`
  have hK : IsClosed (pt '' ball (((-c:ℝ):ℂ)) ε)ᶜ := (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl
  have key : ∀ t ∈ I, L.run t ∈ outD c ε ↔ L.run t ∈ (pt '' ball (((-c:ℝ):ℂ)) ε)ᶜ := fun t ht => by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨ζ, hζ, h⟩
      exact ⟨ζ, by rw [mem_ball, dist_eq_norm]; push_cast; rw [sub_neg_eq_add]; exact hζ.2, h⟩
    · rintro ⟨ζ, hζ, h⟩
      rw [mem_ball, dist_eq_norm] at hζ; push_cast at hζ; rw [sub_neg_eq_add] at hζ
      refine ⟨ζ, ⟨?_, hζ⟩, h⟩
      have h1 := hL ⟨t, ht, rfl⟩
      rw [← h] at h1
      rcases half_or_real h1 (OnePoint.coe_ne_infty _) with ⟨w, hw, hw'⟩ | ⟨a, ha⟩
      · have : w = ζ := OnePoint.coe_injective hw'
        rw [← this]; exact le_of_lt hw
      · have : ζ = (a:ℂ) := OnePoint.coe_injective ha
        rw [this]; simp
  have e : L.firstTime (outD c ε) = L.firstTime (pt '' ball (((-c:ℝ):ℂ)) ε)ᶜ := by
    unfold Curve.firstTime
    congr 2
    ext t
    exact and_congr_right fun ht => key t ht
  refine (key _ (N37_3.firstTime_mem L _)).2 ?_
  rw [e] at h ⊢
  exact run_firstTime hK h

/-- A gate of the whole line, in a ball inside the half disc, is a gate of the stopped line. -/
theorem gate_stop {T T₀ : Set Sph} {Y ρ f : ℝ} (hL : L.trace ⊆ closure half) (hb : ∀ ζ ∈ ball (Y:ℂ) ρ, ‖ζ + c‖ < ε) (g : HasGate T T₀ L.run Y ρ f) :
    HasGate T T₀ (L.through (outD c ε)).run Y ρ f := by
  obtain ⟨a, t, h0, hat, h1, ha, haT, hin, hT, hh, hs⟩ := g
  set F := L.firstTime (outD c ε) with hF
  have hFI := N37_3.firstTime_mem L (outD c ε)
  have htF : t < F := by
    by_contra hn
    have h2 := isClosed_outD hL ((not_lt.1 hn).trans_lt h1)
    refine h2 ?_
    obtain ⟨ζ, hζ, h3⟩ := hs F ⟨hFI.1, not_lt.1 hn⟩
    refine ⟨ζ, ⟨?_, hb ζ hζ⟩, h3⟩
    have h4 := hL ⟨F, hFI, rfl⟩
    rw [← h3] at h4
    rcases half_or_real h4 (OnePoint.coe_ne_infty _) with ⟨w, hw, hw'⟩ | ⟨a, ha⟩
    · have : w = ζ := OnePoint.coe_injective hw'
      rw [← this]; exact le_of_lt hw
    · have : ζ = (a:ℂ) := OnePoint.coe_injective ha
      rw [this]; simp
  have hF0 : 0 < F := (h0.trans_lt hat).trans htF
  have hr : ∀ s ∈ I, (L.through (outD c ε)).run s = L.run (F * s) := fun s hs => N1_1.part_run L hFI hs
  have e : ∀ x, F * (x / F) = x := fun x => mul_div_cancel₀ _ hF0.ne'
  have k1 : a / F ∈ I := ⟨div_nonneg h0 hF0.le, (div_le_one hF0).2 (hat.trans htF).le⟩
  have k2 : t / F ∈ I := ⟨div_nonneg (h0.trans hat.le) hF0.le, (div_le_one hF0).2 htF.le⟩
  refine ⟨a / F, t / F, k1.1, (div_lt_div_iff_of_pos_right hF0).2 hat, (div_lt_one hF0).2 htF, by rw [hr _ k1, e]; exact ha, by rw [hr _ k1, e]; exact haT,
    fun u hu => ?_, by rw [hr _ k2, e]; exact hT, by rw [hr _ k2, e]; exact hh, fun u hu => ?_⟩
  · rw [hr _ ⟨k1.1.trans hu.1.le, hu.2.le.trans k2.2⟩]
    exact hin _ ⟨by have := hu.1; rwa [div_lt_iff₀' hF0] at this, by have := hu.2; rwa [lt_div_iff₀' hF0] at this⟩
  · rw [hr _ ⟨hu.1, hu.2.trans k2.2⟩]
    exact hs _ ⟨mul_nonneg hF0.le hu.1, by have := hu.2; rwa [le_div_iff₀' hF0] at this⟩

/-- A gate of the stopped line is a gate of the whole line. -/
theorem gate_unstop {K T T₀ : Set Sph} {Y ρ f : ℝ} (g : HasGate T T₀ (L.through K).run Y ρ f) : HasGate T T₀ L.run Y ρ f := by
  obtain ⟨a, t, h0, hat, h1, ha, haT, hin, hT, hh, hs⟩ := g
  set F := L.firstTime K with hF
  have hFI := N37_3.firstTime_mem L K
  have hr : ∀ s ∈ I, (L.through K).run s = L.run (F * s) := fun s hs => N1_1.part_run L hFI hs
  have k1 : a ∈ I := ⟨h0, (hat.trans h1).le⟩
  have k2 : t ∈ I := ⟨h0.trans hat.le, h1.le⟩
  have hF0 : 0 < F := lt_of_le_of_ne hFI.1 fun h => by
    have e1 := hr a k1; have e2 := hr t k2
    rw [← h, zero_mul] at e1 e2
    rw [e2, ← e1, ha] at hh; exact real_not_half _ hh
  refine ⟨F * a, F * t, mul_nonneg hF0.le h0, mul_lt_mul_of_pos_left hat hF0, (mul_lt_of_lt_one_right hF0 h1).trans_le hFI.2, by rw [← hr _ k1]; exact ha,
    by rw [← hr _ k1]; exact haT, fun u hu => ?_, by rw [← hr _ k2]; exact hT, by rw [← hr _ k2]; exact hh, fun u hu => ?_⟩
  · have e : F * (u / F) = u := mul_div_cancel₀ _ hF0.ne'
    have h3 : u / F ∈ Ioo a t := ⟨by rw [lt_div_iff₀' hF0]; exact hu.1, by rw [div_lt_iff₀' hF0]; exact hu.2⟩
    have := hin _ h3
    rwa [hr _ ⟨h0.trans h3.1.le, h3.2.le.trans h1.le⟩, e] at this
  · have e : F * (u / F) = u := mul_div_cancel₀ _ hF0.ne'
    have h3 : u / F ∈ Icc 0 t := ⟨div_nonneg hu.1 hF0.le, by rw [div_le_iff₀' hF0]; exact hu.2⟩
    have := hs _ h3
    rwa [hr _ ⟨h3.1, h3.2.trans h1.le⟩, e] at this

theorem HasGate.mono {T T' T₀ T₀' : Set Sph} {D : ℝ → Sph} {Y ρ ρ' f : ℝ} (hT : T' ⊆ T) (hT₀ : T₀ ⊆ T₀') (hρ : ρ ≤ ρ') (g : HasGate T T₀ D Y ρ f) : HasGate T' T₀' D Y ρ' f := by
  obtain ⟨a, t, h0, hat, h1, ha, haT, hin, hT', hh, hs⟩ := g
  exact ⟨a, t, h0, hat, h1, ha, fun h => haT (hT h), fun u hu => ⟨(hin u hu).1, fun h => (hin u hu).2 (hT h)⟩, hT₀ hT', hh, fun u hu => image_mono (ball_subset_ball hρ) (hs u hu)⟩

/-- **Gates of the stopped lines.** -/
theorem loc_stop {ι : Type} {e : ι → ℝ} {M : ι → Curve} {N : Set ℝ} {v : ℝ} (hM : ∀ i, (M i).trace ⊆ closure half ∧ (M i).run 0 = realPt (e i))
    (h : ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, L.run τ = realPt Y → ∀ ρ > 0, GatesAt L.run L.trace (fun i => (M i).run) N v Y ρ τ) :
    Loc (L.through (outD c ε)) (fun i : {i // |e i + c| < ε} => (M i).through (outD c ε)) N := by
  intro τ hτ Y hY ρ hρ
  set F := L.firstTime (outD c ε) with hF
  have hFI := N37_3.firstTime_mem L (outD c ε)
  have hr : ∀ s ∈ I, (L.through (outD c ε)).run s = L.run (F * s) := fun s hs => N1_1.part_run L hFI hs
  have hsubT : (L.through (outD c ε)).trace ⊆ L.trace := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hr s hs]; exact ⟨_, ⟨mul_nonneg hFI.1 hs.1, (mul_le_of_le_one_right hFI.1 hs.2).trans hFI.2⟩, rfl⟩
  rcases hFI.1.eq_or_lt with h0 | hF0
  · -- a constant curve has no excursions
    have h0 : F = 0 := h0.symm
    have hc : ∀ s ∈ I, (L.through (outD c ε)).run s = realPt Y := fun s hs => by
      rw [hr s hs, h0, zero_mul, ← hY, hr τ (Ioo_subset_Icc_self hτ), h0, zero_mul]
    refine ⟨fun τ₂ hτ₂ hexc => ?_, fun τ₁ hτ₁ hexc => ?_⟩
    · have := hexc ((τ + τ₂) / 2) ⟨by linarith [hτ₂.1], by linarith [hτ₂.1]⟩
      rw [hc _ ⟨by linarith [hτ₂.1, hτ.1], by linarith [hτ₂.1, hτ₂.2]⟩] at this
      exact absurd this (real_not_half _)
    · have := hexc ((τ₁ + τ) / 2) ⟨by linarith [hτ₁.2], by linarith [hτ₁.2]⟩
      rw [hc _ ⟨by linarith [hτ₁.1, hτ.1], by linarith [hτ₁.2, hτ.2]⟩] at this
      exact absurd this (real_not_half _)
  have hFτ : F * τ < F := mul_lt_of_lt_one_right hF0 hτ.2
  have hY' : L.run (F * τ) = realPt Y := by rw [← hr τ (Ioo_subset_Icc_self hτ)]; exact hY
  -- `Y` is in the half disc
  have hYd : |Y + c| < ε := by
    have h1 := not_mem_before (L := L) (K := outD c ε) (mul_nonneg hF0.le hτ.1.le) hFτ
    rw [hY'] at h1
    obtain ⟨ζ, hζ, h2⟩ := not_not.1 h1
    have : ζ = (Y:ℂ) := OnePoint.coe_injective h2
    have h3 := hζ.2
    rwa [this, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h3
  set ρ' := min ρ (ε - |Y + c|) with hρ'
  have hρ0 : 0 < ρ' := lt_min hρ (by linarith)
  have hb : ∀ ζ ∈ ball (Y:ℂ) ρ', ‖ζ + c‖ < ε := fun ζ hζ => by
    rw [mem_ball, dist_eq_norm] at hζ
    have h1 : ‖ζ + c‖ ≤ ‖ζ - Y‖ + |Y + c| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1; push_cast; ring
    have := hζ.trans_le (min_le_right _ _)
    linarith
  have hidx : ∀ i f T₀, HasGate L.trace T₀ (M i).run Y ρ' f → |e i + c| < ε := fun i f T₀ g => by
    obtain ⟨a, t, g0, g1, -, -, -, -, -, -, g2⟩ := g
    obtain ⟨ζ, hζ, h1⟩ := g2 0 ⟨le_rfl, g0.trans g1.le⟩
    rw [(hM i).2] at h1
    have : ζ = (e i:ℂ) := OnePoint.coe_injective h1
    have h3 := hb ζ hζ
    rwa [this, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h3
  have hG := h (F * τ) ⟨mul_pos hF0 hτ.1, hFτ.trans_le hFI.2⟩ Y hY' ρ' hρ0
  have himg : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → L.run '' Ioo (F * a) (F * b) ⊆ (L.through (outD c ε)).run '' Ioo a b := by
    rintro a b ha hb _ ⟨s, hs, rfl⟩
    have h3 : s / F ∈ Ioo a b := ⟨by rw [lt_div_iff₀' hF0]; exact hs.1, by rw [div_lt_iff₀' hF0]; exact hs.2⟩
    exact ⟨s / F, h3, by rw [hr _ ⟨ha.trans h3.1.le, h3.2.le.trans hb⟩, mul_div_cancel₀ _ hF0.ne']⟩
  have hexc' : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → (∀ u ∈ Ioo a b, (L.through (outD c ε)).run u ∈ half) → ∀ u ∈ Ioo (F * a) (F * b), L.run u ∈ half := fun a b ha hb h u hu => by
    obtain ⟨s, hs, h1⟩ := himg a b ha hb ⟨u, hu, rfl⟩
    rw [← h1]; exact h s hs
  refine ⟨fun τ₂ hτ₂ hexc => ?_, fun τ₁ hτ₁ hexc => ?_⟩
  · obtain ⟨i, f, hf, -, g⟩ := hG.1 (F * τ₂) ⟨mul_lt_mul_of_pos_left hτ₂.1 hF0, (mul_le_of_le_one_right hF0.le hτ₂.2).trans hFI.2⟩ (hexc' τ τ₂ hτ.1.le hτ₂.2 hexc)
    exact ⟨⟨i, hidx i f _ g⟩, f, hf, (gate_stop (hM i).1 hb g).mono hsubT (himg τ τ₂ hτ.1.le hτ₂.2) (min_le_left _ _)⟩
  · obtain ⟨i, f, hf, -, g⟩ := hG.2 (F * τ₁) ⟨mul_nonneg hF0.le hτ₁.1, mul_lt_mul_of_pos_left hτ₁.2 hF0⟩ (hexc' τ₁ τ hτ₁.1 hτ.2.le hexc)
    exact ⟨⟨i, hidx i f _ g⟩, f, hf, (gate_stop (hM i).1 hb g).mono hsubT (himg τ₁ τ hτ₁.1 hτ.2.le) (min_le_left _ _)⟩

end IGBlueprint.Lib.N79_1Fed
