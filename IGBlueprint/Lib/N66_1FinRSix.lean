import IGBlueprint.Lib.N66_1FinRInfC
import IGBlueprint.Lib.N66_1FinRLnr
import IGBlueprint.Lib.N66_1FinCelFlt
import IGBlueprint.Lib.N65_4FinPAsm

/-!
# Node 66.1, `ReadStep`: no extra turns at any time

`ae_six`: almost surely, near each time at which the image of a bank is in the half-plane, the bank has the heights of its colour, with no extra turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N67_1Fin (RealTurn Pic)

variable {u : ℂ} {J : Curve} {a : ℝ → ℝ → ℝ} {t b : ℝ}

/-- The image of a bank is continuous. -/
theorem Bnk.img_cont (B : Bnk u J a) : ContinuousOn (fun r => coverOut u (J.run r)) (Icc 0 1) :=
  B.cts.comp (N17_2Window.continuous_run J).continuousOn fun r hr => ⟨r, hr, rfl⟩

/-- A point of the image which is not in the half-plane is real. -/
theorem Bnk.img_real (B : Bnk u J a) (hu : u ∈ H) (hb : b ∈ Ioo (0 : ℝ) 1) (hp : coverOut u (J.run b) ≠ pole) (hh : coverOut u (J.run b) ∉ half) :
    ∃ y : ℝ, coverOut u (J.run b) = realPt y := by
  have h1 := N49_5Fin.cover_mem hu (B.mem hb) (B.ne_zero ⟨hb.1, hb.2.le⟩)
  have h2 : coverOut u (J.run b) ∈ frontier half := ⟨h1, by rwa [N1_1.isOpen_half.interior_eq]⟩
  obtain ⟨y, hy⟩ := (front_real hp).1 h2
  exact ⟨y, hy.symm⟩

/-- A time in the half-plane: it is in an interval of such times which starts inside, and ends at a contact or at the pole. -/
theorem Bnk.exc (B : Bnk u J a) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : coverOut u (J.run t) ∈ half) : ∃ t₀ ∈ Ioo 0 t, ∃ b ∈ Ioc t 1,
    (∀ r ∈ Ioo t₀ b, coverOut u (J.run r) ∈ half) ∧ (b < 1 → coverOut u (J.run b) ∉ half) := by
  have hc : ContinuousAt (fun r => coverOut u (J.run r)) t := B.img_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨t₀, ht₀, h1⟩ : ∃ t₀ ∈ Ioo 0 t, ∀ r ∈ Ioc t₀ t, coverOut u (J.run r) ∈ half := by
    have h2 : ∀ᶠ r in 𝓝[≤] t, coverOut u (J.run r) ∈ half := nhdsWithin_le_nhds (hc.eventually (N1_1.isOpen_half.mem_nhds hh))
    obtain ⟨l, hl, h3⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' ht.1).1 h2
    refine ⟨max l (t / 2), ⟨lt_of_lt_of_le (half_pos ht.1) (le_max_right _ _), max_lt hl (half_lt_self ht.1)⟩, fun r hr => h3 ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩⟩
  set Q : Set ℝ := Icc t 1 ∩ (fun r => coverOut u (J.run r)) ⁻¹' halfᶜ with hQ
  have hQc : IsClosed Q := (B.img_cont.mono (Icc_subset_Icc ht.1.le le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc N1_1.isOpen_half.isClosed_compl
  by_cases hne : Q.Nonempty
  · obtain ⟨b, hb, hmin⟩ := (isCompact_Icc.of_isClosed_subset hQc inter_subset_left).exists_isLeast hne
    have hbt : t < b := lt_of_le_of_ne hb.1.1 fun e => hb.2 (e ▸ hh)
    refine ⟨t₀, ht₀, b, ⟨hbt, hb.1.2⟩, fun r hr => ?_, fun _ => hb.2⟩
    rcases le_or_gt r t with h2 | h2
    · exact h1 r ⟨hr.1, h2⟩
    · by_contra h3
      exact absurd (hmin ⟨⟨h2.le, hr.2.le.trans hb.1.2⟩, h3⟩) (not_le.2 hr.2)
  · refine ⟨t₀, ht₀, 1, ⟨ht.2, le_rfl⟩, fun r hr => ?_, fun h => absurd h (lt_irrefl _)⟩
    rcases le_or_gt r t with h2 | h2
    · exact h1 r ⟨hr.1, h2⟩
    · by_contra h3
      exact hne ⟨r, ⟨h2.le, hr.2.le⟩, h3⟩

/-- **No extra turns.** -/
theorem ae_six (hi : N66_3Fin.Inp) (hS : N65_1Fin.Strong) (hI : Inputs) {K : ℝ} {w : Word} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ s a, startingSecants (joined (fusedAt K w g u) s) a → Bnk u (joined (fusedAt K w g u) s) a ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, coverOut u ((joined (fusedAt K w g u) s).run t) ∈ half →
        RidAt (dual K) u (centeredOut (dual K) g) (joined (fusedAt K w g u) s) a s 0 t := by
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨S₀, hS₀, -⟩ := N62_8Fin.exists_read_carrier hk.1
  filter_upwards [ae_ride hI hK hw hu, ae_inf hi hK hw hu, N65_4Fin.lapRule'_of hi hS K hK S₀ hS₀ w hw u hu] with g h1 h2 h3 s a ha
  obtain ⟨B, hR⟩ := h1 s a ha
  refine ⟨B, fun t ht hh => ?_⟩
  obtain ⟨t₀, ht₀, b, hb, hup, hbn⟩ := B.exc ht hh
  have hsub : ∀ r ∈ Ioo t₀ b, r ∈ Ioo (0 : ℝ) 1 := fun r hr => ⟨ht₀.1.trans hr.1, hr.2.trans_le hb.2⟩
  obtain ⟨n, hn⟩ := rid_const (s := s) hk (isPreconnected_Ioo (a := t₀) (b := b)) ⟨t, ht₀.2, hb.1⟩ fun r hr => hR r (hsub r hr) (hup r hr)
  have h0 : n = 0 := by
    rcases hb.2.lt_or_eq with hb1 | rfl
    · have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans hb.1, hb1⟩
      obtain ⟨φ, hφ, hφm⟩ := N65_4Fin.cover_pic hu B.simple (fun r hr => B.ne_zero hr) B.cts
      obtain ⟨hp, hT⟩ := h3 s b hbI
      obtain ⟨y, hy⟩ := B.img_real hu hbI hp (hbn hb1)
      obtain ⟨m, σ, hT, hl⟩ := hT (φ b) ⟨hφ.zero ▸ hφm ⟨le_rfl, zero_le_one⟩ ⟨hbI.1.le, hb1.le⟩ hbI.1, hφ.one ▸ hφm ⟨hbI.1.le, hb1.le⟩ ⟨zero_le_one, le_rfl⟩ hb1⟩ (by
        have := hφ.part 0 b le_rfl hbI.1.le hb1.le
        rwa [hφ.zero] at this) y hy
      exact landed_zero hk hu B hφ hφm ht₀.1.le (ht₀.2.trans hb.1) hb1 hup hy hT hl hn
    · obtain ⟨r, hr, hr'⟩ := ((h2 s a ha B t₀ (ht₀.2.trans hb.1) hup).and (Ioo_mem_nhdsLT (ht₀.2.trans hb.1))).exists
      have h4 := (hn r hr').self_of_nhds
      exact offs_inj (s := s) hk (h4.1.off_eq hr h4.2)
  rw [← h0]; exact hn t ⟨ht₀.2, hb.1⟩

end IGBlueprint.Lib.N66_1Fin
