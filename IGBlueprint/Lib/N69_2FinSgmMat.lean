import IGBlueprint.Lib.N69_2FinSgmGeo
import IGBlueprint.Lib.N69_2FinBnkAsm
import IGBlueprint.Lib.N69_4FinPth

/-!
# Node 69.2, `SeamGerm`: two curves on one line of the logarithmic plane

`Z` runs along the line `L` up to the time `b`, and is at the seam at the time `T < b`. The first sample `c` of the walk of the copy runs, behind the chart of the copy, along the
same line. **`seam_match`**: then a piece of `Z` from the time `T` on is the image of a piece of `c`. **`seam_agree`**: so `Z` starts at `T` as the walk of the copy.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc pk)
open IGBlueprint.Lib.N29_8Geo (il il_mem il_mono)
open IGBlueprint.Lib.N60_4Fin (run_cont)
open IGBlueprint.Lib.N69_4Fin (pre_trans agree_up agree_down map_prefix nontriv_part)

variable {K : ℝ} {a : Arrival} {Ψ : SphereMap} {u : ℂ} {k : ℤ} {S Z c : Curve} {l : ℝ} {δ : ℝ} {q : ℂ} {s t T b t₀ : ℝ} {L L₁ : ℝ → ℂ} {κ τ : ℝ → ℝ}

/-- A continuous injection on a compact set has a continuous inverse on the image. -/
theorem inv_cont {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β] [Nonempty α] {f : α → β} {A : Set α} (hA : IsCompact A)
    (hf : ContinuousOn f A) (hi : InjOn f A) : ContinuousOn (Function.invFunOn f A) (f '' A) := by
  refine continuousOn_iff_isClosed.2 fun s hs => ⟨f '' (A ∩ s), ((hA.inter_right hs).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hys, x, hx, rfl⟩
    rw [hi.leftInvOn_invFunOn hx] at hys
    exact ⟨⟨x, ⟨hx, hys⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxs⟩, rfl⟩, -⟩
    exact ⟨by rw [hi.leftInvOn_invFunOn hx]; exact hxs, x, hx, rfl⟩

theorem arc_away {f : ℝ → ℂ} (hf : ProperLine f) {r w : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (h : r < w) :
    (lineArc f '' Icc w 1)ᶜ ∈ 𝓝 (lineArc f r) := by
  have hsub : Icc w 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hw.1
  refine ((isCompact_Icc.image_of_continuousOn ((N29_5Fin.lineArc_continuousOn hf).mono hsub)).isClosed.isOpen_compl).mem_nhds ?_
  rintro ⟨v, hv, e⟩
  rw [N29_5Fin.lineArc_injOn hf (hsub hv) hr e] at hv
  exact absurd hv.1 (not_le.2 h)

/-- **A piece of `Z` from the seam on is the image of a piece of the sample.** -/
theorem seam_match (hu : u ∈ H) (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hD : Dsc u k a Ψ L₁ δ q s t) (hL : ProperLine L) (hZ : Z.Simple)
    (hZ0 : Z.start = pt 0) (hb1 : b ≤ 1) (hT : T ∈ Ico 0 b) (hTy : Z.run T = Ψ (realPt a.seam)) (Rr : Rn u k Z L b κ) (hc0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hτ : StrictMonoOn τ (Ioc 0 t₀))
    (hrun : ∀ v ∈ Ioc 0 t₀, (∃ z ∈ tipped δ, c.run v = pt z) ∧ lk u k (fst a Ψ (c.run v)) = L (τ v)) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ T' ∈ Ioc T 1, Z.part T T' = (c.part 0 t₁).map (fst a Ψ) := by
  have hb : 0 < b := hT.1.trans_lt hT.2
  have hbI : b ∈ Ioc 0 b := ⟨hb, le_rfl⟩
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1, hT.2.le.trans hb1⟩
  have hc0' : c.run 0 = pt 0 := hc0
  set G : ℝ → Sph := fun v => fst a Ψ (c.run v) with hG
  have hG0 : G 0 = Ψ (realPt a.seam) := by show fst a Ψ (c.run 0) = _; rw [hc0']; exact fst_zero hS
  have hGc : ContinuousOn G (Icc 0 1) := (fst_cont hS hU).comp (run_cont c).continuousOn fun v hv => hc ⟨v, hv, rfl⟩
  have hGh : ∀ v ∈ Ioc 0 t₀, G v ∈ half := fun v hv => by
    obtain ⟨⟨z, hz, e⟩, -⟩ := hrun v hv
    show fst a Ψ (c.run v) ∈ _; rw [e]; exact hD.half z hz
  -- the tip on the line
  obtain ⟨s₂, hs₂, hs₂', e₂⟩ : ∃ s₂ ∈ Icc (0 : ℝ) 1, s₂ < il (κ b) ∧ lineArc L s₂ = q := by
    rcases hD.tip with ⟨-, h⟩ | ⟨h, h'⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (il_mem _).1, by rw [h]; exact N29_5Fin.lineArc_zero⟩
    · have p1 : 0 < T := hT.1.lt_of_ne fun e => N57_2Fin.half_ne h (by rw [← hTy, ← e]; exact hZ0)
      have m1 : T ∈ Ioc 0 b := ⟨p1, hT.2.le⟩
      exact ⟨il (κ T), Ioo_subset_Icc_self (il_mem _), il_mono (Rr.mono m1 hbI hT.2), by rw [arc_il, ← Rr.eq T m1, hTy, h']⟩
  -- the sample near the seam
  have hlim : Tendsto (fun v => value (c.run v)) (𝓝[Ioc 0 t₀] 0) (𝓝[tipped δ] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : ContinuousAt value (c.run 0) := N59_2Fin.continuousAt_value' (by rw [hc0']; exact OnePoint.coe_ne_infty _)
      have h2 : Tendsto (fun v => value (c.run v)) (𝓝 0) (𝓝 (value (c.run 0))) := (ContinuousAt.comp (f := c.run) h1 (run_cont c).continuousAt).tendsto
      rw [hc0'] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      obtain ⟨⟨z, hz, e⟩, -⟩ := hrun v hv
      rw [e]; exact hz
  have hev := (hD.lim.comp hlim).eventually_mem (e₂ ▸ arc_away hL hs₂ (Ioo_subset_Icc_self (il_mem (κ b))) hs₂')
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set t₁ := min (ε / 2) t₀ with ht₁
  have h01 : 0 < t₁ := lt_min (by linarith) ht₀.1
  have h1t : t₁ ≤ t₀ := min_le_right _ _
  have hsub : ∀ v ∈ Ioc 0 t₁, v ∈ Ioc 0 t₀ := fun v hv => ⟨hv.1, hv.2.trans h1t⟩
  have hlow : ∀ v ∈ Ioc 0 t₁, τ v < κ b := fun v hv => by
    by_contra hn
    have h1 := hball ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hv.1]; linarith [hv.2, min_le_left (ε / 2) t₀], hsub v hv⟩
    refine h1 ⟨il (τ v), ⟨il_mono.monotone (not_lt.1 hn), (il_mem _).2.le⟩, ?_⟩
    obtain ⟨⟨z, hz, e⟩, h2⟩ := hrun v (hsub v hv)
    show _ = pk (Fz u k a Ψ (value (c.run v)))
    rw [arc_il, ← h2]
    show _ = pk (lk u k (fst a Ψ (pt (value (c.run v)))))
    rw [e]; rfl
  have hon : ∀ v ∈ Ioc 0 t₁, ∃ s ∈ Ioc 0 b, κ s = τ v ∧ Z.run s = G v := fun v hv => by
    obtain ⟨s, hs, e⟩ := Rr.surj (τ v) (hlow v hv).le
    exact ⟨s, hs, e, lk_inj hu (Rr.half s hs) (hGh v (hsub v hv)) (by rw [Rr.eq s hs, e]; exact (hrun v (hsub v hv)).2.symm)⟩
  -- the clock
  have hZi : InjOn Z.run (Icc 0 1) := fun x hx y hy e => hZ hx hy e
  set ψ : ℝ → ℝ := fun v => Function.invFunOn Z.run (Icc 0 1) (G v) with hψ
  have hψ0 : ψ 0 = T := by show Function.invFunOn _ _ (G 0) = T; rw [hG0, ← hTy]; exact hZi.leftInvOn_invFunOn hTI
  have hψs : ∀ v ∈ Ioc 0 t₁, ψ v ∈ Ioc 0 b ∧ κ (ψ v) = τ v ∧ Z.run (ψ v) = G v := fun v hv => by
    obtain ⟨s, hs, e, e'⟩ := hon v hv
    have : ψ v = s := by show Function.invFunOn _ _ (G v) = s; rw [← e']; exact hZi.leftInvOn_invFunOn ⟨hs.1.le, hs.2.trans hb1⟩
    rw [this]; exact ⟨hs, e, e'⟩
  have hψr : ∀ v ∈ Icc 0 t₁, Z.run (ψ v) = G v := fun v hv => by
    rcases hv.1.eq_or_lt with h | h
    · rw [← h, hψ0, hTy, hG0]
    · exact (hψs v ⟨h, hv.2⟩).2.2
  have hψc : ContinuousOn ψ (Icc 0 t₁) := by
    refine (inv_cont isCompact_Icc (run_cont Z).continuousOn hZi).comp (hGc.mono (Icc_subset_Icc_right (h1t.trans ht₀.2.le))) fun v hv => ?_
    rcases hv.1.eq_or_lt with h | h
    · exact ⟨T, hTI, by rw [← h, hG0, hTy]⟩
    · obtain ⟨h1, -, h3⟩ := hψs v ⟨h, hv.2⟩
      exact ⟨_, ⟨h1.1.le, h1.2.trans hb1⟩, h3⟩
  have hψm : StrictMonoOn ψ (Ioc 0 t₁) := fun v hv w hw h => by
    obtain ⟨h1, h2, -⟩ := hψs v hv
    obtain ⟨h3, h4, -⟩ := hψs w hw
    exact (Rr.mono.lt_iff_lt h1 h3).1 (by rw [h2, h4]; exact hτ (hsub v hv) (hsub w hw) h)
  have hψT : ∀ w ∈ Ioc 0 t₁, T ≤ ψ w := fun w hw => by
    have h1 : Tendsto ψ (𝓝[Ioo 0 w] 0) (𝓝 (ψ 0)) := (hψc 0 ⟨le_rfl, h01.le⟩).mono fun v hv => ⟨hv.1.le, hv.2.le.trans hw.2⟩
    have : (𝓝[Ioo 0 w] (0 : ℝ)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hw.1]; infer_instance
    rw [hψ0] at h1
    refine le_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with v hv using (hψm ⟨hv.1, hv.2.le.trans hw.2⟩ hw hv.2).le
  have hψM : MonotoneOn ψ (Icc 0 t₁) := fun v hv w hw h => by
    rcases hv.1.eq_or_lt with h' | h'
    · rcases hw.1.eq_or_lt with h'' | h''
      · rw [← h', ← h'']
      · rw [← h', hψ0]; exact hψT w ⟨h'', hw.2⟩
    · exact hψm.monotoneOn ⟨h', hv.2⟩ ⟨h'.trans_le h, hw.2⟩ h
  have hlast : t₁ ∈ Ioc 0 t₁ := ⟨h01, le_rfl⟩
  have hhalf : t₁ / 2 ∈ Ioc 0 t₁ := ⟨by linarith, by linarith⟩
  have h11 : t₁ < 1 := h1t.trans_lt ht₀.2
  refine ⟨t₁, ⟨h01, h11⟩, ψ t₁, ⟨(hψT _ hhalf).trans_lt (hψm hhalf hlast (by linarith)), (hψs _ hlast).1.2.trans hb1⟩, ?_⟩
  have h := N47_2Fin.part_of h01.le hψc hψM hψr
  rw [hψ0] at h
  rw [h]
  refine N1_2.ofFun_congr fun v hv => ?_
  show G (0 + (t₁ - 0) * v) = fst a Ψ ((c.part 0 t₁).run v)
  rw [N48_3Fin.part_run c ⟨h01.le, h11.le⟩ hv, zero_add, sub_zero]

/-- A part of a curve is a prefix of a longer part. -/
theorem part_head (Z : Curve) {T T' : ℝ} (h : T < T') (h1 : T' ≤ 1) : (Z.part T T').Prefix (Z.part T 1) := by
  obtain ⟨κ, k0, k1, k2, -⟩ := N69_1Fin.arc_clock (G := Z.run) (a := T) (c := 1) (h.trans_le h1) (run_cont Z).continuousOn
  have h2 := k2 T T' le_rfl h.le h1
  have h3 := (k2 T' 1 h.le h1 le_rfl).1
  rw [k0] at h2; rw [k1] at h3
  exact ⟨κ T', ⟨h2.1, h3⟩, h2.2⟩

/-- **`Z` starts at the seam as the walk of the copy.** -/
theorem seam_agree (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hZ : Z.Simple) {W : Curve} (hW : W.Simple) (hWc : W.trace ⊆ closure half) (hc : c.trace ⊆ closure half)
    (hT : 0 ≤ T) {t₁ T' : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (hT' : T' ∈ Ioc T 1) (he : Z.part T T' = (c.part 0 t₁).map (fst a Ψ)) {p r : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1)
    (hr : r ∈ Ioc (0 : ℝ) 1) (hpr : W.part 0 p = c.part 0 r) : (Z.part T 1).initialAgreement (W.map (fst a Ψ)) := by
  have hF := fst_cont hS hU
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpI : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
  have h1 : (c.map (fst a Ψ)).initialAgreement (Z.part T 1) :=
    ⟨Z.part T T', nontriv_part hZ ⟨hT, hT'.1.le.trans hT'.2⟩ ⟨hT.trans hT'.1.le, hT'.2⟩ hT'.1, he ▸ map_prefix (hF.mono hc) ⟨ht₁.1.le, ht₁.2.le⟩, part_head Z hT'.1 hT'.2⟩
  have hsub : (W.part 0 p).trace ⊆ W.trace := by
    rw [N15_1.trace_part W le_rfl hpI.1 hpI.2]; exact image_mono (Icc_subset_Icc_right hpI.2)
  have hn : ((W.part 0 p).map (fst a Ψ)).Nontrivial := by
    have h2 := nontriv_part hW i0 hpI hp.1
    show (Curve.trace _).Nontrivial
    rw [N67_1Fin.trace_map' (hF.mono (hsub.trans hWc))]
    exact h2.image_of_injOn ((fst_inj hS hU).mono (hsub.trans hWc))
  have h3 : ((W.part 0 p).map (fst a Ψ)).initialAgreement (Z.part T 1) := agree_down h1 (hpr ▸ map_prefix (hF.mono hc) ⟨hr.1.le, hr.2⟩) hn
  obtain ⟨B, b1, b2, b3⟩ := agree_up h3 (map_prefix (hF.mono hWc) hpI)
  exact ⟨B, b1, b3, b2⟩

end IGBlueprint.Lib.N69_2Fin
