import IGBlueprint.Lib.N79_1RulMovOne
import IGBlueprint.Lib.N79_1CloMov

/-!
# Step 1b of 79.1, `WallStep` and `EnterPinch`: curves

* `further_of_agree`: if two simple curves are initial pieces of each other they go on together from each common initial piece, also from the start.
* `agree_prefix`: agreement passes to initial pieces of the first curve.
* `agree_of_map`: agreement read in a chart.
* `follows_part`, `line_part`: an initial piece of a line is a line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWll

open IGBlueprint N79_1Rul N79_1RulMov
open IGBlueprint.Lib.N79_1Pos (Common Further)
open IGBlueprint.Lib.N60_4Fin (part_all part_start part_finish part_tr)

/-- The end of an initial piece comes after each common point. -/
theorem past_common {A G : Curve} (hG : G.Simple) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (h : A = G.part 0 c) {t u : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Ico (0 : ℝ) 1) (e : A.run t = G.run u) : u < c := by
  have h1 : (G.part 0 c).run t = G.run (c * t) := N48_3Fin.part_run G ⟨hc.1.le, hc.2⟩ ⟨ht.1, ht.2.le⟩
  have h2 : c * t = u := hG ⟨mul_nonneg hc.1.le ht.1, by nlinarith [ht.2, hc.2, ht.1, hc.1]⟩ ⟨hu.1, hu.2.le⟩ (by rw [← h1, ← h, e])
  nlinarith [ht.2, hc.1]

theorem end_run {A G : Curve} {t u : ℝ} (h : A.part 0 t = G.part 0 u) : A.run t = G.run u := by
  have := congrArg Curve.finish h
  rwa [part_finish, part_finish] at this

/-- **Initial pieces of each other go on together.** -/
theorem further_of_agree {A G : Curve} (hA : A.Simple) (hG : G.Simple) (h : Agree A G) {t u : ℝ} (hc : Common A G t u) : Further A G t u := by
  obtain ⟨ht, hu, e⟩ := hc
  rcases h with ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  · exact ⟨1, ⟨ht.2, le_rfl⟩, c, ⟨past_common hG hc h ht hu (end_run e), hc.2⟩, by rw [part_all]; exact h⟩
  · exact ⟨c, ⟨past_common hA hc h hu ht (end_run e).symm, hc.2⟩, 1, ⟨hu.2, le_rfl⟩, by rw [part_all]; exact h.symm⟩

theorem further_zero {A G : Curve} (h : Agree A G) : Further A G 0 0 := by
  rcases h with ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  · exact ⟨1, ⟨one_pos, le_rfl⟩, c, hc, by rw [part_all]; exact h⟩
  · exact ⟨c, hc, 1, ⟨one_pos, le_rfl⟩, by rw [part_all]; exact h.symm⟩

/-- Agreement passes to initial pieces. -/
theorem agree_prefix {M G : Curve} (h : Agree M G) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : Agree (M.part 0 s) G := by
  have pp : ∀ (X : Curve) {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → (X.part 0 a).part 0 b = X.part 0 (a * b) := fun X a b ha hb => by
    rw [N50_2Fin.TailE.part_part X ha i0 hb, mul_zero]
  rcases h with ⟨c, hc, rfl⟩ | ⟨c, hc, h⟩
  · exact Or.inl ⟨c * s, ⟨mul_pos hc.1 hs.1, by nlinarith [hc.2, hs.2, hs.1]⟩, pp G ⟨hc.1.le, hc.2⟩ ⟨hs.1.le, hs.2⟩⟩
  · rcases le_total s c with h1 | h1
    · refine Or.inl ⟨s / c, ⟨div_pos hs.1 hc.1, (div_le_one hc.1).2 h1⟩, ?_⟩
      rw [h, pp M ⟨hc.1.le, hc.2⟩ ⟨(div_pos hs.1 hc.1).le, (div_le_one hc.1).2 h1⟩, mul_div_cancel₀ _ hc.1.ne']
    · refine Or.inr ⟨c / s, ⟨div_pos hc.1 hs.1, (div_le_one hs.1).2 h1⟩, ?_⟩
      rw [h, pp M ⟨hs.1.le, hs.2⟩ ⟨(div_pos hc.1 hs.1).le, (div_le_one hs.1).2 h1⟩, mul_div_cancel₀ _ hs.1.ne']

/-- **Agreement in a chart.** -/
theorem agree_of_map {M Y Γ : Curve} {F : SphereMap} {K : Set Sph} (hF : ContinuousOn F K) (hΓ : Γ.trace ⊆ K) (hM : M.Simple) {t u : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) 1) (h1 : t = 1 ∨ u = 1) (h2 : M.part 0 t = Y.map F) (h3 : Y = Γ.part 0 u) :
    Agree M (Γ.map F) := by
  have hFc : ContinuousOn (F ∘ Γ.run) (Icc (0 : ℝ) 1) :=
    (hF.mono hΓ).comp (N60_4Fin.run_cont Γ).continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked hFc
  have hd : Γ.map F = Curve.ofFun (F ∘ Γ.run) := rfl
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have hsub : Icc (0 : ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hu.2
  have h4 : (Γ.map F).part (κ 0) (κ u) = Curve.ofFun fun s => (F ∘ Γ.run) (0 + (u - 0) * s) := by
    rw [hd]
    exact N47_2Fin.part_of hu.1.le (hκ.cont.mono hsub) (hκ.mono.mono hsub) fun v hv => hκ.run v (hsub hv)
  rw [hκ.zero] at h4
  have h5 : M.part 0 t = (Γ.map F).part 0 (κ u) := by
    rw [h2, h3, N60_4Fin.part_map le_rfl hu.1.le hu.2 (hF.mono hΓ), h4]; rfl
  have hκu := hκ.maps huI
  rcases h1 with rfl | rfl
  · refine Or.inl ⟨κ u, ⟨lt_of_le_of_ne hκu.1 fun h0 => ?_, hκu.2⟩, by rw [← h5, part_all]⟩
    rw [← h0, part_all] at h5
    have h6 : M.run 0 = M.run 1 := by
      have a1 := congrArg Curve.start h5
      have a2 := congrArg Curve.finish h5
      rw [part_start] at a1
      rw [part_finish] at a2
      exact a1.trans a2.symm
    exact zero_ne_one (hM i0 i1 h6)
  · rw [hκ.one, part_all] at h5
    exact Or.inr ⟨t, ht, h5.symm⟩

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A : Curve}

/-- **An initial piece of a line follows the rays.** -/
theorem follows_part (hA : A.Simple) (hF : I.follows p h s A) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) : I.follows p h s (A.part 0 T) := by
  have hT0 := hT.1
  have hTI : T ∈ unitInterval := ⟨hT.1.le, hT.2.le⟩
  refine ⟨fun t ht hst => ?_, fun t ht hst => ?_⟩
  · have hTt : T * t ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hT0 ht.1, by nlinarith [hT.2, ht.2, ht.1]⟩
    rw [N48_3Fin.part_run A hTI ⟨ht.1.le, ht.2.le⟩] at hst
    obtain ⟨c, z, δ, η, ε, a, b, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hF.1 _ hTt hst
    obtain ⟨b', k1, k2, k3⟩ := N79_1Clo.short_piece hA hT g8.le g9.le ht.2 g10 (g9.trans g10) g11 g12
    exact ⟨c, z, δ, η, ε, a / T, b', g1, g2, g3, g4, g5, g6, g7, div_pos g8 hT0, (div_lt_iff₀' hT0).2 g9, k1, k2, k3⟩
  · have hTt : T * t ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg hT0.le ht.1, by nlinarith [hT.2, ht.2, ht.1]⟩
    rw [N48_3Fin.part_run A hTI ⟨ht.1, ht.2.le⟩] at hst
    obtain ⟨c, ε, y, a, b, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hF.2 _ hTt hst
    have ha : 0 ≤ a ∧ a ≤ T * t := by
      rcases g4 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · rw [h2, h1]; exact ⟨le_rfl, le_rfl⟩
      · exact ⟨h1.le, h2.le⟩
    obtain ⟨b', k1, k2, k3⟩ := N79_1Clo.short_piece hA hT ha.1 ha.2 ht.2 g6 (ha.2.trans_lt g6) g7 g8
    refine ⟨c, ε, y, a / T, b', g1, g2, g3, ?_, g5, k1, k2, k3⟩
    rcases g4 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨(mul_eq_zero.1 h1).resolve_left hT0.ne', by rw [h2, zero_div], h3⟩
    · exact Or.inr ⟨div_pos h1 hT0, (div_lt_iff₀' hT0).2 h2, h3⟩

/-- **An initial piece of a line which ends in the open strip is a line.** -/
theorem line_part (hA : I.lineBefore p h s A) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (hs : A.run T ∈ I.strip) : I.lineBefore p h s (A.part 0 T) := by
  refine ⟨N4_5B.simple_part hA.1 le_rfl hT.1 hT.2.le, ?_, ?_, ?_, follows_part hA.1 hA.2.2.2.2 hT⟩
  · rw [part_start]; exact hA.2.1
  · rw [part_finish]; exact hs
  · rw [part_tr A le_rfl hT.1.le hT.2.le]
    exact (image_mono (Icc_subset_Icc le_rfl hT.2.le)).trans hA.2.2.2.1

end IGBlueprint.Lib.N79_1RulWll
