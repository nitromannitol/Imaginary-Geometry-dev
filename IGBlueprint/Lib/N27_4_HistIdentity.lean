import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N74_1Full

/-! The observed past of a local record is the image of the pocket stage after the cut, together with
the observed receiver (Node 27.4). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (H Hbar)

/-- `g` inverts the corridor chart `f`, `Φ` is the pocket chart `P` on the stage, and the stage is read
over the set `V` of the points that `P` sends into the corridor. The curve before the cut does not meet
the disk, so it does not contribute. -/
theorem kpre_eq_of_cut {δ_col : ℝ} {gp : GatePair} {p : CorridorNestSpec gp δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}
    {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (h : N27_4HeldCut.PocketCut σ Q P f (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ s₁ t₀)
    (ht : localRec_tRec Ψ j w ∈ Ioo t₀ 1)
    (hpast : ∀ u ∈ Icc (0 : ℝ) t₀,
      value ((Ψ w).2.run u) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ))
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, (Ψ w).1.run u ≠ pole)
    (hb : ∀ u ∈ Ico (0 : ℝ) 1, (Ψ w).2.run u ≠ pole)
    {g Φ : ℂ → ℂ} {V : Set ℂ} (hg : ∀ z ∈ H, g (f z) = z) (hΦ : ∀ t, Φ (Q.η t) = P (Q.η t))
    (hV : ∀ t, Q.η t ∈ V ↔ P (Q.η t) ∈ f '' H) :
    localRec_Kpre Ψ j w = rotMobiusDiskToH j.D (pythUnit j.u) ''
        (rotCompactBase j.D (pythUnit j.u) ∩
          (value '' ((Ψ w).1.run '' Icc 0 1) ∪
            (g ∘ Φ) '' (V ∩ Q.track (φ (localRec_tRec Ψ j w))))) ∧
      value ((Ψ w).2.run (localRec_tRec Ψ j w)) = g (Φ (Q.η (φ (localRec_tRec Ψ j w)))) := by
  obtain ⟨T, hT⟩ : ∃ T, T = localRec_tRec Ψ j w := ⟨_, rfl⟩
  rw [← hT] at ht
  have ht0 : 0 ≤ t₀ := h.t_mem.1
  have hread : ∀ u ∈ Ioo t₀ 1, g (Φ (Q.η (φ u))) = value ((Ψ w).2.run u) := fun u hu => by
    have h1 : f (value ((Ψ w).2.run u)) = P (Q.η (φ u)) := h.φ_eq u hu
    rw [hΦ, ← h1]
    exact hg _ (h.b_H u ⟨ht0.trans_lt hu.1, hu.2⟩)
  have hsub : rotCompactBase j.D (pythUnit j.u) ⊆ Metric.closedBall j.D.center (j.D.rad : ℝ) :=
    fun z hz => hz.1
  unfold localRec_Kpre
  rw [← hT]
  refine ⟨congrArg _ (Set.ext fun z => ⟨?_, ?_⟩), (hread T ht).symm⟩
  · rintro ⟨_, ⟨⟨z', hz', rfl⟩, hs⟩, rfl⟩
    refine ⟨hz', ?_⟩
    rcases hs with hs | ⟨u, hu, he⟩
    · exact Or.inl ⟨pt z', hs, rfl⟩
    · have hzu : value ((Ψ w).2.run u) = z' := congrArg value he
      have hut : t₀ < u := by
        by_contra hle
        refine hpast u ⟨hu.1, not_lt.1 hle⟩ ?_
        rw [hzu]
        exact hsub hz'
      have huI : u ∈ Ioo t₀ 1 := ⟨hut, hu.2.trans_lt ht.2⟩
      refine Or.inr ⟨Q.η (φ u), ⟨(hV _).2 ⟨z', ?_, ?_⟩, φ u, ⟨zero_le, ?_⟩, rfl⟩, ?_⟩
      · rw [← hzu]
        exact h.b_H u ⟨ht0.trans_lt hut, huI.2⟩
      · rw [← hzu]
        exact h.φ_eq u huI
      · exact h.φ_mono.monotoneOn ⟨hut.le, huI.2⟩ ⟨ht.1.le, ht.2⟩ hu.2
      · exact (hread u huI).trans hzu
  · rintro ⟨hz, hz2⟩
    rcases hz2 with ⟨_, ⟨u, hu, rfl⟩, he⟩ | ⟨_, ⟨hζV, t, htI, rfl⟩, he⟩
    · refine ⟨(Ψ w).1.run u, ⟨⟨z, hz, ?_⟩, Or.inl ⟨u, hu, rfl⟩⟩, he⟩
      rw [← he]
      exact N74_1Full.pt_value (ha u hu)
    · obtain ⟨y, hyH, hy⟩ := (hV t).1 hζV
      have hyz : y = z := by
        rw [← he, ← hg y hyH, hy]
        change g (P (Q.η t)) = g (Φ (Q.η t))
        rw [hΦ]
      subst hyz
      have hφc : ContinuousOn φ (Icc t₀ T) := h.φ_cont.mono (Icc_subset_Ico_right ht.2)
      obtain ⟨u, hu, hut⟩ := intermediate_value_Icc ht.1.le hφc
        (show t ∈ Icc (φ t₀) (φ T) from ⟨by rw [h.φ_zero]; exact zero_le, htI.2⟩)
      rcases hu.1.eq_or_lt with h0 | h0
      · -- the cut point itself lies before the cut
        exfalso
        have ht00 : t = 0 := by rw [← hut, ← h0, h.φ_zero]
        have hη0 : Q.η 0 = ((0 : ℝ) : ℂ) := by
          rw [Complex.ofReal_zero]
          exact h.gen.1.1
        rw [ht00, hη0] at hy
        obtain ⟨v, hv, hvy⟩ := h.P_past 0 (by rw [mul_zero]; exact zero_le_one) y hyH hy.symm
        refine hpast v ⟨hv.1.le, hv.2⟩ ?_
        have h3 : value ((Ψ w).2.run v) = y := hvy
        rw [h3]
        exact hsub hz
      · have huI : u ∈ Ioo t₀ 1 := ⟨h0, hu.2.trans_lt ht.2⟩
        have h1 : value ((Ψ w).2.run u) = y := by
          rw [← hread u huI, hut]
          exact he
        refine ⟨(Ψ w).2.run u, ⟨⟨y, hz, ?_⟩, Or.inr ⟨u, ⟨ht0.trans hu.1, hu.2⟩, rfl⟩⟩, h1⟩
        rw [← h1]
        exact N74_1Full.pt_value (hb u ⟨ht0.trans hu.1, huI.2⟩)

end IGBlueprint.Lib.N27_4
