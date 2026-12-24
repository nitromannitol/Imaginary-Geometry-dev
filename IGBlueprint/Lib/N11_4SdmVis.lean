import IGBlueprint.Lib.N11_4SdmShf

/-! # Node 11.4, seen twins: the clock of the rest of a path

`Pre.one`: if the whole picture is the beginning, the path ends at the cut. `vis_rest`: the part of a picture after a cut runs through the rest of the path. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Sdm

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_4Rno (Visit)

theorem Pre.one {f : SphereMap} {R : Set Sph} {w w' : Word} {a₀ a : Stage} {T : ℝ≥0∞} {t : ℝ≥0} {θ : ℝ} {c : Curve} {κ₀ κ : ℝ≥0 → ℝ}
    (h : Pre f R w w' a₀ a T t θ c κ₀ κ) (h1 : θ = 1) : T = t := by
  refine (h.t_le.eq_or_lt).elim Eq.symm fun hlt => ?_
  obtain ⟨v, h2, h3⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨s, s1, s2, s3⟩ := h.dense₀ (ENNReal.coe_lt_coe.1 h2) h3.le
  obtain ⟨u, u1, u2, u3⟩ := h.dense₀ s2 h3.le
  have hu : (u : ℝ≥0∞) < T := (ENNReal.coe_lt_coe.2 u2).trans h3
  have hs : (s : ℝ≥0∞) < T := (ENNReal.coe_lt_coe.2 u1).trans hu
  have key : ∀ r : ℝ≥0, t < r → (r : ℝ≥0∞) ≤ T → κ₀ r = 1 := fun r h4 h5 => le_antisymm (h.vis₀.mem r).2 (h1 ▸ h.after h4 h5)
  refine absurd (h.inj _ u3 _ (bar s3) ?_) (h.ne₀ u1 hu)
  rw [← h.vis₀.run s hs.le, ← h.vis₀.run u hu.le, key s s1 hs.le, key u (s1.trans u1) hu.le]

variable {a b : Stage} {T T' : ℝ≥0∞} {t : ℝ≥0} {θ : ℝ} {f g : SphereMap} {c : Curve} {κ₀ : ℝ≥0 → ℝ}

/-- **The clock after a cut.** -/
theorem vis_rest (V : Visit c a T f κ₀) (ht : (t : ℝ≥0∞) ≤ T) (hT' : T' = T - t) (hg : g pole = f pole)
    (tip : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ T' → g (pt (b.η s)) = f (pt (a.η (t + s)))) (hθ : θ ∈ unitInterval)
    (h1 : ∀ s < t, κ₀ s ≤ θ) (h2 : ∀ s : ℝ≥0, t < s → (s : ℝ≥0∞) ≤ T → θ ≤ κ₀ s) (h3 : c.run θ = f (pt (a.η t))) (h4 : θ = 1 → T = t) :
    ∃ κ, Visit (c.part θ 1) b T' g κ := by
  have hrun := N1_2.continuousOn_run c
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  have hmem : ∀ {y : ℝ}, y ∈ unitInterval → θ + (1 - θ) * y ∈ unitInterval := fun {y} hy =>
    ⟨add_nonneg hθ.1 (mul_nonneg hθ1 hy.1), by nlinarith [mul_le_of_le_one_right hθ1 hy.2]⟩
  have hF : ContinuousOn (fun y => c.run (θ + (1 - θ) * y)) (Icc 0 1) :=
    hrun.comp (by fun_prop) fun y hy => hmem hy
  obtain ⟨α, hα⟩ := N62_7Fin.exists_clocked hF
  have e0 : Curve.ofFun (fun y => c.run (θ + (1 - θ) * y)) = c.part θ 1 := rfl
  have hαr : ∀ y ∈ unitInterval, (c.part θ 1).run (α y) = c.run (θ + (1 - θ) * y) := fun y hy => by rw [← e0]; exact hα.run y hy
  set q : ℝ≥0 → ℝ := fun s => max 0 ((κ₀ (t + s) - θ) / (1 - θ)) with hq
  have hqm : ∀ s, q s ∈ unitInterval := fun s => ⟨le_max_left _ _, max_le zero_le_one (div_le_one_of_le₀ (by linarith [(V.mem (t + s)).2]) hθ1)⟩
  have hle : ∀ {s : ℝ≥0}, (s : ℝ≥0∞) ≤ T' → ((t + s : ℝ≥0) : ℝ≥0∞) ≤ T := fun {s} hs => by
    rw [hT'] at hs; rw [ENNReal.coe_add, add_comm]
    exact (add_le_add hs le_rfl).trans (tsub_add_cancel_of_le ht).le
  have hqθ : ∀ s, θ ≤ κ₀ (t + s) → θ + (1 - θ) * q s = κ₀ (t + s) := fun s hs => by
    rcases hθ1.eq_or_lt with e | e
    · have h5 := (V.mem (t + s)).2
      rw [← e, zero_mul, add_zero]; linarith
    · have : q s = (κ₀ (t + s) - θ) / (1 - θ) := max_eq_right (div_nonneg (by linarith) hθ1)
      rw [this, mul_div_cancel₀ _ e.ne']; ring
  have hq0 : ∀ s, κ₀ (t + s) ≤ θ → q s = 0 := fun s hs => max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hθ1)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun s => α (q s), fun s u hsu => hα.mono (hqm s) (hqm u) (max_le_max le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub_right (V.mono _ _ (add_le_add_right hsu t)) θ) hθ1)), fun s => hα.maps (hqm s), fun s hs => ?_, fun u hu => ?_⟩
  · rw [hαr _ (hqm s), tip s hs]
    by_cases h5 : θ ≤ κ₀ (t + s)
    · rw [hqθ s h5]; exact V.run _ (hle hs)
    · have h6 : s = 0 := by
        by_contra h7
        exact h5 (h2 _ (lt_add_of_pos_right t (pos_iff_ne_zero.2 h7)) (hle hs))
      rw [hq0 s (not_le.1 h5).le, mul_zero, add_zero, h3, h6, add_zero]
  · obtain ⟨y, hy, rfl⟩ := hα.surj hu
    rw [hαr y hy]
    by_cases h5 : θ = 1
    · -- nothing is left
      refine Or.inl ⟨0, by simp, ?_, Or.inr ⟨?_, hα.mono (hqm 0) hy ?_⟩⟩
      · rw [tip 0 (by simp), add_zero, ← h3, h5]; congr 1; ring
      · rw [hT', h4 h5, tsub_self]; simp
      · have : q 0 = 0 := by simp only [hq, h5, sub_self, div_zero, max_self]
        rw [this]; exact hy.1
    · have hlt : 0 < 1 - θ := sub_pos.2 (lt_of_le_of_ne hθ.2 h5)
      rcases V.surj _ (hmem hy) with ⟨s₀, a1, a2, a3⟩ | a1
      · rcases le_or_gt t s₀ with h6 | h6
        · obtain ⟨s, rfl⟩ := exists_add_of_le h6
          have h7 : (s : ℝ≥0∞) ≤ T' := by
            rw [hT']; refine ENNReal.le_sub_of_add_le_right ENNReal.coe_ne_top ?_
            rwa [add_comm, ← ENNReal.coe_add]
          refine Or.inl ⟨s, h7, by rw [a2, tip s h7], ?_⟩
          have h8 : κ₀ (t + s) ≤ θ + (1 - θ) * y → q s ≤ y := fun h9 => max_le hy.1 ((div_le_iff₀ hlt).2 (by linarith))
          rcases a3 with a3 | ⟨a3, a4⟩
          · refine Or.inl (congrArg α (le_antisymm (h8 a3.le) (le_trans (le_of_eq ?_) (le_max_right _ _))))
            rw [a3, add_sub_cancel_left, mul_div_cancel_left₀ _ hlt.ne']
          · refine Or.inr ⟨?_, hα.mono (hqm s) hy (h8 a4)⟩
            rw [hT', ← a3, ENNReal.coe_add, ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
        · have h7 := h1 s₀ h6
          have h8 : κ₀ s₀ = θ + (1 - θ) * y := a3.resolve_right fun e => absurd e.1 (((ENNReal.coe_lt_coe.2 h6).trans_le ht).ne)
          have h9 : y = 0 := by
            have : (1 - θ) * y ≤ 0 := by linarith
            exact le_antisymm (nonpos_of_mul_nonpos_right this hlt) hy.1
          rw [h9, mul_zero, add_zero]
          rcases le_or_gt (κ₀ t) θ with h10 | h10
          · exact Or.inl ⟨0, by simp, by rw [h3, tip 0 (by simp), add_zero], Or.inl (by rw [hq0 0 (by rwa [add_zero])])⟩
          · -- between `θ` and the time of the cut the picture stands at the pole
            right
            have h11 : ∀ p ∈ Ioo θ (κ₀ t), c.run p = f pole := fun p hp => by
              rcases V.surj p ⟨hθ.1.trans hp.1.le, hp.2.le.trans (V.mem t).2⟩ with ⟨s, b1, -, b3⟩ | b1
              · exfalso
                rcases le_or_gt t s with b4 | b4
                · have b5 := V.mono _ _ b4
                  rcases b3 with b3 | ⟨-, b3⟩ <;> linarith [hp.2]
                · rcases b3 with b3 | ⟨b3, -⟩
                  · linarith [h1 s b4, hp.1]
                  · exact absurd b3 (((ENNReal.coe_lt_coe.2 b4).trans_le ht).ne)
              · exact b1
            have h12 : (𝓝[Ioo θ (κ₀ t)] θ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
              rw [closure_Ioo h10.ne]; exact ⟨le_rfl, h10.le⟩)
            have h13 : Tendsto c.run (𝓝[Ioo θ (κ₀ t)] θ) (𝓝 (c.run θ)) := (hrun θ hθ).mono fun p hp =>
              ⟨hθ.1.trans hp.1.le, hp.2.le.trans (V.mem t).2⟩
            rw [hg]
            exact tendsto_nhds_unique h13 (tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with p hp using (h11 p hp).symm))
      · exact Or.inr (a1.trans hg.symm)

end IGBlueprint.Lib.N11_4Sdm
