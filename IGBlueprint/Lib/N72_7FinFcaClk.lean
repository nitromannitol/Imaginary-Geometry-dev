import IGBlueprint.Lib.N72_7FinGeo
import IGBlueprint.Lib.N66_1FinRSid
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# Node 72.7, `CarryStepH`: the clock through the foot

`clock_through`: a simple curve `R` whose image comes to an inner point of the simple curve `B` from the past and leaves it into the future runs along `B`.
`tail_in`: the end of `R` is on each tail of its image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Fca

open IGBlueprint IGBlueprint.Lib

variable {R B P : Curve} {f : SphereMap}

/-- **Through a point of `B`.** -/
theorem clock_through (hB : B.Simple) (hf : ContinuousOn f R.trace) {κ t₀ η : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (ht : t₀ ∈ Ioo (0 : ℝ) 1) (hη : 0 < η)
    (hi : InjOn (fun t => f (R.run t)) (Icc 0 1)) (h0 : f (R.run κ) = B.run t₀) (h1 : ∀ t ∈ Ioo (κ - η) κ, f (R.run t) ∈ B.run '' Icc 0 t₀)
    (h2 : ∀ t ∈ Ioo κ (κ + η), f (R.run t) ∈ B.run '' Icc t₀ 1) :
    ∃ δ > 0, δ < η ∧ Icc (κ - δ) (κ + δ) ⊆ Ioo 0 1 ∧ ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc (κ - δ) (κ + δ)) ∧ StrictMonoOn σ (Icc (κ - δ) (κ + δ)) ∧ σ κ = t₀ ∧
      (∀ t ∈ Icc (κ - δ) (κ + δ), σ t ∈ Ioo (0 : ℝ) 1 ∧ B.run (σ t) = f (R.run t)) := by
  have cF : ContinuousOn (fun t => f (R.run t)) (Icc 0 1) := hf.comp (N17_2Window.continuous_run R).continuousOn fun t ht => ⟨t, ht, rfl⟩
  have cB : ContinuousOn B.run (Icc 0 1) := (N17_2Window.continuous_run B).continuousOn
  set J := Function.invFunOn B.run (Icc 0 1) with hJ
  have cJ : ContinuousOn J (B.run '' Icc 0 1) := N66_1Fin.cont_inv isCompact_Icc cB hB
  have J1 : ∀ y ∈ B.run '' Icc 0 1, J y ∈ Icc (0 : ℝ) 1 ∧ B.run (J y) = y := fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have J2 : ∀ s ∈ Icc (0 : ℝ) 1, J (B.run s) = s := fun s hs => hB (J1 _ ⟨s, hs, rfl⟩).1 hs (J1 _ ⟨s, hs, rfl⟩).2
  have ht' : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  obtain ⟨μ, hμ, l1, l2, l3⟩ : ∃ μ > 0, μ < η ∧ μ < κ ∧ μ < 1 - κ := by
    have h3 : 0 < min η (min κ (1 - κ)) := lt_min hη (lt_min hκ.1 (by linarith [hκ.2]))
    exact ⟨min η (min κ (1 - κ)) / 2, half_pos h3, by linarith [min_le_left η (min κ (1 - κ))], by linarith [(min_le_right η (min κ (1 - κ))).trans (min_le_left _ _)],
      by linarith [(min_le_right η (min κ (1 - κ))).trans (min_le_right _ _)]⟩
  have sub : ∀ {t}, t ∈ Icc (κ - μ) (κ + μ) → t ∈ Icc (0 : ℝ) 1 := fun ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have mem : ∀ t ∈ Icc (κ - μ) (κ + μ), f (R.run t) ∈ B.run '' Icc 0 1 := fun t ht => by
    rcases lt_trichotomy t κ with h | h | h
    · exact image_mono (Icc_subset_Icc le_rfl ht'.2) (h1 t ⟨by linarith [ht.1], h⟩)
    · rw [h, h0]; exact ⟨t₀, ht', rfl⟩
    · exact image_mono (Icc_subset_Icc ht'.1 le_rfl) (h2 t ⟨h, by linarith [ht.2]⟩)
  set σ : ℝ → ℝ := fun t => J (f (R.run t)) with hσ
  have cσ : ContinuousOn σ (Icc (κ - μ) (κ + μ)) := cJ.comp (cF.mono fun _ h => sub h) mem
  have iσ : InjOn σ (Icc (κ - μ) (κ + μ)) := fun s hs t ht e => hi (sub hs) (sub ht) (by
    show f (R.run s) = f (R.run t)
    rw [← (J1 _ (mem s hs)).2, ← (J1 _ (mem t ht)).2]; exact congrArg B.run e)
  have σκ : σ κ = t₀ := by show J (f (R.run κ)) = _; rw [h0, J2 _ ht']
  have mκ : κ ∈ Icc (κ - μ) (κ + μ) := ⟨by linarith, by linarith⟩
  have sσ : StrictMonoOn σ (Icc (κ - μ) (κ + μ)) := by
    rcases cσ.strictMonoOn_of_injOn_Icc' (by linarith) iσ with h | h
    · exact h
    · exfalso
      have h3 : κ - μ ∈ Icc (κ - μ) (κ + μ) := ⟨le_rfl, by linarith⟩
      have h4 := h h3 mκ (by linarith)
      rw [σκ] at h4
      obtain ⟨s, hs, e⟩ := h1 (κ - μ) ⟨by linarith, by linarith⟩
      have h5 : σ (κ - μ) = s := by show J (f (R.run (κ - μ))) = s; rw [← e, J2 s ⟨hs.1, hs.2.trans ht'.2⟩]
      rw [h5] at h4; linarith [hs.2]
  have n1 : ∀ᶠ t in 𝓝 κ, σ t ∈ Ioo (0 : ℝ) 1 := (cσ.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).eventually_mem (by rw [σκ]; exact Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨ν, hν, n2⟩ := Metric.eventually_nhds_iff.1 n1
  have k1 := min_le_left μ (ν / 2)
  have k2 := min_le_right μ (ν / 2)
  have hsub : Icc (κ - min μ (ν / 2)) (κ + min μ (ν / 2)) ⊆ Icc (κ - μ) (κ + μ) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨min μ (ν / 2), lt_min hμ (half_pos hν), by linarith, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, σ, cσ.mono hsub, sσ.mono hsub, σκ, fun t ht => ⟨n2 ?_, (J1 _ (mem t (hsub ht))).2⟩⟩
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]

/-- The piece of `R` goes to the piece of `B`. -/
theorem clock_part (hf : ContinuousOn f R.trace) {σ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (h1 : ContinuousOn σ (Icc a b)) (h2 : MonotoneOn σ (Icc a b))
    (h3 : ∀ t ∈ Icc a b, B.run (σ t) = f (R.run t)) : (R.part a b).map f = B.part (σ a) (σ b) := by
  have km : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc a b := fun u hu =>
    ⟨by have := mul_nonneg (sub_nonneg.2 hab) hu.1; linarith, by have := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hab); linarith⟩
  have c0 : ContinuousOn (fun u : ℝ => R.run (a + (b - a) * u)) (Icc 0 1) := ((N17_2Window.continuous_run R).comp (by fun_prop)).continuousOn
  rw [N47_2Fin.part_of (G := fun t => f (R.run t)) hab h1 h2 h3]
  exact N62_7Fin.map_ofFun c0 (hf.comp c0 fun u hu => ⟨_, ⟨ha.trans (km u hu).1, (km u hu).2.trans hb⟩, rfl⟩)

/-- **The end is on each tail.** -/
theorem tail_in {T : SphereMap} (hT : Continuous T) (hi : Function.Injective T) (hR : R.Simple) {κ₁ κ c r' : ℝ} (h0 : 0 ≤ κ₁) (h1 : κ₁ < κ) (h2 : κ ≤ 1)
    (hc : c ∈ Ico (0 : ℝ) 1) (hr : r' ∈ Ico (0 : ℝ) 1) (e : (R.part κ₁ κ).map T = P.part c 1) (hn : ∃ y ∈ Icc r' 1, P.run y ≠ P.run 1) :
    ∃ η > 0, ∀ t ∈ Ioo (κ - η) κ, T (R.run t) ∈ P.run '' Icc r' 1 := by
  have cP := N17_2Window.continuous_run P
  have cR := N17_2Window.continuous_run R
  have on : ∀ t ∈ Icc κ₁ κ, T (R.run t) ∈ P.run '' Icc c 1 := fun t ht => by
    rw [← N15_1.trace_part P hc.1 hc.2.le le_rfl, ← e, map_tr hT.continuousOn, N15_1.trace_part R h0 h1.le h2]
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have eκ : T (R.run κ) = P.run 1 := by
    have h3 : ((R.part κ₁ κ).map T).finish = P.run 1 := by rw [e, N60_4Fin.part_finish]
    rwa [N63_6Fin.finish_mapK hT.continuousOn, N60_4Fin.part_finish] at h3
  have key : P.run 1 ∉ P.run '' Icc c r' := by
    rintro ⟨s, hs, es⟩
    have cF : ContinuousOn (fun u : ℝ => R.run (κ₁ + (κ - κ₁) * u)) (Icc 0 1) := (cR.comp (by fun_prop)).continuousOn
    have cT : ContinuousOn (fun u : ℝ => T (R.run (κ₁ + (κ - κ₁) * u))) (Icc 0 1) := hT.comp_continuousOn cF
    have e1 : P.part c 1 = Curve.ofFun fun u : ℝ => T (R.run (κ₁ + (κ - κ₁) * u)) := e.symm.trans (N62_7Fin.map_ofFun cF cT)
    have pos : 0 < κ - κ₁ := sub_pos.2 h1
    have sP : (P.part c 1).Simple := by
      obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked cT
      rw [e1]
      refine hφ.simple fun u hu v hv e2 => ?_
      have h3 := hR ⟨by have := mul_nonneg pos.le hu.1; linarith, by have := mul_le_mul_of_nonneg_left hu.2 pos.le; linarith⟩
        ⟨by have := mul_nonneg pos.le hv.1; linarith, by have := mul_le_mul_of_nonneg_left hv.2 pos.le; linarith⟩ (hi e2)
      exact mul_left_cancel₀ pos.ne' (add_left_cancel h3)
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun u : ℝ => P.run (c + (1 - c) * u)) (cP.comp (by fun_prop)).continuousOn
    have pos' : 0 < 1 - c := sub_pos.2 hc.2
    have tm : ∀ y ∈ Icc c 1, (y - c) / (1 - c) ∈ Icc (0 : ℝ) 1 ∧ c + (1 - c) * ((y - c) / (1 - c)) = y := fun y hy =>
      ⟨⟨div_nonneg (by linarith [hy.1]) pos'.le, (div_le_one pos').2 (by linarith [hy.2])⟩, by rw [mul_div_cancel₀ _ pos'.ne']; ring⟩
    have run : ∀ y ∈ Icc c 1, (P.part c 1).run (φ ((y - c) / (1 - c))) = P.run y := fun y hy => by
      have := hφ.run _ (tm y hy).1
      rw [(tm y hy).2] at this; exact this
    obtain ⟨y, hy, hne⟩ := hn
    have ms : s ∈ Icc c 1 := ⟨hs.1, hs.2.trans hr.2.le⟩
    have my : y ∈ Icc c 1 := ⟨hs.1.trans (hs.2.trans hy.1), hy.2⟩
    have m1 : (1 : ℝ) ∈ Icc c 1 := ⟨hc.2.le, le_rfl⟩
    have k1 := sP (hφ.maps (tm s ms).1) (hφ.maps (tm 1 m1).1) (by rw [run s ms, run 1 m1, es])
    have k2 := hφ.mono (tm s ms).1 (tm y my).1 (div_le_div_of_nonneg_right (by linarith [hs.2, hy.1]) pos'.le)
    have k3 := hφ.mono (tm y my).1 (tm 1 m1).1 (div_le_div_of_nonneg_right (by linarith [hy.2]) pos'.le)
    exact hne (by rw [← run y my, ← run 1 m1, le_antisymm k3 (k1 ▸ k2)])
  have cK : IsClosed (P.run '' Icc c r') := (isCompact_Icc.image cP).isClosed
  have n1 : ∀ᶠ t in 𝓝 κ, T (R.run t) ∈ (P.run '' Icc c r')ᶜ := (hT.comp cR).continuousAt.eventually_mem (cK.isOpen_compl.mem_nhds (by show T (R.run κ) ∉ _; rw [eκ]; exact key))
  obtain ⟨η, hη, n2⟩ := Metric.eventually_nhds_iff.1 n1
  refine ⟨min η (κ - κ₁), lt_min hη (sub_pos.2 h1), fun t ht => ?_⟩
  have l1 := min_le_left η (κ - κ₁)
  have l2 := min_le_right η (κ - κ₁)
  obtain ⟨s, hs, es⟩ := on t ⟨by linarith [ht.1], ht.2.le⟩
  refine ⟨s, ⟨?_, hs.2⟩, es⟩
  by_contra hlt
  exact n2 (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) ⟨s, ⟨hs.1, (not_le.1 hlt).le⟩, es⟩

end IGBlueprint.Lib.N72_7Fin.Fca
