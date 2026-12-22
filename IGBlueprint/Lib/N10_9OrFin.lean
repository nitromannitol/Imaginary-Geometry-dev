import IGBlueprint.Lib.N10_9FinSet

/-!
# Node 10.9: two simple curves with the same end

`same_end`: above a level that `P` does not leave again, `P` runs through the common trace in the order of the
simple chord `S`; so patterns of `S` there are patterns of `P`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N10_9Fin
open IGBlueprint IGBlueprint.Lib.N10_7Fin
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem rep_inj_of {c : Curve} (hc : c.Simple) : Function.Injective c.rep := fun x y e =>
  Subtype.ext (hc x.2 y.2 (by rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact e))

theorem exists_rep_eq {c : Curve} {p : Sph} (hp : p ∈ c.trace) : ∃ t, c.rep t = p := by
  obtain ⟨t, ht, rfl⟩ := hp
  exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩

/-- **A final piece of `P` inside a simple curve with the same finish keeps the order.** -/
theorem order_end {S P : Curve} (hS : S.Simple) (hP : P.Simple) (h1 : P.rep 1 = S.rep 1) {T : unitInterval}
    (h : ∀ t, T ≤ t → P.rep t ∈ S.trace) : ∃ φ : unitInterval → unitInterval,
      (∀ t, T ≤ t → S.rep (φ t) = P.rep t) ∧ StrictMonoOn φ (Icc T 1) := by
  have hc : ∀ t, ∃ s, T ≤ t → S.rep s = P.rep t := fun t => by
    by_cases ht : T ≤ t
    · obtain ⟨s, hs⟩ := exists_rep_eq (h t ht)
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose φ hφ using hc
  have hem : IsEmbedding S.rep := (S.rep.continuous.isClosedEmbedding (rep_inj_of hS)).isEmbedding
  have hco : ContinuousOn φ (Icc T 1) := by
    rw [hem.continuousOn_iff]
    exact P.rep.continuous.continuousOn.congr fun t ht => hφ t ht.1
  have hin : InjOn φ (Icc T 1) := fun x hx y hy e => rep_inj_of hP (by rw [← hφ x hx.1, ← hφ y hy.1, e])
  have hT1 : T ≤ 1 := T.2.2
  have hφ1 : φ 1 = 1 := rep_inj_of hS ((hφ 1 hT1).trans h1)
  refine ⟨φ, hφ, ?_⟩
  rcases hco.strictMonoOn_of_injOn_Icc' hT1 hin with h2 | h2
  · exact h2
  · intro x hx y hy hxy
    exfalso
    have h3 := h2 hx ⟨hT1, le_rfl⟩ (hxy.trans_le hy.2)
    rw [hφ1] at h3
    exact absurd h3 (not_lt.2 (φ x).2.2)

/-- **S7.** -/
theorem same_end {S P : Curve} (hS : halfChord S) (hSs : S.Simple) (hP : P.Simple) (hP1 : P.finish = pole) {d₀ : ℝ}
    (h : S.trace ∩ {p | high d₀ p} = P.trace ∩ {p | high d₀ p}) {ℓ g : ℝ} (hg : 0 ≤ g) (hd : d₀ < ℓ - g)
    (hr : ¬ Occ P.rep (Rt ℓ g)) {O : Set Tr}
    (hO : ∀ x ∈ O, high (ℓ + g) x.1 ∧ high (ℓ + g) x.2.1 ∧ high (ℓ + g) x.2.2) (ho : Occ S.rep O) :
    Occ P.rep O := by
  obtain ⟨s, u, t, hsu, hut, hm⟩ := ho
  obtain ⟨o1, o2, o3⟩ := hO _ hm
  have key : ∀ x, high (ℓ + g) (S.rep x) → ∃ y, P.rep y = S.rep x := fun x hx =>
    exists_rep_eq (h.subset ⟨N17_2Chart.rep_mem_trace S x, N10_8Fin.high_mono (by linarith) hx⟩).1
  obtain ⟨s', hs'⟩ := key s o1
  obtain ⟨u', hu'⟩ := key u o2
  obtain ⟨t', ht'⟩ := key t o3
  have fin : ∀ y, high (ℓ + g) (P.rep y) → ∀ z, y ≤ z → P.rep z ∈ S.trace := fun y hy z hyz =>
    (h.superset ⟨N17_2Chart.rep_mem_trace P z,
      N10_8Fin.not_low_high hd fun hl => hr ⟨y, y, z, le_rfl, hyz, hy, hl⟩⟩).1
  obtain ⟨T, hT, hTs, hTu, hTt⟩ : ∃ T, high (ℓ + g) (P.rep T) ∧ T ≤ s' ∧ T ≤ u' ∧ T ≤ t' := by
    have a1 : high (ℓ + g) (P.rep s') := hs' ▸ o1
    have a2 : high (ℓ + g) (P.rep u') := hu' ▸ o2
    have a3 : high (ℓ + g) (P.rep t') := ht' ▸ o3
    refine ⟨min s' (min u' t'), ?_, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
    rcases min_choice s' (min u' t') with e | e <;> rw [e]
    · exact a1
    · rcases min_choice u' t' with e | e <;> rw [e]
      exacts [a2, a3]
  have h1 : P.rep 1 = S.rep 1 := by
    rw [N9_4Fin.rep_one, N9_4Fin.rep_one, hP1]; exact hS.2.1.symm
  obtain ⟨φ, hφ, hmono⟩ := order_end hSs hP h1 (fin T hT)
  have e1 : φ s' = s := rep_inj_of hSs ((hφ s' hTs).trans hs')
  have e2 : φ u' = u := rep_inj_of hSs ((hφ u' hTu).trans hu')
  have e3 : φ t' = t := rep_inj_of hSs ((hφ t' hTt).trans ht')
  refine ⟨s', u', t', ?_, ?_, by rw [hs', hu', ht']; exact hm⟩
  · exact (hmono.le_iff_le ⟨hTs, s'.2.2⟩ ⟨hTu, u'.2.2⟩).1 (by rw [e1, e2]; exact hsu)
  · exact (hmono.le_iff_le ⟨hTu, u'.2.2⟩ ⟨hTt, t'.2.2⟩).1 (by rw [e2, e3]; exact hut)

end IGBlueprint.Lib.N10_9Fin
