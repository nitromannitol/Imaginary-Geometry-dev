import IGBlueprint.Lib.N11_4SqgDefs

/-! # Node 11.4, the middle of a walk: `RefStep` from its four parts

The pairs of `CoverStep` are finitely many, so the constants of `RoomStep` have a common lower bound. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw

theorem Good.mono {N C : Set Sph} {a b : Curve} {δ δ' : ℝ} {g : ℂ → Sph} (h : Good N C a b δ g) (hd : δ' ≤ δ) : Good N C a b δ' g := by
  obtain ⟨e, he, h1, h2⟩ := h.conf
  exact ⟨h.cont, h.inj, h.inside, h.rails, e, ⟨(min_le_min_right 1 hd).trans he.1, he.2⟩, h1, hd.trans h2⟩

theorem Lies.mono {N C N' C' : Set Sph} {R : ℝ} (h : Lies N C R) (hN : N ⊆ N') (hC : C ⊆ C') : Lies N' C' R :=
  fun p hp hn => h p hp fun k => hn (union_subset_union hN hC k)

/-- A positive lower bound of finitely many positive numbers. -/
theorem low {n : ℕ} (δ : Fin n → ℝ) (h : ∀ i, 0 < δ i) : ∃ d, 0 < d ∧ ∀ i, d ≤ δ i := by
  rcases isEmpty_or_nonempty (Fin n) with he | he
  · exact ⟨1, one_pos, fun i => he.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min δ
    exact ⟨δ i, h i, hi⟩

/-- **The gates of a compact family of arcs.** -/
theorem refStep_of (h1 : ChartStep) (h2 : CoverStep) (h3 : RoomStep) (h4 : PickStep) : RefStep := by
  intro N C K₁ K₂ S
  obtain ⟨n, N', C', P, T, σ, hσ, hp, hc⟩ := h2 N C K₁ K₂ S
  obtain ⟨R, hR⟩ := S.lies
  choose δ γ hδ hγ hr using fun i => h3 (P i) (T i) σ R (hp i).2.2.2.1 (hp i).2.2.2.2.1 (hp i).2.2.2.2.2 hσ
  obtain ⟨d, hd, hdi⟩ := low δ hδ
  obtain ⟨g, g1, g2, g3⟩ := h4 N C K₁ K₂ S n N' C' (fun i => ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1⟩) d γ hd hγ
  refine ⟨d, g, hd, g1, g2, fun a b ha hb F => g3 a b ha hb F ?_⟩
  have F₀ := F N C S.pair Subset.rfl Subset.rfl
  obtain ⟨i, ht⟩ := hc a b ha hb F₀.arc₁ F₀.arc₂
  have Fi := F _ _ (hp i).1 (hp i).2.1 (hp i).2.2.1
  obtain ⟨O, hO, f, p₁, q₁, q₂, p₂, hf, hq⟩ := h1 _ _ a b (hp i).1 Fi ht.ends
  refine ⟨i, O, hO, ⟨f, hf⟩, fun f' hf' => ?_⟩
  obtain ⟨m, hm⟩ := hr i _ _ a b (hp i).1 (hR.mono (hp i).2.1 (hp i).2.2.1) Fi ht O hO ⟨f, p₁, q₁, q₂, p₂, hf, hq⟩ f' hf'
  exact ⟨m, hm.mono (hdi i)⟩

end IGBlueprint.Lib.N11_4Sqg
