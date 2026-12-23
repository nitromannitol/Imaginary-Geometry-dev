import IGBlueprint.Lib.N53_3FinLoB

/-!
# Node 53.3: the points of one band of the past on the boundary circle

`Thin`: the two walls of a section coincide on no interval. `gap`: outside of the turn `(β - 2π, β)` the points of the lifted past `T` have empty interior.
`seen_int`: the interior of the set of all boundary parameters with impression in the past is the turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_2Fin (CCut Cell Contacts Raw Flank Fl lo up Joint Bdf Jt ShrU ShrD imp imp_eq imp_deck)
open IGBlueprint.Lib.N45_1Fin (Chart)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig)
open IGBlueprint.Lib.N29_5Fin (pk lt lineArc lineArc_mid)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N36_2Fin (dk dk_pk)

/-- **The walls coincide on no interval.** -/
structure Thin (A P : ℝ → ℂ) : Prop where
  na : ∀ u v : ℝ, u < v → ¬ A '' Icc u v ⊆ range P
  nc : ∀ u v : ℝ, u < v → ¬ P '' Icc u v ⊆ range A

variable {c : ThinCut} {G : HGraph} {U : Window} {T : Set ℂ} {l h s : ℝ} {f : SphereMap} {a : ℝ → ℝ} {σ₁ τ₁ β : ℝ} {o : OuterView} {A P : ℝ → ℂ}

/-- An interval in the image of a strictly monotone map. -/
theorem pull {k : ℝ → ℝ} {μ ν p q : ℝ} (hμ : μ ≤ ν) (h1 : StrictMonoOn k (Icc μ ν)) (h2 : ContinuousOn k (Icc μ ν)) (hpq : p < q)
    (hp : k μ ≤ p) (hq : q ≤ k ν) : ∃ α γ, α < γ ∧ α ∈ Icc μ ν ∧ γ ∈ Icc μ ν ∧ ∀ t ∈ Ioo α γ, k t ∈ Ioo p q := by
  obtain ⟨α, hα, rfl⟩ := intermediate_value_Icc hμ h2 ⟨hp, hpq.le.trans hq⟩
  obtain ⟨γ, hγ, rfl⟩ := intermediate_value_Icc hμ h2 ⟨hp.trans hpq.le, hq⟩
  refine ⟨α, γ, (h1.lt_iff_lt hα hγ).1 hpq, hα, hγ, fun t ht => ?_⟩
  have h3 : t ∈ Icc μ ν := ⟨hα.1.trans ht.1.le, ht.2.le.trans hγ.2⟩
  exact ⟨h1 hα h3 ht.1, h1 h3 hγ ht.2⟩

theorem exists_off {M N : ℝ → ℂ} (h : ∀ u v : ℝ, u < v → ¬ M '' Icc u v ⊆ range N) {α γ : ℝ} (hαγ : α < γ) (h0 : 0 ≤ α) (h1 : γ ≤ 1) :
    ∃ q ∈ Ioo α γ, M (lt q) ∉ range N := by
  have a1 : (2 * α + γ) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have a2 : (α + 2 * γ) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h2 := h _ _ (N29_5Fin.lt_strictMono a1 a2 (by linarith))
  obtain ⟨_, ⟨t, ht, rfl⟩, h3⟩ := not_subset.1 h2
  obtain ⟨q, hq, rfl⟩ := N29_5Fin.exists_lt t
  have b1 := (N53_2Fin.lt_mono_le a1 hq).1 ht.1
  have b2 := (N53_2Fin.lt_mono_le hq a2).1 ht.2
  exact ⟨q, ⟨by linarith, by linarith⟩, h3⟩

/-- **On the arc of the upper wall.** -/
theorem free_R (R : Raw A P T l h) (hT : Thin A P)
    (J : ∀ σ ∈ Icc (Real.sigmoid h) 1, ∀ τ ∈ Icc (Real.sigmoid l) 1, lineArc P σ = lineArc (deck 1 ∘ A) τ → σ₁ ≤ σ ∧ τ₁ ≤ τ)
    {α γ : ℝ} (hαγ : α < γ) (h0 : Real.sigmoid h ≤ α) (h1 : γ ≤ σ₁) (h2 : σ₁ ≤ 1) {m : ℤ} (hm : m ≠ 0) :
    ∃ q ∈ Ioo α γ, deck m (P (lt q)) ∉ T := by
  have hh := sig_mem h
  rcases lt_or_gt_of_ne hm with hm | hm
  · refine ⟨(α + γ) / 2, ⟨by linarith, by linarith⟩, fun e => ?_⟩
    have hq : (α + γ) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hh.1], by linarith⟩
    have ht : h ≤ lt ((α + γ) / 2) := by
      have := (N53_2Fin.lt_mono_le hh hq).2 (by linarith); rwa [lt_sig] at this
    obtain ⟨u, hu, e1⟩ := R.P_neg (n := -m) (by omega) (by rwa [neg_neg])
    obtain ⟨u', hu', e2⟩ := R.fwd' (by omega) e1 ht hu
    have h3 := (J ((α + γ) / 2) ⟨by linarith, hq.2.le⟩ (Real.sigmoid u') ⟨Real.sigmoid_le hu', Real.sigmoid_le_one _⟩ (by
      rw [lineArc_mid hq, lineArc_mid (sig_mem u'), lt_sig, e2]; rfl)).1
    linarith
  · obtain ⟨q, hq, h3⟩ := exists_off hT.nc hαγ (hh.1.le.trans h0) (h1.trans h2)
    exact ⟨q, hq, fun e => h3 (R.P_pos hm e)⟩

/-- **On the arc of the lower wall.** -/
theorem free_L (R : Raw A P T l h) (hT : Thin A P)
    (J : ∀ σ ∈ Icc (Real.sigmoid h) 1, ∀ τ ∈ Icc (Real.sigmoid l) 1, lineArc P σ = lineArc (deck 1 ∘ A) τ → σ₁ ≤ σ ∧ τ₁ ≤ τ)
    {α γ : ℝ} (hαγ : α < γ) (h0 : Real.sigmoid l ≤ α) (h1 : γ ≤ τ₁) (h2 : τ₁ ≤ 1) {m : ℤ} (hm : m ≠ 0) :
    ∃ q ∈ Ioo α γ, deck m (A (lt q)) ∉ T := by
  have hh := sig_mem l
  rcases lt_or_gt_of_ne hm with hm | hm
  · obtain ⟨q, hq, h3⟩ := exists_off hT.na hαγ (hh.1.le.trans h0) (h1.trans h2)
    exact ⟨q, hq, fun e => h3 (R.B_neg (n := -m) (by omega) (by rwa [neg_neg]))⟩
  · refine ⟨(α + γ) / 2, ⟨by linarith, by linarith⟩, fun e => ?_⟩
    have hq : (α + γ) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hh.1], by linarith⟩
    have ht : l ≤ lt ((α + γ) / 2) := by
      have := (N53_2Fin.lt_mono_le hh hq).2 (by linarith); rwa [lt_sig] at this
    obtain ⟨u, hu, e1⟩ := R.B_pos hm e
    obtain ⟨u', hu', e2⟩ := R.bwd' hm e1 hu ht
    have h3 := (J (Real.sigmoid u') ⟨Real.sigmoid_le hu', Real.sigmoid_le_one _⟩ ((α + γ) / 2) ⟨by linarith, hq.2.le⟩ (by
      rw [lineArc_mid hq, lineArc_mid (sig_mem u'), lt_sig, e2]; rfl)).2
    linarith

/-- **On the flank.** -/
theorem free_F (C : Cell c U T l h) (hv : N53_1Fin.valid G c) {α γ : ℝ} (hαγ : α < γ) (h0 : c.newEdge .left ≤ α) (h1 : γ ≤ c.newEdge .right)
    {m : ℤ} (hm : m ≠ 0) : ∃ t ∈ Ioo α γ, deck m (Fl c.l c.cut t) ∉ T := by
  obtain ⟨t, ht, h2⟩ := flank_free C.cut hαγ h0 h1
  obtain ⟨h3, h4⟩ := off_wall C hv h2
  refine ⟨t, ht, fun e => ?_⟩
  have R := C.raw
  have key : ∀ {k : ℝ → ℂ}, ProperLine k → ∀ n z, (deck n z ∈ upSet (deck n ∘ k) ↔ z ∈ upSet k) ∧ (deck n z ∈ downSet (deck n ∘ k) ↔ z ∈ downSet k) :=
    fun hk n z => by have := N29_5Fin.side_deck hk 0 n z; rwa [zero_add, N29_5Fin.deck_zero_comp] at this
  rcases lt_or_gt_of_ne hm with hm | hm
  · exact R.down _ e ((R.nPA (by omega)).1 ((key R.hP m _).2.2 h4))
  · exact R.up _ e ((R.PA hm).2 ((key R.hA m _).1.2 h3))

theorem dk_dk' (j k : ℤ) (z : ℂ) : dk j (pt (pk (deck k z))) = pt (pk (deck (j + k) z)) := by rw [dk_pk, N29_5Fin.deck_add, add_comm]

end IGBlueprint.Lib.N53_3Fin
