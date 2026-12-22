import IGBlueprint.Lib.N62_8FinCapA
import IGBlueprint.Lib.N62_8FinDetAsmE

/-!
# Node 62.8: small caps which start at a landing, at all gate contacts

`CapAtL`: `N36_1Fin.CapAt` with `Lands`. `smallCapsL`: `N36_1Fin.smallCaps` with `CapAtL`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N36_1Fin

/-- Caps of every size at the contact `(u, v)` of the gate lines `a`, `b`, which start at a landing, with a reading in `S`. -/
def CapAtL (k : ℝ) (S : Set (Curve × Fld (hCap 2))) (e : Side) (a b : Passage) (β : ℝ) (h : HField)
    (u v : ℝ) : Prop :=
  ∃ u₁ ∈ Ioo u 1, ∀ ε > 0, ∃ R : RecordCap, R.valid e a b ∧ R.covers a b u v ∧
    R.chart.f '' closure (halfDisk 2) ⊆ ball (a.pos u) ε ∧
    Disjoint (R.chart.f '' halfDisk 2) (a.pos '' Icc 0 u₁) ∧ (R.segment b, R.field k β h) ∈ S ∧ Lands R a b

def SmallCapsL (k : ℝ) : Prop :=
  ∀ (e : Side) (g : GatePair), g.ordered k e → ∀ S : Set (Curve × Fld (hCap 2)),
    (∀ᵐ x ∂localReference k (gateWord k e (g.height k)), x ∈ S) →
    ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      CapAtL k S e (g.first k h) (g.second k h) g.β h p.1 p.2

theorem capAtL_of {k θ : ℝ} {e : Side} {h : HField} {f g : Passage} {τ : ℝ → ℝ≥0}
    {S : Set (Curve × Fld (hCap 2))} {s t u₁ : ℝ} (hτ : StrictMonoOn τ (Ico 0 1)) (hu : u₁ ∈ Ioo s 1) (hs : 0 < s)
    (H : ∀ ε > 0, ∃ C, Good k θ e h f g τ Sᶜ (τ u₁) ε (f.pos s) C ∧ Lands C f g ∧ C.covers f g s t) :
    CapAtL k S e f g θ h s t := by
  refine ⟨u₁, hu, fun ε hε => ?_⟩
  obtain ⟨C, hC, hl, hc⟩ := H (ε / 2) (half_pos hε)
  refine ⟨C, hC.valid, hc, hC.small.trans (Metric.closedBall_subset_ball (by linarith)), ?_, not_not.1 hC.read, hl⟩
  rw [Set.disjoint_right]
  rintro _ ⟨r, hr, rfl⟩
  have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt hu.2⟩
  exact hC.off r hr' ((hτ.le_iff_le hr' ⟨(hs.trans hu.1).le, hu.2⟩).2 hr.2)

/-- **Step 1.** -/
theorem smallCapsL {k : ℝ} (hk : flowing k) : SmallCapsL k := by
  classical
  intro e g hg S hS
  have hN : localReference k (Word.one e.opp 0 (gateM g k e)) Sᶜ = 0 := hS
  have hP := prob_steps hk hg.1.1
  have hm := gateM_gt hk hg
  obtain ⟨Γ', Δ', ζ, ξ, H⟩ := exists_orderedLines hk hg
  obtain ⟨V, op, hcov, hW⟩ := exists_window hk hg H
  have n₁ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.1) H.first
  have n₂ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.2) H.second
  let τ : HField → ℝ → ℝ≥0 := fun h => if hh : ∃ τ, Rides (g.first k h) (Γ' h) (ζ h) τ then
    Classical.choose hh else fun _ => 0
  let σ : HField → ℝ → ℝ≥0 := fun h => if hh : ∃ τ, Rides (g.second k h) (Δ' h) (ξ h) τ then
    Classical.choose hh else fun _ => 0
  have hτ : ∀ᵐ h ∂g.steps.law, Rides (g.first k h) (Γ' h) (ζ h) (τ h) ∧ Rides (g.second k h) (Δ' h) (ξ h) (σ h) := by
    filter_upwards [H.rides] with h ⟨h1, h2⟩
    have e1 : τ h = Classical.choose h1 := dite_eq_left h1
    have e2 : σ h = Classical.choose h2 := dite_eq_left h2
    exact ⟨e1 ▸ Classical.choose_spec h1, e2 ▸ Classical.choose_spec h2⟩
  -- the caps of every window
  have key : ∀ j, ∀ᵐ h ∂g.steps.law, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      (g.first k h).pos s = (g.second k h).pos t →
        (∃ S > τ h s, (S : ℝ≥0∞) < ζ h ∧ ∀ u ≤ S, Γ' h u ∈ V j ∧ (0 < u → 0 < (Γ' h u).im)) →
        (∃ S > σ h t, (S : ℝ≥0∞) < ξ h ∧ ∀ u ≤ S, Δ' h u ∈ V j ∧ (0 < u → 0 < (Δ' h u).im)) →
        CapAtL k S e (g.first k h) (g.second k h) g.β h s t := by
    intro j
    obtain ⟨Q, T, Γ, Δ, E, W, α, s₀, t₀, a, hQ, hac, hT, hw, hae⟩ := hW j
    set μ := g.steps.law.restrict E with hμ
    have hμP : ∀ {p : HField → Prop}, (∀ᵐ h ∂g.steps.law, p h) → ∀ᵐ h ∂μ, p h := fun hp => ae_restrict_of_ae hp
    obtain ⟨ρ, hS⟩ := World.site (h := fun h => h) (f := g.first k) (g := g.second k) (Γ' := Γ') (Δ' := Δ') (τ := τ)
      (σ := σ) hw ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hac)
      (ae_restrict_mem hw.mE) (op j) hT (hμP (hae.mono fun h h1 => h1.1.1)) (hμP (hae.mono fun h h1 => h1.2.1.1))
      (hμP (hae.mono fun h h1 => h1.2.1.2.2.2))
      (hμP (by
        filter_upwards [hτ, hae] with h h1 h2
        refine ⟨_, h1.1, fun S hS => ?_⟩
        obtain ⟨h3, h4⟩ := agree_upto (op j) (N27_4Fin.agree_symm h2.2.2.1) h2.1.1.continuousOn ENNReal.coe_lt_top hS
        exact ⟨h3, fun s hs => (h4 s hs).symm⟩))
      (hμP (by
        filter_upwards [hτ, hae] with h h1 h2
        refine ⟨_, h1.2, fun S hS => ?_⟩
        obtain ⟨h3, h4⟩ := agree_upto (op j) (N27_4Fin.agree_symm h2.2.2.2) h2.2.1.1.continuousOn ENNReal.coe_lt_top hS
        exact ⟨h3, fun s hs => (h4 s hs).symm⟩))
    have h2 := smallL hS hk hm hN
    filter_upwards [(ae_restrict_iff' hw.mE).1 h2, hac.ae_le hw.hit, hae, hτ, n₁, n₂] with h h3 h4 h5 h6 h7 h8
      s hs t ht hst ⟨S, hS1, hS2, hS3⟩ ⟨S', hS1', hS2', hS3'⟩
    obtain ⟨-, q2⟩ := agree_upto (op j) h5.2.2.1 h7.reg.1 hS2 fun u hu => (hS3 u hu).1
    obtain ⟨-, q4⟩ := agree_upto (op j) h5.2.2.2 h8.reg.1 hS2' fun u hu => (hS3' u hu).1
    have hE : h ∈ E := h4 ⟨τ h s, σ h t, by
      rw [← q2 _ hS1.le, ← q4 _ hS1'.le, ← h6.1.pos s ⟨hs.1.le, hs.2⟩, ← h6.2.pos t ⟨ht.1.le, ht.2⟩, hst]⟩
    obtain ⟨u₁, h9, h10⟩ := h3 hE s hs t ht hst
      ⟨S, hS1, fun u hu => by rw [← q2 u hu]; exact hS3 u hu⟩
      ⟨S', hS1', fun u hu => by rw [← q4 u hu]; exact hS3' u hu⟩
    exact capAtL_of h6.1.mono h9 hs.1 h10
  filter_upwards [ae_all_iff.2 key, hτ, n₁, n₂] with h h3 h4 h5 h6 p hp
  obtain ⟨ps, pt', pe⟩ := hp
  obtain ⟨S, hS1, hS2, hS3⟩ := h4.1.arc_up ps
  obtain ⟨S', hS1', hS2', hS3'⟩ := h4.2.arc_up pt'
  have c1 : ContinuousOn (Γ' h) (Icc 0 S) := h5.reg.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hS2.le
  have c2 : ContinuousOn (Δ' h) (Icc 0 S') := h6.reg.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hS2'.le
  obtain ⟨j, hj⟩ := hcov _ ((isCompact_Icc.image_of_continuousOn c1).union (isCompact_Icc.image_of_continuousOn c2)) (by
    rintro z (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0, h5.zero]; exact Or.inr (Or.inl rfl)
      · exact Or.inl (hS3 u ⟨h0, hu.2⟩)
    · rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0, h6.zero]; exact Or.inr (Or.inr rfl)
      · exact Or.inl (hS3' u ⟨h0, hu.2⟩))
  exact h3 j p.1 ⟨ps.1, ps.2.1⟩ p.2 ⟨pt'.1, pt'.2.1⟩ pe
    ⟨S, hS1, hS2, fun u hu => ⟨hj (Or.inl ⟨u, ⟨bot_le, hu⟩, rfl⟩), fun h0 => hS3 u ⟨h0, hu⟩⟩⟩
    ⟨S', hS1', hS2', fun u hu => ⟨hj (Or.inr ⟨u, ⟨bot_le, hu⟩, rfl⟩), fun h0 => hS3' u ⟨h0, hu⟩⟩⟩

end IGBlueprint.Lib.N62_8Fin
