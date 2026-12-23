import IGBlueprint.Lib.N13_1FinInt

/-!
# Node 13.1: comparison of integrals

`compare`: two functions of the path have the same integral under the image of a chord as soon as their weighted
integrals agree for every pair of end segments for which the weighted integral of a third integrable function is
finite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N7_2Fin (Shp Vals turnV resB)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {S : Shp} {σ : Vals S}

/-- The weighted integral over the middle piece. -/
def Two.inn {F A B h₁ h₂ : SphereMap} {e : StubPair} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ}
    (T : Two F e A B a b h₁ h₂ r₁ r₂) (k : ℝ) {S : Shp} (σ : Vals S) (g : Curve → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ C, rw' k (T.S₁ S) (T.σ₁ σ) (yy b h₂ C) * g (e.attach (C.map B)) ∂T.law k σ

theorem cutW_ge (hk : ordinary k) (hσ : ∀ s j, avoid k ≤ σ s j) {r : Side → ℝ → ℝ}
    {hr : ∀ s m, 0 ≤ m → 0 < r s m} {hm : ∀ s, StrictMonoOn (r s) (Ici 0)} :
    ∀ s j, avoid k ≤ (cutW σ : Vals (cutS S r hr hm)) s j := fun s j => by
  have hz : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hz
  · exact hσ s i

/-- **Comparison.** -/
theorem compare {F : SphereMap} (hF : Emb F) (h0 : F (pt 0) = pt 0) (hk : ordinary k)
    (hσ : ∀ s j, avoid k ≤ σ s j) {n : ℝ} (hn : 0 < n) {g : Fin 3 → Curve → ℝ≥0∞}
    (hm : ∀ i, AEMeasurable (fun X : Curve => g i (X.map F)) (chordal k (S.word σ)))
    (hfin : ∫⁻ X, g 0 (X.map F) ∂chordal k (S.word σ) ≠ ⊤)
    (h : ∀ {e : StubPair} {A B : SphereMap} {a b : Curve} {h₁ h₂ : SphereMap} {r₁ r₂ : Side → ℝ → ℝ}
      (T : Two F e A B a b h₁ h₂ r₁ r₂), e.inside (F '' half) n → T.inn k σ (g 0) < ⊤ →
        T.inn k σ (g 1) = T.inn k σ (g 2)) :
    ∫⁻ X, g 1 (X.map F) ∂chordal k (S.word σ) = ∫⁻ X, g 2 (X.map F) ∂chordal k (S.word σ) := by
  obtain ⟨κ, H⟩ := restart_int hk hσ (met_first hF h0 n)
  have r1 := fun i => (H _ (hm i)).1
  have r2 := fun i => (H _ (hm i)).2.1
  have r3 := fun i => (H _ (hm i)).2.2
  rw [← r3 1, ← r3 2]
  have ht := ae_lt_top' (r2 0) (by rw [r3 0]; exact hfin)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 r1, ht, ae_mid hk hσ] with X q hX0 hX
  have hA := isA_of (n := n) hF h0 hX
  set a := X.through (atL F (-n))
  obtain ⟨h₁, r₁, s₁⟩ := exists_slit hA.stub
  have q1 := fun i => (q i h₁ r₁ s₁).1
  have q2 := fun i => (q i h₁ r₁ s₁).2
  rw [q2 0] at hX0
  show ∫⁻ T, g 1 ((a.join T).map F) ∂κ a = ∫⁻ T, g 2 ((a.join T).map F) ∂κ a
  rw [q2 1, q2 2]
  -- the reversal
  set S₁ : Shp := cutS S r₁ s₁.pos s₁.mono
  set σ₁ : Vals S₁ := cutW σ
  have hσ₁ : ∀ s j, avoid k ≤ σ₁ s j := cutW_ge hk hσ
  have hL : chordal k (cutD σ s₁) = chordal k (S₁.word σ₁) := tl_chordal hk.1 S₁ fun _ => rfl
  rw [hL] at q1 hX0 ⊢
  obtain ⟨b, hb, R⟩ := rev_int hk hσ₁
  have u1 := fun i => (R _ (q1 i)).1
  have u2 := fun i => (R _ (q1 i)).2
  rw [u2 0] at hX0
  rw [u2 1, u2 2]
  congr 1
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  -- the second stop
  have hσ₂ : ∀ s j, avoid k ≤ turnV σ₁ s j := fun s j => hσ₁ _ _
  obtain ⟨κ₂, H₂⟩ := restart_int (S := S₁.turn) hk hσ₂ (met_second hn hF h0 hA s₁)
  have v1 := fun i => (H₂ _ (u1 i)).1
  have v2 := fun i => (H₂ _ (u1 i)).2.1
  have v3 := fun i => (H₂ _ (u1 i)).2.2
  rw [← v3 1, ← v3 2]
  have ht2 := ae_lt_top' (v2 0) (by
    rw [v3 0]
    intro hh
    rw [hh, ENNReal.mul_top hb0] at hX0
    exact lt_irrefl _ hX0)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 v1, ht2, ae_mid (S := S₁.turn) hk hσ₂] with Z w hZ0 hZ
  have hB := isB_of hn hF h0 hA s₁ hZ
  set b₂ := Z.through (atL (Mx F h₁) n)
  obtain ⟨h₂, r₂, s₂⟩ := exists_slit hB.stub
  have T : Two F (a.map F, b₂.map (Mx F h₁)) (F ∘ h₁) (F ∘ h₁ ∘ exchange ∘ h₂) a b₂ h₁ h₂ r₁ r₂ :=
    ⟨hF, h0, hA.stub, hB.stub, rfl, rfl, s₁, s₂, fun _ _ => rfl, fun _ _ => rfl⟩
  have key : ∀ i, ∫⁻ C, rw' k S₁ σ₁ (changeEnds (zz b₂ h₂ C)) *
      g i ((zz a h₁ (changeEnds (zz b₂ h₂ C))).map F) ∂chordal k (cutD (turnV σ₁) s₂) = T.inn k σ (g i) := fun i => by
    refine lintegral_congr_ae ((T.law_mid hk hσ).mono fun C hC => ?_)
    show rw' k S₁ σ₁ (yy b₂ h₂ C) * g i ((a.join ((yy b₂ h₂ C).map h₁)).map F) = _
    rw [← T.xi_frame hC]
    rfl
  have w2 := fun i => (w i h₂ r₂ s₂).2.trans (key i)
  rw [w2 0] at hZ0
  exact (w2 1).trans ((h T (inside_of hn hF h0 hA s₁ hB) hZ0).trans (w2 2).symm)

end IGBlueprint.Lib.N13_1Fin
