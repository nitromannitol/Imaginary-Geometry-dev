import IGBlueprint.Lib.N79_1Edges
import IGBlueprint.Lib.N15_8FinCorr

/-!
# Two curves which agree after a contact

`follow_on`: two completed traces whose contacts merge: after a contact the curve `B` runs along `A` through the time `τ`, when `A` does not meet the end of
`B` up to `τ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79Edges InteractingSLE

theorem end_run {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {B : Curve} {ψ : ℝ≥0 → ℝ} (hb : ∀ σ, 0 ≤ ψ σ ∧ ψ σ ≤ 1) (hm : Monotone ψ)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ σ, ψ σ = r) (hr : ∀ σ : ℝ≥0, B.run (ψ σ) = pt (η (min ζ (σ : ℝ≥0∞)).toNNReal)) (hB : B.Simple) (hz : ζ ≠ ⊤) :
    B.run 1 = pt (η ζ.toNNReal) := by
  have hc : (ζ.toNNReal : ℝ≥0∞) = ζ := ENNReal.coe_toNNReal hz
  have h1 : B.run (ψ ζ.toNNReal) = pt (η ζ.toNNReal) := by rw [hr, hc, min_self]
  suffices h : ψ ζ.toNNReal = 1 by rw [← h1, h]
  by_contra hne
  have hlt := lt_of_le_of_ne (hb _).2 hne
  have h0 := (hb ζ.toNNReal).1
  obtain ⟨σ, hσ⟩ := hs ((ψ ζ.toNNReal + 1) / 2) (by linarith) (by linarith)
  have h2 : ζ.toNNReal ≤ σ := by
    by_contra h
    have := hm (not_le.1 h).le
    linarith
  have h3 : B.run (ψ σ) = pt (η ζ.toNNReal) := by
    rw [hr, min_eq_left]; rw [← hc]; exact ENNReal.coe_le_coe.2 h2
  have := hB (hb σ) (hb _) (h3.trans h1.symm)
  linarith

theorem follow_on {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {A B : Curve} {ψ₁ ψ₂ : ℝ≥0 → ℝ}
    (hm₁ : Monotone ψ₁) (hb₁ : ∀ σ, 0 ≤ ψ₁ σ ∧ ψ₁ σ ≤ 1)
    (hs₁ : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ σ, ψ₁ σ = r)
    (hr₁ : ∀ σ : ℝ≥0, A.run (ψ₁ σ) = pt (η₁ (min ζ₁ (σ : ℝ≥0∞)).toNNReal))
    (hm₂ : Monotone ψ₂) (hb₂ : ∀ σ, 0 ≤ ψ₂ σ ∧ ψ₂ σ ≤ 1)
    (hs₂ : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ σ, ψ₂ σ = r)
    (hr₂ : ∀ σ : ℝ≥0, B.run (ψ₂ σ) = pt (η₂ (min ζ₂ (σ : ℝ≥0∞)).toNNReal))
    (hag : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ → (t : ℝ≥0∞) ≤ ζ₂ → η₁ s = η₂ t → AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t)
    (hA : A.Simple) (hB : B.Simple) {r t τ : ℝ} (h0r : 0 ≤ r) (hrτ : r < τ) (hτ : τ < 1) (h0t : 0 ≤ t) (ht : t < 1) (h0 : A.run r = B.run t)
    (hend : ∀ u ∈ Icc r τ, A.run u ≠ B.run 1) :
    ∃ ρ ∈ Ioc τ 1, ∀ r' ∈ Ioo τ ρ, ∃ t' ∈ Ioo t 1, A.part r r' = B.part t t' := by
  set F₁ : ℝ≥0 → Sph := fun σ => pt (η₁ (min ζ₁ (σ : ℝ≥0∞)).toNNReal) with hF₁
  set F₂ : ℝ≥0 → Sph := fun σ => pt (η₂ (min ζ₂ (σ : ℝ≥0∞)).toNNReal) with hF₂
  have hr₁' : ∀ σ, A.run (ψ₁ σ) = F₁ σ := hr₁
  have hr₂' : ∀ σ, B.run (ψ₂ σ) = F₂ σ := hr₂
  have hv₁ : ∀ σ : ℝ≥0, (σ : ℝ≥0∞) ≤ ζ₁ → F₁ σ = pt (η₁ σ) := fun σ h => by
    simp only [hF₁, min_eq_right h, ENNReal.toNNReal_coe]
  have hv₂ : ∀ σ : ℝ≥0, (σ : ℝ≥0∞) ≤ ζ₂ → F₂ σ = pt (η₂ σ) := fun σ h => by
    simp only [hF₂, min_eq_right h, ENNReal.toNNReal_coe]
  obtain ⟨σ0, z0, e0⟩ := exists_capped hm₁ hb₁ hs₁ hr₁ hA le_rfl h0r (hrτ.trans hτ)
  obtain ⟨τ0, w0, f0⟩ := exists_capped hm₂ hb₂ hs₂ hr₂ hB le_rfl h0t ht
  have contact : η₁ σ0 = η₂ τ0 := by
    have h : F₁ σ0 = F₂ τ0 := by rw [← hr₁', ← hr₂', e0, f0]; exact h0
    rw [hv₁ σ0 z0, hv₂ τ0 w0] at h
    exact OnePoint.coe_injective h
  obtain ⟨a, c, ha0, haζ, hc0, hcζ, hend', e, he⟩ := hag σ0 τ0 z0 w0 contact
  let D : ℝ≥0 → Prop := fun s => σ0 ≤ s ∧ (s : ℝ≥0∞) ≤ a
  let E : ℝ≥0 → Prop := fun t => τ0 ≤ t ∧ (t : ℝ≥0∞) ≤ c
  have hD0 : D σ0 := ⟨le_rfl, ha0⟩
  have hE0 : E τ0 := ⟨le_rfl, hc0⟩
  have e00 : (e ⟨σ0, hD0⟩).1 = τ0 := by
    refine le_antisymm ?_ (e ⟨σ0, hD0⟩).2.1
    have h : (⟨σ0, hD0⟩ : {s // D s}) ≤ e.symm ⟨τ0, hE0⟩ := (e.symm ⟨τ0, hE0⟩).2.1
    have h' := e.monotone h
    rw [e.apply_symm_apply] at h'
    exact h'
  have hval : ∀ s : {s // D s}, F₂ (e s).1 = F₁ s.1 := fun s => by
    rw [hv₂ _ ((e s).2.2.trans hcζ), hv₁ _ (s.2.2.trans haζ), he]
  have key : ∀ x y : {s // D s}, F₁ '' Icc x.1 y.1 = F₂ '' Icc (e x).1 (e y).1 := fun x y => by
    refine image_iso (p := D) (q := E) e hval x y (fun z h1 h2 => ?_) (fun w h1 h2 => ?_)
    · exact ⟨x.2.1.trans h1, (ENNReal.coe_le_coe.2 h2).trans y.2.2⟩
    · exact ⟨(e x).2.1.trans h1, (ENNReal.coe_le_coe.2 h2).trans (e y).2.2⟩
  -- the agreement passes `τ`
  obtain ⟨σ2, hσ2⟩ : ∃ s : {s // D s}, τ < ψ₁ s.1 := by
    by_cases ha : a = ζ₁
    · obtain ⟨σ, h1, h2⟩ := exists_capped hm₁ hb₁ hs₁ hr₁ hA le_rfl (by linarith : (0:ℝ) ≤ (τ+1)/2) (by linarith)
      have h3 : σ0 < σ := hm₁.reflect_lt (by rw [e0, h2]; linarith)
      exact ⟨⟨σ, h3.le, ha ▸ h1⟩, by show τ < ψ₁ σ; rw [h2]; linarith⟩
    · have hc : c = ζ₂ := hend'.resolve_left ha
      have hat : a ≠ ⊤ := ((lt_of_le_of_ne haζ ha).trans_le le_top).ne
      have hac : (a.toNNReal : ℝ≥0∞) = a := ENNReal.coe_toNNReal hat
      have hDa : D a.toNNReal := ⟨by rw [← ENNReal.coe_le_coe, hac]; exact ha0, hac.le⟩
      have htop : ∀ s : {s // E s}, s.1 ≤ (e ⟨_, hDa⟩).1 := fun s => by
        have h1 : e.symm s ≤ ⟨_, hDa⟩ := by
          show (e.symm s).1 ≤ a.toNNReal
          rw [← ENNReal.coe_le_coe, hac]; exact (e.symm s).2.2
        have h2 := e.monotone h1
        rwa [e.apply_symm_apply] at h2
      have hct : c ≠ ⊤ := by
        intro h
        have h1 := htop ⟨(e ⟨_, hDa⟩).1 + 1, (e ⟨_, hDa⟩).2.1.trans le_self_add, le_top.trans h.ge⟩
        exact absurd h1 (not_le.2 (lt_add_one _))
      have hcc : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hct
      have h1 : (e ⟨_, hDa⟩).1 = c.toNNReal := by
        refine le_antisymm ?_ (htop ⟨c.toNNReal, by rw [← ENNReal.coe_le_coe, hcc]; exact hc0, hcc.le⟩)
        rw [← ENNReal.coe_le_coe, hcc]; exact (e ⟨_, hDa⟩).2.2
      have h2 : A.run (ψ₁ a.toNNReal) = B.run 1 := by
        rw [end_run hb₂ hm₂ hs₂ hr₂ hB (hc ▸ hct), hr₁', ← hval ⟨_, hDa⟩, h1, hv₂ _ (by rw [hcc]; exact hcζ), hc]
      refine ⟨⟨_, hDa⟩, ?_⟩
      by_contra h
      exact hend _ ⟨by rw [← e0]; exact hm₁ hDa.1, not_lt.1 h⟩ h2
  refine ⟨ψ₁ σ2, ⟨hσ2, (hb₁ _).2⟩, fun r' hr' => ?_⟩
  have hr'1 := hr'.2.trans_le (hb₁ _).2
  have h0r' : 0 ≤ r' := h0r.trans (hrτ.trans hr'.1).le
  obtain ⟨σ1, z1, e1⟩ := exists_capped hm₁ hb₁ hs₁ hr₁ hA le_rfl h0r' hr'1
  have s01 : σ0 < σ1 := hm₁.reflect_lt (by rw [e0, e1]; exact hrτ.trans hr'.1)
  have s12 : σ1 < σ2.1 := hm₁.reflect_lt (by rw [e1]; exact hr'.2)
  have hD1 : D σ1 := ⟨s01.le, (ENNReal.coe_le_coe.2 s12.le).trans σ2.2.2⟩
  set y : {s // D s} := ⟨σ1, hD1⟩ with hy
  have hinj : ∀ s u : {s // D s}, ψ₂ (e s).1 = ψ₂ (e u).1 → ψ₁ s.1 = ψ₁ u.1 := fun s u h => by
    refine hA (hb₁ _) (hb₁ _) ?_
    rw [hr₁', hr₁', ← hval, ← hval, ← hr₂', ← hr₂', h]
  have l1 : t < ψ₂ (e y).1 := by
    refine lt_of_le_of_ne (f0 ▸ hm₂ (e y).2.1) fun h => ?_
    have h1 := hinj ⟨σ0, hD0⟩ y (by rw [e00, f0]; exact h)
    have h2 : ψ₁ σ0 = ψ₁ σ1 := h1
    rw [e0, e1] at h2
    exact (hrτ.trans hr'.1).ne h2
  have l2 : ψ₂ (e y).1 < 1 := by
    refine lt_of_le_of_ne (hb₂ _).2 fun h => ?_
    have h3 : (e y).1 ≤ (e σ2).1 := e.monotone (show y ≤ σ2 from s12.le)
    have h1 := hinj y σ2 (by rw [h]; exact le_antisymm (h ▸ hm₂ h3) (hb₂ _).2)
    have h2 : ψ₁ σ1 = ψ₁ σ2.1 := h1
    rw [e1] at h2
    exact hr'.2.ne h2
  refine ⟨ψ₂ (e y).1, ⟨l1, l2⟩, ?_⟩
  refine N15_8Fin.part_eq_of hA hB h0r (hrτ.trans hr'.1) hr'1.le h0t l1 l2.le h0 ?_
  have h1 : A.run '' Icc r r' = F₁ '' Icc σ0 σ1 := by
    rw [← e0, ← e1]; exact arc_eq hm₁ hb₁ hs₁ hr₁' s01.le (by rw [e1]; exact hr'1)
  have h2 : B.run '' Icc t (ψ₂ (e y).1) = F₂ '' Icc τ0 (e y).1 := by
    rw [← f0]; exact arc_eq hm₂ hb₂ hs₂ hr₂' (e y).2.1 l2
  have h3 := key ⟨σ0, hD0⟩ y
  rw [e00] at h3
  rw [h1, h2]; exact h3

end IGBlueprint.Lib.N79_1Cov
