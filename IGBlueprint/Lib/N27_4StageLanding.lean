import IGBlueprint.S02Path
import IGBlueprint.Lib.N27_4LandingBank

/-!
# The landing correspondence for a generated simple stage (node 27.4)

`stage_banks` applies `N27_4LandingBank.Landing.banks` to a stage with infinite life at a real
time that ends an excursion, when all real times so far lie on one side.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology InteractingSLE
open QuantumZipper (H fwdMapInv)
open scoped NNReal ENNReal

namespace IGBlueprint.N27_4StageLanding

open IGBlueprint.Lib

open N27_4LandingBank

theorem sign_eq (s : Side) : s.sign = 1 ∨ s.sign = -1 := by
  cases s <;> simp [Side.sign]

/-- The boundary correspondence of the inverse stage map at a clear new record. All real times up to
the record lie on its side. -/
theorem stage_banks {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hl : a.life = ⊤) (hs : SimpleStage a) {s : Side} {τ : ℝ≥0} (hτ : 0 < τ)
    (hside : ∀ r : ℝ≥0, 0 < r → r ≤ τ → (a.η r).im = 0 → (a.η r).re ∈ s.ray)
    (hreal : (a.η τ).im = 0) (hgap : ∃ u, u < τ ∧ ∀ r ∈ Ioo u τ, (a.η r).im ≠ 0) :
    Banks a.toDrive.realDriver (fun v : ℝ => a.η v.toNNReal) s.sign τ (a.η τ).re := by
  have hγ : IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hlt : ∀ r : ℝ≥0, (r : ℝ≥0∞) < a.life := fun r => by rw [hl]; exact ENNReal.coe_lt_top
  refine Landing.banks (sign_eq s)
    { trace := isLoewnerTrace_of_isGeneratingTrace hγ
      cont := hW.comp continuous_real_toNNReal
      zero := by
        change a.W (0 : ℝ).toNNReal = 0
        rw [Real.toNNReal_zero, hW0]
      inj := fun x hx y hy he => (Real.toNNReal_eq_toNNReal_iff hx hy).1 (hs.1 (hlt _) (hlt _) he)
      τ_pos := NNReal.coe_pos.2 hτ
      tip := ?_
      record := ?_
      gap := ?_ }
  · change a.η (Real.toNNReal τ) = _
    rw [Real.toNNReal_coe]
    exact Complex.ext (by simp) (by simpa using hreal)
  · intro t ht hi
    have ht0 : 0 < t.toNNReal := Real.toNNReal_pos.2 ht.1
    have htτ : t.toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.2 ht.2
    have hray := hside _ ht0 htτ hi
    refine ⟨hray, fun r hr hir => ?_⟩
    obtain ⟨s', hs'⟩ := hs.2.1 _ ht0 (hlt _) hi
    have hss : s' = s := by
      have h1 : 0 < s'.sign * (a.η t.toNNReal).re := hs'.2.1
      have h2 : 0 < s.sign * (a.η t.toNNReal).re := hray
      cases s <;> cases s' <;> simp only [Side.sign] at h1 h2 <;> first | rfl | (exfalso; linarith)
    exact (hss ▸ hs').2.2 _ ((Real.toNNReal_lt_toNNReal_iff ht.1).2 hr.2) hir
  · obtain ⟨u, hu, hr⟩ := hgap
    refine ⟨u, ⟨u.coe_nonneg, NNReal.coe_lt_coe.2 hu⟩, fun r hr' => ?_⟩
    have hm : r.toNNReal ∈ Ioo u τ := ⟨(Real.lt_toNNReal_iff_coe_lt).2 hr'.1,
      (Real.toNNReal_lt_iff_lt_coe (u.coe_nonneg.trans hr'.1.le)).2 hr'.2⟩
    exact lt_of_le_of_ne (hg.2.1 _ (by rw [hl]; exact le_top)) (Ne.symm (hr _ hm))

end IGBlueprint.N27_4StageLanding
