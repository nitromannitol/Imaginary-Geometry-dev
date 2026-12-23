import IGBlueprint.Lib.N79_1PosLanRib
import IGBlueprint.Lib.N79_1PosLanWrd
import IGBlueprint.Lib.N77_3FinNul
import IGBlueprint.Lib.N62_7FinFac
import IGBlueprint.Lib.N1_1LiftCut

/-!
# Step 1a of 79.1, `LandStep`: from the event of 77.3 to `Lands`

`lands_of`: if the image of a simple chord, stopped at the outer edge, stays in the ribbon and ends in the slot, then the path of the tube
(stopped at its exit from the narrow band) is the same curve, and it lands. For the first line the chord must not touch the inner edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N79_1PosLan

open IGBlueprint
open IGBlueprint.Lib.N79_1Pos
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem)
open IGBlueprint.Lib.N79_1Cross (continuous_pt pt_injective value_pt pt_ne)
open IGBlueprint.Lib.N7_3Fin (realPt_not_half realPt_mem realPt_inj closed_cases)

local notation "band" => N79_1Pos.band
local notation "mouth" => N79_1Pos.mouth

variable {I : AnnularCut} {m : Bool → ℝ} {η δ : ℝ} {j : Bool} {f : SphereMap}

/-- The curve does not come back to the inner edge of the band. -/
def Off (I : AnnularCut) (m : Bool → ℝ) (δ : ℝ) (j : Bool) (f : SphereMap) (c : Curve) : Prop :=
  ∀ x : ℝ, x ≠ 0 → (value (f (realPt x))).re = 0 → |hg I m j (value (f (realPt x)))| < δ * I.modulus → realPt x ∉ c.trace

/-- Points of the closed ribbon. -/
theorem rib_pt (hη : 0 < η) (hI : 0 < I.modulus) {x : Sph}
    (hx : x ∈ (rib I m η j f).inner ∪ (closure (rib I m η j f).inner \ (rib I m η j f).outer)) : ∃ w ∈ cban I m j (η / 2), x = pt w := by
  have h1 : x ∈ closure (pt '' band I m j (η / 2)) := hx.elim (fun h => subset_closure h) fun h => h.1
  rw [closure_band hI (by linarith)] at h1
  obtain ⟨w, hw, e⟩ := h1
  exact ⟨w, hw, e.symm⟩

theorem mark_mouth (hη : 0 < η) (hI : 0 < I.modulus) : pt (mark I j * Complex.I) ∈ pt '' mouth I m j η := by
  refine ⟨_, ⟨by show _ ∈ Ico (0 : ℝ) _; simpa using hI, ?_⟩, rfl⟩
  show |hg I m j _| < _
  have : hg I m j (mark I j * Complex.I) = 0 := by simp [hg]
  rw [this, abs_zero]; exact mul_pos hη hI

/-- **The stopped chord lands.** -/
theorem lands_of (hη : 0 < η) (h : Cht I m j (2 * η) f) {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (ha : j = false → Off I m (2 * η) j f c)
    (hE : (c.map f).through (wall I) ∈ N77_3Fin.Sup.EvC (rib I m η j f) (wall I) (slot I m η j)) :
    Lands I m η j ((c.map f).through (pt '' mouth I m j η)ᶜ) := by
  have hI := h.mod
  have hM : 0 < η * I.modulus := mul_pos hη hI
  set A := c.map f with hA
  set σ := A.firstTime (wall I) with hσ
  have hσI : σ ∈ Icc (0 : ℝ) 1 := N15_3G1Cut.firstTime_mem A _
  set B := A.through (wall I) with hB
  have hrun : ∀ v ∈ Icc (0 : ℝ) 1, B.run v = A.run (σ * v) := fun v hv => N1_1.part_run A hσI hv
  obtain ⟨e0, e1, e2, -, e3⟩ := hE
  have hw1 : B.run 1 ∈ wall I := e2.1.2
  have hoff : ∀ v ∈ Ico (0 : ℝ) 1, B.run v ∉ wall I := fun v hv hn =>
    hv.2.ne ((N79_1Cross.firstTime_eq_one B _).1 e3 v ⟨hv.1, hv.2.le⟩ hn)
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne hσI.1 fun e => hoff 0 ⟨le_rfl, zero_lt_one⟩ ?_
    have h1 := hrun 0 ⟨le_rfl, zero_le_one⟩
    have h2 := hrun 1 ⟨zero_le_one, le_rfl⟩
    rw [← e, zero_mul] at h1 h2
    rw [h1, ← h2]; exact hw1
  -- the points before the end
  have hin : ∀ v ∈ Ioo (0 : ℝ) 1, ∃ w, B.run v = pt w ∧ w.re ∈ Ico 0 I.modulus ∧ |hg I m j w| < η * I.modulus ∧ (j = false → w.re ≠ 0) := by
    intro v hv
    obtain ⟨w, hw, e⟩ := rib_pt hη hI (e1 ⟨v, hv, rfl⟩)
    have hne : w.re ≠ I.modulus := fun h1 => hoff v ⟨hv.1.le, hv.2⟩ (by rw [e]; exact mem_wall.2 h1)
    have hw2 : |hg I m j w| < η * I.modulus := hw.2.trans_lt (by nlinarith)
    refine ⟨w, e, ⟨hw.1.1, lt_of_le_of_ne hw.1.2 hne⟩, hw2, fun hj hre => ?_⟩
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
    obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock hs (h.chart.1.2.mono hc)
    have hσv : σ * v ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hσI.1 hv.1.le, by nlinarith [hσI.2, hv.2, hv.1, hσI.1]⟩
    obtain ⟨u, hu, eu⟩ := hφ.surj hσv
    have e4 : f (c.run u) = pt w := by rw [← hr u hu, eu, ← hrun v hvI, e]
    have hcu : c.run u ∈ closure half := hc ⟨u, hu, rfl⟩
    rcases closed_cases hcu with h1 | h1 | ⟨x, h1⟩
    · obtain ⟨w', hw', e5⟩ := h.chart.1.1.2.2.1.mapsTo h1
      rw [pt_injective (e5.trans e4)] at hw'
      exact hw'.1.1.ne' hre
    · rw [h1, h.chart.2.2] at e4
      have := congrArg Complex.re (pt_injective e4)
      rw [hre] at this
      simp at this
      exact hI.ne' this
    · by_cases hx : x = 0
      · have h2 : c.run u = c.run 0 := by
          rw [h1, hx, N7_3Fin.realPt_zero]; exact h0.symm
        have h3 := hs hu ⟨le_rfl, zero_le_one⟩ h2
        rw [h3, hφ.zero] at eu
        exact (mul_pos hσ0 hv.1).ne eu
      · rw [h1] at e4
        refine ha hj x hx (by rw [e4, value_pt]; exact hre) ?_ ⟨u, hu, h1⟩
        rw [e4, value_pt]; linarith
  -- the exit from the narrow band is the arrival at the outer edge
  have hK : A.firstTime (pt '' mouth I m j η)ᶜ = σ := by
    refine le_antisymm (N15_3G1Cut.firstTime_le hσI ?_) (le_csInf (insert_nonempty _ _) ?_)
    · have h1 := hrun 1 ⟨zero_le_one, le_rfl⟩
      rw [mul_one] at h1
      rw [← h1]
      rintro ⟨w, hw, e⟩
      rw [← e, mem_wall] at hw1
      exact hw.1.2.ne hw1
    · rintro t (rfl | ⟨ht, htK⟩)
      · exact hσI.2
      · by_contra hlt
        push Not at hlt
        have e5 : A.run t = B.run (t / σ) := by
          rw [hrun _ ⟨div_nonneg ht.1 hσ0.le, (div_le_one hσ0).2 hlt.le⟩, mul_div_cancel₀ _ hσ0.ne']
        refine htK ?_
        rw [e5]
        rcases ht.1.eq_or_lt with h1 | h1
        · rw [← h1, zero_div, show B.run 0 = pt (mark I j * Complex.I) from e0]
          exact mark_mouth hη hI
        · obtain ⟨w, e6, h2, h3, -⟩ := hin (t / σ) ⟨div_pos h1 hσ0, (div_lt_one hσ0).2 hlt⟩
          rw [e6]; exact ⟨w, ⟨h2, h3⟩, rfl⟩
  have hthr : A.through (pt '' mouth I m j η)ᶜ = B := by
    show A.part 0 (A.firstTime _) = A.part 0 _
    rw [hK]
  rw [hthr]
  refine ⟨by rw [start_eq]; exact e0, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, e, h2, h3, h4⟩ := hin v hv
    rw [e]
    refine ⟨w, ?_, rfl⟩
    cases j
    · exact ⟨⟨lt_of_le_of_ne h2.1 (h4 rfl).symm, h2.2⟩, h3⟩
    · exact ⟨h2, h3⟩
  · obtain ⟨⟨⟨w, hw, e⟩, h2⟩, -⟩ := e2
    rw [← e, mem_wall] at h2
    exact ⟨w.im, by rw [← e]; congr 1; apply Complex.ext <;> simp [h2], hw.le⟩

end IGBlueprint.Lib.N79_1PosLan
