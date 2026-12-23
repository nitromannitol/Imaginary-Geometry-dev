import IGBlueprint.Lib.N46_1LateSubarcs
import IGBlueprint.Lib.N46_1TailValue
import IGBlueprint.Lib.N46_1SideValue
import IGBlueprint.Lib.N46_1BareSlit
import IGBlueprint.Lib.N46_1SheetReading

/-! The values of the far bank readings of node 46.1 and the reading of the sheet of the
right arm. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The values of the far bank readings, from the late sub-arcs,
the bare slit and the values on the tail. -/
theorem wall_value (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h298 : type_of% @IGBlueprint.n29_8) (h275 : type_of% @IGBlueprint.n27_5)
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∃ I : ℕ → (ℚ → Option Curve) → ℚ × ℚ × ℚ × ℚ, ∃ V : ℕ → (ℚ → Option Curve) → ℝ,
      (∀ k, Measurable (I k)) ∧ (∀ k, Measurable (V k)) ∧
      ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
        RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 n → ∀ᶠ k in atTop,
          let m := (regularPair p x.rep u).1.1
          (regularPair p x.rep u).1.2 (I k m).1 (I k m).2.1 (I k m).2.2.1 (I k m).2.2.2
            = some (V k m - n * p.r) := by
  obtain ⟨I, hI, hA⟩ := late_subarcs K p hK hp u h29
  obtain ⟨V0, hV0, hE⟩ := tail_value K p hK hp u I hI h29
  obtain ⟨κ, hB⟩ := bare_slit_of K p hK hp (side_value K p hK hp)
  refine ⟨I, fun k m => κ (decide (0 < (I k m).2.2.1)) + V0 k m - π/2*p.σ, hI, ?_, ?_⟩
  · intro k
    refine Measurable.sub (Measurable.add ?_ (hV0 k)) measurable_const
    exact (measurable_from_top (f := fun y : ℚ => κ (decide (0 < y)))).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (hI k))))
  · filter_upwards [hA, hE, hB] with x hA hE hB n hn
    filter_upwards [hA n hn, hE n hn] with k hk hk2
    intro m
    obtain ⟨huv, c, d, hc, hd, σ₁, σ₂, hkσ, hσ, hsub, hdc, had, hcl⟩ := hk
    change (I k m).1 < (I k m).2.1 at huv
    change (regularArms p x.rep u).1.sample (I k m).1 = some c at hc
    change (regularArms p x.rep u).1.sample (I k m).2.1 = some d at hd
    change d.after c = subArc (wallSheet p x.rep n) σ₁ σ₂ at hdc
    change Admissible (d.after c) (I k m).2.2.1 (I k m).2.2.2 at had
    change Clear (wallSheet p x.rep n) (d.after c) (I k m).2.2.1 (I k m).2.2.2 σ₁ σ₂ at hcl
    rw [hdc] at had hcl
    have hsame : ∀ a' d' : Curve, (regularArms p x.rep u).1.sample (I k m).1 = some a' →
        (regularArms p x.rep u).1.sample (I k m).2.1 = some d' →
          d'.after a' = subArc (wallSheet p x.rep n) σ₁ σ₂ := by
      intro a' d' h1 h2
      rw [hc] at h1
      rw [hd] at h2
      cases h1
      cases h2
      exact hdc
    obtain ⟨⟨L, hL⟩, hV⟩ := hk2 σ₁ σ₂ hsame hkσ hσ hsub had hcl huv
      (by rw [hc]; simp) (by rw [hd]; simp)
    obtain ⟨t₁, ht₁, t₂, ht₂, h1, h2, hv⟩ := hV L hL
    have hr : (0 : ℝ) < ((I k m).2.2.2 : ℝ) := by exact_mod_cast had.2.2.1
    have := hB n σ₁ σ₂ (I k m).2.2.1 (I k m).2.2.2 hσ hsub had hcl L hL
      (-((I k m).2.2.2 : ℝ)/2) (((I k m).2.2.2 : ℝ)/2) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith) t₁ t₂ ht₁ ht₂ h1 h2
    change (if (I k m).1 < (I k m).2.1 then
      ((regularArms p x.rep u).1.sample (I k m).1).bind fun c =>
        ((regularArms p x.rep u).1.sample (I k m).2.1).bind fun d =>
          (d.after c).bankMark p x.rep (I k m).2.2.1 (I k m).2.2.2 else none) = _
    rw [if_pos huv, hc, hd]
    show (d.after c).bankMark p x.rep (I k m).2.2.1 (I k m).2.2.2 = _
    rw [hdc, this]
    congr 1
    change _ = κ (decide (0 < (I k m).2.2.1)) + V0 k m - π/2*p.σ - n*p.r
    have ho : (wallSheet p x.rep n).offset = -(π/2)*p.σ - n*p.r := rfl
    rw [ho, hv]
    ring

/-- The sheet of the arm is measurably read from the regular mark. -/
theorem sheet_reading (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h298 : type_of% @IGBlueprint.n29_8) (h275 : type_of% @IGBlueprint.n27_5)
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∃ R : RegularMark → ℤ, Measurable R ∧ ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
      RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 n →
      R (regularPair p x.rep u).1 = n := by
  obtain ⟨I, V, hI, hV, h⟩ := wall_value K p hK hp u h298 h275 h29
  exact sheet_reading_of p (N21_2.seed_r_pos hp.2.2.1) u I V hI hV h

end IGBlueprint.Lib.N46_1
