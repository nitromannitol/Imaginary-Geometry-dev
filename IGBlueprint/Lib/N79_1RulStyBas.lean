import IGBlueprint.Lib.N79_1RulBasCov
import IGBlueprint.Lib.N79_1RulStyGst

/-!
# Step 1b of 79.1, `StayStep`: contacts on the inner edge

`base_both`: the general statement of `N79_1RulBas` for any two curves with the geometry of a graph which follow the lines of the edge in small windows,
and in both directions: the upper one does not go below the lower one, and the lower one does not go above the upper one. The second half comes from the
duality of the closed sides of two proper curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1RulSty

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1Cross (ext value_pt pt_value)
open IGBlueprint.Lib.N79_1Pos (turn)
open IGBlueprint.Lib.N79_1RulOrd (Graph Tail start_value deck_eq)
open IGBlueprint.Lib.N79_1RulBas

variable {p : PairParameters} {I : AnnularCut}

/-- **A line on the closed right side stays off the upper side.** -/
theorem off_up {f : ℝ → ℂ} {γ : ℝ≥0 → ℂ} {u₀ d : ℝ} {ρ : ℝ → ℝ≥0} (hf : ProperLine f) (h : Along f γ u₀ d ρ) :
    ∀ᶠ z in 𝓝 (f u₀), back d z ∈ closedRightSide γ → z ∉ upSet f := by
  obtain ⟨F, h0, -, hr, W, hW, hs⟩ := near_sides hf h
  filter_upwards [hW] with z hz hzl hzd
  have h1 := (hs z hz).1.2 hzd
  rcases hzl with h2 | h2
  · exact absurd (hr _ h2) (not_lt.2 h1.le)
  · obtain ⟨t, ht⟩ := seedLine_surj h.real h2
    rw [← ht, h0] at h1
    exact lt_irrefl _ h1

/-- **Two lifts at a contact on the inner edge**, in both directions, for any curves with the geometry of a graph. -/
theorem base_both {h : Fld I.window} (hf : Fine p I h) {s s' : Bool} {A B : Curve} {M M' : ℝ} (GA : Graph M A (value (I.start s)))
    (GB : Graph M' B (value (I.start s')))
    (hA : EdgeNear p I h s A) (hB : EdgeNear p I h s' B) {i j : ℤ} (hst : (deck i (value (I.start s))).im < (deck j (value (I.start s'))).im)
    (hθ : turn p s < turn p s' - ((i - j : ℤ) : ℝ) * p.r) {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (huv : (deck i ∘ ext A) u = (deck j ∘ ext B) v) (h0 : ((deck i ∘ ext A) u).re = 0) :
    (¬ ∃ᶠ w in 𝓝[>] v, (deck j ∘ ext B) w ∈ downSet (deck i ∘ ext A)) ∧ ¬ ∃ᶠ w in 𝓝[>] u, (deck i ∘ ext A) w ∈ upSet (deck j ∘ ext B) := by
  obtain ⟨pA, tA, zA⟩ := lift_line GA i
  obtain ⟨pB, tB, zB⟩ := lift_line GB j
  have huI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hre : ∀ (n : ℤ) z, (deck n z).re = z.re := fun n z => by rw [deck_eq]; simp
  have him : ∀ (n : ℤ) z, (deck n z).im = z.im + fullTurn * n := fun n z => by rw [deck_eq]; simp
  set m : ℤ := i - j with hm
  have hmr : (m : ℝ) = i - j := by rw [hm]; push_cast; ring
  set q : ℝ := (ext A u).im with hq
  have eA : ext A u = (q : ℂ) * Complex.I := Complex.ext (by rw [← hre i]; simpa using h0) (by simp [hq])
  have eB : ext B v = ((q + fullTurn * m : ℝ) : ℂ) * Complex.I := by
    have h1 : deck i (ext A u) = deck j (ext B v) := huv
    refine Complex.ext ?_ ?_
    · rw [← hre j, ← h1, hre, eA]; simp
    · have h2 := congrArg Complex.im h1
      rw [him, him] at h2
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      rw [hmr]; linarith
  have rA : A.run u = pt ((q : ℂ) * Complex.I) := by rw [← eA, GA.pt_ext huI]
  have rB : B.run v = pt (((q + fullTurn * m : ℝ) : ℂ) * Complex.I) := by rw [← eB, GB.pt_ext hvI]
  have Z : ((deck i ∘ ext A) u).im = q + fullTurn * i := him i _
  have Z' : ((deck j ∘ ext B) v).im = q + fullTurn * m + fullTurn * j := by
    show (deck j (ext B v)).im = _
    rw [him, eB]; simp
  -- once the windows are ordered, the claim follows
  have fin : ∀ {c₁ ε₁ y₁ c₂ ε₂ y₂ : ℚ} {a₁ b₁ a₂ b₂ : ℝ}, Win p I h s A u q c₁ ε₁ y₁ a₁ b₁ → Win p I h s' B v (q + fullTurn * m) c₂ ε₂ y₂ a₂ b₂ →
      (y₁:ℝ) ≤ y₂ - fullTurn * m → (|(c₂:ℝ) - (c₁ + fullTurn * m)| + ε₂ ≤ ε₁ ∨ |(c₁:ℝ) - (c₂ - fullTurn * m)| + ε₁ ≤ ε₂) →
      (¬ ∃ᶠ w in 𝓝[>] v, (deck j ∘ ext B) w ∈ downSet (deck i ∘ ext A)) ∧ ¬ ∃ᶠ w in 𝓝[>] u, (deck i ∘ ext A) w ∈ upSet (deck j ∘ ext B) := by
    intro c₁ ε₁ y₁ c₂ ε₂ y₂ a₁ b₁ a₂ b₂ w1 w2 hyy hn
    obtain ⟨-, -, -, α, hα, k1⟩ := along_of GA w1 (hf.1 s c₁ ε₁ y₁ w1.pos w1.small w1.near w1.ready).1 i
    obtain ⟨-, -, -, β, hβ, k2⟩ := along_of GB w2 (hf.1 s' c₂ ε₂ y₂ w2.pos w2.small w2.near w2.ready).1 j
    obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := hf.2 s s' m c₁ ε₁ y₁ c₂ ε₂ y₂ w1.pos w2.pos w1.small w2.small w1.near w2.near w1.ready w2.ready hyy hθ hn
      (max α β) ⟨hα.1.trans (le_max_left _ _), max_lt hα.2 hβ.2⟩
    have mono : ∀ {R : Curve} {y d a a' : ℝ} {γ : ℝ≥0 → ℂ}, EFits R y d a' γ → a ≤ a' → EFits R y d a γ := fun h h' =>
      ⟨h.1, h.2.1, h.2.2.choose, h.2.2.choose_spec.1, fun t ht => h.2.2.choose_spec.2 t ⟨ht.1, ht.2.trans h'⟩⟩
    obtain ⟨ρ₁, l1⟩ := k1 _ _ _ (mono f1 (le_max_left _ _))
    obtain ⟨ρ₂, l2⟩ := k2 _ _ _ (mono f2 (le_max_right _ _))
    have hd : fullTurn * m + fullTurn * j = 0 + fullTurn * (i:ℝ) := by rw [hmr]; ring
    rw [hd] at l2
    have f3' : range γ₁ ⊆ closedRightSide γ₂ := by
      refine range_subset_closedRightSide l1.proper l2.proper l1.real l2.real ?_ f3
      rw [f1.2.1, f2.2.1, Complex.ofReal_re, Complex.ofReal_re]; linarith
    refine ⟨?_, ?_⟩
    · obtain ⟨N, hN, -, hr⟩ := l2.mono
      have e1 := off_down pA l1
      rw [huv] at e1
      have hcont : Tendsto (deck j ∘ ext B) (𝓝 v) (𝓝 ((deck j ∘ ext B) v)) := pB.cont.tendsto v
      rw [not_frequently]
      filter_upwards [nhdsWithin_le_nhds (hcont.eventually e1), nhdsWithin_le_nhds hN] with w a1 a2
      refine a1 (f3 ?_)
      rw [hr w a2]
      exact mem_range_self _
    · obtain ⟨N, hN, -, hr⟩ := l1.mono
      have e1 := off_up pB l2
      rw [← huv] at e1
      have hcont : Tendsto (deck i ∘ ext A) (𝓝 u) (𝓝 ((deck i ∘ ext A) u)) := pA.cont.tendsto u
      rw [not_frequently]
      filter_upwards [nhdsWithin_le_nhds (hcont.eventually e1), nhdsWithin_le_nhds hN] with w a1 a2
      refine a1 (f3' ?_)
      rw [hr w a2]
      exact mem_range_self _
  rcases lt_trichotomy (q + fullTurn * i) (deck j (value (I.start s'))).im with hc | hc | hc
  · -- the contact is below the second start: first a window of the second line
    obtain ⟨c₂, ε₂, y₂, a₂, b₂, w2, -⟩ := exists_win hB hv rB one_pos
    obtain ⟨S2, L2, F2⟩ := hf.1 s' c₂ ε₂ y₂ w2.pos w2.small w2.near w2.ready
    obtain ⟨τ, hτ, rτ, β, hβ, k2⟩ := along_of GB w2 S2 j
    obtain ⟨γ, f⟩ := F2 β hβ
    obtain ⟨ρ, l2⟩ := k2 _ _ _ f
    have h1 := start_above pB tB l2 (by rw [← huv]; exact h0) (by rw [Z']; rw [hmr]; linarith) f.2.1
    rw [Z'] at h1
    have hd : |q + fullTurn * m - c₂| < ε₂ := by
      obtain ⟨w, e1, e2⟩ := L2 τ hτ
      rw [rτ, rB] at e1
      rw [← OnePoint.coe_injective e1, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at e2
      exact e2
    obtain ⟨c₁, ε₁, y₁, a₁, b₁, w1, hr⟩ := exists_win hA hu rA (r := min (ε₂ - |q + fullTurn * m - c₂|) (y₂ - fullTurn * m - q))
      (lt_min (by linarith) (by linarith))
    have r1 := hr.trans (min_le_left _ _)
    have r2 := hr.trans (min_le_right _ _)
    refine fin w1 w2 ?_ (Or.inr ?_)
    · have := abs_lt.1 w1.near
      have := le_abs_self ((c₁:ℝ) - q)
      linarith
    · have h3 := abs_sub_le (c₁:ℝ) q (c₂ - fullTurn * m)
      rw [show q - (c₂ - fullTurn * m) = q + fullTurn * m - c₂ by ring] at h3
      linarith
  · -- the contact is not the second start
    exfalso
    have h1 : (deck j ∘ ext B) v = (deck j ∘ ext B) 0 := by
      rw [zB]
      refine Complex.ext ?_ ?_
      · rw [← huv, h0, tB.re]
      · rw [Z', ← hc, hmr]; ring
    exact hv.1.ne' (pB.inj h1)
  · -- the contact is above both starts: first a window of the first line
    obtain ⟨c₁, ε₁, y₁, a₁, b₁, w1, -⟩ := exists_win hA hu rA one_pos
    obtain ⟨S1, L1, F1⟩ := hf.1 s c₁ ε₁ y₁ w1.pos w1.small w1.near w1.ready
    obtain ⟨τ, hτ, rτ, α, hα, k1⟩ := along_of GA w1 S1 i
    obtain ⟨γ, f⟩ := F1 α hα
    obtain ⟨ρ, l1⟩ := k1 _ _ _ f
    have h1 := start_below pA tA l1 h0 (by rw [Z]; linarith) f.2.1
    rw [Z] at h1
    have hd : |q - c₁| < ε₁ := by
      obtain ⟨w, e1, e2⟩ := L1 τ hτ
      rw [rτ, rA] at e1
      rw [← OnePoint.coe_injective e1, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at e2
      exact e2
    obtain ⟨c₂, ε₂, y₂, a₂, b₂, w2, hr⟩ := exists_win hB hv rB (r := min (ε₁ - |q - c₁|) (q - y₁)) (lt_min (by linarith) (by linarith))
    have r1 := hr.trans (min_le_left _ _)
    have r2 := hr.trans (min_le_right _ _)
    refine fin w1 w2 ?_ (Or.inl ?_)
    · have := abs_lt.1 w2.near
      have := neg_abs_le ((c₂:ℝ) - (q + fullTurn * m))
      linarith
    · have h3 := abs_sub_le (c₂:ℝ) (q + fullTurn * m) (c₁ + fullTurn * m)
      rw [add_sub_add_right_eq_sub] at h3
      linarith

end IGBlueprint.Lib.N79_1RulSty
