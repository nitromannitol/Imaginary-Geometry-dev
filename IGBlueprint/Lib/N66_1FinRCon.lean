import IGBlueprint.Lib.N66_1FinRStd
import IGBlueprint.Lib.N66_1FinCelArm
import IGBlueprint.Lib.N66_1FinRSix

/-!
# Node 66.1, `ReadStep`: the contacts of a bank

`Bnk.ends`: the times at which an excursion or a line piece of the bank ends or a line piece starts. They are countable. `con_str`: at every other contact which is not in
the interior of a line piece there is a strand.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N59_1Fin (Tested)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N67_1Fin (RealTurn Pic)

variable {C C₁ : Set Sample} {K T y : ℝ} {b : Steps} {g : HField} {u : ℂ} {J : Curve} {a : ℝ → ℝ → ℝ} {s σ : Side} {φ : ℝ → ℝ} {m : ℕ}

/-- The times of a bank on the real line. -/
def Rs (u : ℂ) (J : Curve) : Set ℝ := {t | coverOut u (J.run t) ∈ range realPt}

/-- The times of a bank in the half-plane. -/
def Us (u : ℂ) (J : Curve) : Set ℝ := {t | coverOut u (J.run t) ∈ half}

/-- The ends of the excursions and of the line pieces. -/
def endT (u : ℂ) (J : Curve) : Set ℝ := {T | T ∉ interior (Us u J) ∧ ∃ i < T, Ioo i T ⊆ Us u J} ∪ ({T | T ∉ interior (Rs u J) ∧ ∃ i < T, Ioo i T ⊆ Rs u J} ∪
  {T | T ∉ interior (Rs u J) ∧ ∃ i, T < i ∧ Ioo T i ⊆ Rs u J})

theorem endT_countable : (endT u J).Countable := (right_countable _).union ((right_countable _).union (left_countable _))

theorem line_real {x y : ℝ} {z : Sph} (h : z ∈ (linePiece x y).trace) : z ∈ range realPt := by
  have h1 : Continuous fun t : ℝ => realPt (x + t * (y - x)) :=
    (OnePoint.continuous_coe (X := ℂ)).comp (Complex.continuous_ofReal.comp (by fun_prop))
  rw [show linePiece x y = Curve.ofFun fun t => realPt (x + t * (y - x)) from rfl, N5_2.trace_ofFun h1.continuousOn] at h
  obtain ⟨t, -, rfl⟩ := h
  exact ⟨_, rfl⟩

/-- **At the other contacts there is a strand.** -/
theorem con_str (hC₁ : ∀ p ∈ C₁, ∃ X : Stage, X.path = p.2.1 ∧ Tested (dual K) C p.1 X p.2.2) (hu : u ∈ H) (B : Bnk u J a) (hφ : Pic (coverOut u) J φ)
    (hφm : StrictMonoOn φ (Icc 0 1)) (hT : T ∈ Ioo (0 : ℝ) 1) (hy : coverOut u (J.run T) = realPt y)
    (hR : RealTurn C₁ K b s g (J.map (coverOut u)) (φ T) y m σ) (hi : T ∉ interior (Rs u J)) (he : T ∉ endT u J) :
    ∃ i j : ℚ, (i : ℝ) < T ∧ T < (j : ℝ) ∧ HasStr C (dual K) (centeredOut (dual K) g) u J i j := by
  obtain ⟨r, S, A, t₁, hM, hN, hS, -, -⟩ := hR
  have ht₁ := hS.time
  have ht₁I := Ioo_subset_Icc_self ht₁
  obtain ⟨x₀, y₀, p, q, χ, h, hTx, hχ⟩ := spot_clock hu B hφ hφm hT hS.simple ht₁ hM hN
  have hTI := Ioo_subset_Icc_self hTx
  have hpt : p < t₁ ∧ t₁ < q := by rw [← hχ]; exact h.mapsO hTx
  -- from the walk to the bank
  have back : ∀ {R : Set Sph} {a₂ : ℝ}, a₂ < t₁ → (∀ v ∈ Ioo a₂ t₁, A.run v ∈ R) → ∃ i < T, Ioo i T ⊆ {t | coverOut u (J.run t) ∈ R} := fun {R a₂} ha₂ hv => by
    obtain ⟨i, hi, e⟩ := h.surj (r := max a₂ p) ⟨le_max_right _ _, ((max_lt ha₂ hpt.1).trans hpt.2).le⟩
    have hiT : i < T := (h.lt_iff hi hTI).1 (by rw [e, hχ]; exact max_lt ha₂ hpt.1)
    refine ⟨i, hiT, fun t ht => ?_⟩
    have htI : t ∈ Icc x₀ y₀ := ⟨hi.1.trans ht.1.le, ht.2.le.trans hTI.2⟩
    show coverOut u (J.run t) ∈ R
    rw [← h.run t htI]
    refine hv _ ⟨(le_max_left a₂ p).trans_lt ?_, ?_⟩
    · rw [← e]; exact h.mono hi htI ht.1
    · rw [← hχ]; exact h.mono htI hTI ht.2
  have fwd : ∀ {R : Set Sph} {a₂ : ℝ}, t₁ < a₂ → (∀ v ∈ Ioo t₁ a₂, A.run v ∈ R) → ∃ i, T < i ∧ Ioo T i ⊆ {t | coverOut u (J.run t) ∈ R} := fun {R a₂} ha₂ hv => by
    obtain ⟨i, hi, e⟩ := h.surj (r := min a₂ q) ⟨(hpt.1.trans (lt_min ha₂ hpt.2)).le, min_le_right _ _⟩
    have hiT : T < i := (h.lt_iff hTI hi).1 (by rw [e, hχ]; exact lt_min ha₂ hpt.2)
    refine ⟨i, hiT, fun t ht => ?_⟩
    have htI : t ∈ Icc x₀ y₀ := ⟨hTI.1.trans ht.1.le, ht.2.le.trans hi.2⟩
    show coverOut u (J.run t) ∈ R
    rw [← h.run t htI]
    refine hv _ ⟨?_, lt_of_lt_of_le ?_ (min_le_left a₂ q)⟩
    · rw [← hχ]; exact h.mono hTI htI ht.1
    · rw [← e]; exact h.mono htI hi ht.2
  have hTU : T ∉ interior (Us u J) := fun h1 => by
    have h2 : coverOut u (J.run T) ∈ half := interior_subset (s := Us u J) h1
    rw [hy] at h2; exact N7_3Fin.realPt_not_half y h2
  by_cases hacc : N59_1Fin.AccAt A t₁
  swap
  · exfalso
    rcases hS.arr with h1 | h1 | h1
    · obtain ⟨a₂, ha₂, h1⟩ := h1
      rw [N59_1Fin.arc_open hS.simple ha₂.1 ha₂.2 ht₁.2.le] at h1
      exact he (Or.inl ⟨hTU, back ha₂.2 fun v hv => h1 ⟨v, hv, rfl⟩⟩)
    · obtain ⟨a₂, ha₂, h1⟩ := h1
      exact he (Or.inr (Or.inl ⟨hi, back ha₂.2 fun v hv => by obtain ⟨x, hx, -⟩ := h1 v hv; exact ⟨x, hx.symm⟩⟩))
    · exact hacc h1
  rcases hS.go with ⟨-, y', hy', h1⟩ | ⟨-, q₂, hq₂, -, h1⟩
  · exfalso
    obtain ⟨q₂, hq₂, e⟩ := h1 y' hy' (by rw [sub_self, mul_zero])
    refine he (Or.inr (Or.inr ⟨hi, fwd hq₂.1 fun v hv => ?_⟩))
    have h2 : A.run v ∈ (A.part t₁ q₂).trace := by
      rw [N47_3Fin.trace_part A ht₁.1.le hq₂.1.le hq₂.2]; exact ⟨v, Ioo_subset_Icc_self hv, rfl⟩
    rw [e] at h2
    exact line_real h2
  · obtain ⟨-, a₂, ha₂, h1⟩ := h1 hacc
    obtain ⟨v₀, hv₀, hl, x, hx⟩ := hacc (max a₂ (max p 0)) (max_lt ha₂ (max_lt hpt.1 ht₁.1))
    have k1 : a₂ < v₀ := (le_max_left _ _).trans_lt hv₀.1
    have k2 : max p 0 < v₀ := (le_max_right _ _).trans_lt hv₀.1
    exact strand_of hC₁ B.img_cont h hTx hS.simple ((le_max_right p 0).trans k2.le) ((le_max_left p 0).trans k2.le) hq₂.2 (by rw [hχ]; exact ⟨hv₀.2, hq₂.1⟩)
      (by rw [hy]; exact hS.off) (h1 v₀ ⟨k1, hv₀.2⟩ hl x hx)

end IGBlueprint.Lib.N66_1Fin
