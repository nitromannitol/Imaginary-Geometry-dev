import IGBlueprint.Lib.N29_4ShiftRead
import IGBlueprint.Lib.N29_4PositiveCap

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- Under the nonzero-period alternative the integer read can be chosen
constant on the full dense set, since the two support ends agree at zero. -/
theorem ae_constant_shift_formula {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {S : Ω → Set ℝ≥0} {W : Ω → ℝ≥0 → ℝ} {n : Ω → ℝ≥0 → ℤ} {p : ℝ}
    {M : ChordMeans Ω} (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) (n x t*p) (M x t))
    (hp : AllowedShifts P F X w S W n p) (hp0 : 0 < p) (hc : GreenBrackets P F X M) :
    ∃ V : Ω → ℝ≥0 → ℝ, ∃ N : Ω → ℤ,
      (∀ᵐ x ∂P, (X x).capContinuous (V x) ∧ EqOn (V x) (W x) (S x)) ∧
      (∀ u t : ℝ≥0, ∀ B, MeasurableSet B →
        Known P (F t) {x | ∃ s ≤ t, (X x).lastAt u s ∧ V x s ∈ B}) ∧
      ∀ᵐ x ∂P, ∀ t ∈ S x, (X x).formula q w b t (V x t) (N x*p) (M x t) ∧
        (0 < (X x).cap t → n x t = N x) := by
  have hconst := ae_integer_shift_constant hX hq hw b hs hp hc
  rcases hp with ⟨he,_⟩ | ⟨_,_,V,hV,hK⟩
  · rw [he] at hp0
    exact False.elim ((lt_irrefl 0) hp0)
  · let N := fun x => if hx : ∃ t ∈ S x, 0 < (X x).cap t then n x (Classical.choose hx) else 0
    refine ⟨V,N,hV,hK,?_⟩
    filter_upwards [hX,hs,hV,hconst] with x hx hS hv hC t ht
    have hex : ∃ t ∈ S x, 0 < (X x).cap t := by
      obtain ⟨s,hs',hSs⟩ := hS.1.inter_open_nonempty (Ioi 0) isOpen_Ioi nonempty_Ioi
      exact ⟨s,hSs,cap_pos_of_time_pos hx hs'⟩
    have hN (s : ℝ≥0) (hs' : s ∈ S x) (hcap : 0 < (X x).cap s) : n x s = N x := by
      dsimp [N]
      rw [dif_pos hex]
      exact hC s hs' _ (Classical.choose_spec hex).1 hcap (Classical.choose_spec hex).2
    refine ⟨?_,hN t ht⟩
    by_cases hpos : 0 < (X x).cap t
    · rw [hv.2 ht,←hN t ht hpos]
      exact hS.2.2 t ht
    · have ht0 : t = 0 := by by_contra! hne; exact hpos (cap_pos_of_time_pos hx (pos_of_ne_zero hne))
      subst t
      rw [hv.2 ht]
      have h := hS.2.2 0 ht
      refine ⟨h.1,fun φ hφ => ?_⟩
      rw [h.2 φ hφ]
      apply integral_congr_ae
      filter_upwards [] with z
      unfold HalfPath.forceMean
      rw [((n29_3 (X x) hx).2.2.2.2.2.1 .left).1,((n29_3 (X x) hx).2.2.2.2.2.1 .right).1]
      ring

end IGBlueprint.Lib.N29_4
