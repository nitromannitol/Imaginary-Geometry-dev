import IGBlueprint.Lib.N79_1RulWtrRod
import IGBlueprint.Lib.N79_1RulNeaDet

/-!
# `InsideTwo` (part of `ValueStep`, node 79.1): the walk before the entrance, and the copies of the gap

`before_disk`: before its first visit of the entrance of a complete or last disk a walk is not in the disk. `gap_deck`: a whole turn moves no point of the gap
to a point of the closed gap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N79_1RulPstVal.Ins

open IGBlueprint IGBlueprint.Lib N29_1 N29_5Fin N79_1RulPas N79_1RulHld N79_1Rul N79_1RulMov N79_1RulWtr
open IGBlueprint.Lib.N79_1Cross (ext)

/-- A cell of the gap is not visited before its first contact. -/
theorem before_cell {F K P : ℝ → ℂ} {M ρ σ a b c d u : ℝ} (T : N79_1RulPas.Two F K M ρ σ) (C : Cell F K a b c d) (W : Way F K P u (lt a))
    {t : ℝ} (ht0 : 0 ≤ t) (htu : t < u) : P t ∉ pk ⁻¹' jordanIn (loop F K a b c d) := by
  intro hz
  have hcomp := C.comp_eq T.pF T.pK T.below hz
  have hsub : pk ⁻¹' jordanIn (loop F K a b c d) ⊆ Gap F K := by rw [← hcomp]; exact connectedComponentIn_subset _ _
  have hG : P t ∈ Gap F K := hsub hz
  have ht1 : t ≤ 1 := htu.le.trans W.u1
  have h0 : P 0 ∉ Gap F K := W.beg ▸ contact_off T
  have h0t : 0 < t := lt_of_le_of_ne ht0 fun h => h0 (by rw [h]; exact hG)
  obtain ⟨t₁, m1, n1, c1⟩ := back_touch T W.cont le_rfl h0t ht1 h0 hG
  rw [hcomp] at c1
  have hJ := C.jordan T.pF T.pK
  have h2 : closure (pk ⁻¹' jordanIn (loop F K a b c d)) ⊆ pk ⁻¹' (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
    have h3 : IsClosed (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
      rw [← InteractingSLE.WangWu.closure_jordanIn hJ]; exact isClosed_closure
    exact closure_minimal (fun w hw => Or.inl hw) (h3.preimage continuous_pk)
  obtain ⟨ha, -⟩ := T.cell_start C
  obtain ⟨hc, hac⟩ := T.cell_c C
  obtain ⟨w1, w2⟩ := wall_before T W hac m1.1 (m1.2.trans htu)
  rcases h2 c1 with h | h | h
  · exact n1 (hsub h)
  · obtain ⟨x, hx, -, hx'⟩ := arc_time ha C.s1I.2 h
    exact absurd (w1 x hx'.symm) (not_lt.2 hx)
  · obtain ⟨x, hx, -, hx'⟩ := arc_time hc C.t1I.2 h
    exact absurd (w2 x hx'.symm) (not_lt.2 hx)

variable {I : AnnularCut} {A L : Curve} {second : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ}

/-- **Before the entrance** a walk which ends far to the right is not in the disk. -/
theorem before_disk (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) (hL : Walk I A second L) (hfar : ρ < (value (L.run 1)).re)
    {D : Chamber} (hD : D ∈ complete I A second ∨ IsLast I A second D) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < D.first L) : L.run t ∉ D.U := by
  have key : ∀ {s : ℝ} {V : Set ℂ}, 0 ≤ s → dev f s₀ H s ∈ range (dev g s₀' H) → D.enter = pt (dev f s₀ H s) → D.U ⊆ pt '' V →
      (∃ a b c d, Cell (dev f s₀ H) (dev g s₀' H) a b c d ∧ lt a = s ∧
        V = pk ⁻¹' jordanIn (loop (dev f s₀ H) (dev g s₀' H) a b c d)) → L.run t ∉ D.U := by
    rintro s V h0 hK he hU ⟨a, b, c, d, C, rfl, rfl⟩ h
    have W := walk_way S hL hfar h0 hK
    have ht' : t < L.firstTime {pt (dev f s₀ H (lt a))} := by rw [← he]; exact ht
    obtain ⟨z, hz, e⟩ := hU h
    refine before_cell S.two C W ht0 ht' ?_
    show value (L.run t) ∈ _
    rw [← e]; exact hz
  rcases hD with hD | hD
  · obtain ⟨s, s', W, hR, d0, d1, -⟩ := S.complete_spec hD
    have R := S.two.room_facts hR
    obtain ⟨a, b, c, d, C, -, -, h1, -, h3⟩ := hR
    exact key R.pos R.fst d1 d0.subset ⟨a, b, c, d, C, h1, h3⟩
  · obtain ⟨d1, -, -⟩ := S.last_spec hD
    obtain ⟨V, ⟨a, c, C, -, h1, h2⟩, -, -, hU, -⟩ := last_region S hD
    exact key S.two.pos S.two.meet d1 (hU.subset.trans (image_mono inter_subset_left)) ⟨a, 1, c, 1, C, h1, h2⟩

/-! ### The copies of the gap -/

/-- The gap of the held line is the gap between a line and its next copy. -/
theorem gap_form {a M Y₀ : ℝ} (P : Arm A a M Y₀) (hb0 : Below (ext A) (deck 1 ∘ ext A)) :
    ∃ l : ℝ → ℂ, ProperLine l ∧ Below l (deck 1 ∘ l) ∧ I.gap A second = Gap l (deck 1 ∘ l) := by
  cases second
  · have hr := P.range_shift (-1)
    have hr1 : range (deck 1 ∘ ext (AnnularCut.liftShift A (-1))) = range (ext A) := by
      rw [range_comp, hr, ← range_comp]
      congr 1; funext t; simp only [Function.comp_apply, deck]; push_cast; ring
    refine ⟨ext (AnnularCut.liftShift A (-1)), (P.shift (-1)).proper, ?_, ?_⟩
    · have h3 := below_deck_succ P.proper hb0 (-1)
      rw [show (-1 + 1 : ℤ) = 0 by norm_num, N29_5Fin.deck_zero_comp] at h3
      unfold Below; rw [up_congr hr, down_congr hr, up_congr hr1, down_congr hr1]; exact h3
    · unfold Gap; rw [up_congr hr, down_congr hr1]; rfl
  · exact ⟨ext A, P.proper, hb0, rfl⟩

theorem deck_cont (j : ℤ) : Continuous (deck j) := by unfold deck; fun_prop

theorem deck_back (j : ℤ) (z : ℂ) : deck (-j) (deck j z) = z := by unfold deck; push_cast; ring

/-- **A whole turn moves no point of the gap to the closed gap.** -/
theorem gap_deck {a M Y₀ : ℝ} (P : Arm A a M Y₀) (hb0 : Below (ext A) (deck 1 ∘ ext A)) {z : ℂ} {j : ℤ} (hz : z ∈ I.gap A second)
    (hz' : deck j z ∈ closure (I.gap A second)) : deck j z = z := by
  obtain ⟨l, h1, h2, h3⟩ := gap_form (I := I) (second := second) P hb0
  rw [h3] at hz hz'
  have hN : IsOpen (deck (-j) ⁻¹' Gap l (deck 1 ∘ l)) :=
    (gap_open h1 (N29_2.properLine_deck h1 1)).preimage (deck_cont _)
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 hz' _ hN (by rw [mem_preimage, deck_back]; exact hz)
  have h4 : deck (-j) x = x := N79_1Rul.Nea.gap_inj h1 h2 hx' hx
  have h5 : (fullTurn * j : ℝ) = 0 := by
    have h6 := congrArg Complex.im h4
    simp [deck] at h6
    exact mul_eq_zero.2 (h6.imp id fun h => by exact_mod_cast h)
  have h7 : ((fullTurn * j : ℝ) : ℂ) = 0 := by rw [h5]; simp
  show z + _ = z
  push_cast at h7
  rw [h7]; simp

end IGBlueprint.Lib.N79_1RulPstVal.Ins
