import IGBlueprint.Lib.N72_4FinRtd
import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N5_2P

/-!
# Node 72.7, `WallCopy`: the two walls of the band at a collision

`Cy.copy`: if the upper wall is the next sheet of the lower wall, then in the band after the collision the upper wall, up to its point over the foot, is the lower wall moved by one
turn. Same data as in `Cy.line` (72.3), which says what the upper wall does after that point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig)
open Real (sigmoid)

/-- The left wall, up to a time, is the right wall one turn up. -/
def Cpd (Z : BankPair) : Prop := ∃ t ∈ Ioo (0 : ℝ) 1, (Z .left).part 0 t = (Z .right).map (translate 1)

theorem tr_pt (z : ℂ) : translate 1 (pt z) = pt (z + 1) := rfl
theorem tr_pole : translate 1 pole = pole := rfl
theorem tr_inj : Injective (translate 1) := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd (h : (pole : Sph) = pt (w + 1)).symm (OnePoint.coe_ne_infty _)
  | coe z =>
    induction y using OnePoint.rec with
    | infty => exact absurd (h : pt (z + 1) = pole) (OnePoint.coe_ne_infty _)
    | coe w =>
      have h1 : z + 1 = w + 1 := OnePoint.coe_injective (h : pt (z + 1) = pt (w + 1))
      exact congrArg _ (add_right_cancel h1)

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

/-- **The upper wall is a copy of the lower wall.** -/
theorem Cy.copy (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q) (hl : range b.pos = range (deck 1 ∘ a.pos)) : Cpd (Zb a b E x₀ y₁ q) := by
  obtain ⟨xs, h1, h2, h3⟩ := h.exists_star hl
  obtain ⟨ψ, W⟩ := exists_wc h.line_g (sig_mem x₀)
  obtain ⟨φ, V⟩ := exists_wc h.line_f (sig_mem y₁)
  have mx : ∀ {x}, x ≤ x₀ → sigmoid x ∈ Icc 0 (sigmoid x₀) := fun {x} hx => ⟨(sig_mem _).1.le, sig_le.2 hx⟩
  have m0 : (0 : ℝ) ∈ Icc 0 (sigmoid x₀) := ⟨le_rfl, (sig_mem _).1.le⟩
  have n0 : (0 : ℝ) ∈ Icc 0 (sigmoid y₁) := ⟨le_rfl, (sig_mem _).1.le⟩
  have n1 : sigmoid y₁ ∈ Icc 0 (sigmoid y₁) := ⟨(sig_mem _).1.le, le_rfl⟩
  have m1 : ψ (sigmoid xs) ∈ Ioo (0:ℝ) 1 := ⟨by rw [← W.zero]; exact W.mono m0 (mx h1.le) (sig_mem _).1,
    by rw [← W.one]; exact W.mono (mx h1.le) (mx le_rfl) (sig_iff.2 h1)⟩
  have hc := N5_2.continuous_translate 1
  obtain ⟨f1, f2, f3⟩ := N7_4Fin.map_facts' (c := wp (Fl a b E y₁ q) (sigmoid y₁)) hc.continuousOn
  refine ⟨ψ (sigmoid xs), m1, ?_⟩
  show (wp (Gl b E x₀) (sigmoid x₀)).part 0 (ψ (sigmoid xs)) = (wp (Fl a b E y₁ q) (sigmoid y₁)).map (translate 1)
  -- the ends
  have g0 : (wp (Gl b E x₀) (sigmoid x₀)).run 0 = pole := by
    have := W.run 0 m0; rwa [W.zero, wf_zero] at this
  have k0 : (wp (Fl a b E y₁ q) (sigmoid y₁)).run 0 = pole := by
    have := V.run 0 n0; rwa [V.zero, wf_zero] at this
  have k1 : (wp (Fl a b E y₁ q) (sigmoid y₁)).run 1 = pt (sc (ax q)) := by
    have := V.run _ n1; rwa [V.one, wf_sig, fl_y₁] at this
  have g1 : (wp (Gl b E x₀) (sigmoid x₀)).run (ψ (sigmoid xs)) = translate 1 (pt (sc (ax q))) := by
    rw [W.run _ (mx h1.le), wf_sig, h3, tr_pt, sc_ax, sc_ax]; congr 1; push_cast; ring
  refine N64_5Fin.same_of_sub (N62_4Cor.part_simple le_rfl m1.1 m1.2.le fun u hu v hv e1 => W.simple ⟨hu.1, hu.2.trans m1.2.le⟩ ⟨hv.1, hv.2.trans m1.2.le⟩ e1)
    (N7_4Fin.simple_map' V.simple hc.continuousOn tr_inj.injOn) ?_ ?_ ?_
  · rw [N60_4Fin.part_start, g0]
    exact (f1.trans (by rw [k0, tr_pole])).symm
  · rw [N60_4Fin.part_finish, g1]
    exact (f2.trans (by rw [k1])).symm
  · rw [N15_1.trace_part _ le_rfl m1.1.le m1.2.le, f3, V.trace]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t, ht, rfl⟩ := W.surj u ⟨hu.1, hu.2.trans m1.2.le⟩
    have ht' := (W.mono.le_iff_le ht (mx h1.le)).1 hu.2
    rw [W.run t ht]
    rcases ht.1.eq_or_lt with h4 | h4
    · rw [← h4, wf_zero]
      exact ⟨pole, ⟨0, n0, wf_zero _⟩, tr_pole⟩
    have h5 : t ∈ Ioo (0:ℝ) 1 := ⟨h4, ht.2.trans_lt (sig_mem _).2⟩
    obtain ⟨x, rfl⟩ : ∃ x, sigmoid x = t := ⟨N29_5Fin.lt t, N48_4Fin.sig_lt h5⟩
    rcases (sig_le.1 ht').eq_or_lt with h6 | h6
    · refine ⟨pt (sc (ax q)), ⟨_, n1, by rw [wf_sig, fl_y₁]⟩, ?_⟩
      rw [← g1, h6, W.run _ (mx h1.le)]
    · obtain ⟨y, hy⟩ : ∃ y, deck 1 (a.pos y) = b.pos x := by
        have : b.pos x ∈ range (deck 1 ∘ a.pos) := hl ▸ ⟨x, rfl⟩
        exact this
      have h7 : y < y₁ := h.ord1 hy.symm h2 h6
      refine ⟨pt (sc (Fl a b E y₁ q y)), ⟨sigmoid y, ⟨(sig_mem _).1.le, sig_le.2 h7.le⟩, wf_sig _ _⟩, ?_⟩
      rw [wf_sig, tr_pt, gl_lt (h6.trans h1), h.fw_next hl h7 (h6.trans h1) hy.symm, sc_deck, fl_lt h7, Int.cast_one]

end IGBlueprint.Lib.N72_3Fin.Cfg
