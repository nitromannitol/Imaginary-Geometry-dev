import IGBlueprint.Lib.N43_3FinSym

/-!
# Node 43.3: the input of the second stage

`Launch`: the input `launch flip a s` of the second stage and the symmetry `restore flip a s` which carries its path back: the
breaks and the cumulatives correspond, with the complement to `crit K` when the ends have been exchanged. `launch_exchange`: the
launch of the exchanged input is the same input, and `restore` differs by `exchange`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

variable {a : ArmInput} {s : Side}

/-- The ends are exchanged before the second stage. -/
def Lg (a : ArmInput) (s : Side) : Prop := (asLeft flip a s).large

/-- All images of the points of `E` under the four symmetries. -/
def sat (E : Finset ℝ) : Finset ℝ :=
  E ∪ E.image (fun x => -x) ∪ (E.image fun x => x⁻¹) ∪ E.image fun x => -x⁻¹

theorem mem_sat (E : Finset ℝ) {y : ℝ} : y ∈ sat E ↔ ((y ∈ E ∨ -y ∈ E) ∨ y⁻¹ ∈ E) ∨ -y⁻¹ ∈ E := by
  unfold sat
  simp only [Finset.mem_union, Finset.mem_image]
  refine or_congr (or_congr (or_congr Iff.rfl ?_) ?_) ?_
  · exact ⟨fun ⟨x, h, e⟩ => by rw [← e, neg_neg]; exact h, fun h => ⟨_, h, neg_neg y⟩⟩
  · exact ⟨fun ⟨x, h, e⟩ => by rw [← e, inv_inv]; exact h, fun h => ⟨_, h, inv_inv y⟩⟩
  · exact ⟨fun ⟨x, h, e⟩ => by rw [← e, inv_neg, neg_neg, inv_inv]; exact h,
      fun h => ⟨_, h, by rw [inv_neg, neg_neg, inv_inv]⟩⟩

/-- The rays of `a` in the mirrored and in the exchanged field are the mirrored and the exchanged rays. -/
structure Rays (a : ArmInput) : Prop where
  mir : (mirrored flip a).first = (a.initial .right).map mirror
  mirX : (mirrored flip a.reversed).first = (a.reversed.initial .right).map mirror
  exch : ∀ s : Side, a.reversed.initial s.opp = (a.initial s).map exchange

/-- How the input `b` of the second stage and its path come from `a`. -/
structure Launch (a : ArmInput) (s : Side) (b : ArmInput) (ρ : SphereMap) (r : ℝ → ℝ) (τ : Side → Side) : Prop where
  sym : Symm ρ r τ
  left : τ .left = s
  right : τ .right = s.opp
  K : b.K = a.K
  first : b.first.map ρ = a.initial s
  breaks : ∀ y ≠ 0, y ∈ b.w.breaks ↔ r y ∈ a.w.breaks
  cum : ∀ t : Side, ∀ y ∈ t.ray, y ∉ b.w.breaks →
    b.w.cum t |y| = if Lg a s then crit a.K - a.w.cum (τ t) |r y| else a.w.cum (τ t) |r y|
  sat : ∀ E : Finset ℝ, ∀ y, r y ∈ E → y ∈ sat E

theorem breaks_swap' (w : Word) (y : ℝ) : y ∈ w.swap.breaks ↔ -y ∈ w.breaks := by
  have := breaks_swap w (-y)
  rwa [neg_neg] at this

theorem breaks_compl' (K : ℝ) (w : Word) {y : ℝ} (h : y ≠ 0) : y ∈ (w.complement K).breaks ↔ -y⁻¹ ∈ w.breaks := by
  have := breaks_compl K w (x := -y⁻¹) (neg_ne_zero.2 (inv_ne_zero h))
  rwa [inv_neg, neg_neg, inv_inv] at this

theorem opp_opp (t : Side) : t.opp.opp = t := by cases t <;> rfl

theorem cum_compl_at' {K : ℝ} {w : Word} {t : Side} {y : ℝ} (hw : w.ordered) (h : y ∈ t.ray)
    (hb : y ∉ (w.complement K).breaks) : (w.complement K).cum t |y| = crit K - w.cum t.opp |-y⁻¹| := by
  have h0 := ne_of_ray h
  have h1 := cum_compl_at (K := K) hw (inv_ray h) fun h' => hb ((breaks_compl' K w h0).2 h')
  rwa [opp_opp, inv_neg, neg_neg, inv_inv] at h1

theorem restore_pos (h : Lg a s) : restore flip a s = ArmInput.flipMap s ∘ antiExchange :=
  congrArg (fun f : SphereMap => ArmInput.flipMap s ∘ f) (if_pos h)

theorem restore_neg (h : ¬ Lg a s) : restore flip a s = ArmInput.flipMap s ∘ id :=
  congrArg (fun f : SphereMap => ArmInput.flipMap s ∘ f) (if_neg h)

theorem map_id (c : Curve) : c.map id = c := by
  rw [N1_1.map_eq_cmap sym_id.iso]
  conv_rhs => rw [← N1_2.ofRaw_rep (N4_3Rep.hasRep c)]
  conv_lhs => rw [← N1_2.ofRaw_rep (N4_3Rep.hasRep c)]
  rfl

/-- **The launch of the second stage.** -/
theorem exists_launch (hw : a.w.ordered) (hR : Rays a) (s : Side) :
    ∃ r τ, Launch a s (launch flip a s) (restore flip a s) r τ := by
  have hi : ∀ y : ℝ, (-y)⁻¹ = -y⁻¹ := fun y => inv_neg
  by_cases hL : Lg a s
  · have h1 : launch flip a s = mirrored flip (asLeft flip a s).reversed := if_pos hL
    have h2 : restore flip a s = ArmInput.flipMap s ∘ antiExchange := restore_pos hL
    cases s
    · refine ⟨fun y => y⁻¹, id, ?_⟩
      rw [h1, h2]
      refine ⟨sym_anti, rfl, rfl, rfl, ?_, fun y hy => ?_, fun t y hy hb => ?_, fun E y hy => (mem_sat E).2 (.inl (.inr hy))⟩
      · show ((mirrored flip a.reversed).first).map antiExchange = a.first
        rw [hR.mirX, show a.reversed.initial .right = _ from hR.exch .left,
          map_comp N6_3.iso_exchange N1_1.iso_mirror]
        exact sym_anti.map_map _
      · show y ∈ (a.w.complement a.K).swap.breaks ↔ _
        rw [breaks_swap', breaks_compl' _ _ (neg_ne_zero.2 hy), hi, neg_neg]
      · have hb' : -y ∉ (a.w.complement a.K).breaks := fun h => hb ((breaks_swap' _ _).2 h)
        rw [if_pos hL]
        show (a.w.complement a.K).swap.cum t |y| = crit a.K - a.w.cum t |y⁻¹|
        rw [cum_swap, ← abs_neg, cum_compl_at' hw (opp_ray hy) hb', opp_opp, hi, neg_neg]
    · refine ⟨fun y => -y⁻¹, Side.opp, ?_⟩
      have h3 : launch flip a .right = a.reversed := by
        rw [h1]
        show mirrored flip (mirrored flip a).reversed = _
        rw [← mirrored_reversed, mirrored_mirrored]
      rw [h3, h2, show ArmInput.flipMap .right ∘ antiExchange = exchange from funext mirror_anti]
      refine ⟨sym_exchange, rfl, rfl, rfl, ?_, fun y hy => ?_, fun t y hy hb => ?_, fun E y hy => (mem_sat E).2 (.inr hy)⟩
      · show (a.reversed.initial .left).map exchange = _
        rw [show a.reversed.initial .left = _ from hR.exch .right]
        exact sym_exchange.map_map _
      · exact breaks_compl' _ _ hy
      · rw [if_pos hL]
        exact cum_compl_at' hw hy hb
  · have h1 : launch flip a s = asLeft flip a s := if_neg hL
    have h2 : restore flip a s = ArmInput.flipMap s ∘ id := restore_neg hL
    cases s
    · refine ⟨fun y => y, id, ?_⟩
      rw [h1, h2]
      refine ⟨sym_id, rfl, rfl, rfl, map_id a.first, fun y _ => Iff.rfl, fun t y _ _ => ?_,
        fun E y hy => (mem_sat E).2 (.inl (.inl (.inl hy)))⟩
      · rw [if_neg hL]; rfl
    · refine ⟨fun y => -y, Side.opp, ?_⟩
      rw [h1, h2]
      refine ⟨sym_mirror, rfl, rfl, rfl, ?_, fun y _ => breaks_swap' _ _, fun t y _ _ => ?_,
        fun E y hy => (mem_sat E).2 (.inl (.inl (.inr hy)))⟩
      · show ((mirrored flip a).first).map mirror = _
        rw [hR.mir]
        exact sym_mirror.map_map _
      · rw [if_neg hL]
        show a.w.swap.cum t |y| = a.w.cum t.opp |-y|
        rw [cum_swap, abs_neg]

/-- **The launch of the exchanged input** is the launch of the input. -/
theorem launch_exchange (h : Lg a.reversed s.opp ↔ ¬ Lg a s) :
    Same (launch flip a.reversed s.opp) (launch flip a s) ∧ restore flip a.reversed s.opp = exchange ∘ restore flip a s := by
  have hm := same_reversed a
  by_cases hL : Lg a s
  · have hL' := h.not_left.2 hL
    have h1 : launch flip a s = mirrored flip (asLeft flip a s).reversed := if_pos hL
    have h2 : launch flip a.reversed s.opp = asLeft flip a.reversed s.opp := if_neg hL'
    have h3 : restore flip a s = ArmInput.flipMap s ∘ antiExchange := restore_pos hL
    have h4 : restore flip a.reversed s.opp = ArmInput.flipMap s.opp ∘ id := restore_neg hL'
    have hs : ∀ b : ArmInput, Same b b := fun b => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    rw [h1, h2, h3, h4]
    cases s
    · refine ⟨hs _, funext fun p => ?_⟩
      show mirror p = exchange (mirror (exchange p))
      rw [← N6_5Fin.mirror_exchange, N3_2.exchange_exchange]
    · refine ⟨?_, funext fun p => ?_⟩
      · show Same a.reversed (mirrored flip (mirrored flip a).reversed)
        rw [← mirrored_reversed, mirrored_mirrored]
        exact hs _
      · show p = exchange (mirror (antiExchange p))
        rw [mirror_anti, N3_2.exchange_exchange]
  · have hL' := h.2 hL
    have h1 : launch flip a s = asLeft flip a s := if_neg hL
    have h2 : launch flip a.reversed s.opp = mirrored flip (asLeft flip a.reversed s.opp).reversed := if_pos hL'
    have h3 : restore flip a s = ArmInput.flipMap s ∘ id := restore_neg hL
    have h4 : restore flip a.reversed s.opp = ArmInput.flipMap s.opp ∘ antiExchange := restore_pos hL'
    rw [h1, h2, h3, h4]
    cases s
    · refine ⟨?_, funext fun p => mirror_anti p⟩
      show Same (mirrored flip (mirrored flip a.reversed).reversed) a
      rw [← mirrored_reversed, mirrored_mirrored]
      exact hm
    · refine ⟨?_, funext fun p => (N6_5Fin.mirror_exchange p).symm⟩
      show Same (mirrored flip a.reversed.reversed) (mirrored flip a)
      rw [mirrored_reversed, mirrored_reversed]
      exact same_reversed (mirrored flip a)

end IGBlueprint.Lib.N43_3Fin
