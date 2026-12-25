import MoT.S28K1D

/-!
# Piece 28.K1, proof, part 4: the lifted chart of a piece runs on the two walls

`Clk`: the clock of a projected wall. `piece_std`: the lifted chart of a piece between the walls runs with its left ray on the upper and with
its right ray on the lower wall, on the sheet of the lens. `no_swap`: with the walls exchanged there is no piece in a lens, unless the walls
have the same projection.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below deck_zero_comp pk lineArc lineArc_mid Icc_cases)
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls mem_clH ofReal_clH half_mem exists_walls)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (proper_deck)

variable {a c : Passage} {F : SphereMap} {L : ℂ → ℂ} {l : Lens} {τ σ : ℝ → ℝ} {V : Region} {e i e' i' : ℝ → ℝ}

/-- The projected line. -/
abbrev pj (a : Passage) : Curve := a.packedLine.map expPacked

/-- `e` is the clock of the projected line, on the compactified time of the line, and `i` its inverse. -/
structure Clk (a : Passage) (e i : ℝ → ℝ) : Prop where
  ce : ContinuousOn e (Icc 0 1)
  ci : ContinuousOn i (Icc 0 1)
  me : StrictMonoOn e (Icc 0 1)
  mi : StrictMonoOn i (Icc 0 1)
  e0 : e 0 = 0
  e1 : e 1 = 1
  i0 : i 0 = 0
  i1 : i 1 = 1
  te : MapsTo e (Icc 0 1) (Icc 0 1)
  ti : MapsTo i (Icc 0 1) (Icc 0 1)
  ie : ∀ t ∈ Icc (0:ℝ) 1, i (e t) = t
  ei : ∀ t ∈ Icc (0:ℝ) 1, e (i t) = t
  run : ∀ t ∈ Icc (0:ℝ) 1, (pj a).run (e t) = expPacked (pt (lineArc a.pos t))

theorem exists_clk (ha : ProperLine a.pos) : ∃ e i, Clk a e i := by
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := N77_2Fin.line_clock ha
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have ev : ∀ (K : unitInterval ≃ₜ unitInterval) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1),
      IccExtend h0 (fun x => (K x : ℝ)) t = K ⟨t, ht⟩ := fun K t ht => IccExtend_of_mem _ _ ht
  have h3' : E.symm 0 = 0 := (Homeomorph.symm_apply_eq _).2 h3.symm
  have h4' : E.symm 1 = 1 := (Homeomorph.symm_apply_eq _).2 h4.symm
  refine ⟨IccExtend h0 fun x => (E x : ℝ), IccExtend h0 fun x => (E.symm x : ℝ),
    ((continuous_subtype_val.comp E.continuous).Icc_extend').continuousOn,
    ((continuous_subtype_val.comp E.symm.continuous).Icc_extend').continuousOn, fun s hs t ht hst => ?_, fun s hs t ht hst => ?_,
    ?_, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [ev E s hs, ev E t ht]; exact h1 (show (⟨s, hs⟩ : unitInterval) < ⟨t, ht⟩ from hst)
  · rw [ev E.symm s hs, ev E.symm t ht]; exact h2 (show (⟨s, hs⟩ : unitInterval) < ⟨t, ht⟩ from hst)
  · rw [ev E 0 ⟨le_rfl, h0⟩]; exact congrArg Subtype.val h3
  · rw [ev E 1 ⟨h0, le_rfl⟩]; exact congrArg Subtype.val h4
  · rw [ev E.symm 0 ⟨le_rfl, h0⟩]; exact congrArg Subtype.val h3'
  · rw [ev E.symm 1 ⟨h0, le_rfl⟩]; exact congrArg Subtype.val h4'
  · rw [ev E t ht]; exact (E _).2
  · rw [ev E.symm t ht]; exact (E.symm _).2
  · rw [ev E t ht, ev E.symm _ (E _).2]; exact congrArg Subtype.val (E.symm_apply_apply _)
  · rw [ev E.symm t ht, ev E _ (E.symm _).2]; exact congrArg Subtype.val (E.apply_symm_apply _)
  · rw [ev E t ht]; exact h5 ⟨t, ht⟩

namespace Clk

variable (h : Clk a e i)
include h

theorem te' {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : e t ∈ Ioo (0:ℝ) 1 :=
  ⟨by have := h.me ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht) ht.1; rwa [h.e0] at this,
    by have := h.me (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ ht.2; rwa [h.e1] at this⟩

theorem ti' {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : i t ∈ Ioo (0:ℝ) 1 :=
  ⟨by have := h.mi ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht) ht.1; rwa [h.i0] at this,
    by have := h.mi (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ ht.2; rwa [h.i1] at this⟩

theorem run_mid {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : (pj a).run (e t) = proj (a.pos (N29_5Fin.lt t)) := by
  rw [h.run t (Ioo_subset_Icc_self ht)]; exact N37_4Fin.exp_arc ht

theorem run_inv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : (pj a).run t = proj (a.pos (N29_5Fin.lt (i t))) := by
  rw [← h.run_mid (h.ti' ht), h.ei t (Ioo_subset_Icc_self ht)]

theorem run_zero : (pj a).run 0 = pt 0 := by
  rw [← h.e0, h.run 0 ⟨le_rfl, zero_le_one⟩, N29_5Fin.lineArc_zero]; simp [expPacked]

theorem run_one : (pj a).run 1 = pole := by
  rw [← h.e1, h.run 1 ⟨zero_le_one, le_rfl⟩, N29_5Fin.lineArc_one]
  have : pt (1 : ℂ) ≠ pt (-1) := fun h => by have := OnePoint.coe_injective h; norm_num at this
  simp [expPacked, this]

/-- The trace of the projected line. -/
theorem trace_eq : (pj a).trace = insert (pt 0) (insert pole (proj '' range a.pos)) := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases Icc_cases ht with rfl | rfl | h'
    · exact .inl h.run_zero
    · exact .inr (.inl h.run_one)
    · exact .inr (.inr ⟨_, ⟨_, rfl⟩, (h.run_inv h').symm⟩)
  · rintro (rfl | rfl | ⟨_, ⟨s, rfl⟩, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h.run_zero⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h.run_one⟩
    · obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt s
      exact ⟨e u, h.te (Ioo_subset_Icc_self hu), h.run_mid hu⟩

/-- The time on the line of a wall which runs along a chart. -/
theorem runs {s : Side} {α β : ℝ} {u : ℝ → ℝ} (R : RunsAlong F s (pj a) α β u) :
    ContinuousOn (fun x => N29_5Fin.lt (i (u x))) (Ioi 0) ∧ StrictMonoOn (fun x => N29_5Fin.lt (i (u x))) (Ioi 0) ∧
      (∀ x > 0, u x ∈ Ioo (0:ℝ) 1) ∧ ∀ x > 0, F (realPt (s.sign * x)) = proj (a.pos (N29_5Fin.lt (i (u x)))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := R
  have hu : ∀ x > 0, u x ∈ Ioo (0:ℝ) 1 := fun x hx => by
    have : u x ∈ Ioo α β := h6 ▸ mem_image_of_mem u hx
    exact ⟨h1.trans_lt this.1, this.2.trans_le h3⟩
  refine ⟨N29_5Fin.continuousOn_lt.comp (h.ci.comp h4 fun x hx => Ioo_subset_Icc_self (hu x hx)) fun x hx => h.ti' (hu x hx),
    fun x hx y hy hxy => N29_5Fin.lt_strictMono (h.ti' (hu x hx)) (h.ti' (hu y hy))
      (h.mi (Ioo_subset_Icc_self (hu x hx)) (Ioo_subset_Icc_self (hu y hy)) (h5 hx hy hxy)), hu, fun x hx => ?_⟩
  rw [h7 x hx, h.run_inv (hu x hx)]

end Clk

theorem isOpen_dom (hi : l.incident a c) (hS : Str a c) : IsOpen (points l.dom) := by
  obtain ⟨-, ⟨z, hz, h⟩, -⟩ := hi
  rw [h]; exact (N29_5Fin.isOpen_Gap hS.la hS.lc).connectedComponentIn

/-- The lift of a chart whose rays run on the projected walls, in some order. -/
theorem lift_runs (H : Sec a c) (hi : l.incident a c) (hF : Extended F half V) (hV : V ⊆ proj '' points l.dom) {f g : ℝ → ℂ}
    (hf : f = a.pos ∨ f = c.pos) (hg : g = a.pos ∨ g = c.pos) {w w' : ℝ → ℝ} (hwc : ContinuousOn w (Ioi 0))
    (hwc' : ContinuousOn w' (Ioi 0)) (h : ∀ x > 0, F (realPt (-1 * x)) = proj (f (w x))) (h' : ∀ x > 0, F (realPt (1 * x)) = proj (g (w' x))) :
    ∃ L, LiftC F (points l.dom) L ∧ (∀ x : ℝ, x ≠ 0 → L x ∉ points l.dom) ∧
      (∃ n : ℤ, ∀ x > 0, L ((-1 * x : ℝ) : ℂ) = deck n (f (w x))) ∧ ∃ n : ℤ, ∀ x > 0, L ((1 * x : ℝ) : ℂ) = deck n (g (w' x)) := by
  have la := H.str.la
  have lc := H.str.lc
  have hsub := inc_sub hi
  have hr : ∀ x : ℝ, x ≠ 0 → ∃ z, (z ∈ range a.pos ∨ z ∈ range c.pos) ∧ F (realPt x) = proj z := fun x hx => by
    rcases lt_or_gt_of_ne hx with h0 | h0
    · have := h (-x) (by linarith)
      rw [show -1 * -x = x by ring] at this
      exact ⟨_, hf.imp (fun e => ⟨_, by rw [e]⟩) (fun e => ⟨_, by rw [e]⟩), this⟩
    · have := h' x h0
      rw [one_mul] at this
      exact ⟨_, hg.imp (fun e => ⟨_, by rw [e]⟩) (fun e => ⟨_, by rw [e]⟩), this⟩
  obtain ⟨L, hL⟩ := lift_chart hF hV (isOpen_dom hi H.str) ((N40_4Fin.gap_injOn la H.str.h1 H.str.h2).mono hsub)
    fun x hx => by obtain ⟨z, -, e⟩ := hr x hx; exact ⟨z, e.symm⟩
  have cf : Continuous f := by rcases hf with rfl | rfl; exacts [la.cont, lc.cont]
  have cg : Continuous g := by rcases hg with rfl | rfl; exacts [la.cont, lc.cont]
  refine ⟨L, hL, fun x hx hm => ?_, ray_sheet hL cf hwc (by norm_num) h, ray_sheet hL cg hwc' (by norm_num) h'⟩
  obtain ⟨z, hz, e⟩ := hr x hx
  have e1 : proj (L x) = proj z := by
    rw [← e]; exact (hL.eq x ⟨ofReal_clH _, by simpa using hx⟩).symm
  have h1 := H.proj_off (hsub hm)
  rw [e1] at h1
  rcases hz with hz | hz
  · exact h1.1 ⟨z, hz, rfl⟩
  · exact h1.2 ⟨z, hz, rfl⟩

/-- Times at which a wall runs give an arc on the wall. -/
theorem shr_ray {f g : ℝ → ℂ} {w : ℝ → ℝ} (hwc : ContinuousOn w (Ioi 0)) (hwm : StrictMonoOn w (Ioi 0))
    (h : ∀ x > 0, f (w x) ∈ range g) : Shr f g :=
  arc_of_clock (u := 1) (v := 2) (by norm_num) (hwc.mono fun x hx => (zero_lt_one.trans hx.1 : (0:ℝ) < x))
    (hwm.injOn.mono fun x hx => (zero_lt_one.trans hx.1 : (0:ℝ) < x)) fun x hx => h x (zero_lt_one.trans hx.1)

/-- **The lifted chart of a part of a lens between the two walls** runs on the sheet of the lens. -/
theorem piece_std (H : Sec a c) (hi : l.incident a c) (hF : Extended F half V) (hV : V ⊆ proj '' points l.dom) {w w' : ℝ → ℝ}
    (hwc : ContinuousOn w (Ioi 0)) (hwm : StrictMonoOn w (Ioi 0)) (hwc' : ContinuousOn w' (Ioi 0)) (hwm' : StrictMonoOn w' (Ioi 0))
    (h : ∀ x > 0, F (realPt (-1 * x)) = proj (c.pos (w x))) (h' : ∀ x > 0, F (realPt (1 * x)) = proj (a.pos (w' x))) :
    ∃ L, LiftC F (points l.dom) L ∧ (∀ x : ℝ, x ≠ 0 → L x ∉ points l.dom) ∧
      (∀ x > 0, L ((-1 * x : ℝ) : ℂ) = c.pos (w x)) ∧ ∀ x > 0, L ((1 * x : ℝ) : ℂ) = a.pos (w' x) := by
  have la := H.str.la
  have lc := H.str.lc
  obtain ⟨L, hL, hr, ⟨n, hn⟩, m, hm⟩ := lift_runs H hi hF hV (.inr rfl) (.inl rfl) hwc hwc' h h'
  obtain ⟨hl, τ, σ, W⟩ := exists_walls la lc hi.1 hi.2.2
  have h1 := left_ray H.str hi hl W hL hr hwc hwm (f := deck n ∘ c.pos) hn fun h => by
    have := h.symm.deck 0
    rw [deck_zero_comp, deck_zero_comp] at this
    exact H.opp_ac n this
  have h2 := right_ray H.str hi hl W hL hr hwc' hwm' (f := deck m ∘ a.pos) hm fun h => H.opp_ca m h.symm
  have hn0 : n = 0 := by
    by_contra h0
    have : Shr (deck n ∘ c.pos) c.pos := shr_ray hwc hwm fun x hx => by rw [comp_apply, ← hn x hx]; exact h1 x hx
    exact H.nc n h0 (this.swap (proper_deck lc n) lc)
  have hm0 : m = 0 := by
    by_contra h0
    have : Shr (deck m ∘ a.pos) a.pos := shr_ray hwc' hwm' fun x hx => by rw [comp_apply, ← hm x hx]; exact h2 x hx
    exact H.na m h0 (this.swap (proper_deck la m) la)
  subst hn0 hm0
  exact ⟨L, hL, hr, fun x hx => by rw [hn x hx]; simp [IGBlueprint.deck], fun x hx => by rw [hm x hx]; simp [IGBlueprint.deck]⟩

/-- **With exchanged walls there is no piece in a lens**, if no arc of the upper wall lies on the next sheet of the lower wall. -/
theorem no_swap (H : Sec a c) (H' : Str c (a.translate 1)) (hi : l.incident a c) (hF : Extended F half V) (hV : V ⊆ proj '' points l.dom)
    {w w' : ℝ → ℝ} (hwc : ContinuousOn w (Ioi 0)) (hwm : StrictMonoOn w (Ioi 0)) (hwc' : ContinuousOn w' (Ioi 0))
    (h : ∀ x > 0, F (realPt (-1 * x)) = proj (a.pos (w x))) (h' : ∀ x > 0, F (realPt (1 * x)) = proj (c.pos (w' x))) : False := by
  have la := H.str.la
  have lc := H.str.lc
  obtain ⟨L, hL, hr, ⟨n, hn⟩, -⟩ := lift_runs H hi hF hV (.inl rfl) (.inr rfl) hwc hwc' h h'
  obtain ⟨hl, τ, σ, W⟩ := exists_walls la lc hi.1 hi.2.2
  have h1 := left_ray H.str hi hl W hL hr hwc hwm (f := deck n ∘ a.pos) hn fun h => H.opp_aa n h.symm
  have h2 : Shr (deck n ∘ a.pos) c.pos := shr_ray hwc hwm fun x hx => by rw [comp_apply, ← hn x hx]; exact h1 x hx
  obtain ⟨rfl, -⟩ := H.ca (h2.swap (proper_deck la n) lc)
  obtain ⟨u, v, huv, h3⟩ := h2
  exact H'.nc u v huv h3

end MoT.S28K1
