import IGBlueprint.Lib.N62_1FinPol
import IGBlueprint.Lib.N35_2FinField

/-!
# Node 72.7, `AbkNulR`: the one-sided polar rule

One mark of weight `c > crit q` just right of the driver. `ae_esc_one`: a given point of the circle at an angle in `(0, β)` is not hit on short windows after the start. The
number `β > 0` depends only on the word. No condition on the left side is used, so the rule holds for all `q > 0`; for `q ≥ 8` the path fills the left side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Abu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N40_2Rep IGBlueprint.Lib.N62_1Fin IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N35_2Fin (Cls exists_cls one_legal)
open N15_3

variable {q c : ℝ}

/-- **A chord does not hit a given point on the right** if the readings on the right are above the critical weight. -/
theorem polar_right (hq : 0 < q) {w : Word} (hw : w.legal) (hc : ∀ r, 0 ≤ r → crit q < w.cum .right r) {x : ℝ} (h : 0 < x) :
    ∀ᵐ c ∂chordal q w, x ∉ c.realTrace := by
  have hf := N6_3.ae_finish_legal hq hw
  obtain ⟨n, hn, hlo, hhi⟩ := exists_split hw.1.2.2.1 x
  have ho := ordered_insR hw.1 hn h.le hlo (fun i hi => (hhi i hi).le)
  have he := chordal_insR hq hw.1 hn h.le hlo (fun i hi => (hhi i hi).le)
  let j : Fin (insR w n x).right.length := ⟨n, by rw [← len_insR hn]; omega⟩
  have hj : (insR w n x).xR j = x := xR_ins_self hn x
  have hv := novisit_right hq ho j (by rwa [hj]) (fun r hr _ => by rw [cum_insR w hn]; exact hw.2 _ r hr) (by rw [hj, cum_insR w hn]; exact hc _ h.le)
  rw [he, hj] at hv
  filter_upwards [hv, hf] with c hv hf using hv hf

/-- The readings of the opened word on the right. -/
theorem cum_one {o : Opening} (ho : o.a = .one 0 0 c) (g : Geo o) {r : ℝ} (hr : 0 ≤ r) : o.word.cum .right r = c := by
  obtain ⟨n, hn, he⟩ := cum_right_open g r
  rw [he]
  have hp := (pivot_spec o g.z_pos).1
  have h1 : ∀ (a : CircleWord) (ha : a = .one 0 0 c) (i : a.Idx), a.gap i = 0 := fun a ha i => by
    subst ha
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    show (0 : ℝ) + 2 * π * ((0 : ℤ) : ℝ) - 0 = 0
    simp
  have h2 : ∀ i, Rt o i ∧ o.location i ≤ r := fun i => by
    have h0 := h1 _ ho i
    have hR : Rt o i := by unfold Rt; rw [h0]; exact hp.1
    refine ⟨hR, le_trans (le_of_eq ?_) hr⟩
    rw [location_eq o g.z_pos g.marks, h0, re_eq o g.z_pos, sub_zero]; ring
  refine (Finset.sum_congr rfl fun i _ => ite_eq_left (by rw [← hn i]; exact h2 i)).trans ?_
  show o.a.total = c
  rw [ho]
  show ∑ i : Fin 1, c = c
  simp

/-- **The one-sided polar rule** at the start of the path. -/
theorem ae_esc_one (hq : 0 < q) (hc2 : -2 < c) (hc : crit q < c) : ∃ β > (0 : ℝ), β < 2 * π ∧ ∀ (μ x : ℝ), x ∈ Ioo 0 β →
    ∀ᵐ r ∂radial q μ (.one 0 0 c), (cis x, r) ∈ N40_2Rep.Esc := by
  have hl : (CircleWord.one 0 0 c).legal := by
    have := one_legal (w := 0) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ hc2
    rwa [add_zero] at this
  obtain ⟨ε, hε, hcl⟩ := exists_cls hl
  obtain ⟨o, ho, hs⟩ := exists_opening hl
  have g := geo_of_valid hs.valid
  have hp := (pivot_spec o g.z_pos).1
  refine ⟨o.pivot, hp.1, hp.2, fun μ x hx => ?_⟩
  have hw0 : o.a.w = 0 := by rw [ho]; rfl
  have hwl : o.word.legal := word_leg g hε (ho ▸ hcl)
  have hpl : 0 < place o x := place_zero g ▸ place_lt g.z_pos hx.1 hx.2 (by linarith [hp.2])
  have h1 : ∀ᵐ r ∂radial q μ o.a, realPt (place o x) ∉ (o.cut r).trace := by
    refine ae_cut hq hs.valid hwl μ (S := {c | realPt (place o x) ∉ c.trace}) (N15_3.measurableSet_mem_trace' _).compl ?_
    filter_upwards [polar_right hq hwl (fun r hr => by rw [cum_one ho g hr]; exact hc) hpl] with c hc hx
    refine hc (((N37_3.trace_through_subset _ _).trans (image_mono fun t ht => ?_)) hx)
    exact ⟨ht.1, ht.2.trans (N37_3.firstTime_mem _ _).2⟩
  rw [← ho] at hcl ⊢
  filter_upwards [ae_gen_cls hq hε hcl μ, h1, ae_rg (μ := μ) hq hε hcl] with r h0 h1 h2
  have hr : Reg o r := h2.reg rfl
  refine mem_esc h0 fun δ hδ hosc u hu he => ?_
  have h3 := inv_mem_cut hr g (hu.trans_lt (lt_time hs hr hδ hosc))
  have h4 := inv_cis g (x := x) (by linarith [hx.1, hp.2]) hx.2
  rw [hw0, zero_add] at h4
  rw [he, h4] at h3
  exact h1 h3

end IGBlueprint.Lib.N72_7Fin.Abu
