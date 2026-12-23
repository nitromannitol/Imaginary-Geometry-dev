import IGBlueprint.Lib.N61_3FinCut
import IGBlueprint.Lib.N64_1FinSgn

/-!
# Node 61.3, `LateStep`: shortly before the full fusion the path is in a cap

`late_avoid`: the tip at the full fusion is in the open disc; so shortly before it the rest of the path misses the old arc. `late_choice`: a good
choice, for which the path stays in the cap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (Pst nearStep tendStep)
open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.RadSew (shiftW)

variable {K : ℝ} {w : Word} {u : ℂ} {a : CircleWord} {r : Radial} {t : ℝ≥0}

/-- **The rest of the path misses the old arc.** -/
theorem late_avoid (hR : Run a r) (hC : N58_1Fin.Clear a r) (hn : a.data ≠ []) (hoff : ∀ i, a.offset i = 0)
    (hmono : ∀ t, Monotone fun i => r.gap a i t) (hT : ‖r.tip (r.firstFull a)‖ < 1) :
    ∃ t₀ < r.firstFull a, ∀ q : ℚ, t₀ < (q : ℝ).toNNReal → (q : ℝ).toNNReal < r.firstFull a →
      (∀ i, r.gap a i (q : ℝ).toNNReal ∈ Ioo 0 fullTurn) →
      r.V 0 (q : ℝ).toNNReal < r.V (lst a) (q : ℝ).toNNReal ∧ ∀ x, (q : ℝ).toNNReal + x ≤ r.firstFull a →
        ∀ θ ∈ Icc (r.V 0 (q : ℝ).toNNReal) (r.V (lst a) (q : ℝ).toNNReal), (r.rest (q : ℝ).toNNReal).tip x ≠ cis θ := by
  obtain ⟨s, hs, hs1, -⟩ := tendStep _ _ hR
  have hpos := List.length_pos_of_ne_nil hn
  have ho : IsOpen {t : ℝ≥0 | ‖r.tip t‖ < 1} := isOpen_Iio.preimage hR.whole.tip_cont.norm
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds (ho.mem_nhds hT) ⟨s, hs⟩
  obtain ⟨i, j, hi, hj, hM, hij⟩ := hR.marks
  refine ⟨max s l, max_lt hs hl, fun q hq1 hq2 hq3 => ?_⟩
  set τ := (q : ℝ).toNNReal with hτ
  have hN := hs1 τ ((le_max_left _ _).trans_lt hq1) hq2 hq3
  have hlt : r.V 0 τ < r.V (lst a) τ := nonempty_Ioo.1 (nearStep a r q hn hoff hmono hR hC hN).1
  have h0 : r.V i.val τ = r.V 0 τ := by
    have h1 := (hij τ ⟨0, hpos⟩).1
    have h2 := hmono τ (show (⟨0, hpos⟩ : a.Idx) ≤ i from Fin.le_def.2 (Nat.zero_le _))
    have h3 : r.gap a i τ = r.gap a ⟨0, hpos⟩ τ := le_antisymm h1 h2
    have h4 : r.V i.val τ + a.offset i - r.W τ = r.V 0 τ + a.offset ⟨0, hpos⟩ - r.W τ := h3
    rw [hoff, hoff] at h4; linarith
  have h0' : r.V j.val τ = r.V (lst a) τ := by
    have hl2 : lst a < a.data.length := by unfold lst; omega
    have h1 := (hij τ ⟨lst a, hl2⟩).2
    have h2 := hmono τ (show j ≤ (⟨lst a, hl2⟩ : a.Idx) from Fin.le_def.2 (by show j.val ≤ a.data.length - 1; have := j.2; omega))
    have h3 : r.gap a j τ = r.gap a ⟨lst a, hl2⟩ τ := le_antisymm h2 h1
    have h4 : r.V j.val τ + a.offset j - r.W τ = r.V (lst a) τ + a.offset ⟨lst a, hl2⟩ - r.W τ := h3
    rw [hoff, hoff] at h4; linarith
  refine ⟨hlt, fun x hx θ hθ he => ?_⟩
  have hg := hR.gen.gen0 τ
  have h1 : r.tip (τ + x) = radialInv r.W τ (cis θ) := by
    rw [← he]
    exact RadSew.radialTip_add hR.gen.cont hg.1 (hR.gen.gen τ x).1
  have h2 : ‖radialInv r.W τ (cis θ)‖ = 1 := by
    have hc : ContinuousOn (fun θ : ℝ => ‖radialInv r.W τ (cis θ)‖) univ :=
      (hg.1.comp N22_1Fin.continuous_cis.continuousOn fun y _ => RadSew.mem_closure_D_cis _).norm
    have h3 : Ioo (r.V 0 τ) (r.V (lst a) τ) ⊆ {θ | ‖radialInv r.W τ (cis θ)‖ = 1} := fun ξ hξ => by
      obtain ⟨α, -, h4⟩ := N64_1Fin.line_free hR.gen hM (t := τ) (ξ := ξ) (by rw [h0]; exact hξ.1) (by rw [h0']; exact hξ.2)
      show ‖_‖ = 1
      rw [h4, norm_cis]
    have h5 := closure_minimal h3 (isClosed_singleton.preimage (continuousOn_univ.1 hc))
    rw [closure_Ioo hlt.ne] at h5
    exact h5 hθ
  have h3 : ‖r.tip (τ + x)‖ < 1 := hl' ⟨((le_max_right _ _).trans_lt hq1).trans_le le_self_add, hx⟩
  rw [h1, h2] at h3
  exact lt_irrefl _ h3

/-- A rational pole in the old arc, off the marks and off the middle. -/
theorem exists_pole {p : Pst} (h : gp t p 0 < gp t p (lst a)) :
    ∃ g : ℚ, (g : ℝ) ∈ Ioo (gp t p 0) (gp t p (lst a)) ∧ (∀ i < a.data.length, gp t p i ≠ g) ∧ Ym a t p ≠ g := by
  let X : Set ℝ := insert (Ym a t p) ((fun i => gp t p i) '' Iio a.data.length)
  have hX : X.Finite := ((finite_Iio _).image _).insert _
  have hd : Dense (Set.range ((↑) : ℚ → ℝ) \ X) := Rat.denseRange_cast.sdiff_finite hX
  obtain ⟨g, ⟨⟨g', rfl⟩, hgX⟩, hg⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  exact ⟨g', hg, fun i hi h => hgX (Or.inr ⟨i, hi, h⟩), fun h => hgX (Or.inl h.symm)⟩

/-- **The cap.** -/
theorem late_choice (hR : Run a r) (hoff : ∀ i, a.offset i = 0) (hb : Wd K (bw a t (r.past t))) (hG : Gp a t (r.past t))
    (hC : r.past t ∈ Clr a t) (hbw : (bw a t (r.past t)).w = r.W t) (hf : ∃ s, t ≤ s ∧ r.allFused a s) (hT : r.allFused a (r.firstFull a))
    (htT : t ≤ r.firstFull a) (hlt : r.V 0 t < r.V (lst a) t)
    (hav : ∀ x, t + x ≤ r.firstFull a → ∀ θ ∈ Icc (r.V 0 t) (r.V (lst a) t), (r.rest t).tip x ≠ cis θ) :
    ∃ c : Chc, ∃ j : ℕ, r.past t ∈ SS a t (Ym a t) c ∧ Inn c.1 c.2 (rr c.2 j) (bw a t (r.past t)) (r.rest t) := by
  have hn : a.data ≠ [] := by
    rintro h; have h1 : lst a = 0 := by unfold lst; rw [h]; rfl
    rw [h1] at hlt; exact lt_irrefl _ hlt
  have hpos := List.length_pos_of_ne_nil hn
  have hfz := fz_rest hoff hR hb hG hf
  have g0 := gp_past r t 0
  have g1 := gp_past r t (lst a)
  have hmM : gp t (r.past t) 0 < gp t (r.past t) (lst a) := by rw [g0, g1]; linarith
  have hm := (hC 0 hpos).1
  have hM := (hC (lst a) (by unfold lst; omega)).2
  obtain ⟨g', hg, hg1, hg2⟩ := exists_pole hmM
  -- the end of the rest
  obtain ⟨d, hd'⟩ := exists_add_of_le htT
  have hlen : (bw a t (r.past t)).data.length = a.data.length := by rw [hG.eq]; exact N33_1Fin.cut_len _ _ _
  have hle : (r.rest t).firstFull (bw a t (r.past t)) ≤ d := by
    refine csInf_le (OrderBot.bddBelow _) ?_
    have hg' : ∀ i : (bw a t (r.past t)).Idx, (r.rest t).gap (bw a t (r.past t)) i d = r.gap a ⟨i.val, i.2.trans_eq hlen⟩ (r.firstFull a) := fun i => by
      rw [hfz.gap, hd']; show r.V i.val (t + d) - r.W (t + d) = r.V i.val (t + d) + _ - r.W (t + d); rw [hoff, add_zero]
    exact hT.imp (fun h i => by rw [hg', h]) fun h i => by rw [hg', h]
  obtain ⟨p, hp, j, hj⟩ := exists_cap (β := r.W t + g') hg hm hM (F := (r.rest t).tip '' Icc 0 ((r.rest t).firstFull (bw a t (r.past t))))
    (isCompact_Icc.image hfz.tip) (by
      rintro _ ⟨x, -, rfl⟩
      exact N49_3Fin.norm_tip hfz.gen x) (by
      rintro _ ⟨x, hx, rfl⟩ θ hθ
      refine hav x (by rw [hd']; gcongr; exact hx.2.trans hle) θ ?_
      rw [g0, g1] at hθ
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  refine ⟨(g', p), j, mem_SS hC hg.1 hg.2 hg1 (by unfold Ym; constructor <;> linarith)
    hg2 hp, fun x hx => ?_⟩
  rw [hbw]
  exact hj ⟨x, ⟨zero_le, hx⟩, rfl⟩

end IGBlueprint.Lib.N61_3Fin
