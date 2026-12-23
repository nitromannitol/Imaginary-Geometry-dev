import IGBlueprint.Lib.N72_6FinClrDefs

/-!
# Node 72.6: the heights in the cells from the values along the banks

`readAt_of_near`: `ReadAt p`, if each bank gives the right values (`Rd 0`) off countably many times. (The proof is that of `readAt_of_tame`.)
`zero_of_anch`: one time with the right value makes the constant `m` zero. `rdOn_glue`: two halves of a bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_1Fin (cell_clk ray_mem heights_of)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {s : Side} {t m a b c : ℝ}

theorem Fg.of_cell {C : Chamber} {d : RoundCell} (h : Cell p Z C d) : Fg Z C d := ⟨h.fits, h.ground⟩

/-- A time with the value of the side: the constant is zero. -/
theorem zero_of_anch (h : Rd m p x Z s t) (h' : Anch p x Z s t) : m = 0 := by
  obtain ⟨C, hC, d, hd, y, hy, e, hh, q, hq, h1⟩ := h'
  obtain ⟨q', hq', h2⟩ := (h C hC d hd y hy e).1 hh
  have := N59_2Fin.boundaryValue_unique (I := Ioo (y - q) (y + q) ∩ Ioo (y - q') (y + q')) (isOpen_Ioo.inter isOpen_Ioo)
    ⟨y, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩ (N62_8Fin.bv_mono h1 inter_subset_left) (N62_8Fin.bv_mono h2 inter_subset_right)
  linarith

theorem rdOn_glue (h1 : RdOn p x Z s a c) (h2 : RdOn p x Z s c b) : RdOn p x Z s a b := by
  obtain ⟨E, hE, h1⟩ := h1
  obtain ⟨F, hF, h2⟩ := h2
  refine ⟨E ∪ F ∪ {c}, (hE.union hF).union (countable_singleton c), fun t ht hn => ?_⟩
  rcases lt_trichotomy t c with h | h | h
  · exact h1 t ⟨ht.1, h⟩ fun h' => hn (Or.inl (Or.inl h'))
  · exact absurd (Or.inr h) hn
  · exact h2 t ⟨h, ht.2⟩ fun h' => hn (Or.inl (Or.inr h'))

/-- Countably many pieces, in the form of `RdOn`. -/
theorem rdOn_cover {E₀ : Set ℝ} (hE₀ : E₀.Countable) (h : ∀ t ∈ Ioo a b, t ∉ E₀ → ∃ l r : ℝ, l < t ∧ t < r ∧ RdOn p x Z s l r) (ha : 0 ≤ a) (hb : b ≤ 1) :
    RdOn p x Z s a b := by
  -- the two ends are added to the exceptional times, so each other time is inside or outside with a neighbourhood
  obtain ⟨E, hE, h1⟩ := cover_times (A := fun t => t ∈ Ioo a b → Rd 0 p x Z s t) (hE₀.union (countable_insert.2 (countable_singleton b) : ({a, b} : Set ℝ).Countable))
    fun t _ hn => by
      have ha' : t ≠ a := fun e => hn (Or.inr (Or.inl e))
      have hb' : t ≠ b := fun e => hn (Or.inr (Or.inr e))
      rcases lt_or_gt_of_ne ha' with h2 | h2
      · exact ⟨t - 1, a, by linarith, h2, ∅, countable_empty, fun v hv _ hvI => absurd hvI.1 hv.2.asymm⟩
      · rcases lt_or_gt_of_ne hb' with h3 | h3
        · obtain ⟨l, r, hl, hr, E, hE, h1⟩ := h t ⟨h2, h3⟩ fun h => hn (Or.inl h)
          exact ⟨l, r, hl, hr, E, hE, fun v hv hvE _ => h1 v hv hvE⟩
        · exact ⟨b, t + 1, h3, by linarith, ∅, countable_empty, fun v hv _ hvI => absurd hvI.2 hv.1.asymm⟩
  exact ⟨E, hE, fun t ht hn => h1 t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩ hn ht⟩

/-- **The heights in the cells of one profile**, from the values along the banks. -/
theorem readAt_of_near (hG : GenStep) (hp : p.good) (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x))
    (hN : ∀ᵐ x ∂markedLaw p, ∀ s, RdOn p x (banks p x) s 0 1) : ReadAt p := by
  filter_upwards [hS, hN, hG p hp] with x h1 h2 h3 C hC d hd
  have hside : ∀ s : Side, ∃ F : Set ℝ, F.Countable ∧ ∀ y ∈ s.ray, y ∉ F → y ∉ ConeProfile.cellGenuine d →
      ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K) := fun s => by
    obtain ⟨E, hE, h5⟩ := h2 s
    exact side_val h1 hC hd s hE fun y hy t ht htE e => by
      have := h5 t ht htE C hC d (.of_cell hd) y hy e
      rwa [add_zero] at this
  choose F hF hval using hside
  have hone : {y : ℝ | d.f (realPt y) = pole}.Countable := by
    refine Set.Subsingleton.countable fun y hy z hz => ?_
    have := hd.fits.1.2 (real_cl y) (real_cl z) (hy.trans hz.symm)
    exact Complex.ofReal_injective (OnePoint.coe_injective this)
  refine heights_of (b := d.b) (E := (⋃ s, F s) ∪ {y : ℝ | d.f (realPt y) = pole}) hd.valid ((countable_iUnion hF).union hone) fun y hyF hy0 hyc => ?_
  by_cases hg : y ∈ ConeProfile.cellGenuine d
  · have hnp : d.f (realPt y) ≠ pole := fun h => hyF (Or.inr h)
    have h7 : d.f (realPt y) ∈ closure half := by
      rcases N9_3Fin.sign_pos_or hy0 with ⟨s, hs⟩
      obtain ⟨φ, Q⟩ := cell_clk (cell_gst h1 hC hd.fits) s
      have hs' : y ∈ s.ray := hs
      rw [← Q.at_ hs']; exact ((cell_gst h1 hC hd.fits).arc s).half ⟨_, Ioo_subset_Icc_self (Q.mem _ (ray_mem hs')), rfl⟩
    have h8 : d.f (realPt y) ∈ frontier half := ⟨h7, fun h => half_disc (interior_subset h) (interior_subset (s := {y : ℝ | coneProjection (d.f (realPt y)) ∈ frontier disc}) hg)⟩
    obtain ⟨t, ht⟩ := (N66_1Fin.front_real hnp).1 h8
    have hm : ¬p.realMark t := fun h => hyc (hd.marks y hg t ht.symm h)
    rw [hd.genuine y hg t ht.symm hm]
    exact h3 _ h1 C hC d hd.fits hd.ground y hg t ht.symm hm (hd.rim y hg t ht.symm)
  · obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or hy0
    rw [(hd.gap s y hs hyc hg).1]
    exact hval s y hs (fun h => hyF (Or.inl (mem_iUnion.2 ⟨s, h⟩))) hg

end IGBlueprint.Lib.N72_6Fin
