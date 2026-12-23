import IGBlueprint.Lib.N72_7FinAsiWal
import IGBlueprint.Lib.N72_7FinAbkPrt
import IGBlueprint.Lib.N72_3FinRooRea

/-!
# Node 72.7, `AbkNew`: beside the left wall

`abkSid : AbkSid`. A point `a` of the wall piece in the half-plane is on an excursion from a real point `x₁ ≤ c` to a real point `x₂ < x₁`. `L` is its pocket, `θ` the middle of
`(x₂, x₁)`. The path is in the closure of the disks of the band and of the contacts; none of them is below the line of the excursion (`free`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Asi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Root filled)
open IGBlueprint.Lib.N72_3Fin.Roo (Nr cv root_cv)
open IGBlueprint.Lib.N47_2Fin (Whole run_mem)
open IGBlueprint.Lib.N57_2Fin (rim_of)

variable {K : ℝ} {e : Prop} {r : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber}

/-- The left wall of the band from the root. -/
theorem wa_root (he : ¬ e) (hR : Root K e r Y Z q V) : Wa (fn (Z .left)) ∧ ∀ t ∈ Ioc (0 : ℝ) 1, (Z .left).run t = pt (fn (Z .left) t) := by
  refine wa_of (hR.walls .left).2.1 (hR.walls .left).1 hR.endL (fun x hx => hR.inside (Or.inr (rim_of (Z := filled Z q) (s := .left) hx))) fun t ht ξ h => ?_
  rcases hR.real .left t ht ⟨ξ, h.symm⟩ with ⟨j, hj, z, hz, hze⟩ | ⟨h6, -⟩
  · have h6 : z = ξ := N43_3Fin.realPt_injective (hze.trans h)
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith [hz.1]
  · exact absurd h6 he

/-- **The path is not below the line of an excursion.** -/
theorem free (hw : Whole r) (hn : Nr r) (he : ¬ e) (hR : Root K e r Y Z q V) {u₁ u₂ ρ : ℝ} (E : Ec (fn (Z .left)) u₁ u₂)
    (hρ : ∀ t ∈ Icc u₁ u₂, ‖fn (Z .left) t‖ < ρ) (t : ℝ≥0) : cv r t ∉ Ec.Dn (fn (Z .left)) u₁ u₂ := fun h => by
  obtain ⟨-, hpt⟩ := wa_root he hR
  obtain ⟨v, hv, h1⟩ := (root_cv hw hn.gen hR).2 t
  have h2 : pt (cv r t) ∈ Y.trace := ⟨v, ⟨hv.1, hv.2.le⟩, h1⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, h3⟩ := mem_closure_iff.1 (hR.dense h2) _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ E.dn_open) ⟨_, h, rfl⟩
  rcases h3 with h3 | h3
  · obtain ⟨C, hC, h4⟩ := mem_iUnion₂.1 h3
    rw [← hR.split] at hC
    exact E.disk (W := filled Z q) (hR.weak.simple .left) hpt hρ hC (hR.disks C hC) (disjoint_union_right.1 (hR.weak.clean hC)).1 hz h4
  · obtain ⟨s, hs, h4⟩ := h3.1
    have hs0 : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 fun h5 => by
      rw [← h5, show (Z .left).run 0 = pole from (hR.walls .left).1] at h4
      exact OnePoint.infty_ne_coe _ h4, hs.2⟩
    rw [hpt s hs0] at h4
    exact E.off hs0 (OnePoint.coe_injective h4 ▸ hz)

end IGBlueprint.Lib.N72_7Fin.Asi

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib Asi
open IGBlueprint.Lib.N72_3Fin.Roo (cv)

/-- **Beside the left wall.** -/
theorem abkSid : AbkSid := by
  intro K e r Y Z q V he hw hn hR l hl c hc hlc ρ _ hρ u hu a hua ha
  obtain ⟨W, hpt⟩ := wa_root he hR
  set α := fn (Z .left) with hα
  have hI : ∀ {t}, t ∈ Icc l 1 → t ∈ Ioc (0 : ℝ) 1 := fun h => ⟨hl.1.trans_le h.1, h.2⟩
  have val : ∀ {t : ℝ} {z : ℂ}, (Z .left).run t = pt z → α t = z := fun h => by show value _ = _; rw [h]; rfl
  have hl0 : α l = (c : ℂ) := val hlc
  have hua' : α u = a := val hua
  obtain ⟨u₁, u₂, E, h1, h2⟩ := exists_ec W hl (by rw [hl0]; simp) hu (by rw [hua']; exact ha)
  have hsub : ∀ t ∈ Icc u₁ u₂, t ∈ Icc l 1 := fun t ht => ⟨h1.trans ht.1, ht.2.trans E.le⟩
  have hρ' : ∀ t ∈ Icc u₁ u₂, ‖α t‖ < ρ := fun t ht => by
    obtain ⟨z, hz, h3⟩ := hρ t (hsub t ht)
    rwa [val hz]
  have hfree := free hw hn he hR E hρ'
  have hx : (α u₁).re ≤ c := by
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3, hl0]; simp
    · have := W.ord l hl u₁ E.u₁_mem h3 (by rw [hl0]; simp) E.im₁
      rw [hl0] at this; simpa using this.le
  have h0 := E.end_le
  have h01 := E.ends
  have hθ : ((α u₁).re + (α u₂).re) / 2 ∈ Ioo (α u₂).re (α u₁).re := ⟨by linarith, by linarith⟩
  refine ⟨Ec.L α u₁ u₂, E.L_conn, fun z hz => ⟨hz.2, E.small hρ' hz, fun t h3 => hfree t (h3 ▸ hz.1)⟩, hua' ▸ E.arc_cl h2, ((α u₁).re + (α u₂).re) / 2,
    ⟨by linarith, by linarith⟩, E.seg_cl hθ, fun t h3 => hfree t (h3 ▸ E.dn_real.2 hθ), fun M hM hM' ⟨ξ, hξ, hξM⟩ => ?_⟩
  have h3 := E.above hM fun z hz => ⟨(hM' z hz).1.le, fun t ht h4 => (hM' z hz).2 t (hsub t ht) (by rw [hpt t (hI (hsub t ht))]; exact congrArg pt h4)⟩
  rcases h3 with h3 | h3
  · refine ⟨disjoint_left.2 fun z hz hz' => h3 z hz' (subset_closure hz.1), fun h4 => ?_⟩
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 h4 _ E.dn_open (E.dn_real.2 hθ)
    exact h3 z hz' (subset_closure hz)
  · have h4 : M ⊆ Ec.L α u₁ u₂ := fun z hz => ⟨h3 hz, (hM' z hz).1⟩
    linarith [E.real_cl (closure_mono h4 hξM)]

end IGBlueprint.Lib.N72_7Fin
