import IGBlueprint.Lib.N72_6FinReaAsm
import IGBlueprint.Lib.N42_1FinWorks

/-!
# Node 72.6, `CarryStep`: the walk stays in the closed half-plane

`goodWalk` does not say that the walk stays in the closed half-plane. This holds almost surely only: `sampleStage` is arbitrary on a null set of fields, and below
the line the chart `f` of `Clear` is arbitrary. So `CarryStep` cannot be proved with `goodWalk`. Repair: `tameWalk`, the fields of `goodWalk` whose walk begins at `0`
and stays in the closed half-plane. It has full measure as soon as `goodWalk` has (`tame_full`), so `WalkStep` and `ClearAt` do not change.
`TameCarryStep`: the text of `CarryStep` with `tameWalk`. `readAt_of_tame`: the assembly of `ReadStep` with it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N66_1Fin (cell_clk ray_mem heights_of)
open IGBlueprint.Lib.N57_2Fin (Arc0)

variable {p : ConeProfile}

/-- The good walks which begin at `0` and stay in the closed half-plane. -/
def tameWalk (k : ℝ) : WalkTests := fun b u => {G | G ∈ goodWalk k b u ∧
  (Outward.result k b u G).state.past.start = pt 0 ∧ (Outward.result k b u G).state.past.trace ⊆ closure half}

/-- **One walk almost surely is good and tame.** -/
theorem tame_full (hW : WalkStep) {K : ℝ} (hK : 4 < K) : Full (dual K) (tameWalk (dual K)) := fun b u hb hu hp => by
  have hk := N47_2Fin.dual_flowing hK
  filter_upwards [hW K hK b u hb hu hp, N42_1Fin.ae_path hk hb hu hp] with G h1 h2
  obtain ⟨-, h3, h4, -⟩ := N42_1Fin.works_of hk hb hu h2
  exact ⟨h1, h3, h4⟩

/-- **From the walk to the cells** (not random): the text of `CarryStep` with `tameWalk`. -/
def TameCarryStep : Prop := ∀ p : ConeProfile, p.good → ∀ (x : DiskPair) (Z : BankPair), shape p x Z → ∀ (s : Side) (l r : ℝ), 0 < l → l < r → r < 1 →
  Clear p (tameWalk (dual p.K)) x (s.θ+π) (Z s) l r → ∃ E : Set ℝ, E.Countable ∧ ∀ C ∈ Z.disks, ∀ d : RoundCell, Cell p Z C d →
    ∀ y ∈ s.ray, ∀ t ∈ Ioo l r, t ∉ E → (Z s).run t = d.f (realPt y) →
      (d.f (realPt y) ∈ half → ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K)) ∧
      (d.f (realPt y) ∉ half → y ∉ ConeProfile.cellGenuine d → ∃ v, ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) v)

/-- **The heights in the cells of one profile.** -/
theorem readAt_of_tame (hW : WalkStep) (hK : TameCarryStep) (hG : GenStep) (hp : p.good) (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (hQ : ClearAt p) : ReadAt p := by
  filter_upwards [hS, hQ _ (tame_full hW hp.1), hG p hp] with x h1 h2 h3 C hC d hd
  have hside : ∀ s : Side, ∃ F : Set ℝ, F.Countable ∧ ∀ y ∈ s.ray, y ∉ F → y ∉ ConeProfile.cellGenuine d →
      ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K) := fun s => by
    obtain ⟨E₀, hE₀, h4⟩ := h2 s
    obtain ⟨E, hE, h5⟩ := cover_times (A := fun t => ∀ y ∈ s.ray, (banks p x s).run t = d.f (realPt y) →
      (d.f (realPt y) ∈ half → ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K)) ∧
      (d.f (realPt y) ∉ half → y ∉ ConeProfile.cellGenuine d → ∃ v, ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) v)) hE₀ fun t ht hn => by
        obtain ⟨l, hl, r, hr, hc⟩ := h4 t ht hn
        obtain ⟨E, hE, h6⟩ := hK p hp x _ h1 s l r hl.1 (hl.2.trans hr.1) hr.2 hc
        exact ⟨l, r, hl.2, hr.1, E, hE, fun v hv hvE y hy e => h6 C hC d hd y hy v hv hvE e⟩
    exact side_val h1 hC hd s hE fun y hy t ht htE e => h5 t ht htE y hy e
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

/-- **`ReadStep` from the pieces**, with the repaired `CarryStep`. -/
theorem readStep_of_tame (hW : WalkStep) (hK : TameCarryStep) (hG : GenStep) (hS : ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, shape p x (banks p x))
    (hQ : ∀ p, Fit p → ClearAt p) : ReadStep := fun p hp => readAt_of_tame hW hK hG hp.1 (hS p hp) (hQ p hp)

end IGBlueprint.Lib.N72_6Fin
