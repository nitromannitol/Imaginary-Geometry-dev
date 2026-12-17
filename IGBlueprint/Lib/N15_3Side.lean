import IGBlueprint.Lib.N15_3Hit
import IGBlueprint.Lib.N15_3Mirror

/-!
# Node 15.3: the single visit on both sides, and the node from the access correspondence

* `visits_cmap`: an isometry of the sphere keeps the number of visits of corresponding points.
* `visit_left`: the left single visit, from the right one for the swapped word
  (`N15_3.chordal_swap`).
* **`n15_3_of_singleReturn`**: the frozen conclusion of node 15.3 from Lemma bandcontacts and
  the access correspondence `N15_3H.SingleReturn`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_3S

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N15_3H

theorem visits_cmap {f : Sph → Sph} (hf : Iso f) (hinj : Function.Injective f) (c : Curve)
    (p : Sph) : (cmap hf c).visits (f p) = c.visits p := by
  unfold Curve.visits Curve.times
  congr 1
  ext t
  simp only [mem_ofPred_eq, N1_3.run_cmap, hinj.eq_iff]

theorem mirror_realPt (x : ℝ) : mirror (realPt (-x)) = realPt x := by
  show mirror (pt ((-x : ℝ) : ℂ)) = pt (x : ℂ)
  rw [mirror_pt]
  congr 1
  simp

theorem mirror_injective : Function.Injective mirror := fun a b h => by
  rw [← mirror_mirror a, h, mirror_mirror]

/-- **The single visit on the left**, by mirror symmetry. -/
theorem visit_left {K : ℝ} (hK : narrow K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {x : ℝ} (hx0 : x < 0)
    (hfree : ∀ i, w.xL i ≠ x) (hcum : w.cum .left (-x) ∈ Ioc (-2) (crit K))
    (hvis : ∀ᵐ c ∂chordal K w, x ∈ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hSR : SingleReturn) :
    ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hsw := N15_3.chordal_swap hK0 hw
  have hinv : ∀ c, cmap iso_mirror (cmap iso_mirror c) = c := cmap_invol iso_mirror mirror_mirror
  have hm := measurable_cmap iso_mirror
  have hc' : ∀ᵐ c ∂chordal K w.swap, c.finish = pole := by
    rw [hsw]
    refine ae_map_invol hm hinv ?_
    filter_upwards [hc] with c h
    rw [N15_3.finish_cmap, h, mirror_pole]
  have hvis' : ∀ᵐ c ∂chordal K w.swap, -x ∈ c.realTrace := by
    rw [hsw]
    refine ae_map_invol hm hinv ?_
    filter_upwards [hvis] with c h
    have h1 : ({x} : Set ℝ) ⊆ c.realTrace := singleton_subset_iff.2 h
    exact N15_3.realTrace_cmap h1 (show - -x ∈ ({x} : Set ℝ) by rw [neg_neg]; rfl)
  have hfree' : ∀ i, w.swap.xR i ≠ -x := fun i h => by
    rw [N15_3.xR_swap, neg_inj] at h
    exact hfree _ h
  have hcum' : w.swap.cum .right (-x) ∈ Ioc (-2) (crit K) := by
    rw [N15_3.cum_swap_right]
    exact hcum
  have h := visit_right hK (N15_3.ordered_swap hw) hc' (neg_pos.2 hx0) hfree' hcum' hvis'
    hband hSR
  have hback : chordal K w = (chordal K w.swap).map (cmap iso_mirror) := by
    rw [hsw, Measure.map_map hm hm]
    have e : cmap iso_mirror ∘ cmap iso_mirror = id := funext hinv
    rw [e, Measure.map_id]
  rw [hback]
  refine ae_map_invol hm hinv ?_
  filter_upwards [h] with c hc
  rw [← mirror_realPt x, visits_cmap iso_mirror mirror_injective, hc]

/-- **Node 15.3 from the access correspondence.** -/
theorem n15_3_of_singleReturn (K : ℝ) (hK : narrow K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hSR : SingleReturn) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) := by
  refine N15_3P.n15_3_of_visit K hK w hw hc s J hs hf fun I hIJ _ _ hIm x hx hcum => ?_
  have hvis : ∀ᵐ c ∂chordal K w, x ∈ c.realTrace := hf.mono fun c h => h (hIJ hx)
  have hxm : x ∉ w.marks := fun h => Set.disjoint_left.1 hIm hx h
  have hray := hs (hIJ hx)
  cases s with
  | left =>
    have hx0 : x < 0 := by
      simp only [Side.ray, Side.sign, mem_ofPred_eq] at hray
      linarith
    refine visit_left hK hw.1 hc hx0 (fun i h => hxm ?_) ?_ hvis hband hSR
    · rw [← h]
      exact Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)
    · rwa [abs_of_neg hx0] at hcum
  | right =>
    have hx0 : 0 < x := by
      simp only [Side.ray, Side.sign, mem_ofPred_eq, one_mul] at hray
      exact hray
    refine visit_right hK hw.1 hc hx0 (fun i h => hxm ?_) ?_ hvis hband hSR
    · rw [← h]
      exact Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)
    · rwa [abs_of_pos hx0] at hcum

end IGBlueprint.Lib.N15_3S
