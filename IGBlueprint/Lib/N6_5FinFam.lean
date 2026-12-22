import IGBlueprint.Lib.N6_5FinRead
import IGBlueprint.Lib.N6_5FinProd
import IGBlueprint.Lib.N6_5FinFine

/-!
# Node 6.5: a family of incident pockets, one for each disk

* `arms_any`: the path in a disk read through any pocket of that disk;
* `indep_family`: independence over a family of pockets with distinct disks;
* `exists_family`: for every disk of the reversed curve a pair of matching incident pockets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N9_8 (ispec)
open N6_6Region

variable {c y : Curve} {x : ℝ} {p q : Pocket} {σ : Side}

theorem pull_chart (hq : q.ofChord c) {z : Curve} (hz : z.trace ⊆ closure (onSphere q.dom)) :
    (pullArc q z).map q.chart = z := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hL : IsCompact (closure (onSphere q.dom)) := isClosed_closure.isCompact
  have e : q.chart '' closure half = closure (onSphere q.dom) := N6_6Branch.closed_image hq
  have hi := N6_6Branch.inverse_continuous hq
  have hm : MapsTo (InverseOn q.chart (closure half)) (closure (onSphere q.dom)) (closure half) := by
    rw [← e]
    rintro _ ⟨u, hu, rfl⟩
    rw [N6_6Branch.inverse_at hq hu]
    exact hu
  unfold pullArc
  rw [N17_2Chart.map_map hL hK hz hi hm hq.2.2.2.2.1.1.1.2,
    N17_2Chart.map_congr (g := id) hz fun u hu => ?_]
  · exact N1_1.map_id z
  · rw [← e] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    show q.chart (InverseOn q.chart (closure half) (q.chart v)) = q.chart v
    rw [N6_6Branch.inverse_at hq hv]

theorem arms_any (hc : Good c) (h : Pasted c y σ) (hq : q.ofChord c) (hs : q.side = σ) :
    (q.branch y).map q.chart = arms c σ y (diskOf hq hs) := by
  have h1 := glue_branch hc (arms_piece hc h) hq hs
  rw [glue_arms hc h] at h1
  rw [h1]
  exact pull_chart hq (arms_piece hc h (diskOf hq hs)).2.2.2

theorem indep_family {ι Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    {S : Pocket → Prop} {obs : Pocket → Ω → Y} (h : Across P S obs) {r : ι → Pocket}
    (hr : ∀ i, S (r i)) (hi : Function.Injective fun i => (r i).dom) :
    iIndepFun (fun i => obs (r i)) P := by
  rw [iIndepFun_iff_finset]
  intro s
  have e := (s.equivFin).symm
  have h' := h s.card (fun j => r (e j).1) (fun j => hr _) fun i j hij =>
    e.injective (Subtype.ext (hi hij))
  exact iIndepFun.of_precomp (g := e) e.surjective h'

theorem onSphere_inj {U V : Window} (h : onSphere U = onSphere V) : U = V := by
  apply SetLike.coe_injective
  have hi : Function.Injective pt := OnePoint.coe_injective
  exact hi.image_injective h

/-- Two pockets with a common base point have the same domain. -/
theorem dom_of_base (hp : p.ofChord c) (hq : q.ofChord c) (h1 : realPt x ∈ p.base)
    (h2 : realPt x ∈ q.base) : p.dom = q.dom :=
  onSphere_inj (region_at (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq) (dom_closed hp)
    (dom_closed hq) (disjoint_left.1 hp.2.2.2.2.2.2.1 h1) (base_closure hp h1) (base_closure hq h2))

/-- Some incident pocket of a disk. -/
theorem exists_incident (hc : Good c) (hp : p.ofChord c) :
    ∃ t q, ispec c t q ∧ q.dom = p.dom ∧ q.side = p.side := by
  have h1 := N5_2Fin.base_atReal hp (sign_mem p.side)
  have h2 := N14_1.pocket_atReal_mem_ray hp (sign_mem p.side)
  obtain ⟨q, hq⟩ := exists_pocket hc (disjoint_left.1 hp.2.2.2.2.2.2.1 h1)
  exact ⟨_, q, hq, dom_of_base hq.1 hp hq.2.1 h1, N6_6.side_eq_of_sign (N6_6.ispec_sign hq) h2⟩

/-- **Matching pockets for all disks**, with a prescribed pair at one disk. -/
theorem exists_family (hc : Good c) (σ : Side) :
    ∃ (x : Disks σ.opp (changeEnds c) → ℝ) (p q : Disks σ.opp (changeEnds c) → Pocket),
      ∀ i, Mate c (x i) (p i) (q i) ∧ (p i).side = σ ∧ (q i).side = σ.opp ∧ (q i).dom = i.val := by
  have key : ∀ i : Disks σ.opp (changeEnds c), ∃ (x : ℝ) (p q : Pocket),
      Mate c x p q ∧ p.side = σ ∧ q.side = σ.opp ∧ q.dom = i.val := by
    intro i
    obtain ⟨hr, hs, hd⟩ := rep_info i
    obtain ⟨t, q, hq, hqd, hqs⟩ := exists_incident (good_changeEnds hc) hr
    have ht := ispec_ne hq
    have ht' : -t⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero ht)
    have hn : realPt (-t⁻¹) ∉ c.trace := fun h => (N6_6.not_mem_trace hq)
      ((mem_changeEnds ht).2 h)
    obtain ⟨p, hp⟩ := exists_pocket hc hn
    have hm : Mate c (-t⁻¹) p q := ⟨hp, by rw [inv_neg, inv_inv, neg_neg]; exact hq⟩
    have hside : q.side = σ.opp := hqs.trans hs
    refine ⟨-t⁻¹, p, q, hm, ?_, hside, hqd.trans hd⟩
    have := hm.side
    rw [hside] at this
    rw [← opp_opp p.side, ← this, opp_opp]
  choose x p q h using key
  exact ⟨x, p, q, h⟩

theorem mates_dom {c : Curve} {x x' : ℝ} {p q p' q' : Pocket} (h : Mate c x p q)
    (h' : Mate c x' p' q') (hd : p.dom = p'.dom) : q.dom = q'.dom :=
  onSphere_inj (by rw [← h.dom, ← h'.dom, hd])

end IGBlueprint.Lib.N6_5Fin
