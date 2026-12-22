import IGBlueprint.Lib.N9_4Defs
import IGBlueprint.Lib.N8_2Wall
import IGBlueprint.Lib.N8_4Integrate

/-!
# Node 9.4, piece `allCuts`: the profile law is the limit under any two shrinking cuts
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_4

private theorem top_eq' (u : Wall) : u.top = u.bottom + (u.steps.map Prod.snd).sum :=
  N8_2Wall.top_eq u

/-- Cutting both ends of a wall keeps it valid and makes both ends nonnegative. -/
theorem repair_valid_endsOK {u : Wall} (hu : u.valid) {a b : ℝ} (h : u.endCuts a b) :
    (u.repair a b).valid ∧ (u.repair a b).endsOK := by
  obtain ⟨ha, hab, hpos⟩ := h
  set v : Wall := if u.bottom < 0 then u.changeBottom a else u with hv
  have hvv : v.valid := by
    rw [hv]
    split_ifs
    · exact N8_4.changeBottom_valid hu ha fun i => (hpos i).1
    · exact hu
  have hvb : 0 ≤ v.bottom := by
    rw [hv]
    split_ifs with h
    · exact (neg_pos.2 h).le
    · exact not_lt.1 h
  have hvt : v.top = u.top := by
    rw [hv]
    split_ifs
    · rw [top_eq', top_eq']
      simp only [Wall.changeBottom, List.map_cons, List.sum_cons]
      ring
    · rfl
  have hvpos : ∀ i : v.Idx, v.pos i < b := by
    have hmem : ∀ x ∈ v.steps, x.1 < b := by
      intro x hx
      have hu' : ∀ y ∈ u.steps, y.1 < b := by
        intro y hy
        obtain ⟨i, rfl⟩ := List.get_of_mem hy
        exact (hpos i).2
      rw [hv] at hx
      split_ifs at hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hab
        · exact hu' x hx
      · exact hu' x hx
    exact fun i => hmem _ (List.get_mem _ _)
  have hr : u.repair a b = if u.top < 0 then v.changeTop b else v := rfl
  rw [hr]
  split_ifs with ht
  · refine ⟨N8_2Wall.changeTop_valid hvv (ha.trans hab) hvpos, hvb, ?_⟩
    have e : (v.changeTop b).top = -v.top := by
      rw [top_eq', top_eq']
      simp only [Wall.changeTop, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, top_eq']
      ring
    rw [e, hvt]
    exact (neg_pos.2 ht).le
  · exact ⟨hvv, hvb, hvt ▸ not_lt.1 ht⟩

theorem partialCut_all (p : Profile) (a b : Side → ℝ) :
    partialCut p (fun _ => true) (fun _ => true) a b = p.cutoff a b := by
  unfold partialCut Profile.cutoff Wall.repair
  congr 1
  funext s
  simp only [true_and]

theorem allCuts {k : ℝ} (hb : Base k) (hc : CutLimit k) (hg : AllGood k)
    (p : Profile) (hp : p.valid) (hn : p.one = none) : p.limitOrdinary k := by
  intro a b hs
  have hq : ∀ n, (p.cutoff (a n) (b n)).valid ∧ (p.cutoff (a n) (b n)).one = none ∧
      (p.cutoff (a n) (b n)).endsOK := by
    intro n
    have h : ∀ s, ((p.wall s).repair (a n s) (b n s)).valid ∧
        ((p.wall s).repair (a n s) (b n s)).endsOK := fun s =>
      repair_valid_endsOK (hp.1 s) (hs.1 n s)
    exact ⟨⟨fun s => (h s).1, fun h1 => (h1 hn).elim⟩, hn, fun s _ => (h s).2⟩
  have hbase : ∀ n, 0 < (p.cutoff (a n) (b n)).mass k ∧
      (p.cutoff (a n) (b n)).ordinaryLaw k = (p.cutoff (a n) (b n)).Q k := by
    intro n
    obtain ⟨⟨h1, h2, -⟩, -⟩ := hb _ (hq n).1 (hq n).2.1
    have h0 := h1.2 (hq n).2.2
    exact ⟨h0, h2 h0⟩
  have hgood : ∀ n, Good k (partialCut p (fun _ => true) (fun _ => true) (a n) (b n)) := by
    intro n
    rw [partialCut_all]
    exact hg _ (hq n).1 (hq n).2.1
  have hlim := (hc p hp hn (fun _ => true) (fun _ => true) a b hs hgood).2
  refine ⟨fun n => (hbase n).1, ?_⟩
  have e : (fun n => (p.cutoff (a n) (b n)).ordinaryLaw k) =
      fun n => (partialCut p (fun _ => true) (fun _ => true) (a n) (b n)).Q k := by
    funext n
    rw [(hbase n).2, partialCut_all]
  rw [e]
  exact hlim

end IGBlueprint.Lib.N9_4
