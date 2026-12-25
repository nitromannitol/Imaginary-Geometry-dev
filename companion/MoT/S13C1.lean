import MoT.S12G
import MoT.S28C3A
import MoT.S13C0B
import MoT.S13FD
import MoT.S13FE

/-!
# 13.C1: geometry of the walls of a fan (13.C, first half; `17-splits.tex` 4 to 15)

Shorter than planned in the table: that two neighbouring rays run through no common arc in opposite
directions needs no law of the chord in a pocket. By 13.F the second ray is pasted into the components on the right of the first one, and the library
(`N5_3Fin.common_order`) says that such a curve visits the common points in the same order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S13C1

open MoT.S13C0 MoT.S12E1 MoT.S28C1 MoT.S28C3
open IGBlueprint.Lib.N5_3Fin (Good common_order)

variable {W : Curve} {s : Side} {q : Pocket} {p : Piece}

/-! ## One chord -/

theorem outwards (hc : Good W) (s : Side) : Outwards W s := S12G.order_contacts hc s

/-- The piece in a pocket, with the times on the chord. -/
theorem pocket_piece_times (hc : Good W) (hq : q.ofChord W) :
    ∃ p, IsPiece half (walls (sideOf q.side) fun _ : Fin 1 => W) p ∧ p.U = onSphere q.dom ∧
      p.a q.side.opp = q.first ∧ p.b q.side.opp = q.last := by
  have hF := hq.2.2.2.2.1
  have key : ∀ t : Side, ∃ (a b : ℝ) (u : ℝ → ℝ),
      (ChordChart q.chart (onSphere q.dom) ((walls (sideOf q.side) (fun _ : Fin 1 => W) t).run a)
        ((walls (sideOf q.side) (fun _ : Fin 1 => W) t).run b) ∧
      RunsAlong q.chart t (walls (sideOf q.side) (fun _ : Fin 1 => W) t) a b u) ∧
        (t = q.side.opp → a = q.first ∧ b = q.last) := by
    intro t
    by_cases ht : t = q.side.opp
    · rw [ht, wall_in]
      obtain ⟨u, hu⟩ := runs_along hF hc.1 hq.1 hq.2.1 hq.2.2.1 rfl
        (hq.2.2.2.2.2.2.2.1.trans (N15_1.openTrace_part' hc.1 hq.1 hq.2.1 hq.2.2.1))
      exact ⟨_, _, u, ⟨hF.1, hu⟩, fun _ => ⟨rfl, rfl⟩⟩
    · have ht' : t = q.side := by cases t <;> cases h : q.side <;> simp_all [Side.opp]
      subst ht'
      obtain ⟨v, v', h0, h1, h2, e, e', hb⟩ := base_ray hc hq
      obtain ⟨u, hu⟩ := runs_along hF (ray_simple q.side) h0 h1 h2 e hb
      rw [wall_out]
      exact ⟨v, v', u, ⟨by rw [e, e']; exact hF.1, hu⟩, fun h => (ht h).elim⟩
  choose a b u h h' using key
  exact ⟨⟨onSphere q.dom, q.chart, a, b, u⟩, ⟨by rw [half_walls]; exact pocket_comp hq, h⟩, rfl, h' _ rfl⟩

theorem pole_notMem_half : pole ∉ half := by
  rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e

/-- A piece on the side `s` is a pocket on that side, with the same times on the chord. -/
theorem piece_pocket_times (hc : Good W) (hp : IsPiece half (walls (sideOf s) fun _ : Fin 1 => W) p) :
    ∃ q : Pocket, q.ofChord W ∧ q.side = s ∧ onSphere q.dom = p.U ∧ q.first = p.a s.opp ∧ q.last = p.b s.opp := by
  have h0 := hp.1
  rw [half_walls] at h0
  obtain ⟨q, hq, hU⟩ := comp_pocket hc h0
  obtain rfl : q.side = s := (outer_pocket hq).1 (hU ▸ (outer_iff_piece hc).2 ⟨p, hp, rfl⟩)
  obtain ⟨p', hp', hU', ha, hb⟩ := pocket_piece_times hc hq
  obtain ⟨-, -, -, -, -, ea, eb⟩ :=
    determined (goodWalls_chord (c := fun _ => W) hc.1 (outwards hc) _) hp hp' (hU.symm.trans hU'.symm) pole_notMem_half
  exact ⟨q, hq, rfl, hU, by rw [ea, ha], by rw [eb, hb]⟩

/-- Every component is a piece on exactly one side. -/
theorem comp_side (hc : Good W) {U : Region} (hU : IsComp (half \ W.trace) U) :
    ∃! s : Side, ∃ p, IsPiece half (walls (sideOf s) fun _ : Fin 1 => W) p ∧ p.U = U := by
  obtain ⟨q, hq, rfl⟩ := comp_pocket hc hU
  exact ⟨q.side, pocket_piece hc hq, fun s h => ((outer_pocket hq).1 ((outer_iff_piece hc).2 h)).symm⟩

/-! ## Two neighbours -/

theorem noReverse_pasted {c c' : Curve} (hc : Good c) (h : Pasted c c' s) : NoReverse c c' :=
  noReverse_of_order fun _ ht _ ht' _ hu _ hu' e e' hlt =>
    common_order hc h (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self hu)
      (Ioo_subset_Icc_self hu') e e' hlt

/-! ## The fan -/

/-- Almost every fan: each ray is a simple chord, and each ray is pasted on the right of the rays before it. -/
theorem fan_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i) :
    ∀ᵐ c ∂fanLaw γ v, (∀ j, Good (c j)) ∧ ∀ i j, i < j → Pasted (c i) (c j) .right := by
  have := S13F.prob_fan hγ (∑ i, v i)
  have hx := S13F.pos_mem hv
  have hF : Measurable fun (h : HField) (j : Fin n) => S13F.ray γ (∑ i, v i) (S13F.pos v j) h :=
    measurable_pi_iff.2 fun j => S13F.measurable_ray hγ (hx j)
  rw [S13F.fanLaw_eq, S13F.raysLaw]
  refine (ae_all_iff.2 fun j => ?_).and (ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_)
  · refine ae_of_ae_map (f := fun c : Fin n → Curve => c j) (p := Good) (measurable_pi_apply j).aemeasurable ?_
    rw [Measure.map_map (measurable_pi_apply j) hF]
    show ∀ᵐ c ∂(fanData γ (∑ i, v i)).law.map (S13F.ray γ (∑ i, v i) (S13F.pos v j)), Good c
    rw [(S13F.ray_law hγ (hx j)).2]
    filter_upwards [(S12G.chord_geometry (S13F.flowing_sq hγ) (l := S13F.pos v j - 2) (r := ∑ i, v i - S13F.pos v j - 2)
      (by linarith [(hx j).1]) (by linarith [(hx j).2])).1] with c hc
    exact ⟨hc.simple, hc.chord⟩
  · by_cases hij : i < j
    swap
    · exact ae_of_all _ fun _ h => (hij h).elim
    have hm := (((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (N5_3.measurable_ordinary_pasted .right) :
      MeasurableSet {c : Fin n → Curve | (c i, c j) ∈ _})
    have h := (ae_map_iff hF.aemeasurable hm).2
      (S13F.ae_ordinary hγ (hx i) hx .right j (S13F.pos_strictMono hv hij))
    exact h.mono fun c hc _ => hc.2.2

/-- **13.C, first half: geometry of the walls** (`17-splits.tex` 4 to 15, 17 to 65; `16-inverse.tex` 148 to 173): `S13C1.walls_geometry`.
For almost every fan with positive weights: (1) the two walls of each sector are good, so 13.C0 applies; (2) for each single ray, every component of
its complement is a piece of exactly one of the two sides; (3) these pieces are the components (`Pocket`) of 12.G, with the same side and the same
two times. -/
theorem walls_geometry {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i) :
    ∀ᵐ c ∂fanLaw γ v, (∀ i, S13C0.GoodWalls (walls i c)) ∧
      ∀ j, (∀ U, IsComp (half \ (c j).trace) U → ∃! s : Side, ∃ p, IsPiece half (walls (sideOf s) fun _ : Fin 1 => c j) p ∧ p.U = U) ∧
        (∀ (s : Side) (p : Piece), IsPiece half (walls (sideOf s) fun _ : Fin 1 => c j) p →
          ∃ q : Pocket, q.ofChord (c j) ∧ q.side = s ∧ onSphere q.dom = p.U ∧ q.first = p.a s.opp ∧ q.last = p.b s.opp) ∧
        ∀ q : Pocket, q.ofChord (c j) → ∃ p : Piece, IsPiece half (walls (sideOf q.side) fun _ : Fin 1 => c j) p ∧ p.U = onSphere q.dom ∧
          p.a q.side.opp = q.first ∧ p.b q.side.opp = q.last := by
  filter_upwards [fan_good hγ v hv] with c ⟨h1, h2⟩
  exact ⟨goodWalls_walls (fun j => (h1 j).1) (fun j => outwards (h1 j)) fun j j' h =>
      noReverse_pasted (h1 j) (h2 j j' (Fin.lt_def.2 (by omega))),
    fun j => ⟨fun _ hU => comp_side (h1 j) hU, fun _ _ hp => piece_pocket_times (h1 j) hp,
      fun _ hq => pocket_piece_times (h1 j) hq⟩⟩

end MoT.S13C1
