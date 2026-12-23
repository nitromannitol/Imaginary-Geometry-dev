import IGBlueprint.Lib.N34_5FinAsmO
import IGBlueprint.Lib.N34_5FinAsmS
import IGBlueprint.Lib.N32_3FinKe
import IGBlueprint.Lib.N32_3FinWs
import IGBlueprint.Lib.N32_3FinSi
import IGBlueprint.Lib.N32_3FinSpC

/-!
# Node 34.5: the disk of a mark

`img_window`: the image of the half plane under the chart of a lens at `z`. `Geo.prj_act`: the target is visited after the mark
if and only if it is in the open future of the mark. `Fine.comp`, `Fine.prj_surv`: the disk of the mark is the component of the open future
which contains the target, and its translate is the survivor of the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5FinPrj

open IGBlueprint IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr sideStep)
open IGBlueprint.Lib.N29_5Fin (pk pk_mem packed_eq unpack_pk one_notMem_Diam neg_one_notMem_Diam)

section Lens

variable {l : Lens}

theorem expPacked_pk (w : ℂ) : expPacked (pt (pk w)) = pt (Complex.exp w) := by
  have h1 : pt (pk w) ≠ pt (-1) := fun h => neg_one_notMem_Diam (OnePoint.coe_injective h ▸ pk_mem w)
  have h2 : pt (pk w) ≠ pt 1 := fun h => one_notMem_Diam (OnePoint.coe_injective h ▸ pk_mem w)
  unfold expPacked
  rw [ite_eq_right h1, ite_eq_right h2, unpack_pk]

theorem chartAt_pt (hv : l.valid) (z : ℂ) {ζ : ℂ} (hζ : ζ ∈ H) : l.chartAt z (pt ζ) = pt (l.project ζ + z) := by
  show translate z (expPacked (l.chart (pt ζ))) = _
  rw [(N29_7Fin.lift_open hv hζ).2, expPacked_pk]
  rfl

theorem points_window (l : Lens) (z : ℂ) : points (l.window z) = (fun x => x + z) '' l.physical := by
  have h : IsOpen ((fun x => x + z) '' l.physical) := (Homeomorph.addRight z).isOpenMap _ (N29_7Fin.physical_open l)
  exact h.interior_eq

theorem project_image (hv : l.valid) : l.project '' H = l.physical := by
  rw [N29_7Fin.project_eq, image_comp, N29_8Lens.dom_image hv]; rfl

/-- **The image of the half plane under the chart at `z`.** -/
theorem img_window (hv : l.valid) (z : ℂ) : l.chartAt z '' half = pt '' points (l.window z) := by
  rw [points_window, ← project_image hv]
  show l.chartAt z '' (pt '' H) = _
  rw [image_image, image_image, image_image]
  exact image_congr fun ζ hζ => chartAt_pt hv z hζ

theorem window_connected (hv : l.valid) (z : ℂ) : IsConnected (points (l.window z)) := by
  rw [points_window]
  exact ((N29_8Lens.dom_connected hv).image _ Complex.continuous_exp.continuousOn).image _ (by fun_prop)

end Lens

section Geo

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {e : Inward}

/-- **The target is visited after the mark if and only if it is in the open future of the mark.** -/
theorem _root_.IGBlueprint.Lib.N34_5Fin.Geo.prj_act (G : Geo k q L R c) (hS : Sites q u) (j : ℕ) :
    c.through (q j) < c.through u ↔ u ∈ points (c.openSide (q j) .right) := by
  obtain ⟨E, E', W, F, -, -⟩ := G.world
  have hj := mem_range_self (f := q) j
  obtain ⟨d, hd⟩ := W.alt _ hj
  rw [(sideStep k E E' _ W hS.dy c _ F _ hj d hd).2.1, ← F.thru.lt _ hj _ hS.mem]
  exact ⟨fun h => rt_of_lt W hS.mem hj hd h, fun h => lt_of_rt W hS.mem hj hd h⟩

/-- The two sides of a mark are open, disjoint and cover the complement of the two rays. -/
theorem _root_.IGBlueprint.Lib.N34_5Fin.Geo.prj_disj (G : Geo k q L R c) (hS : Sites q u) (j : ℕ) :
    Disjoint (points (c.openSide (q j) .left)) (points (c.openSide (q j) .right)) := by
  obtain ⟨E, E', W, F, -, -⟩ := G.world
  have hj := mem_range_self (f := q) j
  obtain ⟨d, hd⟩ := W.alt _ hj
  obtain ⟨h1, h2, -, -, h3⟩ := sideStep k E E' _ W hS.dy c _ F _ hj d hd
  rwa [h1, h2]

/-- A calibrated lens of the future of a mark is a component of the open future. -/
theorem _root_.IGBlueprint.Lib.N34_5Fin.Geo.prj_comp (G : Geo k q L R c) (j : ℕ) {l : Lens} (hl : l.atWalls k (wls (L j) (R j)) .right) :
    IsComp (points (c.openSide (q j) .right)) (points (l.window (q j))) := by
  rcases le_or_gt k 2 with h | h
  · rw [((G.one h j).2 l hl).1]
    have h1 := window_connected hl.1.1 (q j)
    rw [((G.one h j).2 l hl).1] at h1
    obtain ⟨x, hx⟩ := h1.nonempty
    exact ⟨x, hx, (h1.isPreconnected.connectedComponentIn hx).symm⟩
  · exact ((G.many h j .right).2.2 l hl).2.2.1

theorem _root_.IGBlueprint.Lib.N34_5Fin.Fine.prj_comp (G : Geo k q L R c) (hF : Fine k u q L R c e) (j : ℕ) (h : c.through (q j) < c.through u) :
    IsComp (points (c.openSide (q j) .right)) (points ((lns k (L j) (R j) (q j) u).window (q j))) :=
  G.prj_comp j (hF.ident j h).1

/-- The survivor at a mark is the translate of the disk. -/
theorem _root_.IGBlueprint.Lib.N34_5Fin.Fine.prj_surv (hF : Fine k u q L R c e) (j : ℕ) (h : c.through (q j) < c.through u) :
    e.survivor (c.through (q j)) = {x | x + u ∈ points ((lns k (L j) (R j) (q j) u).window (q j))} := by
  obtain ⟨h1, h2, -, T, ⟨⟨hT, -⟩, -⟩, hE⟩ := hF.ident j h
  have hn := hF.contour.2.2.2.2.2.1 (e.A (c.through (q j)))
  have e1 := img_window h1.1.1 (q j)
  rw [← hE.image_eq, image_comp, image_comp, hT.1.2.2.1.image_eq, hn.1.2.2.1.image_eq] at e1
  ext x
  have e2 : translate u (pt x) = pt (x + u) := rfl
  constructor
  · intro hx
    have h3 : translate u (pt x) ∈ pt '' points ((lns k (L j) (R j) (q j) u).window (q j)) :=
      e1 ▸ mem_image_of_mem _ (mem_image_of_mem _ hx)
    obtain ⟨y, hy, he⟩ := h3
    have h4 : y = x + u := OnePoint.coe_injective he
    exact mem_ofPred_eq ▸ (h4 ▸ hy)
  · intro hx
    have h3 : pt (x + u) ∈ translate u '' onSphere (e.U (e.A (c.through (q j)))) := by
      rw [e1]; exact mem_image_of_mem _ hx
    obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := h3
    have : y + u = x + u := OnePoint.coe_injective he
    rw [← add_right_cancel this]; exact hy

end Geo

end IGBlueprint.Lib.N34_5FinPrj
