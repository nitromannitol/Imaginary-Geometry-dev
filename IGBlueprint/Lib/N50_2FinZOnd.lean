import IGBlueprint.Lib.N50_2FinZDsk
import IGBlueprint.Lib.N10_7FinRay

/-!
# Node 50.2, step `LastStep`: the disks at `p`, all properties

`Hub.exists_disk`: every disk of `p` has a scaled lens at the walls of `p`. `Hub.disk`: the properties of a lens at the walls. `Hub.onDisks`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_11Fin (line Alt properLine)
open IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)

variable {k : ℝ} {p : ℂ} {S : Set ℂ} {e e' : ℂ → PlaneRay} {x y : PlaneRay} {c : Contour} {T : ℂ → ℝ} {𝒱 : Ultrafilter ℂ} {D : ℤ} {U : Set ℂ}
  {s : Side}

theorem win_eq (l : Lens) (z : ℂ) : points (l.window z) = (fun a => Complex.exp a + z) '' points l.dom := by
  rw [N34_5FinPrj.points_window]; unfold Lens.physical; rw [image_image]

theorem win_chart {l : Lens} (hv : l.valid) (z : ℂ) : onSphere (l.window z) = l.chartAt z '' half := by
  show pt '' points _ = _
  rw [N34_5FinPrj.points_window, ← N34_5FinPrj.project_image hv, image_image, image_image]
  show _ = l.chartAt z '' (pt '' H)
  rw [image_image]
  exact image_congr fun ζ hζ => (N34_5FinPrj.chartAt_pt hv z hζ).symm

theorem win_same {l l' : Lens} (hv : l.valid) (hv' : l'.valid) {z z' : ℂ} (h : ∀ a ∈ closure half, l'.chartAt z' a = l.chartAt z a) :
    points (l'.window z') = points (l.window z) := by
  have h1 : pt '' points (l'.window z') = pt '' points (l.window z) := by
    have h2 := win_chart hv z
    have h3 := win_chart hv' z'
    unfold onSphere at h2 h3
    rw [h2, h3]
    exact image_congr fun a ha => h a (subset_closure ha)
  exact image_injective.2 OnePoint.coe_injective h1

theorem at_iff {E E' : PlaneRay} {d : ℤ} {l : Lens} : l.atWalls k (wl E E' d) s ↔
    l.incident (pr k E E' d 0 s).1 (pr k E E' d 0 s).2 ∧ l.calibrated (pr k E E' d 0 s).1 (pr k E E' d 0 s).2 := by
  rw [pr_zero]; rfl

theorem thr {e e' : ℂ → PlaneRay} {S : Set ℂ} (F : Full e e' S c T) {w : ℂ} (hw : w ∈ S) : c.through w = T w ∧ ∀ t, c.η t = w ↔ t = c.through w := by
  have h : c.η ⁻¹' {w} = {T w} := by
    ext t
    exact ⟨fun h => F.once w hw t h, fun h => by rw [mem_singleton_iff.1 h]; exact F.thru.val w hw⟩
  have h1 : c.through w = T w := by rw [Contour.through, h, csInf_singleton]
  exact ⟨h1, fun t => ⟨fun h2 => (F.once w hw t h2).trans h1.symm, fun h2 => by rw [h2, h1]; exact F.thru.val w hw⟩⟩

/-- **The block from two points**, both sides. -/
theorem ordered_two {e e' E E' : ℂ → PlaneRay} {S S' : Set ℂ} (F : Full e e' S c T) (F' : Full E E' S' c T) {w z : ℂ} (hw : w ∈ S) (hz : z ∈ S')
    {l₁ l₂ : Lens} (hw₁ : points (l₁.window w) = U) (hw₂ : points (l₂.window z) = U) (hV : Bornology.IsBounded U) (hVo : IsOpen U)
    (h1 : U ⊆ sd c (T w) s) (h2 : U ⊆ sd c (T z) s) (hch : ∀ a ∈ closure half, l₁.chartAt w a = l₂.chartAt z a)
    (ho : l₁.orderedBlock w (c.outward w s)) : l₂.orderedBlock z (c.outward z s) := by
  obtain ⟨t1, m1⟩ := thr F hw
  obtain ⟨t2, m2⟩ := thr F' hz
  cases s
  · rw [N48_4Fin.outward_bwc m1] at ho
    rw [N48_4Fin.outward_bwc m2]
    refine ordered_same (N48_4Fin.bwc_area F.area) (N48_4Fin.bwc_area F.area) hw₁ hw₂ hV hVo (σ := 2 * T z - 2 * T w) (fun t => ?_) (fun t ht => ?_) hch ho
    · show c.η (2 * c.through z - (t + (2 * T z - 2 * T w))) = c.η (2 * c.through w - t)
      rw [t1, t2]; congr 1; ring
    · rw [N48_4Fin.bwc_through m1, N48_4Fin.bwc_through m2, t1, t2]
      have ht : c.η (2 * c.through w - t) ∈ U := ht
      rw [t1] at ht
      have h3 : 2 * T w - t < T w := not_le.1 fun h => h1 ht ⟨_, h, rfl⟩
      have h4 : 2 * T w - t < T z := not_le.1 fun h => h2 ht ⟨_, h, rfl⟩
      exact iff_of_true (by linarith) (by linarith)
  · have er : ∀ v, c.outward v .right = c.side v .right := fun v => by
      unfold Contour.outward Side.select; exact ite_eq_right (by simp)
    rw [er] at ho ⊢
    refine ordered_same F.area F.area hw₁ hw₂ hV hVo (σ := 0) (fun t => by rw [add_zero]) (fun t ht => ?_) hch ho
    rw [t1, t2, add_zero]
    have h3 : T w < t := not_le.1 fun h => h1 ht ⟨_, h, rfl⟩
    have h4 : T z < t := not_le.1 fun h => h2 ht ⟨_, h, rfl⟩
    exact iff_of_true h3.le h4.le

variable (H : Hub k e e' S c T p x y D 𝒱)
include H

theorem Hub.bij (s : Side) : BijOn (fun a => Complex.exp a + p) ((pr k x y D 0 s).1.gapRegion (pr k x y D 0 s).2) (sd c (T p) s) := by
  have e1 : Function.update e p x p = x := Function.update_self _ _ _
  have e2 : Function.update e' p y p = y := Function.update_self _ _ _
  have := side_bij (k := k) H.W' (H.hD.trans (subset_insert _ _)) H.F' (mem_insert p S) (d := D) (by rw [e1, e2]; exact H.alt) s
  rwa [e1, e2] at this

theorem Hub.nx : N28_4Fin.Nice x ∧ N28_4Fin.Nice y := by
  have h1 := H.W'.nL p (mem_insert _ _)
  have h2 := H.W'.nR p (mem_insert _ _)
  rw [Function.update_self] at h1 h2
  exact ⟨h1, h2⟩

/-- **A bounded lens at the walls of `p`** for every disk. -/
theorem Hub.exists_disk (hU : IsComp (sd c (T p) s) U) : ∃ l : Lens, l.atWalls k (wl x y D) s ∧ l.scaled ∧ points (l.window p) = U ∧
    IsCompact (closure (points l.dom)) := by
  obtain ⟨w, hw, d', R, a1, a2, a3, h1, h2⟩ := H.pick hU
  obtain ⟨-, d2, d3⟩ := H.dsk w hw s d' a1
  rw [side_eq H.W H.hD H.F hw s] at d2
  obtain ⟨l, hl, -, hlw⟩ := d2 U h1
  obtain ⟨hc, -⟩ := d3 l hl
  have h3 := h2 w (by simp) (points l.dom) fun a ha => by rw [← hlw, win_eq]; exact ⟨a, ha, rfl⟩
  obtain ⟨l', hl', hch, hc'⟩ := a3.swing (z := w) (z' := p) (by ring) (at_iff.1 hl).1 hc (fun a ha => (h3 a ha).2.2) fun a ha => (h3 a ha).1
  obtain ⟨o1, o2, o3⟩ := pr_ok (k := k) H.nx.1 H.nx.2 H.alt 0 s
  obtain ⟨j, j1, j2, j3, j4⟩ := N40_4Fin.exists_occupied o1 o2 o3 (at_iff.1 hl').1
  refine ⟨j, at_iff.2 ⟨j1, j2⟩, j4, ?_, by rw [j3]; exact hc'⟩
  rw [win_eq, j3, ← win_eq, win_same hl.1.1 hl'.1.1 hch, hlw]

/-- **The properties of a lens at the walls of `p`.** -/
theorem Hub.disk {l : Lens} (hl : l.atWalls k (wl x y D) s) : IsCompact (closure (points l.dom)) ∧
    ChordChart (l.chartAt p) (onSphere (l.window p)) (translate p (expPacked l.entry)) (translate p (expPacked l.exit)) ∧
    IsComp (sd c (T p) s) (points (l.window p)) ∧ l.orderedBlock p (c.outward p s) := by
  obtain ⟨o1, o2, o3⟩ := pr_ok (k := k) H.nx.1 H.nx.2 H.alt 0 s
  have hb := H.bij s
  have hG : IsOpen ((pr k x y D 0 s).1.gapRegion (pr k x y D 0 s).2) := o1.line.sides.1.inter o2.line.sides.2.1
  have hC := (at_iff.1 hl).1.2.1
  have hU : IsComp (sd c (T p) s) (points (l.window p)) := by rw [win_eq]; exact comp_map (expc p) (expo p) hG hb hC
  -- the closure is compact
  have hc : IsCompact (closure (points l.dom)) := by
    obtain ⟨l', hl', -, hw', hc'⟩ := H.exists_disk hU
    rw [win_eq, win_eq] at hw'
    rwa [hb.injOn.image_eq_image_iff (comp_sub (at_iff.1 hl').1.2.1) (comp_sub hC) |>.1 hw'] at hc'
  obtain ⟨w, hw, d', R, a1, a2, a3, h1, h2⟩ := H.pick hU
  have h3 := h2 p (by simp) (points l.dom) fun a ha => by rw [win_eq]; exact ⟨a, ha, rfl⟩
  obtain ⟨l', hl', hch, hc'⟩ := a2.swing (z := p) (z' := w) (by ring) (at_iff.1 hl).1 hc (fun a ha => (h3 a ha).2.1) fun a ha => (h3 a ha).1
  obtain ⟨-, q2, -, q4⟩ := (H.dsk w hw s d' a1).2.2 l' hl'
  have hwin : points (l'.window w) = points (l.window p) := win_same hl.1.1 hl'.1.1 hch
  have hwin' : onSphere (l'.window w) = onSphere (l.window p) := by show pt '' points _ = pt '' points _; rw [hwin]
  refine ⟨hc, ⟨?_, rfl, rfl⟩, hU, ?_⟩
  · rw [← hwin']
    exact (N10_7Fin.chord_congr q2 fun a ha => (hch a ha).symm).1
  · have hbd : Bornology.IsBounded (points (l.window p)) := by
      rw [win_eq]
      exact (hc.image (expc p)).isBounded.subset (image_mono subset_closure)
    exact ordered_two H.F H.F' hw (mem_insert p S) hwin rfl hbd (l.window p).isOpen (comp_sub h1) (comp_sub hU) hch q4

/-- **The disks at the point `p`.** -/
theorem Hub.onDisks (s : Side) : c.onDisks k (wl x y D) p s := by
  have h1 : points (c.openSide p s) = sd c (T p) s := side_eq H.W' (H.hD.trans (subset_insert _ _)) H.F' (mem_insert p S) s
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · rw [← pr_zero, h1]; exact H.bij s
  · rw [h1]
    intro U hU
    obtain ⟨l, h2, h3, h4, -⟩ := H.exists_disk hU
    exact ⟨l, h2, h3, h4⟩
  · rw [h1]; exact H.disk hl

end IGBlueprint.Lib.N50_2Fin.LastZ
