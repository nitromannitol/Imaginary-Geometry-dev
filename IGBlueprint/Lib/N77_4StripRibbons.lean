import IGBlueprint.Lib.N77_4Band
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.S77SupportData

/-!
`strip_ribbons` of node 77.4: two ribbons in the sphere about the images of a strip pair. The strip chart and the strip
pair of the statement are written out as hypotheses. The tubes in the strip are those of `N77_4Band.two_tubes`, but with
the heights of the four outer arcs chosen so that no corner is sent to the image of an end of the two arcs.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology InteractingSLE InteractingSLE.Foundations.ThetaCurve
open scoped Topology Real

namespace IGBlueprint.Lib.N77_4StripRibbons

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N77_4Band
open IGBlueprint.Lib.N77_4Narrow

/-- A line below its translate by one period is below all later translates. -/
private theorem run_eq_iccExtend' (c : Curve) : c.run = IccExtend (zero_le_one' ℝ) c.rep := by
  funext t
  unfold Curve.run
  by_cases h : t ∈ unitInterval
  · rw [dif_pos h, IccExtend_of_mem _ _ h]
  · rw [dif_neg h]
    by_cases h0 : t < 0
    · rw [if_pos h0, IccExtend_of_le_left _ _ h0.le]; rfl
    · have h1 : 1 ≤ t := le_of_lt (lt_of_not_ge fun h1 => h ⟨le_of_not_gt h0, h1⟩)
      rw [if_neg h0, IccExtend_of_right_le _ _ h1]; rfl

private theorem continuous_run' (c : Curve) : Continuous c.run := by
  rw [run_eq_iccExtend']; exact c.rep.continuous.Icc_extend'

private theorem periods {m y0 y1 T : ℝ} {f : ℝ → ℂ} (hm : 0 < m)
    (h : Lt m y0 y1 (y0 + T) (y1 + T) f (fun t => f t + (T : ℂ) * Complex.I)) {a b : ℤ} (hab : a ≤ b) :
    downSet (fun t => f t + ((T * a : ℝ) : ℂ) * Complex.I) ⊆
        downSet (fun t => f t + ((T * b : ℝ) : ℂ) * Complex.I) ∧
      upSet (fun t => f t + ((T * b : ℝ) : ℂ) * Complex.I) ⊆
        upSet (fun t => f t + ((T * a : ℝ) : ℂ) * Complex.I) := by
  induction b, hab using Int.le_induction with
  | base => exact ⟨Subset.rfl, Subset.rfl⟩
  | succ n _ ih =>
    have s := h.shift (T * n)
    have e : (fun t => f t + (T : ℂ) * Complex.I + ((T * n : ℝ) : ℂ) * Complex.I) =
        (fun t => f t + ((T * ((n + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
      funext t; push_cast; ring
    rw [e] at s
    exact ⟨ih.1.trans (s.down_mono hm), (s.up_mono hm).trans ih.2⟩

/-- `two_tubes` with the heights of the outer arcs chosen in prescribed dense sets. -/
theorem two_tubes_good {m T : ℝ} (hm : 0 < m) {x0 x1 y0 y1 : ℝ} {X Y : Curve}
    (hX : Cross m x0 x1 X) (hY : Cross m y0 y1 Y) (h0 : x0 < y0) (h1 : x1 < y1)
    (h0' : y0 < x0 + T) (h1' : y1 < x1 + T)
    (d1 : Disjoint (range (lineOf X)) (range (lineOf Y)))
    (d2 : Disjoint (range (lineOf Y)) (range (fun t => lineOf X t + (T : ℂ) * Complex.I)))
    {G0 G1 : ℝ → Prop} (g0 : ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, G0 y)
    (g1 : ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, G1 y) :
    ∃ (F : SphereMap) (V U E : Set Sph) (G : SphereMap) (W Z E' : Set Sph),
      N77_4Band.Tube m X F V U E ∧ N77_4Band.Tube m Y G W Z E' ∧
      (∃ (c1 c2 : Curve) (f1 f2 : ℝ → ℂ) (u0 u1 v0 v1 : ℝ), Below m u0 u1 v0 v1 c1 c2 f1 f2 ∧
        G0 u0 ∧ G1 u1 ∧ G0 v0 ∧ G1 v1 ∧ U = pt '' Band m f1 f2 ∧ E = pt '' flanks m u0 v0 u1 v1) ∧
      (∃ (c1 c2 : Curve) (f1 f2 : ℝ → ℂ) (u0 u1 v0 v1 : ℝ), Below m u0 u1 v0 v1 c1 c2 f1 f2 ∧
        G0 u0 ∧ G1 u1 ∧ G0 v0 ∧ G1 v1 ∧ Z = pt '' Band m f1 f2 ∧ E' = pt '' flanks m u0 v0 u1 v1) ∧
      (∀ j : ℤ, Disjoint U (OnePoint.map (fun w : ℂ => w + (T : ℂ) * (j : ℂ) * Complex.I) '' Z)) ∧
      (∀ j : ℤ, j ≠ 0 →
        Disjoint U (OnePoint.map (fun w : ℂ => w + (T : ℂ) * (j : ℂ) * Complex.I) '' U) ∧
        Disjoint Z (OnePoint.map (fun w : ℂ => w + (T : ℂ) * (j : ℂ) * Complex.I) '' Z)) := by
  have LX := line_of hm hX
  have LY := line_of hm hY
  have XY : Lt m x0 x1 y0 y1 (lineOf X) (lineOf Y) := ⟨LX.wall hm, LY.wall hm, h0, h1, d1⟩
  have YX : Lt m y0 y1 (x0 + T) (x1 + T) (lineOf Y) (fun t => lineOf X t + (T : ℂ) * Complex.I) :=
    ⟨LY.wall hm, (LX.wall hm).shift T, h0', h1', d2⟩
  obtain ⟨y0c2, hy0c2, g0c2⟩ := g0 _ _ XY.h0
  obtain ⟨y1c2, hy1c2, g1c2⟩ := g1 _ _ XY.h1
  obtain ⟨c2, Lc2, Xc2, c2Y⟩ := between hm XY hy0c2 hy1c2
  obtain ⟨y0e1, hy0e1, g0e1⟩ := g0 _ _ c2Y.h0
  obtain ⟨y1e1, hy1e1, g1e1⟩ := g1 _ _ c2Y.h1
  obtain ⟨e1, Le1, c2e1, e1Y⟩ := between hm c2Y hy0e1 hy1e1
  obtain ⟨y0e2, hy0e2, g0e2⟩ := g0 _ _ YX.h0
  obtain ⟨y1e2, hy1e2, g1e2⟩ := g1 _ _ YX.h1
  obtain ⟨e2, Le2, Ye2, e2X⟩ := between hm YX hy0e2 hy1e2
  have back : Lt m (y0e2 + -T) (y1e2 + -T) x0 x1 (fun t => lineOf e2 t + ((-T : ℝ) : ℂ) * Complex.I) (lineOf X) := by
    have s := e2X.shift (-T)
    have e : (fun t => lineOf X t + (T : ℂ) * Complex.I + ((-T : ℝ) : ℂ) * Complex.I) = lineOf X := by
      funext t; push_cast; ring
    rw [e, add_neg_cancel_right, add_neg_cancel_right] at s
    exact s
  obtain ⟨y0c1, hy0c1, g0c1⟩ := g0 _ _ back.h0
  obtain ⟨y1c1, hy1c1, g1c1⟩ := g1 _ _ back.h1
  obtain ⟨c1, Lc1, e2c1, c1X⟩ := between hm back hy0c1 hy1c1
  obtain ⟨y0d1', hy0d1', g0d1'⟩ := g0 _ _ c1X.h0
  obtain ⟨y1d1', hy1d1', g1d1'⟩ := g1 _ _ c1X.h1
  obtain ⟨d1', Ld1, c1d1, d1X⟩ := between hm c1X hy0d1' hy1d1'
  obtain ⟨y0d2', hy0d2', g0d2'⟩ := g0 _ _ Xc2.h0
  obtain ⟨y1d2', hy1d2', g1d2'⟩ := g1 _ _ Xc2.h1
  obtain ⟨d2', Ld2, Xd2, d2c2⟩ := between hm Xc2 hy0d2' hy1d2'
  obtain ⟨y0p1, hy0p1, g0p1⟩ := g0 _ _ e1Y.h0
  obtain ⟨y1p1, hy1p1, g1p1⟩ := g1 _ _ e1Y.h1
  obtain ⟨p1, Lp1, e1p1, p1Y⟩ := between hm e1Y hy0p1 hy1p1
  obtain ⟨y0p2, hy0p2, g0p2⟩ := g0 _ _ Ye2.h0
  obtain ⟨y1p2, hy1p2, g1p2⟩ := g1 _ _ Ye2.h1
  obtain ⟨p2, Lp2, Yp2, p2e2⟩ := between hm Ye2 hy0p2 hy1p2
  have c1c2 := c1X.trans Xc2 hm
  have e1e2 := e1Y.trans Ye2 hm
  have below : ∀ {a0 a1 b0 b1 : ℝ} {c c' : Curve}, Line m a0 a1 c (lineOf c) →
      Line m b0 b1 c' (lineOf c') → Lt m a0 a1 b0 b1 (lineOf c) (lineOf c') →
      Below m a0 a1 b0 b1 c c' (lineOf c) (lineOf c') :=
    fun a b h => ⟨a, b, h.h0, h.h1, h.disj⟩
  obtain ⟨F, hF⟩ := ribbon hm (below Lc1 Ld1 c1d1) (below Ld1 LX d1X) (below LX Ld2 Xd2)
    (below Ld2 Lc2 d2c2) (below Lc1 Lc2 c1c2)
  obtain ⟨G, hG⟩ := ribbon hm (below Le1 Lp1 e1p1) (below Lp1 LY p1Y) (below LY Lp2 Yp2)
    (below Lp2 Le2 p2e2) (below Le1 Le2 e1e2)
  -- translates of the outer lines
  have unshift : ∀ (f : ℝ → ℂ), (fun t => f t + ((T * ((0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) = f := by
    intro f; funext t; simp
  have one : ∀ (f : ℝ → ℂ), (fun t => f t + ((T * ((1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      fun t => f t + (T : ℂ) * Complex.I := by
    intro f; funext t; simp
  have neg : ∀ (f : ℝ → ℂ), (fun t => f t + ((T * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      fun t => f t + ((-T : ℝ) : ℂ) * Complex.I := by
    intro f; funext t; simp
  -- `e2 < D c1`
  have e2Dc1 := e2c1.shift T
  have back' : (fun t => lineOf e2 t + ((-T : ℝ) : ℂ) * Complex.I + (T : ℂ) * Complex.I) =
      lineOf e2 := by
    funext t; push_cast; ring
  rw [back'] at e2Dc1
  simp only [neg_add_cancel_right, add_neg_cancel_right] at e2Dc1
  have c1e1 := c1c2.trans c2e1 hm
  have c2e2 := c2e1.trans e1e2 hm
  have c2Dc1 := c2e2.trans e2Dc1 hm
  have c1Dc1 := c1c2.trans c2Dc1 hm
  have Dc1Dc2 := c1c2.shift T
  have Dc1De1 := c1e1.shift T
  have c2Dc2 := c2Dc1.trans Dc1Dc2 hm
  have e2De1 := e2Dc1.trans Dc1De1 hm
  have e1De1 := e1e2.trans e2De1 hm
  have De1De2 := e1e2.shift T
  have e2De2 := e2De1.trans De1De2 hm
  have Pc1 := fun a b (h : a ≤ b) => periods hm (T := T) c1Dc1 (a := a) (b := b) h
  have Pc2 := fun a b (h : a ≤ b) => periods hm (T := T) c2Dc2 (a := a) (b := b) h
  have Pe1 := fun a b (h : a ≤ b) => periods hm (T := T) e1De1 (a := a) (b := b) h
  have Pe2 := fun a b (h : a ≤ b) => periods hm (T := T) e2De2 (a := a) (b := b) h
  -- a point of a translated band
  have tr : ∀ (j : ℤ) (S Q : Set ℂ) (x : Sph), x ∈ pt '' S →
      x ∈ OnePoint.map (fun w : ℂ => w + (T : ℂ) * (j : ℂ) * Complex.I) '' (pt '' Q) →
      ∃ w ∈ Q, w + ((T * j : ℝ) : ℂ) * Complex.I ∈ S := by
    rintro j S Q x ⟨z, hz, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, e⟩
    refine ⟨w, hw, ?_⟩
    have : w + (T : ℂ) * (j : ℂ) * Complex.I = z := OnePoint.coe_injective e
    have e' : w + ((T * j : ℝ) : ℂ) * Complex.I = z := by rw [← this]; push_cast; ring
    rw [e']; exact hz
  have up : ∀ {a0 a1 : ℝ} {f : ℝ → ℂ}, N77_4Band.Wall m a0 a1 f → ∀ (j : ℤ) {w : ℂ}, w ∈ upSet f →
      w + ((T * j : ℝ) : ℂ) * Complex.I ∈ upSet (fun t => f t + ((T * j : ℝ) : ℂ) * Complex.I) :=
    fun h j _ hw => (h.shift_sides _ _).1.2 hw
  have down : ∀ {a0 a1 : ℝ} {f : ℝ → ℂ}, N77_4Band.Wall m a0 a1 f → ∀ (j : ℤ) {w : ℂ}, w ∈ downSet f →
      w + ((T * j : ℝ) : ℂ) * Complex.I ∈ downSet (fun t => f t + ((T * j : ℝ) : ℂ) * Complex.I) :=
    fun h j _ hw => (h.shift_sides _ _).2.2 hw
  have no : ∀ {a0 a1 : ℝ} {f : ℝ → ℂ}, N77_4Band.Wall m a0 a1 f → ∀ (j : ℤ) {z : ℂ},
      z ∈ upSet (fun t => f t + ((T * j : ℝ) : ℂ) * Complex.I) →
      z ∈ downSet (fun t => f t + ((T * j : ℝ) : ℂ) * Complex.I) → False :=
    fun h j _ a b => (h.shift _).disj.le_bot ⟨a, b⟩
  -- `D⁻¹ c2 < c1` and `D⁻¹ e2 < e1`
  have bk : ∀ {a0 a1 b0 b1 : ℝ} {f g : ℝ → ℂ},
      Lt m a0 a1 (b0 + T) (b1 + T) f (fun t => g t + (T : ℂ) * Complex.I) →
      upSet g ⊆ upSet (fun t => f t + ((T * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro a0 a1 b0 b1 f g h
    have s := h.shift (-T)
    have e : (fun t => g t + (T : ℂ) * Complex.I + ((-T : ℝ) : ℂ) * Complex.I) = g := by
      funext t; push_cast; ring
    rw [e] at s
    rw [neg]
    exact s.up_mono hm
  refine ⟨F, _, _, _, G, _, _, _, hF, hG,
    ⟨_, _, _, _, _, _, _, _, below Lc1 Lc2 c1c2, g0c1, g1c1, g0c2, g1c2, rfl, rfl⟩,
    ⟨_, _, _, _, _, _, _, _, below Le1 Le2 e1e2, g0e1, g1e1, g0e2, g1e2, rfl, rfl⟩,
    fun j => ?_, fun j hj => ⟨?_, ?_⟩⟩
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨w, hw, hz⟩ := tr j _ _ x hx hx'
    rcases le_or_gt 0 j with k | k
    · have a := c2e1.down_mono hm hz.1.2
      have b := (Pe1 0 j k).1 (by rw [unshift]; exact a)
      exact no (Le1.wall hm) j (up (Le1.wall hm) j hw.1.1) b
    · have a := e2c1.up_mono hm hz.1.1
      rw [← neg] at a
      have b := (Pe2 j (-1) (by omega)).2 a
      exact no (Le2.wall hm) j b (down (Le2.wall hm) j hw.1.2)
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨w, hw, hz⟩ := tr j _ _ x hx hx'
    rcases lt_or_gt_of_ne hj with k | k
    · have a := bk (g := lineOf c1) c2Dc1 hz.1.1
      have b := (Pc2 j (-1) (by omega)).2 a
      exact no (Lc2.wall hm) j b (down (Lc2.wall hm) j hw.1.2)
    · have a := c2Dc1.down_mono hm hz.1.2
      have b := (Pc1 1 j (by omega)).1 (by rw [one]; exact a)
      exact no (Lc1.wall hm) j (up (Lc1.wall hm) j hw.1.1) b
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨w, hw, hz⟩ := tr j _ _ x hx hx'
    rcases lt_or_gt_of_ne hj with k | k
    · have e2e1 : Lt m _ _ _ _ (lineOf e2) (fun t => lineOf e1 t + (T : ℂ) * Complex.I) := e2De1
      have a := bk (g := lineOf e1) e2e1 hz.1.1
      have b := (Pe2 j (-1) (by omega)).2 a
      exact no (Le2.wall hm) j b (down (Le2.wall hm) j hw.1.2)
    · have a := e2De1.down_mono hm hz.1.2
      have b := (Pe1 1 j (by omega)).1 (by rw [one]; exact a)
      exact no (Le1.wall hm) j (up (Le1.wall hm) j hw.1.1) b

/-- What is used of the strip chart. -/
structure Ch (A D : Curve) (m : ℝ) (φ : ℂ → Sph) : Prop where
  pos : 0 < m
  cont : ContinuousOn φ {z : ℂ | z.re ∈ Icc 0 m}
  periodic : ∀ z, φ (z + (fullTurn : ℂ) * Complex.I) = φ z
  onto : φ '' {z : ℂ | z.re ∈ Ioo 0 m} =
    ((connectedComponentIn A.traceᶜ pole)ᶜ ∪ (connectedComponentIn D.traceᶜ (pt 0))ᶜ)ᶜ
  deck : ∀ z ∈ {z : ℂ | z.re ∈ Ioo 0 m}, ∀ w ∈ {z : ℂ | z.re ∈ Ioo 0 m}, φ z = φ w →
    ∃ k : ℤ, w = z + (k : ℂ) * ((fullTurn : ℂ) * Complex.I)
  left : φ '' {z : ℂ | z.re = 0} = frontier (connectedComponentIn A.traceᶜ pole)ᶜ
  right : φ '' {z : ℂ | z.re = m} = frontier (connectedComponentIn D.traceᶜ (pt 0))ᶜ
  light : ∀ p, IsTotallyDisconnected ({z : ℂ | z.re ∈ Icc 0 m} ∩ φ ⁻¹' {p})
  holo : ∀ z ∈ {z : ℂ | z.re ∈ Ioo 0 m}, DifferentiableAt ℂ (fun w => value (φ w)) z
  hdis : Disjoint (connectedComponentIn A.traceᶜ pole)ᶜ (connectedComponentIn D.traceᶜ (pt 0))ᶜ

section
variable {A D : Curve} {m : ℝ} {φ : ℂ → Sph}

private theorem isOpen_strip : IsOpen {z : ℂ | z.re ∈ Ioo 0 m} :=
  isOpen_Ioo.preimage Complex.continuous_re

private theorem isClosed_strip : IsClosed {z : ℂ | z.re ∈ Icc 0 m} :=
  isClosed_Icc.preimage Complex.continuous_re

private theorem convex_strip : Convex ℝ {z : ℂ | z.re ∈ Icc 0 m} :=
  (convex_Icc 0 m).linear_preimage Complex.reCLM.toLinearMap

private theorem convex_openStrip : Convex ℝ {z : ℂ | z.re ∈ Ioo 0 m} :=
  (convex_Ioo 0 m).linear_preimage Complex.reCLM.toLinearMap

private theorem strip_sub : {z : ℂ | z.re ∈ Ioo 0 m} ⊆ {z : ℂ | z.re ∈ Icc 0 m} :=
  fun _ h => Ioo_subset_Icc_self h

private theorem isClosed_trace (c : Curve) : IsClosed c.trace :=
  (isCompact_Icc.image (continuous_run' c)).isClosed

private theorem frontier_fill {c : Set Sph} (hc : IsClosed c) (x : Sph) :
    frontier (connectedComponentIn cᶜ x)ᶜ ⊆ c := by
  intro y hy
  rw [frontier_compl] at hy
  by_contra h
  have hC : IsOpen (connectedComponentIn cᶜ x) := hc.isOpen_compl.connectedComponentIn
  have hD : IsOpen (connectedComponentIn cᶜ y) := hc.isOpen_compl.connectedComponentIn
  obtain ⟨z, hzD, hzC⟩ := mem_closure_iff.1 hy.1 _ hD (mem_connectedComponentIn h)
  have e : connectedComponentIn cᶜ x = connectedComponentIn cᶜ y := by
    rw [connectedComponentIn_eq hzC, connectedComponentIn_eq hzD]
  apply hy.2
  rw [hC.interior_eq, e]
  exact mem_connectedComponentIn h

private theorem sub_fill (c : Set Sph) (x : Sph) : c ⊆ (connectedComponentIn cᶜ x)ᶜ :=
  fun _ h h' => connectedComponentIn_subset _ _ h' h

theorem wall_left (h : Ch A D m φ) {z : ℂ} (hz : z.re = 0) :
    φ z ∈ frontier (connectedComponentIn A.traceᶜ pole)ᶜ := by
  rw [← h.left]; exact mem_image_of_mem _ hz

theorem wall_right (h : Ch A D m φ) {z : ℂ} (hz : z.re = m) :
    φ z ∈ frontier (connectedComponentIn D.traceᶜ (pt 0))ᶜ := by
  rw [← h.right]; exact mem_image_of_mem _ hz

theorem wall_mem (h : Ch A D m φ) {z : ℂ} (hz : z.re = 0 ∨ z.re = m) : φ z ∈ A.trace ∪ D.trace := by
  rcases hz with e | e
  · exact Or.inl (frontier_fill (isClosed_trace A) pole (wall_left h e))
  · exact Or.inr (frontier_fill (isClosed_trace D) (pt 0) (wall_right h e))

theorem walls_ne (h : Ch A D m φ) {z w : ℂ} (hz : z.re = 0) (hw : w.re = m) : φ z ≠ φ w := by
  intro e
  have hA : IsClosed (connectedComponentIn A.traceᶜ pole)ᶜ :=
    (isClosed_trace A).isOpen_compl.connectedComponentIn.isClosed_compl
  have hD : IsClosed (connectedComponentIn D.traceᶜ (pt 0))ᶜ :=
    (isClosed_trace D).isOpen_compl.connectedComponentIn.isClosed_compl
  have a := hA.frontier_subset (wall_left h hz)
  have b := hD.frontier_subset (wall_right h hw)
  rw [← e] at b
  exact h.hdis.le_bot ⟨a, b⟩

theorem inner_notMem (h : Ch A D m φ) {z : ℂ} (hz : z.re ∈ Ioo 0 m) : φ z ∉ A.trace ∪ D.trace := by
  have : φ z ∈ φ '' {z : ℂ | z.re ∈ Ioo 0 m} := mem_image_of_mem _ hz
  rw [h.onto] at this
  rintro (a | a)
  · exact this (Or.inl (sub_fill _ _ a))
  · exact this (Or.inr (sub_fill _ _ a))

/-- The chart is finite inside the strip. -/
theorem fin (h : Ch A D m φ) {z : ℂ} (hz : z.re ∈ Ioo 0 m) : φ z = pt (value (φ z)) := by
  have hne : φ z ≠ pole := by
    intro e
    have hc : ContinuousAt φ z :=
      (h.cont.mono strip_sub).continuousAt (isOpen_strip.mem_nhds hz)
    have hv : Tendsto (fun w => value (φ w)) (𝓝[≠] z) (𝓝 0) := by
      have := (h.holo z hz).continuousAt.tendsto
      rw [e] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hK : IsClosed (pt '' closedBall (0 : ℂ) 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
    have h1 : ∀ᶠ w in 𝓝[≠] z, φ w ∉ pt '' closedBall (0 : ℂ) 1 := by
      refine nhdsWithin_le_nhds (hc.eventually (hK.isOpen_compl.mem_nhds ?_))
      rw [e]; rintro ⟨v, -, hv'⟩; exact OnePoint.coe_ne_infty v hv'
    have h2 : ∀ᶠ w in 𝓝[≠] z, φ w ≠ pole := by
      have hb : ∀ᶠ w in 𝓝 z, w ∈ ball z 1 ∧ w ∈ {z : ℂ | z.re ∈ Ioo 0 m} :=
        (show ∀ᶠ w in 𝓝 z, w ∈ ball z 1 from ball_mem_nhds _ one_pos).and (isOpen_strip.mem_nhds hz)
      filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with w hw hwz ew
      obtain ⟨k, hk⟩ := h.deck z hz w hw.2 (e.trans ew.symm)
      have hd := mem_ball.1 hw.1
      rw [hk, dist_eq_norm, add_sub_cancel_left] at hd
      have hn : ‖(k : ℂ) * ((fullTurn : ℂ) * Complex.I)‖ = |(k : ℝ)| * (2 * π) := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
          Real.norm_of_nonneg (by unfold fullTurn; positivity)]
        rfl
      rw [hn] at hd
      rcases eq_or_ne k 0 with k0 | k0
      · apply hwz
        rw [hk, k0]; simp
      · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs k0
        nlinarith [Real.pi_gt_three]
    have h3 : ∀ᶠ w in 𝓝[≠] z, ‖value (φ w)‖ < 1 := by
      have := hv.norm
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    obtain ⟨w, ⟨a, b⟩, c⟩ := ((h1.and h2).and h3).exists
    obtain ⟨v, hv'⟩ := OnePoint.ne_infty_iff_exists.1 b
    refine a ⟨v, ?_, hv'⟩
    rw [← hv'] at c
    rw [mem_closedBall_zero_iff]
    exact c.le
  obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hne
  rw [← hv]; rfl

/-- The chart is an open map on the open strip. -/
theorem open_img (h : Ch A D m φ) {W : Set ℂ} (hW : IsOpen W) (hs : W ⊆ {z : ℂ | z.re ∈ Ioo 0 m}) :
    IsOpen (φ '' W) := by
  have han : AnalyticOnNhd ℂ (fun w => value (φ w)) {z : ℂ | z.re ∈ Ioo 0 m} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (h.holo z hz).differentiableWithinAt) isOpen_strip
  rcases han.is_constant_or_isOpen convex_openStrip.isPreconnected with ⟨c, hc⟩ | ho
  · exfalso
    set a : ℂ := ((m / 2 : ℝ) : ℂ) with ha
    have m1 : a ∈ {z : ℂ | z.re ∈ Ioo 0 m} := by
      show a.re ∈ Ioo 0 m
      rw [ha, Complex.ofReal_re]; constructor <;> linarith [h.pos]
    have m2 : a + Complex.I ∈ {z : ℂ | z.re ∈ Ioo 0 m} := by
      show (a + Complex.I).re ∈ Ioo 0 m
      rw [Complex.add_re, Complex.I_re, add_zero]; exact m1
    have e : φ a = φ (a + Complex.I) := by
      rw [fin h m1, fin h m2, hc _ m1, hc _ m2]
    obtain ⟨k, hk⟩ := h.deck a m1 _ m2 e
    have := congrArg Complex.im (add_left_cancel hk)
    have h2 : (1 : ℝ) = (k : ℝ) * (2 * π) := by
      simpa [fullTurn] using this
    rcases lt_trichotomy k 0 with k0 | k0 | k0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt k0
      nlinarith [Real.pi_pos]
    · rw [k0] at h2; simp at h2
    · have : (1 : ℝ) ≤ k := by exact_mod_cast k0
      nlinarith [Real.pi_gt_three]
  · have e : φ '' W = pt '' ((fun w => value (φ w)) '' W) := by
      rw [image_image]
      exact image_congr fun z hz => fin h (hs hz)
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (ho W hs hW)

private theorem isOpen_sBall (x : Sph) (r : ℝ) : IsOpen (sBall x r) :=
  isOpen_lt (N15_1.continuous_sdist x) continuous_const

private theorem sBall_sub {O : Set Sph} (hO : IsOpen O) {x : Sph} (hx : x ∈ O) :
    ∃ ε > 0, sBall x ε ⊆ O := by
  rcases Oᶜ.eq_empty_or_nonempty with e | ne
  · exact ⟨1, one_pos, fun y _ => by rw [compl_empty_iff.1 e]; trivial⟩
  obtain ⟨y, hy, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn ne
    (N15_1.continuous_sdist x).continuousOn
  refine ⟨sdist x y, N15_1.sdist_pos fun e => hy (e ▸ hx), fun z hz => ?_⟩
  by_contra c
  exact (lt_irrefl _) ((isMinOn_iff.1 hmin z c).trans_lt hz)

/-- Near a point of the closed strip, a small component of the complement of the two curves is the image of a connected
set near that point. -/
theorem lift (h : Ch A D m φ) {w : ℂ} (hw : w ∈ {z : ℂ | z.re ∈ Icc 0 m}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∃ ρ > 0, ∀ y ∈ {z : ℂ | z.re ∈ Ioo 0 m}, dist y w < ρ → ∃ C' : Set ℂ,
      IsPreconnected C' ∧ y ∈ C' ∧ C' ⊆ {z : ℂ | z.re ∈ Ioo 0 m} ∩ ball w δ ∧
        connectedComponentIn (sBall (φ w) ε \ (A.trace ∪ D.trace)) (φ y) ⊆ φ '' C' := by
  set d := min δ 1 with hd
  have d0 : 0 < d := lt_min hδ one_pos
  have d1 : d ≤ 1 := min_le_right _ _
  set S : Set ℂ := {z : ℂ | z.re ∈ Icc 0 m} with hS
  set Tn : ℕ → Set ℂ := fun n => S ∩ φ ⁻¹' {x | sdist (φ w) x ≤ 1 / ((n : ℝ) + 1)} with hTn
  have hTc : ∀ n, IsClosed (Tn n) := fun n =>
    h.cont.preimage_isClosed_of_isClosed isClosed_strip
      (isClosed_le (N15_1.continuous_sdist _) continuous_const)
  set K : ℕ → Set ℂ := fun n => Tn n ∩ closedBall w 1 with hK
  have hKc : ∀ n, IsCompact (K n) := fun n => (isCompact_closedBall w 1).inter_left (hTc n)
  have hKa : ∀ a b : ℕ, a ≤ b → K b ⊆ K a := by
    intro a b hab z hz
    refine ⟨⟨hz.1.1, le_trans (show sdist (φ w) (φ z) ≤ 1 / ((b : ℝ) + 1) from hz.1.2) ?_⟩, hz.2⟩
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  set E : Set ℂ := (S ∩ φ ⁻¹' {φ w}) ∩ closedBall w 1 with hE
  have hEc : IsCompact E :=
    (isCompact_closedBall w 1).inter_left
      (h.cont.preimage_isClosed_of_isClosed isClosed_strip isClosed_singleton)
  have wE : w ∈ E := ⟨⟨hw, rfl⟩, mem_closedBall_self zero_le_one⟩
  have split : ∃ O0 O1 : Set ℂ, IsOpen O0 ∧ IsOpen O1 ∧ Disjoint O0 O1 ∧ w ∈ O0 ∧
      O0 ⊆ ball w (d / 2) ∧ E ⊆ O0 ∪ O1 := by
    haveI : CompactSpace E := isCompact_iff_compactSpace.1 hEc
    haveI : TotallyDisconnectedSpace E :=
      (IsEmbedding.subtypeVal.isTotallyDisconnected_range).1
        (by
          rw [Subtype.range_coe]
          intro t ht htc
          exact h.light (φ w) t (ht.trans inter_subset_left) htc)
    obtain ⟨W, hW, hwW, hWs⟩ := compact_exists_isClopen_in_isOpen (x := (⟨w, wE⟩ : E))
      (U := Subtype.val ⁻¹' ball w (d / 2)) (isOpen_ball.preimage continuous_subtype_val)
      (mem_ball_self (half_pos d0))
    obtain ⟨U0, U1, o0, o1, s0, s1, dj⟩ := SeparatedNhds.of_isCompact_isCompact
      (hW.isClosed.isCompact.image continuous_subtype_val)
      (hW.compl.isClosed.isCompact.image continuous_subtype_val)
      (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
    refine ⟨U0 ∩ ball w (d / 2), U1, o0.inter isOpen_ball, o1, dj.mono_left inter_subset_left,
      ⟨s0 ⟨_, hwW, rfl⟩, mem_ball_self (half_pos d0)⟩, inter_subset_right, fun z hz => ?_⟩
    by_cases c : (⟨z, hz⟩ : E) ∈ W
    · exact Or.inl ⟨s0 ⟨_, c, rfl⟩, hWs c⟩
    · exact Or.inr (s1 ⟨⟨z, hz⟩, c, rfl⟩)
  obtain ⟨O0, O1, o0, o1, dj, wO, Ob, EO⟩ := split
  have : ∃ n, K n ⊆ O0 ∪ O1 := by
    have e0 : (K 0 \ (O0 ∪ O1)) ∩ ⋂ n, K n = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => hz.1.2 (EO ?_)
      have hz' := mem_iInter.1 hz.2
      refine ⟨⟨(hz' 0).1.1, ?_⟩, (hz' 0).2⟩
      show φ z = φ w
      by_contra c
      have p : 0 < sdist (φ w) (φ z) := N15_1.sdist_pos (Ne.symm c)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt p
      exact (lt_irrefl _) (hn.trans_le' (hz' n).1.2)
    obtain ⟨n, hn⟩ := ((hKc 0).diff (o0.union o1)).elim_directed_family_closed K
      (fun n => (hKc n).isClosed) (disjoint_iff_inter_eq_empty.2 e0)
      (fun a b => ⟨max a b, hKa _ _ (le_max_left _ _), hKa _ _ (le_max_right _ _)⟩)
    refine ⟨n, fun z hz => ?_⟩
    by_contra c
    exact disjoint_left.1 hn ⟨hKa 0 n (Nat.zero_le _) hz, c⟩ hz
  obtain ⟨n, hn⟩ := this
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
  have ε0 : 0 < ε := by positivity
  have hc : ∀ᶠ z in 𝓝[S] w, φ z ∈ sBall (φ w) ε :=
    (h.cont w hw).eventually ((isOpen_sBall _ _).mem_nhds
      (show sdist (φ w) (φ w) < ε by rw [CurveBorel.sdist_self]; exact ε0))
  obtain ⟨ρ0, ρ0p, hρ0⟩ := Metric.mem_nhdsWithin_iff.1 hc
  refine ⟨ε, ε0, min ρ0 (d / 2), lt_min ρ0p (half_pos d0), fun y hy hyw => ?_⟩
  set R := A.trace ∪ D.trace with hR
  have hRc : IsClosed R := (isClosed_trace A).union (isClosed_trace D)
  have yS : y ∈ S := strip_sub hy
  have φy : φ y ∈ sBall (φ w) ε \ R :=
    ⟨hρ0 ⟨mem_ball.2 (hyw.trans_le (min_le_left _ _)), yS⟩, inner_notMem h hy⟩
  set C := connectedComponentIn (sBall (φ w) ε \ R) (φ y) with hC
  have Co : IsOpen C := ((isOpen_sBall _ _).sdiff hRc).connectedComponentIn
  have Csub : C ⊆ sBall (φ w) ε \ R := connectedComponentIn_subset _ _
  have yC : φ y ∈ C := mem_connectedComponentIn φy
  have Cp : IsPreconnected C := isPreconnected_connectedComponentIn
  set Om : Set Sph := ((connectedComponentIn A.traceᶜ pole)ᶜ ∪ (connectedComponentIn D.traceᶜ (pt 0))ᶜ)ᶜ
    with hOm
  have hA : IsClosed (connectedComponentIn A.traceᶜ pole)ᶜ :=
    (isClosed_trace A).isOpen_compl.connectedComponentIn.isClosed_compl
  have hD : IsClosed (connectedComponentIn D.traceᶜ (pt 0))ᶜ :=
    (isClosed_trace D).isOpen_compl.connectedComponentIn.isClosed_compl
  have Omo : IsOpen Om := (hA.union hD).isOpen_compl
  have Ω : φ '' {z : ℂ | z.re ∈ Ioo 0 m} = Om := h.onto
  have COm : C ⊆ Om := by
    refine Cp.subset_left_of_subset_union Omo isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_closure) (fun x hx => ?_)
      ⟨φ y, yC, Ω ▸ mem_image_of_mem _ hy⟩
    by_cases c : x ∈ closure Om
    swap; · exact Or.inr c
    refine Or.inl ?_
    by_contra c'
    have xf : x ∈ frontier ((connectedComponentIn A.traceᶜ pole)ᶜ ∪
        (connectedComponentIn D.traceᶜ (pt 0))ᶜ) := by
      rw [← frontier_compl]
      exact ⟨c, by rwa [Omo.interior_eq]⟩
    rcases frontier_union_subset _ _ xf with a | a
    · exact (Csub hx).2 (Or.inl (frontier_fill (isClosed_trace A) pole a.1))
    · exact (Csub hx).2 (Or.inr (frontier_fill (isClosed_trace D) (pt 0) a.2))
  set O : Set ℂ := {z : ℂ | z.re ∈ Ioo 0 m} ∩ φ ⁻¹' C with hO
  have Oo : IsOpen O := (h.cont.mono strip_sub).isOpen_inter_preimage isOpen_strip Co
  have yO : y ∈ O := ⟨hy, yC⟩
  set C' := connectedComponentIn O y with hC'
  have C'sub : C' ⊆ O := connectedComponentIn_subset _ _
  have C'o : IsOpen C' := Oo.connectedComponentIn
  have yC' : y ∈ C' := mem_connectedComponentIn yO
  have CC' : C ⊆ φ '' C' := by
    have io : IsOpen (φ '' C') := open_img h C'o (C'sub.trans inter_subset_left)
    refine Cp.subset_left_of_subset_union io isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_closure) (fun x hx => ?_) ⟨φ y, yC, y, yC', rfl⟩
    by_cases c : x ∈ closure (φ '' C')
    swap; · exact Or.inr c
    refine Or.inl ?_
    obtain ⟨z0, hz0, e0⟩ : x ∈ φ '' {z : ℂ | z.re ∈ Ioo 0 m} := Ω ▸ COm hx
    have z0O : z0 ∈ O := ⟨hz0, show φ z0 ∈ C from e0 ▸ hx⟩
    set D0 := connectedComponentIn O z0 with hD0
    have D0sub : D0 ⊆ O := connectedComponentIn_subset _ _
    have D0o : IsOpen (φ '' D0) := open_img h Oo.connectedComponentIn (D0sub.trans inter_subset_left)
    obtain ⟨p, ⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩ :=
      mem_closure_iff.1 c _ D0o ⟨z0, mem_connectedComponentIn z0O, e0⟩
    obtain ⟨k, hk⟩ := h.deck a (D0sub ha).1 b (C'sub hb).1 (ea.trans eb.symm)
    have per : ∀ z, φ (z + (k : ℂ) * ((fullTurn : ℂ) * Complex.I)) = φ z :=
      Function.Periodic.int_mul h.periodic k
    set τ : ℂ := (k : ℂ) * ((fullTurn : ℂ) * Complex.I) with hτ
    have τre : τ.re = 0 := by simp [hτ]
    set D1 := (fun z => z + τ) '' D0 with hD1
    have D1p : IsPreconnected D1 :=
      isPreconnected_connectedComponentIn.image _ (continuous_id.add continuous_const).continuousOn
    have D1O : D1 ⊆ O := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, ?_⟩
      · show (z + τ).re ∈ Ioo 0 m
        rw [Complex.add_re, τre, add_zero]; exact (D0sub hz).1
      · show φ (z + τ) ∈ C
        rw [per]; exact (D0sub hz).2
    have bD1 : b ∈ D1 := ⟨a, ha, hk.symm⟩
    have D1C : D1 ⊆ C' := by
      rw [hC', connectedComponentIn_eq hb]
      exact D1p.subset_connectedComponentIn bD1 D1O
    exact ⟨z0 + τ, D1C ⟨z0, mem_connectedComponentIn z0O, rfl⟩, (per z0).trans e0⟩
  have C'O0 : C' ⊆ O0 := by
    have seg : segment ℝ w y ⊆ S ∩ ball w (min ρ0 (d / 2)) :=
      (convex_strip.inter (convex_ball _ _)).segment_subset
        ⟨hw, mem_ball_self (lt_min ρ0p (half_pos d0))⟩ ⟨yS, mem_ball.2 hyw⟩
    set Sg := segment ℝ w y ∪ C' with hSg
    have Sp : IsPreconnected Sg :=
      (convex_segment w y).isPreconnected.union y (right_mem_segment ℝ w y) yC'
        isPreconnected_connectedComponentIn
    have ST : Sg ⊆ Tn n := by
      rintro z (hz | hz)
      · have a := seg hz
        refine ⟨a.1, ?_⟩
        have q : sdist (φ w) (φ z) < ε := hρ0 ⟨ball_subset_ball (min_le_left _ _) a.2, a.1⟩
        exact le_of_lt q
      · have q : sdist (φ w) (φ z) < ε := (Csub (C'sub hz).2).1
        exact ⟨strip_sub (C'sub hz).1, le_of_lt q⟩
    have SO : Sg ⊆ O0 := by
      have dj' : Disjoint O0 (closedBall w (3 / 4))ᶜ := by
        refine disjoint_compl_right_iff_subset.2 (Ob.trans fun z hz => ?_)
        rw [mem_closedBall]; rw [mem_ball] at hz; linarith
      refine Sp.subset_left_of_subset_union o0 (o1.union isClosed_closedBall.isOpen_compl)
        (disjoint_union_right.2 ⟨dj, dj'⟩) (fun z hz => ?_) ⟨w, Or.inl (left_mem_segment ℝ w y), wO⟩
      by_cases c : z ∈ closedBall w 1
      · rcases hn ⟨ST hz, c⟩ with a | a
        exacts [Or.inl a, Or.inr (Or.inl a)]
      · refine Or.inr (Or.inr fun c' => c (closedBall_subset_closedBall (by norm_num) c'))
    exact subset_union_right.trans SO
  refine ⟨C', isPreconnected_connectedComponentIn, yC', fun z hz => ⟨(C'sub hz).1, ?_⟩, CC'⟩
  refine ball_subset_ball ?_ (Ob (C'O0 hz))
  exact (half_le_self d0.le).trans (min_le_left _ _)

/-- Near the end of a simple arc, its points have parameters near the end. -/
private theorem near_end {g : ℝ → Sph} (hg : ContinuousOn g unitInterval) (hi : InjOn g unitInterval)
    {e : ℝ} (he : e ∈ unitInterval) {U : Set ℝ} (hU : IsOpen U) (heU : e ∈ U) :
    ∀ᶠ x in 𝓝 (g e), x ∈ g '' Ioo 0 1 → ∃ r ∈ Ioo (0 : ℝ) 1, r ∈ U ∧ g r = x := by
  have hK : IsCompact (g '' (unitInterval \ U)) :=
    (isCompact_Icc.diff hU).image_of_continuousOn (hg.mono diff_subset)
  have : g e ∉ g '' (unitInterval \ U) := by
    rintro ⟨t, ht, et⟩
    exact ht.2 (hi ht.1 he et ▸ heU)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds this] with x hx ⟨r, hr, er⟩
  refine ⟨r, hr, ?_, er⟩
  by_contra c
  exact hx ⟨r, ⟨Ioo_subset_Icc_self hr, c⟩, er⟩

/-- Compactness and the corners of a band of the strip. -/
private theorem band_facts {y0 y1 z0 z1 : ℝ} {c1 c2 : Curve} {f1 f2 : ℝ → ℂ}
    (h : Below m y0 y1 z0 z1 c1 c2 f1 f2) (hm : 0 < m) :
    (∃ K : Set ℂ, IsCompact K ∧ K ⊆ {z : ℂ | z.re ∈ Icc 0 m} ∧ pt '' Band m f1 f2 ⊆ pt '' K) ∧
      ∀ w : ℂ, (w.re = 0 ∨ w.re = m) → pt w ∈ closure (pt '' Band m f1 f2) →
        pt w ∈ pt '' flanks m y0 z0 y1 z1 ∨
          w ∈ ({(y0 : ℂ) * Complex.I, (m : ℂ) + (y1 : ℂ) * Complex.I, (z0 : ℂ) * Complex.I,
            (m : ℂ) + (z1 : ℂ) * Complex.I} : Set ℂ) := by
  refine ⟨⟨closure (Band m f1 f2), h.band_bounded.isCompact_closure, ?_, image_mono subset_closure⟩,
    fun w hw hc => ?_⟩
  · refine closure_minimal (fun z hz => ?_) isClosed_strip
    exact Ioo_subset_Icc_self hz.2
  have hcl : w ∈ closure (Band m f1 f2) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact hc
  have notS : w.re ∉ Ioo 0 m := by
    rintro ⟨a, b⟩
    rcases hw with e | e <;> linarith
  have corner : ∀ {u0 u1 : ℝ} {c : Curve}, Cross m u0 u1 c → pt w ∈ c.trace →
      w = (u0 : ℂ) * Complex.I ∨ w = (m : ℂ) + (u1 : ℂ) * Complex.I := by
    intro u0 u1 c hcr hwc
    rcases hcr.mem hwc with e | e | ⟨v, hv, e⟩
    · exact Or.inl (OnePoint.coe_injective e)
    · exact Or.inr (OnePoint.coe_injective e)
    · exact (notS (OnePoint.coe_injective e ▸ hv)).elim
  rcases h.closure_band hm hcl with a | a | a | a
  · exact (notS a.2).elim
  · rcases corner h.lo.cross a with e | e <;> right <;> rw [e] <;> simp
  · rcases corner h.hi.cross a with e | e <;> right <;> rw [e] <;> simp
  · exact Or.inl (mem_image_of_mem _ a)

private theorem continuousOn_chart (h : Ch A D m φ) :
    ContinuousOn (fun x => φ (value x)) (pt '' {z : ℂ | z.re ∈ Icc 0 m}) := by
  exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 h.cont

/-- The ribbon that the chart makes of a tube of the strip. -/
private theorem ribbon_of_tube (h : Ch A D m φ) {x0 x1 : ℝ} {M : Curve} (hM : Cross m x0 x1 M)
    {F : SphereMap} {V U E : Set Sph} (T : N77_4Band.Tube m M F V U E)
    (hUs : U ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m})
    (hUK : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ {z : ℂ | z.re ∈ Icc 0 m} ∧ U ⊆ pt '' K)
    {Q : Set ℂ} (hQf : Q.Finite)
    (hQ : ∀ q ∈ Q, φ q ≠ φ ((x0 : ℂ) * Complex.I) ∧ φ q ≠ φ ((m : ℂ) + (x1 : ℂ) * Complex.I))
    (hcl : ∀ w : ℂ, (w.re = 0 ∨ w.re = m) → pt w ∈ closure U → pt w ∈ E ∨ w ∈ Q)
    (hUt : ∀ j : ℤ, j ≠ 0 →
      Disjoint U (OnePoint.map (fun w : ℂ => w + (fullTurn : ℂ) * (j : ℂ) * Complex.I) '' U)) :
    ∃ B : Ribbon, B.valid ∧ (endsFull B ∧
        (IsOpen B.inner ∧ B.endFlanks ⊆ A.trace ∪ D.trace ∧ ∃ ε > 0,
          (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall B.entry ε \ (A.trace ∪ D.trace))
            (B.model.run t) ⊆ B.inner) ∧
          (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall B.exit ε \ (A.trace ∪ D.trace))
            (B.model.run t) ⊆ B.inner)) ∧
        (∀ u ∈ closure half \ half, B.chart u ∈ B.endFlanks → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
          connectedComponentIn (sBall (B.chart u) δ \ (A.trace ∪ D.trace)) (B.chart x) ⊆ B.outer)) ∧
      B.outer = (fun x => φ (value x)) '' U ∧ B.entry = φ ((x0 : ℂ) * Complex.I) ∧
      B.exit = φ ((m : ℂ) + (x1 : ℂ) * Complex.I) ∧ B.model = M.map (fun x => φ (value x)) := by
  set P : SphereMap := fun x => φ (value x) with hP
  set R := A.trace ∪ D.trace with hR
  set S : Set ℂ := {z : ℂ | z.re ∈ Icc 0 m} with hS
  set So : Set ℂ := {z : ℂ | z.re ∈ Ioo 0 m} with hSo
  set z0 : ℂ := (x0 : ℂ) * Complex.I with hz0
  set z1 : ℂ := (m : ℂ) + (x1 : ℂ) * Complex.I with hz1
  have m0 := h.pos
  have z0re : z0.re = 0 := by simp [hz0]
  have z1re : z1.re = m := by simp [hz1]
  have z0S : z0 ∈ S := by show z0.re ∈ Icc 0 m; rw [z0re]; exact ⟨le_rfl, m0.le⟩
  have z1S : z1 ∈ S := by show z1.re ∈ Icc 0 m; rw [z1re]; exact ⟨m0.le, le_rfl⟩
  have Ms : M.start = pt z0 := hM.start
  have Mf : M.finish = pt z1 := hM.finish
  have hPS : ContinuousOn P (pt '' S) := continuousOn_chart h
  have hMc : Continuous M.run := continuous_run' M
  have Mpts : ∀ x ∈ M.trace, x = pt z0 ∨ x = pt z1 ∨ (x ∈ pt '' So ∧ x ∈ M.openTrace) := by
    rintro x ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with e | a
    · exact Or.inl (by rw [← e]; exact Ms)
    rcases eq_or_lt_of_le ht.2 with e | b
    · exact Or.inr (Or.inl (by rw [e]; exact Mf))
    exact Or.inr (Or.inr ⟨hM.inside ⟨t, ⟨a, b⟩, rfl⟩, t, ⟨a, b⟩, rfl⟩)
  have MS : M.trace ⊆ pt '' S := by
    intro x hx
    rcases Mpts x hx with e | e | ⟨e, -⟩
    · exact ⟨z0, z0S, e.symm⟩
    · exact ⟨z1, z1S, e.symm⟩
    · exact image_mono strip_sub e
  have PU : InjOn P U := by
    intro a ha b hb e
    obtain ⟨a', ha', rfl⟩ := hUs ha
    obtain ⟨b', hb', rfl⟩ := hUs hb
    obtain ⟨k, hk⟩ := h.deck a' ha' b' hb' e
    rcases eq_or_ne k 0 with k0 | k0
    · rw [hk, k0]; simp
    refine ((hUt k k0).le_bot ⟨hb, pt a', ha, ?_⟩).elim
    show pt (a' + (fullTurn : ℂ) * (k : ℂ) * Complex.I) = pt b'
    rw [hk]; congr 1; ring
  have PM : InjOn P M.trace := by
    have ne01 : φ z0 ≠ φ z1 := walls_ne h z0re z1re
    have wi : ∀ z : ℂ, (z.re = 0 ∨ z.re = m) → ∀ y ∈ So, φ z ≠ φ y := fun z hz y hy e =>
      inner_notMem h hy (e ▸ wall_mem h hz)
    intro a ha b hb e
    rcases Mpts a ha with ea | ea | ⟨⟨a', ha', ea⟩, oa⟩ <;>
      rcases Mpts b hb with eb | eb | ⟨⟨b', hb', eb⟩, ob⟩
    · rw [ea, eb]
    · rw [ea, eb] at e; exact (ne01 e).elim
    · rw [ea, ← eb] at e; exact (wi z0 (Or.inl z0re) b' hb' e).elim
    · rw [ea, eb] at e; exact (ne01 e.symm).elim
    · rw [ea, eb]
    · rw [ea, ← eb] at e; exact (wi z1 (Or.inr z1re) b' hb' e).elim
    · rw [← ea, eb] at e; exact (wi z0 (Or.inl z0re) a' ha' e.symm).elim
    · rw [← ea, eb] at e; exact (wi z1 (Or.inr z1re) a' ha' e.symm).elim
    · exact PU (T.sub (T.model oa)) (T.sub (T.model ob)) e
  -- the two small balls at the ends and the middle of the strip
  have hη : ∀ z ∈ S, (∀ q ∈ Q, φ q ≠ φ z) → ∃ η > 0, ∀ v ∈ closedBall z η, v ∈ S → φ v ∉ φ '' Q := by
    intro z hz hne
    have : ∀ᶠ v in 𝓝[S] z, φ v ∈ (φ '' Q)ᶜ :=
      (h.cont z hz).eventually ((hQf.image φ).isClosed.isOpen_compl.mem_nhds
        (by rintro ⟨q, hq, e⟩; exact hne q hq e))
    obtain ⟨η, η0, hη'⟩ := Metric.mem_nhdsWithin_iff.1 this
    refine ⟨η / 2, half_pos η0, fun v hv hvS => hη' ⟨?_, hvS⟩⟩
    rw [mem_ball]; rw [mem_closedBall] at hv; linarith
  obtain ⟨ηa, ηa0, hηa⟩ := hη z0 z0S fun q hq => (hQ q hq).1
  obtain ⟨ηb, ηb0, hηb⟩ := hη z1 z1S fun q hq => (hQ q hq).2
  set η := min ηa ηb with hηd
  have η0 : 0 < η := lt_min ηa0 ηb0
  set Bs : Set ℂ := ball z0 η ∪ ball z1 η with hBs
  have ptopen : ∀ O : Set ℂ, IsOpen O → IsOpen (pt '' O) := fun O ho =>
    OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
  obtain ⟨η', η'0, hη'⟩ : ∃ η' > 0, M.trace ⊆ pt '' (Bs ∪ {z : ℂ | η' < z.re ∧ z.re < m - η'}) := by
    set K2 := M.trace \ pt '' Bs with hK2
    have K2c : IsCompact K2 :=
      (isCompact_Icc.image hMc).diff (ptopen _ (isOpen_ball.union isOpen_ball))
    have K2v : ∀ x ∈ K2, x = pt (value x) ∧ value x ∈ So := by
      rintro x ⟨hx, hxB⟩
      rcases Mpts x hx with e | e | ⟨⟨v, hv, e⟩, -⟩
      · exact (hxB ⟨z0, Or.inl (mem_ball_self η0), e.symm⟩).elim
      · exact (hxB ⟨z1, Or.inr (mem_ball_self η0), e.symm⟩).elim
      · rw [← e]; exact ⟨rfl, hv⟩
    have vc : ContinuousOn value K2 := by
      have : ContinuousOn value (pt '' univ) := by
        exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2
          (continuousOn_id.congr fun z _ => rfl)
      exact this.mono fun x hx => ⟨value x, trivial, ((K2v x hx).1).symm⟩
    have fc : ContinuousOn (fun x => min (value x).re (m - (value x).re)) K2 := by
      have r := Complex.continuous_re.comp_continuousOn vc
      exact continuous_min.comp_continuousOn (r.prodMk (continuousOn_const.sub r))
    obtain ⟨a, a0, ha⟩ := K2c.exists_forall_le' (a := (0 : ℝ)) fc fun x hx =>
      lt_min (K2v x hx).2.1 (sub_pos.2 (K2v x hx).2.2)
    refine ⟨a / 2, half_pos a0, fun x hx => ?_⟩
    by_cases c : x ∈ pt '' Bs
    · exact image_mono subset_union_left c
    have k : x ∈ K2 := ⟨hx, c⟩
    have l := le_min_iff.1 (ha x k)
    exact ⟨value x, Or.inr ⟨by linarith [l.1], by linarith [l.2]⟩, ((K2v x k).1).symm⟩
  set W : Set ℂ := Bs ∪ {z : ℂ | η' < z.re ∧ z.re < m - η'} with hW
  have Wo : IsOpen W :=
    (isOpen_ball.union isOpen_ball).union
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const))
  set V' := V ∩ pt '' W with hV'
  have V'U : V' ⊆ U := inter_subset_left.trans T.sub
  have V'o : IsOpen V' := T.isOpen.inter (ptopen _ Wo)
  have hu := T.ext.1
  have UR : IsRegion U := hu.2.1
  have Fbij : BijOn F half U := hu.2.2.1
  have Fc : ContinuousOn F (closure half) := T.ext.2
  have Fcl : MapsTo F (closure half) (closure U) := fun u hu' =>
    closure_mono Fbij.image_eq.subset (Fc.image_closure (mem_image_of_mem F hu'))
  obtain ⟨K, Kc, KS, UK⟩ := hUK
  have clUK : closure U ⊆ pt '' K := closure_minimal UK (Kc.image OnePoint.continuous_coe).isClosed
  have hPcl : ContinuousOn P (closure U) := hPS.mono (clUK.trans (image_mono KS))
  -- images of open subsets of the tube are open
  have opim : ∀ O : Set Sph, IsOpen O → O ⊆ U → IsOpen (P '' O) := by
    intro O ho hOU
    have e : P '' O = φ '' (pt ⁻¹' O) := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨v, -, rfl⟩ := hUs (hOU hx)
        exact ⟨v, hx, rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨pt v, hv, rfl⟩
    rw [e]
    refine open_img h (ho.preimage OnePoint.continuous_coe) fun v hv => ?_
    obtain ⟨v', hv', e'⟩ := hUs (hOU hv)
    exact OnePoint.coe_injective e' ▸ hv'
  -- the flanks of the shrunken tube
  set E' := closure V' \ U with hE'
  have E'f : ∀ e ∈ E', e ∈ E ∧ ∃ v, e = pt v ∧ v ∈ S ∧ (v.re = 0 ∨ v.re = m) ∧ φ v ∉ φ '' Q := by
    rintro e ⟨he, heU⟩
    have eE : e ∈ E := by
      by_contra c
      exact heU (T.cl ⟨closure_mono inter_subset_left he, c⟩)
    refine ⟨eE, ?_⟩
    obtain ⟨v, hv, ev⟩ : ∃ v : ℂ, (v.re = 0 ∨ v.re = m) ∧ pt v = e := by
      rcases T.onWalls eE with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
      exacts [⟨v, Or.inl hv, ev⟩, ⟨v, Or.inr hv, ev⟩]
    have vS : v ∈ S := by
      show v.re ∈ Icc 0 m
      rcases hv with a | a <;> rw [a]
      exacts [⟨le_rfl, m0.le⟩, ⟨m0.le, le_rfl⟩]
    refine ⟨v, ev.symm, vS, hv, ?_⟩
    set Km : Set ℂ := K ∩ {z : ℂ | η' ≤ z.re ∧ z.re ≤ m - η'} with hKm
    have Kmc : IsCompact Km := Kc.inter_right
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const))
    have big : closure V' ⊆ pt '' (closedBall z0 η ∪ closedBall z1 η ∪ Km) := by
      refine closure_minimal ?_ ((((isCompact_closedBall z0 η).union (isCompact_closedBall z1 η)).union
        Kmc).image OnePoint.continuous_coe).isClosed
      rintro x ⟨xV, y, hy, rfl⟩
      rcases hy with (a | a) | a
      · exact ⟨y, Or.inl (Or.inl (ball_subset_closedBall a)), rfl⟩
      · exact ⟨y, Or.inl (Or.inr (ball_subset_closedBall a)), rfl⟩
      · obtain ⟨y', hy', e'⟩ := UK (T.sub xV)
        have : y' = y := OnePoint.coe_injective e'
        exact ⟨y, Or.inr ⟨this ▸ hy', le_of_lt a.1, le_of_lt a.2⟩, rfl⟩
    obtain ⟨v', hv', ev'⟩ := big he
    have : v' = v := OnePoint.coe_injective (ev'.trans ev.symm)
    rw [this] at hv'
    rcases hv' with (a | a) | a
    · exact hηa v (closedBall_subset_closedBall (min_le_left _ _) a) vS
    · exact hηb v (closedBall_subset_closedBall (min_le_right _ _) a) vS
    · rcases hv with b | b
      · have := a.2.1; linarith
      · have := a.2.2; linarith
  have E'R : P '' E' ⊆ R := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨-, v, rfl, -, hv, -⟩ := E'f e he
    exact wall_mem h hv
  have UnR : ∀ x ∈ P '' U, x ∉ R := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hUs he
    exact inner_notMem h hv
  have mV : M.openTrace ⊆ V' := by
    intro x hx
    refine ⟨T.model hx, hη' ?_⟩
    obtain ⟨t, ht, rfl⟩ := hx
    exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  -- the model
  set N := M.map P with hN
  have hPM : ContinuousOn P M.trace := hPS.mono MS
  have gc : ContinuousOn (P ∘ M.run) unitInterval :=
    hPM.comp hMc.continuousOn fun t ht => mem_image_of_mem _ ht
  have gi : InjOn (P ∘ M.run) unitInterval := fun a ha b hb e =>
    hM.simple ha hb (PM (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) e)
  have Ne : N = Curve.ofFun (P ∘ M.run) := by
    have := map_ofFun (F := M.run) hMc.continuousOn (Φ := P) hPM
    rwa [ofFun_run_eq] at this
  have Nsimple : N.Simple := Ne ▸ simple_ofFun gc gi
  have Nstart : N.start = P (pt z0) := by
    rw [Ne, N4_3Rep.start_ofFun gc, ← Ms]; rfl
  have Nfinish : N.finish = P (pt z1) := by
    rw [Ne, finish_ofFun gc, ← Mf]; rfl
  have Ntrace : N.trace = (P ∘ M.run) '' unitInterval := by
    rw [Ne, N30_2Trace.trace_ofFun gc]
  have Nopen : N.openTrace ⊆ (P ∘ M.run) '' Ioo 0 1 := by
    rintro x ⟨t, ht, rfl⟩
    have : N.run t ∈ (P ∘ M.run) '' unitInterval :=
      Ntrace ▸ mem_image_of_mem _ (Ioo_subset_Icc_self ht)
    obtain ⟨r, hr, er⟩ := this
    have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have o : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun c => ?_, lt_of_le_of_ne hr.2 fun c => ?_⟩, er⟩
    · have : N.run t = N.run 0 := by
        rw [← er, ← c]
        refine Eq.trans ?_ (show N.start = N.run 0 from rfl)
        rw [Nstart, ← Ms]; rfl
      exact ht.1.ne' (Nsimple (Ioo_subset_Icc_self ht) z this)
    · have : N.run t = N.run 1 := by
        rw [← er, c]
        refine Eq.trans ?_ (show N.finish = N.run 1 from rfl)
        rw [Nfinish, ← Mf]; rfl
      exact ht.2.ne (Nsimple (Ioo_subset_Icc_self ht) o this)
  -- the sectors at the two ends
  have sec : ∀ e ∈ unitInterval, ∀ z ∈ S, M.run e = pt z → z ∈ Bs → ∀ εt > 0,
      (∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] e, connectedComponentIn (sBall (M.run e) εt \ walls m) (M.run r) ⊆ V) →
      ∃ ε > 0, ∀ᶠ x in 𝓝 (φ z), x ∈ N.openTrace →
        connectedComponentIn (sBall (φ z) ε \ R) x ⊆ P '' V' := by
    intro e he z zS ez zB εt εt0 hsec
    obtain ⟨U0, U0o, eU0, hU0⟩ := mem_nhdsWithin.1 hsec
    have Bo : IsOpen Bs := isOpen_ball.union isOpen_ball
    have o : IsOpen (Bs ∩ pt ⁻¹' sBall (M.run e) εt) :=
      Bo.inter ((isOpen_sBall _ _).preimage OnePoint.continuous_coe)
    have zo : z ∈ Bs ∩ pt ⁻¹' sBall (M.run e) εt :=
      ⟨zB, show sdist (M.run e) (pt z) < εt by rw [← ez, CurveBorel.sdist_self]; exact εt0⟩
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 o z zo
    obtain ⟨ε, ε0, ρ, ρ0, hl⟩ := lift h zS δ0
    refine ⟨ε, ε0, ?_⟩
    have ge : (P ∘ M.run) e = φ z := by
      show P (M.run e) = φ z
      rw [ez]; rfl
    have Uo : IsOpen (U0 ∩ M.run ⁻¹' (pt '' ball z ρ)) := U0o.inter ((ptopen _ isOpen_ball).preimage hMc)
    have := near_end gc gi he Uo ⟨eU0, z, mem_ball_self ρ0, ez.symm⟩
    rw [ge] at this
    filter_upwards [this] with x hx hxN
    obtain ⟨r, hr, ⟨rU, y, hy, ey⟩, er⟩ := hx (Nopen hxN)
    have rM : M.run r ∈ M.openTrace := ⟨r, hr, rfl⟩
    have ySo : y ∈ So := by
      obtain ⟨y', hy', e'⟩ := hM.inside rM
      have : y' = y := OnePoint.coe_injective (e'.trans ey.symm)
      exact this ▸ hy'
    obtain ⟨C', C'p, yC', C's, hC'⟩ := hl y ySo (mem_ball.1 hy)
    have C'B : pt '' C' ⊆ sBall (M.run e) εt \ walls m := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨(hδ (C's hv).2).2, ?_⟩
      have a : v.re ∈ Ioo 0 m := (C's hv).1
      rintro (⟨v', hv', e'⟩ | ⟨v', hv', e'⟩)
      · have := OnePoint.coe_injective e'; rw [this] at hv'; exact a.1.ne' hv'
      · have := OnePoint.coe_injective e'; rw [this] at hv'; exact a.2.ne hv'
    have C'V : pt '' C' ⊆ V := by
      refine ((C'p.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
        (x := M.run r) ?_ C'B).trans (hU0 ⟨rU, hr⟩)
      exact ⟨y, yC', ey⟩
    have C'W : pt '' C' ⊆ pt '' W :=
      image_mono fun v hv => Or.inl (hδ (C's hv).2).1
    have xe : x = φ y := by
      rw [← er]; show P (M.run r) = φ y
      rw [← ey]; rfl
    rw [xe]
    refine hC'.trans ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨pt v, ⟨C'V ⟨v, hv, rfl⟩, C'W ⟨v, hv, rfl⟩⟩, rfl⟩
  have I0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨εt, εt0, hs0, hs1⟩ := T.sector
  obtain ⟨εa, εa0, ha⟩ := sec 0 I0 z0 z0S Ms (Or.inl (mem_ball_self η0)) εt εt0 (by
    rw [show M.run 0 = M.start from rfl]
    exact nhdsWithin_mono _ Ioo_subset_Ioi_self hs0)
  obtain ⟨εb, εb0, hb⟩ := sec 1 I1 z1 z1S Mf (Or.inr (mem_ball_self η0)) εt εt0 (by
    rw [show M.run 1 = M.finish from rfl]
    exact nhdsWithin_mono _ Ioo_subset_Iio_self hs1)
  have mono : ∀ (x y : Sph) (a b : ℝ), a ≤ b →
      connectedComponentIn (sBall x a \ R) y ⊆ connectedComponentIn (sBall x b \ R) y :=
    fun x y a b hab => connectedComponentIn_mono y
      (diff_subset_diff_left fun w (hw : sdist x w < a) => lt_of_lt_of_le hw hab)
  have inner_open : IsOpen (P '' V') := opim V' V'o V'U
  set Bb : Ribbon := ⟨P '' V', P '' U, P ∘ F, P (pt z0), P (pt z1), P '' E', N⟩ with hBb
  have ch : ChordChart (P ∘ F) (P '' U) (P (pt z0)) (P (pt z1)) := by
    refine ⟨⟨⟨hu.1, ⟨opim U UR.1 subset_rfl, UR.2.image P (hPcl.mono subset_closure)⟩,
      BijOn.comp PU.bijOn_image Fbij, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · exact (hPcl.mono subset_closure).comp (Fc.mono subset_closure) Fbij.mapsTo
    · intro z hz _
      have Fz : F (pt z) ∈ U := Fbij.mapsTo hz
      obtain ⟨v, hv, ev⟩ := hUs Fz
      have d1 : DifferentiableAt ℂ (localCoord F) z :=
        hu.2.2.2.2 z hz (by rw [← ev]; exact OnePoint.coe_ne_infty v)
      have d2 : DifferentiableAt ℂ (fun w => value (φ w)) (localCoord F z) := by
        have : localCoord F z = v := by
          show value (F (pt z)) = v
          rw [← ev]; rfl
        rw [this]; exact h.holo v hv
      exact d2.comp z d1
    · exact hPcl.comp Fc Fcl
    · show P (F (pt 0)) = P (pt z0)
      rw [T.zero, Ms]
    · show P (F pole) = P (pt z1)
      rw [T.inf, Mf]
  have pt0 : pt 0 ∈ closure half := by
    have : (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
      rw [Complex.closure_setOfPred_lt_im]; simp
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt this)
  have ends : ∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, P (F u) ∈ P '' V' := by
    have a : ∀ u0 ∈ closure half, ∀ z ∈ Bs, F u0 = pt z → ∀ᶠ u in 𝓝[half] u0, F u ∈ pt '' W := by
      intro u0 hu0 z hz e
      have t : Tendsto F (𝓝[half] u0) (𝓝 (F u0)) := (Fc u0 hu0).mono subset_closure
      refine t.eventually ((ptopen _ Wo).mem_nhds ?_)
      exact ⟨z, Or.inl hz, e.symm⟩
    have b : ∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, F u ∈ pt '' W :=
      eventually_sup.2 ⟨a _ pt0 z0 (Or.inl (mem_ball_self η0)) (T.zero.trans Ms),
        a _ N1_1.pole_mem_closure_half z1 (Or.inr (mem_ball_self η0)) (T.inf.trans Mf)⟩
    filter_upwards [T.ends, b] with u h1 h2
    exact mem_image_of_mem _ ⟨h1, h2⟩
  have full : endsFull Bb := by
    refine ⟨inner_open, ends, ?_⟩
    obtain ⟨c, cs, cc, ce⟩ := T.chord
    have cin : c.trace ⊆ closure half := cc.2.2
    have cF : ContinuousOn F c.trace := Fc.mono cin
    have e1 : c.map F = Curve.ofFun (F ∘ c.run) := by
      have := map_ofFun (F := c.run) (continuous_run' c).continuousOn (Φ := F) cF
      rwa [ofFun_run_eq] at this
    have Fcr : ContinuousOn (F ∘ c.run) unitInterval :=
      cF.comp (continuous_run' c).continuousOn fun t ht => mem_image_of_mem _ ht
    have e2 : c.map (P ∘ F) = Curve.ofFun ((P ∘ F) ∘ c.run) := by
      have := map_ofFun (F := c.run) (continuous_run' c).continuousOn (Φ := P ∘ F)
        (hPcl.comp cF fun x hx => Fcl (cin hx))
      rwa [ofFun_run_eq] at this
    have e3 : (c.map F).map P = Curve.ofFun (P ∘ (F ∘ c.run)) := by
      rw [e1]
      refine map_ofFun Fcr (hPM.mono ?_)
      rw [← N30_2Trace.trace_ofFun Fcr, ← e1, ce]
    refine ⟨c, cs, cc, ?_⟩
    show c.map (P ∘ F) = M.map P
    rw [e2, ← ce, e3]
    rfl
  refine ⟨Bb, ⟨ch, image_mono V'U, ?_, ?_, Nsimple, Nstart, Nfinish, ?_⟩,
    ⟨full, ⟨inner_open, E'R, min εa εb, lt_min εa0 εb0, ?_, ?_⟩, ?_⟩, rfl, rfl, rfl, rfl⟩
  · rintro x ⟨hx, hxE⟩
    have cV : closure V' ⊆ closure U := closure_mono V'U
    have cK : IsCompact (closure V') := isClosed_closure.isCompact
    have : x ∈ P '' closure V' :=
      closure_minimal (image_mono subset_closure)
        (cK.image_of_continuousOn (hPcl.mono cV)).isClosed hx
    obtain ⟨y, hy, rfl⟩ := this
    by_cases c : y ∈ U
    · exact mem_image_of_mem _ c
    · exact (hxE (mem_image_of_mem _ ⟨hy, c⟩)).elim
  · intro x hx
    refine ⟨?_, fun c => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      have : y ∈ closure U := closure_mono V'U hy.1
      exact closure_mono (image_mono Subset.rfl)
        ((hPcl y this).mono subset_closure |>.mem_closure_image this)
    · exact UnR x (interior_subset c) (E'R hx)
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Nopen hx
    exact mem_image_of_mem _ (mV ⟨r, hr, rfl⟩)
  · have t : Tendsto N.run (𝓝[>] (0 : ℝ)) (𝓝 (φ z0)) := by
      have : N.run 0 = φ z0 := by
        rw [show N.run 0 = N.start from rfl, Nstart]; rfl
      exact this ▸ ((continuous_run' N).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [t.eventually ha, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with r h1 h2
    exact (mono _ _ _ _ (min_le_left _ _)).trans (h1 ⟨r, h2, rfl⟩)
  · have t : Tendsto N.run (𝓝[<] (1 : ℝ)) (𝓝 (φ z1)) := by
      have : N.run 1 = φ z1 := by
        rw [show N.run 1 = N.finish from rfl, Nfinish]; rfl
      exact this ▸ ((continuous_run' N).tendsto 1).mono_left nhdsWithin_le_nhds
    filter_upwards [t.eventually hb, Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with r h1 h2
    exact (mono _ _ _ _ (min_le_right _ _)).trans (h1 ⟨r, h2, rfl⟩)
  · intro u hu' huE
    have uc : u ∈ closure half := hu'.1
    have Fu : F u ∈ closure U := Fcl uc
    obtain ⟨w, wK, ew⟩ := clUK Fu
    have wS : w ∈ S := KS wK
    have φw : P (F u) = φ w := by rw [← ew]; rfl
    obtain ⟨e, he, ee⟩ := huE
    obtain ⟨-, v, ev, -, hv, hvQ⟩ := E'f e he
    have φwv : φ w = φ v := by
      rw [← φw]
      refine Eq.trans ee.symm ?_
      rw [ev]; rfl
    have wwall : w.re = 0 ∨ w.re = m := by
      rcases eq_or_lt_of_le wS.1 with a | a
      · exact Or.inl a.symm
      rcases eq_or_lt_of_le wS.2 with b | b
      · exact Or.inr b
      exact (inner_notMem h ⟨a, b⟩ (φwv ▸ wall_mem h hv)).elim
    have FuE : F u ∈ E := by
      rcases hcl w wwall (ew ▸ Fu) with a | a
      · exact ew ▸ a
      · exact (hvQ (φwv ▸ mem_image_of_mem φ a)).elim
    obtain ⟨δt, δt0, hfl⟩ := T.flank u hu' FuE
    have o : IsOpen (pt ⁻¹' sBall (F u) δt) := (isOpen_sBall _ _).preimage OnePoint.continuous_coe
    have wo : w ∈ pt ⁻¹' sBall (F u) δt :=
      show sdist (F u) (pt w) < δt by rw [ew, CurveBorel.sdist_self]; exact δt0
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 o w wo
    obtain ⟨ε, ε0, ρ, ρ0, hl⟩ := lift h wS δ0
    refine ⟨ε, ε0, ?_⟩
    have t : Tendsto F (𝓝[half] u) (𝓝 (F u)) := (Fc u uc).mono subset_closure
    have near : ∀ᶠ x in 𝓝[half] u, F x ∈ pt '' ball w ρ :=
      t.eventually ((ptopen _ isOpen_ball).mem_nhds ⟨w, mem_ball_self ρ0, ew⟩)
    filter_upwards [hfl, near, self_mem_nhdsWithin] with x h1 ⟨y, hy, ey⟩ hx
    have FxU : F x ∈ U := Fbij.mapsTo hx
    have ySo : y ∈ So := by
      obtain ⟨y', hy', e'⟩ := hUs FxU
      have : y' = y := OnePoint.coe_injective (e'.trans ey.symm)
      exact this ▸ hy'
    obtain ⟨C', C'p, yC', C's, hC'⟩ := hl y ySo (mem_ball.1 hy)
    have C'B : pt '' C' ⊆ sBall (F u) δt \ walls m := by
      rintro _ ⟨v', hv', rfl⟩
      refine ⟨hδ (C's hv').2, ?_⟩
      have a : v'.re ∈ Ioo 0 m := (C's hv').1
      rintro (⟨v'', h'', e'⟩ | ⟨v'', h'', e'⟩)
      · have := OnePoint.coe_injective e'; rw [this] at h''; exact a.1.ne' h''
      · have := OnePoint.coe_injective e'; rw [this] at h''; exact a.2.ne h''
    have C'U : pt '' C' ⊆ U :=
      ((C'p.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
        (x := F x) ⟨y, yC', ey⟩ C'B).trans h1
    have e1 : (P ∘ F) x = φ y := by show P (F x) = φ y; rw [← ey]; rfl
    have e0 : (P ∘ F) u = φ w := φw
    show connectedComponentIn (sBall ((P ∘ F) u) ε \ R) ((P ∘ F) x) ⊆ P '' U
    rw [e0, e1]
    refine hC'.trans ?_
    rintro _ ⟨v', hv', rfl⟩
    exact ⟨pt v', C'U ⟨v', hv', rfl⟩, rfl⟩

/-- Heights of a wall whose images avoid finitely many points are dense in every interval. -/
private theorem good (h : Ch A D m φ) {o : ℂ} (ho : o.re ∈ Icc 0 m) {S : Set Sph} (hS : S.Finite)
    (a b : ℝ) (hab : a < b) : ∃ y ∈ Ioo a b, φ (o + (y : ℂ) * Complex.I) ∉ S := by
  set l : ℝ → ℂ := fun y => o + (y : ℂ) * Complex.I with hl
  have lc : Continuous l := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have lS : ∀ y, l y ∈ {z : ℂ | z.re ∈ Icc 0 m} := fun y => by
    show (l y).re ∈ Icc 0 m
    simpa [hl] using ho
  have op : ∀ p ∈ S, IsOpen {y : ℝ | φ (l y) ≠ p} := fun p _ =>
    (isClosed_eq (h.cont.comp_continuous lc lS) continuous_const).isOpen_compl
  have dn : ∀ p ∈ S, Dense {y : ℝ | φ (l y) ≠ p} := by
    intro p _
    refine dense_of_exists_between fun c d cd => ?_
    by_contra no
    have sub : l '' Ioo c d ⊆ {z : ℂ | z.re ∈ Icc 0 m} ∩ φ ⁻¹' {p} := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨lS y, ?_⟩
      by_contra ne
      exact no ⟨y, ne, hy⟩
    have ss := h.light p _ sub (isPreconnected_Ioo.image l lc.continuousOn)
    have m1 : (2 * c + d) / 3 ∈ Ioo c d := ⟨by linarith, by linarith⟩
    have m2 : (c + 2 * d) / 3 ∈ Ioo c d := ⟨by linarith, by linarith⟩
    have := congrArg Complex.im (ss (mem_image_of_mem l m1) (mem_image_of_mem l m2))
    simp [hl] at this
    linarith
  have D := dense_biInter_of_isOpen op hS.countable dn
  obtain ⟨y, hy, hab'⟩ := D.exists_between hab
  refine ⟨y, hab', fun c => ?_⟩
  exact (mem_iInter₂.1 hy _ c) rfl

end

/-- `strip_ribbons` with the strip chart and the strip pair written out. -/
theorem strip_ribbons (A D : Curve)
    (hdis : Disjoint (connectedComponentIn A.traceᶜ pole)ᶜ (connectedComponentIn D.traceᶜ (pt 0))ᶜ)
    (m : ℝ) (φ : ℂ → Sph) (hpos : 0 < m) (hcont : ContinuousOn φ {z : ℂ | z.re ∈ Icc 0 m})
    (hper : ∀ z, φ (z + (fullTurn : ℂ) * Complex.I) = φ z)
    (honto : φ '' {z : ℂ | z.re ∈ Ioo 0 m} =
      ((connectedComponentIn A.traceᶜ pole)ᶜ ∪ (connectedComponentIn D.traceᶜ (pt 0))ᶜ)ᶜ)
    (hdeck : ∀ z ∈ {z : ℂ | z.re ∈ Ioo 0 m}, ∀ w ∈ {z : ℂ | z.re ∈ Ioo 0 m}, φ z = φ w →
      ∃ k : ℤ, w = z + (k : ℂ) * ((fullTurn : ℂ) * Complex.I))
    (hleft : φ '' {z : ℂ | z.re = 0} = frontier (connectedComponentIn A.traceᶜ pole)ᶜ)
    (hright : φ '' {z : ℂ | z.re = m} = frontier (connectedComponentIn D.traceᶜ (pt 0))ᶜ)
    (hlight : ∀ p, IsTotallyDisconnected ({z : ℂ | z.re ∈ Icc 0 m} ∩ φ ⁻¹' {p}))
    (hholo : ∀ z ∈ {z : ℂ | z.re ∈ Ioo 0 m}, DifferentiableAt ℂ (fun w => value (φ w)) z)
    (a0 a1 b0 b1 : ℝ) (M N : Curve) (hM : Cross m a0 a1 M) (hN : Cross m b0 b1 N)
    (h0 : a0 < b0) (h1 : a1 < b1) (h0' : b0 < a0 + fullTurn) (h1' : b1 < a1 + fullTurn)
    (d1 : Disjoint (range (lineOf M)) (range (lineOf N)))
    (d2 : Disjoint (range (lineOf N)) (range (fun t => lineOf M t + (fullTurn : ℂ) * Complex.I))) :
    ∃ B C : Ribbon, B.valid ∧ C.valid ∧
      (endsFull B ∧
        (IsOpen B.inner ∧ B.endFlanks ⊆ A.trace ∪ D.trace ∧ ∃ ε > 0,
          (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall B.entry ε \ (A.trace ∪ D.trace))
            (B.model.run t) ⊆ B.inner) ∧
          (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall B.exit ε \ (A.trace ∪ D.trace))
            (B.model.run t) ⊆ B.inner)) ∧
        (∀ u ∈ closure half \ half, B.chart u ∈ B.endFlanks → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
          connectedComponentIn (sBall (B.chart u) δ \ (A.trace ∪ D.trace)) (B.chart x) ⊆ B.outer)) ∧
      (endsFull C ∧
        (IsOpen C.inner ∧ C.endFlanks ⊆ A.trace ∪ D.trace ∧ ∃ ε > 0,
          (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall C.entry ε \ (A.trace ∪ D.trace))
            (C.model.run t) ⊆ C.inner) ∧
          (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall C.exit ε \ (A.trace ∪ D.trace))
            (C.model.run t) ⊆ C.inner)) ∧
        (∀ u ∈ closure half \ half, C.chart u ∈ C.endFlanks → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
          connectedComponentIn (sBall (C.chart u) δ \ (A.trace ∪ D.trace)) (C.chart x) ⊆ C.outer)) ∧
      Disjoint B.outer C.outer ∧ Disjoint (B.outer ∪ C.outer) (A.trace ∪ D.trace) ∧
      B.entry = (M.map fun z => φ (value z)).start ∧ B.exit = (M.map fun z => φ (value z)).finish ∧
      C.entry = (N.map fun z => φ (value z)).start ∧ C.exit = (N.map fun z => φ (value z)).finish ∧
      B.model = M.map (fun z => φ (value z)) ∧ C.model = N.map (fun z => φ (value z)) := by
  have h : Ch A D m φ :=
    ⟨hpos, hcont, hper, honto, hdeck, hleft, hright, hlight, hholo, hdis⟩
  set S : Set Sph := {φ ((a0 : ℂ) * Complex.I), φ ((m : ℂ) + (a1 : ℂ) * Complex.I),
    φ ((b0 : ℂ) * Complex.I), φ ((m : ℂ) + (b1 : ℂ) * Complex.I)} with hS
  have Sf : S.Finite := by simp [hS]
  have g0 : ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, φ ((y : ℂ) * Complex.I) ∉ S := by
    intro a b hab
    have := good h (o := 0) (by simp [hpos.le]) Sf a b hab
    simpa using this
  have g1 : ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, φ ((m : ℂ) + (y : ℂ) * Complex.I) ∉ S := fun a b hab =>
    good h (o := (m : ℂ)) (by simp [hpos.le]) Sf a b hab
  obtain ⟨F, V, U, E, G, W, Z, E', T1, T2, hU, hZ, hUZ, hself⟩ :=
    two_tubes_good hpos hM hN h0 h1 h0' h1' d1 d2 g0 g1
  have key : ∀ {X : Curve} {x0 x1 : ℝ} {F : SphereMap} {V U E : Set Sph}, Cross m x0 x1 X →
      N77_4Band.Tube m X F V U E → φ ((x0 : ℂ) * Complex.I) ∈ S → φ ((m : ℂ) + (x1 : ℂ) * Complex.I) ∈ S →
      (∃ (c1 c2 : Curve) (f1 f2 : ℝ → ℂ) (u0 u1 v0 v1 : ℝ), Below m u0 u1 v0 v1 c1 c2 f1 f2 ∧
        φ ((u0 : ℂ) * Complex.I) ∉ S ∧ φ ((m : ℂ) + (u1 : ℂ) * Complex.I) ∉ S ∧
        φ ((v0 : ℂ) * Complex.I) ∉ S ∧ φ ((m : ℂ) + (v1 : ℂ) * Complex.I) ∉ S ∧
        U = pt '' Band m f1 f2 ∧ E = pt '' flanks m u0 v0 u1 v1) →
      (∀ j : ℤ, j ≠ 0 →
        Disjoint U (OnePoint.map (fun w : ℂ => w + (fullTurn : ℂ) * (j : ℂ) * Complex.I) '' U)) →
      U ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} ∧ ∃ B : Ribbon, B.valid ∧ (endsFull B ∧
          (IsOpen B.inner ∧ B.endFlanks ⊆ A.trace ∪ D.trace ∧ ∃ ε > 0,
            (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall B.entry ε \ (A.trace ∪ D.trace))
              (B.model.run t) ⊆ B.inner) ∧
            (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall B.exit ε \ (A.trace ∪ D.trace))
              (B.model.run t) ⊆ B.inner)) ∧
          (∀ u ∈ closure half \ half, B.chart u ∈ B.endFlanks → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
            connectedComponentIn (sBall (B.chart u) δ \ (A.trace ∪ D.trace)) (B.chart x) ⊆ B.outer)) ∧
        B.outer = (fun x => φ (value x)) '' U ∧ B.entry = (X.map fun z => φ (value z)).start ∧
        B.exit = (X.map fun z => φ (value z)).finish ∧ B.model = X.map (fun x => φ (value x)) := by
    rintro X x0 x1 F V U E hX T s0 s1 ⟨c1, c2, f1, f2, u0, u1, v0, v1, hb, n1, n2, n3, n4, rfl, rfl⟩ hself
    have Us : pt '' Band m f1 f2 ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} := image_mono fun z hz => hz.2
    obtain ⟨hK, hc⟩ := band_facts hb hpos
    obtain ⟨B, v, f, o, en, ex, md⟩ := ribbon_of_tube h hX T Us hK
      (Q := {(u0 : ℂ) * Complex.I, (m : ℂ) + (u1 : ℂ) * Complex.I, (v0 : ℂ) * Complex.I,
        (m : ℂ) + (v1 : ℂ) * Complex.I}) (by simp)
      (by
        intro q hq
        have : φ q ∉ S := by
          rcases hq with rfl | rfl | rfl | rfl
          exacts [n1, n2, n3, n4]
        exact ⟨fun e => this (e ▸ s0), fun e => this (e ▸ s1)⟩)
      hc hself
    have vm := v.2.2.2.2
    refine ⟨Us, B, v, f, o, ?_, ?_, md⟩
    · rw [← md]; exact vm.2.1.symm
    · rw [← md]; exact vm.2.2.1.symm
  obtain ⟨Us, B, Bv, Bf, Bo, Ben, Bex, Bm⟩ := key hM T1 (by simp [hS]) (by simp [hS]) hU
    fun j hj => (hself j hj).1
  obtain ⟨Zs, C, Cv, Cf, Co, Cen, Cex, Cm⟩ := key hN T2 (by simp [hS]) (by simp [hS]) hZ
    fun j hj => (hself j hj).2
  have dBC : Disjoint B.outer C.outer := by
    rw [Bo, Co, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    obtain ⟨a, ha, rfl⟩ := Us hx
    obtain ⟨b, hb, rfl⟩ := Zs hy
    obtain ⟨k, hk⟩ := h.deck a ha b hb e.symm
    refine (hUZ (-k)).le_bot ⟨hx, pt b, hy, ?_⟩
    show pt (b + (fullTurn : ℂ) * ((-k : ℤ) : ℂ) * Complex.I) = pt a
    rw [hk]; congr 1; push_cast; ring
  have nR : ∀ {X : Set Sph}, X ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} →
      Disjoint ((fun x => φ (value x)) '' X) (A.trace ∪ D.trace) := by
    intro X hX
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hX hx
    exact inner_notMem h ha
  refine ⟨B, C, Bv, Cv, Bf, Cf, dBC, disjoint_union_left.2 ⟨?_, ?_⟩, Ben, Bex, Cen, Cex, Bm, Cm⟩
  · rw [Bo]; exact nR Us
  · rw [Co]; exact nR Zs

end IGBlueprint.Lib.N77_4StripRibbons
