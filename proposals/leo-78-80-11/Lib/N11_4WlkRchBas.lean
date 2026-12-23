import IGBlueprint.Lib.N11_4RchSid
import IGBlueprint.Lib.N11_4RdgDefs
import IGBlueprint.Lib.S2_N11_4FrC
import IGBlueprint.Lib.S2_N11_4FrDRoot
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, `ChartStepR`: the cut of a key and its chart

`Bars`: what is used of the near parts of the two flanks. `Ctx`: a chart of the domain of a key, from the end to `F (r₀, 0)`.
`uniq_off`, `uniq_wall`: the chart is one to one off `K₁` and over the wall `re = r₀`.

Copy of `N11_4RchBas` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rch

open IGBlueprint.Lib.N11_4Rch

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4FrC (wl on_line line_off line_cl pole_off U_half turn_ne turn_cl line_turn turn_win box_valid wall_frame
  in_block box_sub_open)

variable {J : Junction} {r₀ : ℝ} {K₁ U₀ S : Set Sph} {k : Key} {U : Set Sph} {f : SphereMap}

/-- The near parts of the two flanks: off the box, off `K₁` in the window, on the line where there is no shield, simple arcs from the end
where there is one; they meet only at the end. -/
structure Bars (J : Junction) (K₁ : Set Sph) (k : Key) : Prop where
  area : ∀ t, Disjoint (bar J k t) (J.box .free).F.box.area
  off : ∀ t, ∀ p ∈ bar J k t, p ∈ Win J → p ∉ K₁
  wall : ∀ t, J.e.wallValue (J.p.wall t) = 0 → ∀ p ∈ bar J k t, p ∈ J.e.near (-(19 * J.L)) → p ∈ closure t.physicalRay
  arc : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → bar J k t ⊆ closure half ∧
    ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = bar J k t ∧
      g 0 = J.e.turn (pt 0) ∧ g 1 ∉ J.e.near (-(19 * J.L)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v → g u ∉ Win J → g v ∉ J.e.near (-(6 * J.L))
  apart : ∀ t, ∀ p ∈ closure half, p ∈ Win J → p ∈ shoreOf J k t → p ∈ bar J k t.opp → p = J.e.turn (pt 0)

/-- A chart of the domain of a key. -/
structure Ctx (J : Junction) (r₀ : ℝ) (K₁ U₀ S : Set Sph) (k : Key) (U : Set Sph) (f : SphereMap) : Prop where
  ok : Fit J
  dom : FreeDomain J r₀ K₁ U₀ S
  red : RedrawDomain J r₀ K₁ U₀ S k U
  bars : Bars J K₁ k
  chart : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)

theorem mem_rcut {p : Sph} : p ∈ rcut J K₁ k ↔ (p ∉ half ∨ p ∈ K₁) ∨ ∃ t, p ∈ bar J k t := by
  show (p ∈ halfᶜ ∪ K₁ ∪ ⋃ s, shiftH J '' (k.1 s).trace) ↔ _
  rw [mem_union, mem_union, mem_iUnion]
  rfl

theorem rcut_closed (D : FreeDomain J r₀ K₁ U₀ S) (k : Key) : IsClosed (rcut J K₁ k) :=
  isClosed_keyCut (N17_2Far.isOpen_half.isClosed_compl.union D.closed) _ _

theorem bar_closed (J : Junction) (k : Key) (t : Side) : IsClosed (bar J k t) :=
  (shiftH J).isClosedMap _ (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).isClosed

theorem bar_conn (J : Junction) (k : Key) (t : Side) : IsPreconnected (bar J k t) :=
  (isPreconnected_Icc.image _ (N1_2.continuousOn_run _)).image _ (shiftH J).continuous.continuousOn

theorem bar_nonempty (J : Junction) (k : Key) (t : Side) : (bar J k t).Nonempty :=
  ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1))⟩

theorem ray_off (t : Side) : closure t.physicalRay ⊆ halfᶜ := by
  refine closure_minimal ?_ N17_2Far.isOpen_half.isClosed_compl
  rintro _ ⟨y, -, rfl⟩
  exact line_off y

theorem win_19 (hJ : Fit J) : Win J ⊆ J.e.near (-(19 * J.L)) := near_sub _ (by linarith [hJ.pos])

theorem end_win (J : Junction) : J.e.turn (pt 0) ∈ Win J := near_mem_nhds J.e _ |> mem_of_mem_nhds

theorem area_near (hJ : Fit J) {n : ℝ} (hn : 4 ≤ n) : (J.box .free).F.box.area ⊆ J.e.near (-(n * J.L)) := by
  have hbox := hJ.box
  have hval := hJ.vband
  have e : (J.box .free).F.box = (J.A.mid J.i).B := hbox.box
  rw [e]
  exact fun p hp => near_sub _ (by nlinarith [hJ.pos]) (Front.band_near J.e hJ.pos (hval.1.2.2 hp) (hval.2.1 hp))

/-- A boundary point of a component of the complement lies on the cut. -/
theorem comp_cut {A V : Set Sph} (h : IsComp Aᶜ V) {p : Sph} (hp : p ∈ closure V) (hn : p ∉ V) : p ∈ A := by
  by_contra k
  obtain ⟨z, hz, e⟩ := h
  have hc : IsConnected V := e ▸ isConnected_connectedComponentIn_iff.2 hz
  have h1 : IsPreconnected (insert p V) := hc.isPreconnected.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
  have hzV : z ∈ V := e ▸ mem_connectedComponentIn hz
  have hV : V ⊆ Aᶜ := e ▸ connectedComponentIn_subset _ _
  have h2 := h1.subset_connectedComponentIn (mem_insert_of_mem p hzV) (insert_subset k hV)
  rw [← e] at h2
  exact hn (h2 (mem_insert _ _))

theorem R_sub (R : RedrawDomain J r₀ K₁ U₀ S k U) : U ⊆ (rcut J K₁ k)ᶜ := by
  obtain ⟨z, -, h⟩ := R.comp
  exact h ▸ connectedComponentIn_subset _ _

theorem R_half (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S k U) : U ⊆ half := R.sub.trans (U_half D)

/-- A set which joins `p` to the inside gives `p` in the closure. -/
theorem join_cl {C V : Set Sph} {p q : Sph} (hC : IsConnected C) (hp : p ∈ C) (hq : q ∈ C) (hqp : q ≠ p) (h : C \ {p} ⊆ V) :
    p ∈ closure (C ∩ V) := by
  by_contra k
  have h1 := hC.isPreconnected (closure (C ∩ V))ᶜ {p}ᶜ isClosed_closure.isOpen_compl isOpen_compl_singleton
    (fun x _ => by
      by_cases e : x = p
      · exact Or.inl (e ▸ k)
      · exact Or.inr e) ⟨p, hp, k⟩ ⟨q, hq, hqp⟩
  obtain ⟨x, hx, hx1, hx2⟩ := h1
  exact hx1 (subset_closure ⟨hx, h ⟨hx, hx2⟩⟩)

theorem F1_frame : (⟨1, 0⟩ : ℂ) ∈ EndBox.frame := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem F1_ne (hJ : Fit J) : (J.box .free).F.box.F ⟨1, 0⟩ ≠ J.e.turn (pt 0) := fun e =>
  turn_ne J.e (e ▸ (box_valid hJ).2.2 ⟨_, F1_frame, rfl⟩)

theorem end_cl (hJ : Fit J) (R : RedrawDomain J r₀ K₁ U₀ S k U) : J.e.turn (pt 0) ∈ closure U := by
  obtain ⟨C, -, hC, h1, h2, h3⟩ := R.join
  exact closure_mono inter_subset_right (join_cl hC h1 h2 (F1_ne hJ) h3)

/-- The points of the wall are boundary points. -/
theorem wall_cl (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S k U) {y : ℝ} (hy : |y| < 8 / 5) :
    wl J r₀ y ∈ closure U := by
  have hf := wall_frame D (hy.le.trans (by norm_num))
  set O : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} with hO
  have hOf : O ⊆ EndBox.frame := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2, D.range.2]⟩, hz.2.le.trans (by norm_num)⟩
  have h1 : (⟨r₀, y⟩ : ℂ) ∈ closure O := by
    have e : O = Ioo (-1 : ℝ) r₀ ×ℂ Ioo (-(8 / 5) : ℝ) (8 / 5) := by
      ext z
      simp only [hO, Complex.mem_reProdIm, mem_ofPred_eq, mem_Ioo, abs_lt]
    rw [e, Complex.closure_reProdIm, closure_Ioo (by linarith [D.range.1]), closure_Ioo (by norm_num)]
    have := abs_lt.1 hy
    exact ⟨⟨by show (-1 : ℝ) ≤ r₀; linarith [D.range.1], le_rfl⟩, this.1.le, this.2.le⟩
  exact closure_mono R.inner ((((box_valid hJ).1 _ hf).mono hOf).mem_closure_image h1)

theorem wall_half (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) {y : ℝ} (hy : |y| < 8 / 5) : wl J r₀ y ∈ half :=
  (N11_4Wlk.wall_mem hJ D hy).1

theorem wall_K (D : FreeDomain J r₀ K₁ U₀ S) {y : ℝ} (hy : |y| < 8 / 5) : wl J r₀ y ∈ K₁ := in_block D hy

theorem zero_lt : |(0 : ℝ)| < 8 / 5 := by norm_num

theorem exists_chart (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S k U) :
    ∃ f, ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0) := by
  refine N77_3Fin.exists_chordChart (rcut_closed D k).isCompact R.conn
    ⟨pole, mem_rcut.2 (Or.inl (Or.inl pole_off)), pt 0, mem_rcut.2 (Or.inl (Or.inl (turn_ne .bottom))), OnePoint.infty_ne_coe 0⟩ R.loc R.comp
    ⟨end_cl hJ R, fun h => turn_ne _ (R_half D R h)⟩ ⟨wall_cl hJ D R zero_lt, fun h => R_sub R h (mem_rcut.2 (Or.inl (Or.inr (wall_K D zero_lt))))⟩
    fun e => turn_ne J.e (e ▸ wall_half hJ D zero_lt)

/-- Taking a point of the wall away leaves the cut of the key connected. -/
theorem wall_punct (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (B : Bars J K₁ k) {y : ℝ} (hy : |y| < 8 / 5) :
    IsPreconnected (rcut J K₁ k \ {wl J r₀ y}) := by
  have h0 := N11_4Wlk.wall_punct hJ D hy
  have hw : ∀ t, wl J r₀ y ∉ bar J k t := fun t h =>
    disjoint_left.1 (B.area t) h ⟨_, wall_frame D (hy.le.trans (by norm_num)), rfl⟩
  have hs : (halfᶜ ∪ K₁) \ {wl J r₀ y} ⊆ rcut J K₁ k \ {wl J r₀ y} := fun p hp => ⟨mem_rcut.2 (Or.inl hp.1), hp.2⟩
  have hx : pole ∈ (halfᶜ ∪ K₁) \ {wl J r₀ y} :=
    ⟨Or.inl pole_off, fun e => pole_off ((show pole = wl J r₀ y from e) ▸ wall_half hJ D hy)⟩
  refine isPreconnected_of_forall pole fun p hp => ?_
  rcases mem_rcut.1 hp.1 with h | ⟨t, h⟩
  · exact ⟨_, hs, hx, ⟨h, hp.2⟩, h0⟩
  · obtain ⟨q, hq⟩ := bar_nonempty J k t
    refine ⟨(halfᶜ ∪ K₁) \ {wl J r₀ y} ∪ bar J k t, union_subset hs fun z hz => ⟨mem_rcut.2 (Or.inr ⟨t, hz⟩), fun e => hw t (e ▸ hz)⟩,
      Or.inl hx, Or.inr h, ?_⟩
    have hq' : ∃ q ∈ bar J k t, q ∈ halfᶜ ∪ K₁ := by
      by_cases ht : J.e.wallValue (J.p.wall t) = 0
      · refine ⟨q, hq, ?_⟩
        by_cases hn : q ∈ J.e.near (-(19 * J.L))
        · exact Or.inl (ray_off t (B.wall t ht q hq hn))
        · exact Or.inr (D.far fun h' => hn (win_19 hJ h'))
      · obtain ⟨-, g, -, -, g3, g4, -⟩ := B.arc t ht
        exact ⟨g 0, g3 ▸ mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩, Or.inl (g4 ▸ turn_ne _)⟩
    obtain ⟨q, hq1, hq2⟩ := hq'
    exact h0.union q ⟨hq2, fun e => hw t (e ▸ hq1)⟩ hq1 (bar_conn J k t)

namespace Ctx

variable (X : Ctx J r₀ K₁ U₀ S k U f)
include X

theorem pole_U : pole ∉ U := fun h => pole_off (R_half X.dom X.red h)

theorem im_cl {u : Sph} (hu : u ∈ closure half) : f u ∈ closure U := (N77_3Fin.closure_eq X.chart.1) ▸ mem_image_of_mem _ hu

theorem im_half {u : Sph} (hu : u ∈ closure half) : f u ∈ closure half := closure_mono (R_half X.dom X.red) (X.im_cl hu)

theorem im_in {u : Sph} (hu : u ∈ half) : f u ∈ U := X.chart.1.1.2.2.1.mapsTo hu

theorem im_out {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) : f u ∉ U := N77_3Fin.Sup.ext_out X.chart.1 hu hn

theorem im_cut {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) : f u ∈ rcut J K₁ k := comp_cut X.red.comp (X.im_cl hu) (X.im_out hu hn)

/-- Off `K₁` the chart is one to one. -/
theorem uniq_off {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (hK : f u ∉ K₁) (e : f v = f u) : v = u := by
  by_cases h : f u ∈ U
  · have h1 : u ∈ half := by_contra fun k => X.im_out hu k h
    have h2 : v ∈ half := by_contra fun k => X.im_out hv k (e ▸ h)
    exact X.chart.1.1.2.2.1.injOn h2 h1 e
  · exact preimage_unique (rcut_closed X.dom k) X.red.comp X.chart.1 (comp_cut X.red.comp (X.im_cl hu) h)
      (X.red.punct _ (X.im_cl hu) hK) hv hu e rfl

/-- Over the wall the chart is one to one. -/
theorem uniq_wall {y : ℝ} (hy : |y| < 8 / 5) {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (e1 : f u = wl J r₀ y)
    (e2 : f v = wl J r₀ y) : v = u :=
  preimage_unique (rcut_closed X.dom k) X.red.comp X.chart.1 (mem_rcut.2 (Or.inl (Or.inr (wall_K X.dom hy))))
    (wall_punct X.ok X.dom X.bars hy) hv hu e2 e1

theorem wall_off {y : ℝ} (hy : |y| < 8 / 5) {u : Sph} (e : f u = wl J r₀ y) : u ∉ half := fun h =>
  R_sub X.red (X.im_in h) (mem_rcut.2 (Or.inl (Or.inr (e ▸ wall_K X.dom hy))))

theorem end_off : f (pt 0) ∉ K₁ := by
  rw [X.chart.2.1]
  exact N11_4FrC.line_K X.dom (turn_ne _) (end_win J)

theorem pole_K : f pole ∈ K₁ := X.chart.2.2 ▸ wall_K X.dom zero_lt

/-- A point of the line which is not sent to `K₁` is sent to the line or to a flank, in the window. -/
theorem line_im {y : ℝ} (hK : f (realPt y) ∉ K₁) : f (realPt y) ∈ Win J ∧ (f (realPt y) ∉ half ∨ ∃ t, f (realPt y) ∈ bar J k t) := by
  refine ⟨off_cut_win X.dom hK, ?_⟩
  rcases mem_rcut.1 (X.im_cut (line_cl y) (line_off y)) with (h | h) | h
  · exact Or.inl h
  · exact absurd h hK
  · exact Or.inr h

end Ctx

end Lib.N11_4Wlk.Rch
end IGBlueprint
