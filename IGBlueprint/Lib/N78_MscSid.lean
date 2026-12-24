import IGBlueprint.Lib.N78_MscTra

/-! Node 78.1, the Markov step, `SideChartStep`: a pocket of the traversal in the log plane.
`cmp l 𝔭`: the chart of the pocket followed by the chart of the lens. `near_down`, `far_up`: a pocket on the right lies below the
moving line, a pocket on the left above it. `ray_base`, `ray_opp`: the two real rays run on the two lines. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.E3.Msc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N77_2Fin (Core proper_deck)

variable {a b : Passage} {l : Lens} {X : Curve} {χ : ℝ → ℝ} {𝔭 : Pocket}

def cmp (l : Lens) (𝔭 : Pocket) (x : Sph) : Sph := l.chart (𝔭.chart x)

theorem pocket_maps (hp : 𝔭.ofChord X) : MapsTo 𝔭.chart (closure half) (closure half) := fun x hx => by
  have h1 : 𝔭.chart x ∈ closure (onSphere 𝔭.dom) := N7_3Pocket.closed_image hp ▸ mem_image_of_mem _ hx
  exact closure_mono (fun z hz => (N7_3Pocket.dom_in hp hz).1) h1

theorem cmp_cont (hv : l.valid) (hp : 𝔭.ofChord X) : ContinuousOn (cmp l 𝔭) (closure half) :=
  hv.2.2.1.comp hp.2.2.2.2.1.1.1.2 (pocket_maps hp)

theorem cmp_inj (hv : l.valid) (hp : 𝔭.ofChord X) : InjOn (cmp l 𝔭) (closure half) := fun _ hx _ hy e =>
  hp.2.2.2.2.1.2 hx hy (hv.2.2.2.1.injOn (pocket_maps hp hx) (pocket_maps hp hy) e)

theorem coord_dom (hp : 𝔭.ofChord X) {w : ℂ} (hw : w ∈ H) : localCoord 𝔭.chart w ∈ points 𝔭.dom :=
  (N4_5J.pocket_facts hp).2.2.2.1 ▸ mem_image_of_mem _ hw

theorem dom_half (hp : 𝔭.ofChord X) {ζ : ℂ} (h : ζ ∈ points 𝔭.dom) : ζ ∈ H := (N9_8.dom_subset hp h).1

theorem half_slit {ζ : ℂ} (h : ζ ∈ H) : ζ ∈ closure H \ {0} := ⟨subset_closure h, fun e => by
  rw [mem_singleton_iff.1 e] at h; exact lt_irrefl (0 : ℝ) h⟩

theorem chart_packed (hL : LiftOK l) {ζ : ℂ} (h : ζ ∈ closure H \ {0}) : l.chart (pt ζ) = packed (l.liftMap ζ) := hL.chart ζ h

theorem cmp_pt (hL : LiftOK l) (hp : 𝔭.ofChord X) {w : ℂ} (hw : w ∈ H) :
    cmp l 𝔭 (pt w) = packed (l.liftMap (localCoord 𝔭.chart w)) := by
  rw [cmp, N17_2Chart.chart_pt (N6_5Fin.pole_dom hp) hp.2.2.2.2.1 hw]
  exact chart_packed hL (half_slit (dom_half hp (coord_dom hp hw)))

/-- The pocket misses the moving line. -/
theorem off_line (hL : LiftOK l) (T : Tra l b X χ) (hp : 𝔭.ofChord X) {ζ : ℂ} (h : ζ ∈ points 𝔭.dom) :
    l.liftMap ζ ∉ range b.pos := fun h1 => by
  have h2 := N9_8.dom_subset hp h
  refine h2.2 (T.hit _ (N4_5.pt_mem_closure_half (le_of_lt h2.1)) ?_)
  rw [chart_packed hL (half_slit h2.1)]
  exact arcSet_packed.2 h1

theorem closure_dom {V : Window} {y : ℂ} (h : pt y ∈ closure (onSphere V)) : y ∈ closure (points V) := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
  exact h

/-- A connected domain off the line lies on the side of one limit point. -/
theorem side_all (hL : LiftOK l) (hp : 𝔭.ofChord X) {S S' : Set ℂ} (hS : IsOpen S) (hS' : IsOpen S') (hd : Disjoint S S')
    (hc : ∀ ζ ∈ points 𝔭.dom, l.liftMap ζ ∈ S ∪ S') {y : ℂ} (hy : y ∈ closure H \ {0}) (hyd : pt y ∈ closure (onSphere 𝔭.dom))
    (hyS : l.liftMap y ∈ S) : ∀ ζ ∈ points 𝔭.dom, l.liftMap ζ ∈ S := by
  have hsub : points 𝔭.dom ⊆ closure H \ {0} := fun ζ h => half_slit (dom_half hp h)
  have h1 := (hL.cont y hy).mono hsub
  have : (𝓝[points 𝔭.dom] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (closure_dom hyd)
  obtain ⟨ζ, hζS, hζ⟩ := ((h1.eventually (hS.mem_nhds hyS)).and self_mem_nhdsWithin).exists
  have hpre : IsPreconnected (l.liftMap '' points 𝔭.dom) := by
    obtain ⟨z, -, hz⟩ := hp.2.2.2.1
    exact (hz ▸ isPreconnected_connectedComponentIn).image _ (hL.cont.mono hsub)
  have hne : (l.liftMap '' points 𝔭.dom ∩ S).Nonempty := ⟨l.liftMap ζ, mem_image_of_mem _ hζ, hζS⟩
  have hcov : l.liftMap '' points 𝔭.dom ⊆ S ∪ S' := image_subset_iff.2 hc
  have h2 := hpre.subset_left_of_subset_union hS hS' hd hcov hne
  exact fun w hw => h2 (mem_image_of_mem _ hw)

/-- The real rays of a lens run on its two lines. -/
theorem bank_line {f : Passage} (hf : ProperLine f.pos) {x y : Sph} {e : Side} (h : (f.packedLine.between x y).openTrace = bank l.chart e)
    {t : ℝ} (ht : t ∈ e.ray) : l.chart (realPt t) ∈ arcSet f.pos := by
  have h1 : l.chart (realPt t) ∈ (f.packedLine.between x y).openTrace := by
    rw [h]; exact ⟨realPt t, ⟨t, ht, rfl⟩, rfl⟩
  have h2 := N9_8.openTrace_part_subset _ _ _ h1
  rwa [packed_trace hf] at h2

/-- A base point of the pocket. -/
theorem base_pt (hp : 𝔭.ofChord X) {x : ℝ} (hx : x ∈ 𝔭.side.ray) : ∃ y ∈ 𝔭.side.ray, 𝔭.chart (realPt x) = realPt y ∧
    realPt y ∉ X.trace ∧ realPt y ∈ closure (onSphere 𝔭.dom) := by
  have h1 : 𝔭.chart (realPt x) ∈ 𝔭.base := ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := hp.2.2.2.2.2.1 h1
  exact ⟨y, hy, e.symm, fun h => disjoint_left.1 hp.2.2.2.2.2.2.1 h1 (e ▸ h), e ▸ N7_3Pocket.base_closure hp h1⟩

theorem ray_opp (T : Tra l b X χ) (hp : 𝔭.ofChord X) {x : ℝ} (hx : x ∈ 𝔭.side.opp.ray) : cmp l 𝔭 (realPt x) ∈ arcSet b.pos :=
  T.arc (N7_3Pocket.opp_mem hp hx)

theorem ray_base {f : Passage} (hf : ProperLine f.pos) (hp : 𝔭.ofChord X)
    (h : (f.packedLine.between l.entry l.exit).openTrace = bank l.chart 𝔭.side) {x : ℝ} (hx : x ∈ 𝔭.side.ray) :
    cmp l 𝔭 (realPt x) ∈ arcSet f.pos := by
  obtain ⟨y, hy, e, -⟩ := base_pt hp hx
  rw [cmp, e]
  exact bank_line hf h hy

theorem sign_mem (e : Side) : e.sign ∈ e.ray := by cases e <;> simp [Side.ray, Side.sign]

theorem ray_slit {e : Side} {y : ℝ} (hy : y ∈ e.ray) : (y : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH y, fun h => by
  have h1 : y = 0 := Complex.ofReal_eq_zero.1 h
  rw [h1] at hy
  have h2 : 0 < e.sign * 0 := hy
  rw [mul_zero] at h2
  exact lt_irrefl _ h2⟩

/-- A limit point of the pocket on the held wall and off the moving line. -/
theorem wall_pt (hL : LiftOK l) (T : Tra l b X χ) {f : Passage} (hf : ProperLine f.pos) (hp : 𝔭.ofChord X)
    (h : (f.packedLine.between l.entry l.exit).openTrace = bank l.chart 𝔭.side) :
    ∃ y : ℂ, y ∈ closure H \ {0} ∧ pt y ∈ closure (onSphere 𝔭.dom) ∧ l.liftMap y ∈ range f.pos ∧ l.liftMap y ∉ range b.pos := by
  obtain ⟨y, hy, -, hyX, hyd⟩ := base_pt hp (sign_mem 𝔭.side)
  have hs := ray_slit hy
  have e : l.chart (realPt y) = packed (l.liftMap y) := chart_packed hL hs
  refine ⟨y, hs, hyd, arcSet_packed.1 (e ▸ bank_line hf h hy), fun h1 => hyX ?_⟩
  exact T.hit _ (N9_8.realPt_mem_closure_half y) (e ▸ arcSet_packed.2 h1)

theorem near_down (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (hL : LiftOK l) (T : Tra l b X χ)
    (hp : 𝔭.ofChord X) (hs : 𝔭.side = .right) : ∀ ζ ∈ points 𝔭.dom, l.liftMap ζ ∈ downSet b.pos := by
  obtain ⟨y, h1, h2, ⟨r, hr⟩, h4⟩ := wall_pt hL T h.lf hp (hs ▸ hl.2.2.2.2.1)
  obtain ⟨o1, o2, o3, o4, -⟩ := h.lg.sides
  refine side_all hL hp o2 o1 o3.symm (fun ζ hζ => ?_) h1 h2 ?_
  · rw [union_comm, o4]; exact off_line hL T hp hζ
  · by_contra h5
    exact h4 (mem_range_of_notMem h.lg (hr ▸ h.lo.down h.lf r) h5)

theorem far_up (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (hL : LiftOK l) (T : Tra l b X χ)
    (hp : 𝔭.ofChord X) (hs : 𝔭.side = .left) : ∀ ζ ∈ points 𝔭.dom, l.liftMap ζ ∈ upSet b.pos := by
  have hf : ProperLine (a.translate 1).pos := proper_deck h.lf 1
  obtain ⟨y, h1, h2, ⟨r, hr⟩, h4⟩ := wall_pt hL T hf hp (hs ▸ hl.2.2.2.2.2)
  obtain ⟨o1, o2, o3, o4, -⟩ := h.lg.sides
  refine side_all hL hp o1 o2 o3 (fun ζ hζ => ?_) h1 h2 ?_
  · rw [o4]; exact off_line hL T hp hζ
  · by_contra h5
    exact h4 (mem_range_of_notMem h.lg h5 (hr ▸ h.hi.up hf r))

end IGBlueprint.E3.Msc
end
