import IGBlueprint.Lib.N11_4RdlArc
import IGBlueprint.Lib.S2_N11_4Check
import IGBlueprint.Lib.N11_4AdmFix

/-! # Node 11.4, `LivePart`: the middle misses the ends of the shields

`mid_off`: from its box on, away from the tip, a middle of the test misses the end pieces of the shields of EVERY walk of the test, not
only of the walk it was drawn with: an active end piece lies in its tube, which the central arcs miss (`Central.mixed`), an inactive one on
the line. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke

local notation "I" => unitInterval

/-- The map of a zoom. -/
def zm (e : End) (d : ℝ) : SphereMap := dilation (Real.exp (-(e.sign * d)))

theorem zm_inj (e : End) (d : ℝ) : Function.Injective (zm e d) := fun p q h => by
  have back : ∀ z, dilation (Real.exp (e.sign * d)) (zm e d z) = z := fun z => dil_cancel _ z
  rw [← back p, ← back q, h]

theorem outward_zoom (e : End) (d : ℝ) (c : Curve) : e.outward (zoomEnd e d c) = (e.outward c).map (zm e d) := by
  have δc : Continuous (zm e d) := cont_zoom e d
  show e.outward (c.map (zm e d)) = _
  cases e
  · rfl
  · have r : ∀ c : Curve, End.top.outward c = c.rev := fun c => if_neg (by decide)
    rw [r, r]
    exact N3_2.rev_map isCompact_univ (subset_univ _) δc.continuousOn

/-- A curve through a box: the part up to the last `v`, and the rest. -/
theorem box_split {B : EndBox} (hB : B.valid) (a : Curve) : ∃ σ ∈ I, (B.toV a).trace = a.run '' Icc 0 σ ∧
    (B.fromV a) = a.part σ 1 := by
  obtain ⟨T, σ, c, -, -⟩ := N11_3Fin.exists_cut hB a
  have hz := N11_3Fin.run_cont a
  have hσ : σ ∈ I := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  refine ⟨σ, hσ, ?_, ?_⟩
  · rw [c.toV, N11_3Fin.seg_trace hz unitInterval.zero_mem hσ, uIcc_of_le hσ.1]
  · have h1 : B.fromV a = N11_3Fin.seg a.run σ 1 := by
      unfold EndBox.fromV
      rw [c.toV]
      have := N11_3Fin.seg_after hz unitInterval.zero_mem unitInterval.one_mem hσ
      simp only [sub_zero, one_mul, zero_add] at this
      rwa [← N11_3Fin.seg_run a] at this
    exact h1

/-- The curve in the coordinates of a label. -/
theorem zoomed {x : Curve} (hx : x.Simple) (hc : halfChord x) (e : End) (d : ℝ) :
    ∃ κ, N29_7Fin.Clock κ ∧ (e.outward (zoomEnd e d x)).Simple ∧
      (∀ u ∈ I, (e.outward (zoomEnd e d x)).run u = zm e d ((e.outward x).run (κ u))) ∧
      e.turn ((e.outward (zoomEnd e d x)).run 0) = pt 0 ∧ e.turn ((e.outward (zoomEnd e d x)).run 1) = pole := by
  obtain ⟨κ, hκ, h1, h2⟩ := map_clock (outward_facts hx hc e).1 (cont_zoom e d) (zm_inj e d)
  have h3 := outward_facts (N11_4ProtectedStroke.simple_zoom e d hx) (half_zoom hc e d) e
  refine ⟨κ, hκ, h3.1, fun u hu => ?_, h3.2.1, h3.2.2⟩
  rw [outward_zoom]
  exact h2 u hu

theorem clock_surj {κ : ℝ → ℝ} (hκ : N29_7Fin.Clock κ) : ∀ u ∈ I, ∃ w ∈ I, κ w = u := by
  intro u hu
  have := intermediate_value_Icc zero_le_one hκ.cont
  rw [hκ.zero, hκ.one] at this
  exact this hu

/-- An active end piece is the part of the curve before its box. -/
theorem end_toV {A : ArcLabel} {e : End} {d : ℝ} {extra : Bool} (hB : A.B.valid) {c : Curve} (hc : c.Simple)
    (hh : halfChord c) (hf : A.fits e d extra c) {θ : ℝ} (hθ : LastIn (e.outward c) (A.gate e d) θ) {u : ℝ} (hu : u ∈ Icc 0 θ) :
    zm e d ((e.outward c).run u) ∈ (A.B.toV (e.outward (zoomEnd e d c))).trace := by
  obtain ⟨κ, hκ, hs, hrun, h0, h1⟩ := zoomed hc hh e d
  obtain ⟨l, hl, htr⟩ := passes_last hB hs (end_not_half e (Or.inl h0)) (end_not_half e (Or.inr h1)) hf.1
  have θI : θ ∈ I := Ioo_subset_Icc_self hθ.mem
  obtain ⟨w, hw, rfl⟩ := clock_surj hκ θ θI
  obtain ⟨v, hv, rfl⟩ := clock_surj hκ u ⟨hu.1, hu.2.trans θI.2⟩
  have hwl : w ≤ l := by
    by_contra hn
    refine hl.out w ⟨not_le.1 hn, hw.2⟩ ?_
    rw [hrun w hw]
    obtain ⟨q, hq, e1⟩ := hθ.hit
    rw [← e1]
    show dilation _ (dilation _ q) ∈ _
    rw [dil_cancel']
    exact hq
  rw [htr, ← hrun v hv]
  exact ⟨v, ⟨hv.1, ((hκ.mono.le_iff_le hv hw).1 hu.2).trans hwl⟩, rfl⟩

variable {A : Scheme} {p : Profile} {L D : ℝ}

/-- An inactive end piece lies on the line. -/
theorem end_ray (hL : 0 < L) {B : Labels} {e : End} {d : ℝ} {j : Fin B.w} {w : Walks} (hw : w.proper)
    (hok : B.shieldOK p e L j d w) {s : Side} (h0 : e.wallValue (p.wall s) = 0) {θ : ℝ}
    (hθ : LastIn (e.outward (walkArc w s false)) (extendedLevel e d) θ) {u : ℝ} (hu : u ∈ Icc 0 θ) :
    (e.outward (walkArc w s false)).run u ∈ closure s.physicalRay := by
  have ha := hw.2 s true
  have hb := hw.2 s false
  obtain ⟨as_, a0, a1⟩ := outward_facts ha.1 ha.2 e
  obtain ⟨bs, b0, b1⟩ := outward_facts hb.1 hb.2 e
  obtain ⟨-, un2, un3, -⟩ := hok.1 s
  obtain ⟨-, c, ⟨p', hp', ec⟩, hct, hdis⟩ := un2 h0.le
  have ends := circle_end a0 a1 d
  obtain ⟨θ', hθ', img⟩ := last_transfer bs as_ (sev_symm (un3 h0)) (circle_sub hL e) hθ ends.1 ends.2
  obtain ⟨v, hv, ev⟩ : (e.outward (walkArc w s false)).run u ∈ (e.outward (walkArc w s true)).run '' Icc 0 θ' :=
    img ▸ mem_image_of_mem _ hu
  rw [← ev]
  refine hct ?_
  rw [← ec, prefix_trace hp']
  refine ⟨v, ⟨hv.1, hv.2.trans (le_of_lt ?_)⟩, rfl⟩
  by_contra k
  rw [← ec, after_of_simple as_ hp'] at hdis
  exact Set.disjoint_left.1 hdis (mem_part_trace as_ hp' ⟨not_lt.1 k, hθ'.mem.2.le⟩) (circle_sub hL e hθ'.hit)

/-- The part of the middle from its box on, as a set in the plane. -/
def rest (B : EndBox) (e : End) (h : ℝ) (x : Curve) : Set Sph := {q | zm e h q ∈ (B.fromV (e.outward (zoomEnd e h x))).trace}

/-- Points of the rest: on the open chord, or its far end. The rest is connected and begins on the box. -/
theorem rest_facts {B : EndBox} (hB : B.valid) {e : End} {h : ℝ} {x : Curve} (hx : Middle x)
    (hp : B.passes (e.outward (zoomEnd e h x))) : IsPreconnected (rest B e h x) ∧ (∃ q ∈ rest B e h x, q ∈ x.openTrace ∧ zm e h q ∈ B.v) ∧
      (∃ q ∈ rest B e h x, e.turn q = pole) ∧ ∀ q ∈ rest B e h x, q ∈ x.openTrace ∨ e.turn q = pole := by
  obtain ⟨κ, hκ, hs, hrun, h0, h1⟩ := zoomed hx.2.1 hx.1 e h
  set a := e.outward (zoomEnd e h x) with ha
  obtain ⟨l, hl, htr⟩ := passes_last hB hs (end_not_half e (Or.inl h0)) (end_not_half e (Or.inr h1)) hp
  obtain ⟨σ, hσ, e1, e2⟩ := box_split hB a
  have hlI : l ∈ I := Ioo_subset_Icc_self hl.mem
  have eσ : σ = l := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv, ev⟩ : a.run σ ∈ a.run '' Icc 0 l := htr ▸ e1 ▸ mem_image_of_mem _ ⟨hσ.1, le_rfl⟩
      exact (hs ⟨hv.1, hv.2.trans hlI.2⟩ hσ ev) ▸ hv.2
    · obtain ⟨v, hv, ev⟩ : a.run l ∈ a.run '' Icc 0 σ := e1 ▸ htr ▸ mem_image_of_mem _ ⟨hlI.1, le_rfl⟩
      exact (hs ⟨hv.1, hv.2.trans hσ.2⟩ hlI ev) ▸ hv.2
  rw [eσ] at e2
  have tr : (B.fromV a).trace = a.run '' Icc l 1 := by rw [e2]; exact part_trace hlI unitInterval.one_mem hlI.2
  obtain ⟨-, y0, y1⟩ := outward_facts hx.2.1 hx.1 e
  -- the rest, on the clock of the chord
  have er : rest B e h x = (e.outward x).run '' Icc (κ l) 1 := by
    ext q
    show zm e h q ∈ (B.fromV a).trace ↔ _
    rw [tr]
    constructor
    · rintro ⟨u, hu, eu⟩
      have uI : u ∈ I := ⟨hlI.1.trans hu.1, hu.2⟩
      rw [hrun u uI] at eu
      exact ⟨κ u, ⟨(hκ.mono.le_iff_le hlI uI).2 hu.1, (hκ.maps uI).2⟩, zm_inj e h eu⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨v, hv, rfl⟩ := clock_surj hκ u ⟨(hκ.maps hlI).1.trans hu.1, hu.2⟩
      exact ⟨v, ⟨(hκ.mono.le_iff_le hlI hv).1 hu.1, hv.2⟩, hrun v hv⟩
  have κ0 : 0 < κ l := hκ.zero ▸ hκ.mono unitInterval.zero_mem hlI hl.mem.1
  have κ1 : κ l < 1 := hκ.one ▸ hκ.mono hlI unitInterval.one_mem hl.mem.2
  have hopen : ∀ u ∈ Ioo (0:ℝ) 1, (e.outward x).run u ∈ x.openTrace := by
    intro u hu
    have hm : (e.outward x).run u ∈ x.trace := by
      have : (e.outward x).run u ∈ (e.outward x).trace := ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
      cases e
      · exact this
      · exact N14_1.trace_rev_eq x ▸ this
    have ne0 : e.turn ((e.outward x).run u) ≠ pt 0 := fun k => hu.1.ne'
      (turned_inj hx.2.1 hx.1 e ⟨hu.1.le, hu.2.le⟩ unitInterval.zero_mem (k.trans y0.symm))
    have ne1 : e.turn ((e.outward x).run u) ≠ pole := fun k => hu.2.ne
      (turned_inj hx.2.1 hx.1 e ⟨hu.1.le, hu.2.le⟩ unitInterval.one_mem (k.trans y1.symm))
    rcases N9_3Fin.trace_split x hm with k | k | k
    · exact k
    · rw [k, hx.1.1] at ne0 ne1
      cases e
      · exact absurd rfl ne0
      · exact absurd exch_zero ne1
    · rw [k, hx.1.2.1] at ne0 ne1
      cases e
      · exact absurd rfl ne1
      · exact absurd exch_pole ne0
  refine ⟨?_, ⟨(e.outward x).run (κ l), ?_, hopen _ ⟨κ0, κ1⟩, ?_⟩, ⟨(e.outward x).run 1, ?_, y1⟩, ?_⟩
  · rw [er]
    exact isPreconnected_Icc.image _ (run_cont _).continuousOn
  · rw [er]; exact mem_image_of_mem _ ⟨le_rfl, κ1.le⟩
  · rw [← hrun l hlI]; exact hl.hit
  · rw [er]; exact mem_image_of_mem _ ⟨κ1.le, le_rfl⟩
  · rw [er]
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.2.eq_or_lt with k | k
    · right; rw [k]; exact y1
    · exact Or.inl (hopen u ⟨κ0.trans_le hu.1, k⟩)

end IGBlueprint.Lib.N11_4Rdl
