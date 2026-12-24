import IGBlueprint.Lib.N11_4SsbStg
import IGBlueprint.Lib.N11_4SsbOnc
import IGBlueprint.Lib.N50_2FinGeo
import IGBlueprint.Lib.N8_2FinJn
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N11_4RokTip

/-! # Node 11.4, `AfterStep`: the chord after a stroke

`Cut Φ z σ a t`: a posed chord, a stroke and its stage, which is regular up to `t`. `Cut.chart`, `Cut.reg`: the chart and the region after the stroke; `Cut.path`: the
path; `Cut.aim`: the aim is not on the stroke; `no_run`: a path of a stage does not run along the line. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N11_3Fin (I0 I1)

variable {A : Scheme} {Φ : Strand A} {z : Pt} {σ : Curve} {a : Stage} {t : ℝ≥0}

/-- A connected set on the path of a stage which misses the open half plane is a point. -/
theorem no_run {y : Curve} (hy : N11_4Sqc.Nice y) {s : Set Sph} (hs : IsPreconnected s) (h1 : s ⊆ y.trace) (h2 : Disjoint s half) : s.Subsingleton := by
  set f : unitInterval → Sph := fun r => y.run r with hf
  have fc : Continuous f := (N17_2Window.continuous_run y).comp continuous_subtype_val
  have fi : Function.Injective f := fun r r' e => Subtype.ext (hy.simple r.2 r'.2 e)
  have hK := hs.preimage_of_isClosedMap fi fc.isClosedMap fun p hp => by
    obtain ⟨r, hr, e⟩ := h1 hp; exact ⟨⟨r, hr⟩, e⟩
  have key : ∀ r r' : unitInterval, f r ∈ s → f r' ∈ s → r < r' → False := fun r r' m m' hlt => by
    obtain ⟨u, hu, hH⟩ := hy.thin r r' r.2.1 hlt r'.2.2
    have hu1 : u ∈ unitInterval := ⟨r.2.1.trans hu.1, hu.2.trans r'.2.2⟩
    have h3 : (⟨u, hu1⟩ : unitInterval) ∈ f ⁻¹' s := hK.ordConnected.out m m' ⟨hu.1, hu.2⟩
    refine disjoint_left.1 h2 h3 ⟨_, hH, ?_⟩
    exact N11_4Sqc.pt_pth hy.fin hu1
  intro p hp q hq
  obtain ⟨r, hr, rfl⟩ := h1 hp
  obtain ⟨r', hr', rfl⟩ := h1 hq
  rcases lt_trichotomy r r' with h | h | h
  · exact (key ⟨r, hr⟩ ⟨r', hr'⟩ hp hq h).elim
  · rw [h]
  · exact (key ⟨r', hr'⟩ ⟨r, hr⟩ hq hp h).elim

/-- A posed chord, a stroke from it, and the stage of the stroke. -/
structure Cut (Φ : Strand A) (z : Pt) (σ : Curve) (a : Stage) (t : ℝ≥0) : Prop where
  posed : Posed Φ univ z
  link : Linked z
  stroke : Stroke Φ z σ
  fine : N11_1FinDefs.Fine z.d.w a
  reg : N42_1Fin.Reg z.d.w a
  pos : 0 < t
  le : (t : ℝ≥0∞) ≤ a.life
  nice : N11_4Sqc.Nice (a.segment t)
  img : (a.segment t).map z.d.f = σ

theorem cut_of (h : Posed Φ univ z) (l : Linked z) (S : Stroke Φ z σ) : ∃ (a : Stage) (t : ℝ≥0), Cut Φ z σ a t := by
  obtain ⟨a, t, hf, h0, ht, e⟩ := S.stage
  have hs := N11_4Sqc.simple_of_map hf h0 ht h.chart.2 h.chart.1.2.2.1.injOn (e.symm ▸ S.simple)
  obtain ⟨b, T, h1, h2, h3, h4, h5⟩ := reg_of h.ordered hf h0 ht hs
  exact ⟨b, T, h, l, S, h1, h2, h3, h4, N11_4Sqc.nice_of_fine h1 h3 h4 (h5.symm ▸ hs), h5.symm ▸ e⟩

/-- The chord after the stroke. -/
def nxt (z : Pt) (a : Stage) (t : ℝ≥0) : ChordData := ⟨a.reword z.d.w t, z.d.f ∘ a.zipChart t⟩

namespace Cut
variable (C : Cut Φ z σ a t)
include C

theorem geo : N42_1Fin.Geo (a.zipChart t) (a.segment t) := C.reg.geo C.pos C.le

theorem tr : σ.trace = z.d.f '' (a.segment t).trace := by
  rw [← C.img]; exact N11_4Sqc.trace_pic C.posed.chart.2 C.geo.sub

theorem zcl {q : Sph} (hq : q ∈ closure half) : a.zipChart t q ∈ closure half :=
  ((C.geo.up.mono_right sdiff_subset).closure_of_continuousOn C.geo.cont) hq

theorem start : σ.start = z.P.finish := C.stroke.start.trans C.posed.tip

theorem finish : (nxt z a t).launch = σ.finish := by
  have h1 : ((a.segment t).map z.d.f).finish = z.d.f (a.segment t).finish := N62_6Fin.finish_map' (C.posed.chart.2.mono C.geo.sub)
  rw [← C.img, h1, ← C.geo.tip]; rfl

theorem zchord : ∃ U, U ⊆ half ∧ Extended (a.zipChart t) half U := by
  obtain ⟨b, hb, -, -, hbZ, hbs, -⟩ := C.reg.exists_fine C.pos C.le
  obtain ⟨U, hU, ⟨hE, -, -⟩⟩ := StrongMarkov.zipChart_chord hb.good.2.2.1 hb.good.2.2.2 hb.good.1 hb.good.2.1 C.pos
  rw [hbZ] at hE
  exact ⟨U, (comp_sub hU).trans sdiff_subset, hE⟩

theorem reg_sub : (nxt z a t).region ⊆ z.d.region := by
  rintro _ ⟨q, hq, rfl⟩
  exact mem_image_of_mem _ (C.geo.up hq).1

theorem chart : Extended (nxt z a t).f half (nxt z a t).region := by
  obtain ⟨U, hU, hE⟩ := C.zchord
  have h := C.posed.chart
  have e : pt '' {w : ℂ | w ∈ IGBlueprint.H ∧ pt w ∈ U} = U := by
    refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hw.2) fun q hq => ?_
    obtain ⟨w, hw, rfl⟩ := hU hq
    exact ⟨w, ⟨hw, hq⟩, rfl⟩
  have e2 : (nxt z a t).region = z.d.f '' U := by
    show (z.d.f ∘ a.zipChart t) '' half = _
    rw [image_comp, hE.1.2.2.1.image_eq]
  rw [e2]
  refine N50_2Fin.ext_comp (g := a.zipChart t) (f := z.d.f) (E := {w : ℂ | w ∈ IGBlueprint.H ∧ pt w ∈ U}) (fun w hw => hw.1) (e.symm ▸ hE) h.2 (fun w hw => h.1.2.2.2.2 w ⟨w, hw, rfl⟩) ?_
    (isOpen_image_uniform h C.posed.sub hU hE.1.2.1.1)
  rw [e]
  exact (h.1.2.2.1.injOn.mono hU).bijOn_image

theorem sub_half : (nxt z a t).region ⊆ half := C.reg_sub.trans C.posed.sub

theorem ptrace : (z.P.join σ).trace = z.P.trace ∪ σ.trace := N7_3Fin.trace_join C.start.symm

theorem psimple : (z.P.join σ).Simple :=
  N7_3Fin.simple_join C.start.symm C.posed.simple C.stroke.simple fun _ h1 h2 => C.stroke.meet ⟨h2, h1⟩

theorem path : (tot z σ (nxt z a t)).P = z.P.join σ := by
  have l := C.link
  have h1 : (z.u.2.join z.u.1).finish = z.m.start := (N1_1.join_finish _ _ l.first).trans l.second
  have h2 : z.m.finish = σ.start := l.last.trans C.stroke.start.symm
  have e : way z.u (z.m.join σ) = z.P.join σ := by
    rw [l.path]; exact (N8_2Fin.join_assoc' h1 h2).symm
  have h3 : (z.P.join σ).finish = σ.finish := N1_1.join_finish _ _ C.start.symm
  show (way z.u (z.m.join σ)).through {(nxt z a t).launch} = _
  rw [e, C.finish, ← h3, thr_finish C.psimple]

theorem comp : IsComp (half \ ((⋃ t, (flk Φ z.x z.y t).trace) ∪ (z.P.join σ).trace)) (nxt z a t).region := by
  rw [C.ptrace, C.tr, ← union_assoc]
  exact gate_region C.reg C.pos C.le C.geo.sub C.posed.chart C.posed.sub C.posed.region

/-- The aim is not on the stroke. -/
theorem aim : Φ.b.turn (pt 0) ∉ (z.P.join σ).trace := by
  rw [C.ptrace]
  rintro (h | h)
  · exact C.posed.aim h
  · rw [C.tr] at h
    obtain ⟨q, hq, e⟩ := h
    obtain ⟨φ, V, L, -, -⟩ := C.posed.lane
    have hw : Φ.b.turn (pt 0) ∈ wal Φ z.y := by
      rw [wal_eq z.x]
      rcases end_two Φ.b with k | k <;> rw [k]
      · rw [← L.chord.1]; exact ⟨0, I0, rfl⟩
      · rw [← L.chord.2.1]; exact ⟨1, I1, rfl⟩
    have := C.posed.once hw C.posed.aim (C.geo.sub hq) N17_2Chart.pole_mem e C.posed.goal
    exact C.geo.fin (this ▸ hq)

/-- The line after the stroke does not rest on an interval. -/
theorem moves (p : Sph) {x y : ℝ} (hxy : x < y) : ∃ v ∈ Ioo x y, (nxt z a t).f (realPt v) ≠ p := by
  obtain ⟨v, hv, h⟩ := N11_4.fibre_no_interval C.chart C.sub_half p (x₀ := (x + y) / 2) (ρ := (y - x) / 2) (by linarith)
  exact ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, h⟩

theorem cont : Continuous fun v : ℝ => (nxt z a t).f (realPt v) :=
  C.chart.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun v => realPt_mem v

theorem seg_img {q : Sph} (hq : q ∈ (a.segment t).trace) : z.d.f q ∈ σ.trace := C.tr ▸ mem_image_of_mem _ hq

end Cut

end IGBlueprint.Lib.N11_4Ssn
