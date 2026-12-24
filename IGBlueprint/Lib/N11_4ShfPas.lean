import IGBlueprint.Lib.N11_4ShfLnd
import IGBlueprint.Lib.N11_4SdgSt
import IGBlueprint.Lib.N11_4SsnLnk
import IGBlueprint.Lib.N8_2FinJn
import IGBlueprint.Lib.N11_4RgdScl

/-! # Node 11.4, `WholeStep`: a stroke which stops at the flank is a whole stroke of the pass

`End t w C`: the path `C` in the half plane is nice, keeps off the other half of the line and ends at its first dead point. `act_end`: put after a cursor of the pass with
the word `w` it gives a cursor of the pass. `rest_launch`, `rest_fresh`: **so after a stroke from a state the path is the one of a cursor again**, for both modes. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdg (dead Under Cht sd runs_st nextC)
open IGBlueprint.Lib.N11_4Sdm (Pt Ready Stroke wal rdg ded wnd)
open IGBlueprint.Lib.N11_4Sqc (Nice)
open IGBlueprint.Lib.StrongMarkov (segWord segChart)

local notation "I" => unitInterval

/-- A nice path up to its first dead point. -/
structure End (t : Side) (w : Word) (C : Curve) : Prop where
  nice : Nice C
  off : Disjoint C.trace t.opp.physicalRay
  dead : C.finish ∈ dead t w
  first : C.trace ∩ N11_4Sdg.dead t w ⊆ {C.finish}

theorem dead_tidy {t : Side} {w : Word} (hw : w.ordered) : dead t (tidy w) = dead t w := by
  ext p
  constructor <;> rintro ⟨r, h1, h2, h3⟩ <;> refine ⟨r, h1, ?_, h3⟩
  · rwa [tidy_cum hw] at h2
  · rwa [tidy_cum hw]

theorem End.tidy {t : Side} {w : Word} {C : Curve} (hw : w.ordered) (h : End t (tidy w) C) : End t w C :=
  ⟨h.nice, h.off, dead_tidy hw ▸ h.dead, dead_tidy (t := t) hw ▸ h.first⟩

theorem cl_cpt : IsCompact (closure half) := isClosed_closure.isCompact

theorem nice_sub {C : Curve} (h : Nice C) : C.trace ⊆ closure half := by
  rintro _ ⟨u, hu, rfl⟩; exact run_half h u hu

section
variable {k : ℝ} {t : Side} {w : Wall} {φ : SphereMap} {c : Cursor}

/-- **A whole stroke after a cursor.** -/
theorem act_end (hk : ordinary k) (hw : w.valid) (hφ : Cht φ) (hc : N11_4Sdg.Runs k t w c) (hr : c.w.ready) {Q : Curve} (hQ : End t c.w Q) :
    ∃ c', N11_4Sdg.Runs k t w c' ∧ strokePath φ c' = (strokePath φ c).join (Q.map (φ ∘ c.chart)) := by
  obtain ⟨h, hS⟩ := runs_st hk hw hc
  obtain ⟨V, hV, -⟩ := hφ.ext
  obtain ⟨a, ha, hF, hl, rfl⟩ := whole_of_nice hS.ord hQ.nice hQ.off hQ.dead
  refine ⟨nextC k c a, .act c a hc hr ha hF hl hQ.dead hQ.first, ?_⟩
  have hq := nice_sub hQ.nice
  have m := map_facts hq hS.trav.emb.cont
  have e1 : c.past.finish = (a.path.map c.chart).start := by rw [m.1, hS.trav.tip]; exact congrArg c.chart hQ.nice.start.symm
  have e2 : (a.path.map c.chart).trace ⊆ closure half := by
    rw [m.2.2]; rintro _ ⟨q, hq', rfl⟩; exact hS.trav.emb.maps (hq hq')
  show (c.past.join (a.path.map c.chart)).map φ = _
  rw [N8_2Fin.map_join' e1 hS.trav.walk.sub e2 hV.2, N17_2Chart.map_map cl_cpt cl_cpt hq hS.trav.emb.cont hS.trav.emb.maps hV.2]
  rfl

end

/-- **The picture of a nice path runs through each point once** if it is simple. -/
theorem run_inj {C : Curve} {f : SphereMap} (hC : Nice C) (hf : ContinuousOn f (closure half)) (hi : InjOn f half) (h : (C.map f).Simple) :
    InjOn (fun u => f (C.run u)) I := by
  have hc : ContinuousOn (fun u => f (C.run u)) I := hf.comp (N17_2Window.continuous_run C).continuousOn (run_half hC)
  obtain ⟨ψ, hψ⟩ := N17_3Fin.clocked_fun hc
  have hr : ∀ s ∈ I, (C.map f).run (ψ s) = f (C.run s) := hψ.run
  have key : ∀ x ∈ I, ∀ y ∈ I, x < y → f (C.run x) ≠ f (C.run y) := fun x hx y hy hxy e => by
    have e1 : ψ x = ψ y := h (hψ.maps hx) (hψ.maps hy) (by rw [hr x hx, hr y hy, e])
    have hcon : ∀ r ∈ Icc x y, f (C.run r) = f (C.run x) := fun r hr' => by
      have hrI : r ∈ I := ⟨hx.1.trans hr'.1, hr'.2.trans hy.2⟩
      rw [← hr r hrI, ← hr x hx, le_antisymm ((hψ.mono hrI hy hr'.2).trans e1.ge) (hψ.mono hx hrI hr'.1)]
    obtain ⟨m, m1, m2⟩ := exists_between hxy
    obtain ⟨m', m3, m4⟩ := exists_between m2
    obtain ⟨r, r1, r2⟩ := hC.thin x m hx.1 m1 (m2.le.trans hy.2)
    obtain ⟨s, s1, s2⟩ := hC.thin m' y (hx.1.trans (m1.trans m3).le) m4 hy.2
    have rI : r ∈ I := ⟨hx.1.trans r1.1, r1.2.trans (m2.le.trans hy.2)⟩
    have sI : s ∈ I := ⟨hx.1.trans ((m1.trans m3).le.trans s1.1), s1.2.trans hy.2⟩
    have hh : ∀ v ∈ I, N11_4Sqc.pth C v ∈ IGBlueprint.H → C.run v ∈ half := fun v hv h' => by
      rw [← N11_4Sqc.pt_pth hC.fin hv]; exact ⟨_, h', rfl⟩
    have e2 := hi (hh r rI r2) (hh s sI s2) ((hcon r ⟨r1.1, r1.2.trans m2.le⟩).trans (hcon s ⟨(m1.trans m3).le.trans s1.1, s1.2⟩).symm)
    linarith [hC.simple rI sI e2, r1.2, s1.1]
  intro x hx y hy e
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e (key x hx y hy h)
  · exact h
  · exact absurd e.symm (key y hy x hx h)

/-! ### The two modes -/

variable {A : Scheme} {Φ : Strand A} {z : Pt} {N₀ : ℕ} {B₀ : ℝ} {w : Wall} {φ : SphereMap} {C σ : Curve}

/-- The path after the stroke. -/
theorem way_join (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (S : Stroke Φ z σ) : way z.u (z.m.join σ) = (way z.u z.m).join σ :=
  (N8_2Fin.join_assoc' (N11_4Ssn.way_links h).2 ((N11_4Ssn.linked h hi).last.trans S.start.symm)).symm

/-- **From the start of a stroke.** -/
theorem rest_launch (hk : ordinary Φ.k) (hw : w.valid) (hφ : Cht φ) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {c : Cursor}
    (hc : N11_4Sdg.Runs Φ.k (sd Φ) w c) (hr : c.w.ready) (hp : strokePath φ c = way z.u z.m) (hd : z.d = tidyData φ c)
    (hC : End (sd Φ) z.d.w C) (S : Stroke Φ z σ) (e : C.map z.d.f = σ) : N11_4Sch.Rests Φ w φ (way z.u (z.m.join σ)) := by
  obtain ⟨h', hS⟩ := runs_st hk hw hc
  rw [hd] at hC e
  obtain ⟨c', h1, h2⟩ := act_end (φ := φ) hk hw hφ hc hr (hC.tidy hS.ord)
  exact ⟨c', h1, by rw [h2, way_join h hi S, hp, ← e]; rfl⟩

/-- **After the beginning of a stroke.** -/
theorem rest_fresh (hk : ordinary Φ.k) (hw : w.valid) (hφ : Cht φ) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {c : Cursor} {y b : Curve}
    (U : Under (sd Φ) w φ (N11_4Sch.frs Φ) (way z.u z.m) c y b z.d) (hC : End (sd Φ) z.d.w C) (S : Stroke Φ z σ) (e : C.map z.d.f = σ)
    (hg : z.d.goal ∉ σ.trace) : N11_4Sch.Rests Φ w φ (way z.u (z.m.join σ)) := by
  obtain ⟨h', hS⟩ := runs_st hk hw U.runs
  obtain ⟨V, hV, -⟩ := hφ.ext
  set Ψ : Strand A := N11_4Sch.frs Φ with hΨ
  have hcψ : ContinuousOn (φ ∘ c.chart) (closure half) := hV.2.comp hS.trav.emb.cont hS.trav.emb.maps
  have dd : ∀ q : Sph, dilation (Real.exp (-(Ψ.J₁.e.sign * -(ht Ψ)))) (dilation (Real.exp (-(Ψ.J₁.e.sign * ht Ψ))) q) = q := fun q => by
    rw [N11_4.dil_dil, ← Real.exp_add, show -(Ψ.J₁.e.sign * -(ht Ψ)) + -(Ψ.J₁.e.sign * ht Ψ) = 0 by ring, Real.exp_zero, N11_4.dil_one]
  have ew : z.d.w = segWord (tidy c.w) b := congrArg ChordData.w U.stroke.dom
  have ef : ∀ q, z.d.f q = (φ ∘ c.chart) (segChart b q) := fun q => by
    have h1 : z.d.f q = _ := congrFun (congrArg ChordData.f U.stroke.dom) q
    rw [h1]; exact dd _
  have ey : b.map (φ ∘ c.chart) = y := by
    have h1 := U.back.img
    rw [N14_4.mapOnTrace_apply U.back.sub] at h1
    have h2 : b.map (dilation (Real.exp (-(Ψ.J₁.e.sign * ht Ψ))) ∘ (φ ∘ c.chart)) = zoomEnd Ψ.J₁.e (ht Ψ) y := h1
    rw [← N17_2Chart.map_map cl_cpt isCompact_univ U.back.sub hcψ (mapsTo_univ _ _) (N11_4ProtectedStroke.cont_zoom _ _).continuousOn] at h2
    have h3 : zoomEnd Ψ.J₁.e (ht Ψ) (b.map (φ ∘ c.chart)) = zoomEnd Ψ.J₁.e (ht Ψ) y := h2
    have h4 := congrArg (zoomEnd Ψ.J₁.e (-(ht Ψ))) h3
    rwa [N11_4ProtectedStroke.zoom_cancel_neg, N11_4ProtectedStroke.zoom_cancel_neg] at h4
  have B : Beg (tidy c.w) b := by
    obtain ⟨a, T, h1, -, h2, -, h3⟩ := U.back.stage
    exact ⟨tidy_ordered hS.ord, U.back.simple, a, T, h1, h2, h3⟩
  obtain ⟨W, hW, hK⟩ := B.chart
  rw [ew] at hC
  have hCs := nice_sub hC.nice
  have hCr := run_half hC.nice
  have hinj := run_inj hC.nice h.good.2.1.2 h.good.2.1.1.2.2.1.injOn (e ▸ S.simple)
  have hCf : ∀ u ∈ I, z.d.f (C.run u) ∈ σ.trace := fun u hu => by
    rw [← e, (map_facts hCs h.good.2.1.2).2.2]; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hbs : b.trace ⊆ closure half := U.back.sub
  have hgm : MapsTo (segChart b) (closure half) (closure half) := by
    have hWh : W ⊆ half := by obtain ⟨q, -, rfl⟩ := hW; exact (connectedComponentIn_subset _ _).trans sdiff_subset
    exact (show MapsTo (segChart b) half half from fun q hq => hWh (hK.1.1.2.2.1.mapsTo hq)).closure_of_continuousOn hK.1.2
  have hyP : y.trace ⊆ z.P.trace := by
    rw [(N11_4Ssn.linked h hi).path, U.stroke.path]
    have e0 : (strokePath φ c).finish = y.start := by
      rw [← ey, (map_facts hbs hcψ).1, B.nice.start]
      exact (map_facts hS.trav.walk.sub hV.2).2.1.trans (congrArg φ hS.trav.tip)
    rw [trace_join e0]; exact subset_union_right
  obtain ⟨q1, q2, q3, q4⟩ := fresh_whole (t := sd Φ) B U.off (by rw [dead_tidy hS.ord]; exact U.live) hC.nice hC.off hC.dead hC.first
    (fun u hu v hv e' => hinj hu hv (by show z.d.f _ = z.d.f _; rw [ef, ef]; exact congrArg _ e'))
    (fun u hu hb => by
      have h1 : z.d.f (C.run u) ∈ y.trace := by
        rw [ef, ← ey, (map_facts hbs hcψ).2.2]; exact mem_image_of_mem _ hb
      have h2 : z.d.f (C.run u) = σ.start := S.meet ⟨hCf u hu, hyP h1⟩
      refine hinj hu i0 (h2.trans ?_)
      show σ.start = z.d.f (C.run 0)
      rw [← e]; exact (map_facts hCs h.good.2.1.2).1)
    (fun u hu hp => hg (by
      have h1 : z.d.f (C.run u) = z.d.goal := by
        show _ = z.d.f pole
        rw [ef, ef, hp, hK.2.2]
      exact h1 ▸ hCf u hu))
  obtain ⟨c', h1, h2⟩ := act_end (φ := φ) hk hw hφ U.runs U.stroke.ready (End.tidy hS.ord ⟨q1, q2, q3, q4⟩)
  refine ⟨c', h1, ?_⟩
  have m := map_facts hCs hK.1.2
  have e1 : b.finish = (C.map (segChart b)).start := by rw [m.1, hC.nice.start, hK.2.1]
  have e2 : (C.map (segChart b)).trace ⊆ closure half := by
    rw [m.2.2]; rintro _ ⟨q, hq, rfl⟩; exact hgm (hCs hq)
  have e3 : (C.map (segChart b)).map (φ ∘ c.chart) = σ := by
    rw [N17_2Chart.map_map cl_cpt cl_cpt hCs hK.1.2 hgm hcψ, ← e]
    exact N17_2Chart.map_congr hCs fun q _ => (ef q).symm
  have e4 : (strokePath φ c).finish = y.start := by
    rw [← ey, (map_facts hbs hcψ).1, B.nice.start]
    exact (map_facts hS.trav.walk.sub hV.2).2.1.trans (congrArg φ hS.trav.tip)
  have e5 : y.finish = σ.start := by
    rw [← ey, ← e3, (map_facts hbs hcψ).2.1, (map_facts e2 hcψ).1, e1]
  rw [h2, N8_2Fin.map_join' e1 hbs e2 hcψ, ey, e3, way_join h hi S, U.stroke.path, N8_2Fin.join_assoc' e4 e5]

end IGBlueprint.Lib.N11_4Shf
