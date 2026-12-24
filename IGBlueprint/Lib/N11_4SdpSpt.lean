import IGBlueprint.Lib.N11_4WlkRoot
import IGBlueprint.Lib.N11_4RdpRds

/-!
# Node 11.4, `CompareStep`: the box of a walk, for the room after a rear segment

`Spot J n`: what `N11_4Rdp.rearStep` uses of a site at the shape `redraw`, with the level `n` of the broad tube of the box. `spot_walk`: the
junction `twin J s` of a walk has it, with the level `12`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Sdp.Rr

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fix IGBlueprint.Lib.N11_4FrW IGBlueprint.R11w.Rom IGBlueprint.Lib.N11_4Rot
open IGBlueprint.Lib.N11_4Fre (FreeDomain Win)
open IGBlueprint.Lib.N11_4Wlk (Fit twin twin_fit twin_shield)
open IGBlueprint.Lib.N11_3Fin (I0 I1)

/-- What the room after a rear segment uses of the box at the shape `redraw` and of its broad tube, which has the level `n`. -/
structure Spot (J : Junction) (n : ℝ) : Prop where
  fit : Fit J
  low : 8 ≤ n
  gap : 0 < J.δ
  active : ∃ s, J.e.wallValue (J.p.wall s) ≠ 0
  thr : Through (J.box .redraw).X.broad J.e J.L n
  two : 2 ≤ (J.box .redraw).X.broad.n
  reach : (J.box .redraw).X.broad.patch ((J.box .redraw).X.broad.n - 2) ⊆ J.e.near ((n + 7 / 4) * J.L)
  stay : Stay J.e J.L n (J.box .redraw).X.broad
  full : (J.box .redraw).F.K.Nonempty
  route : ∀ x₀ ∈ (J.box .redraw).F.K, ∃ ρ, Route (J.box .redraw).X.broad J.e (J.box .redraw).X.B J.δ x₀ ρ

/-- **The box of a walk.** -/
theorem spot_walk {J : Junction} {s : Side} (hs : R11w.Rom.Site J (.walk s)) : Spot (twin J s) 12 := by
  have hm := hs.ok.models
  have ha : J.e.wallValue (J.p.wall s) ≠ 0 := hs.allows
  obtain ⟨t1, -, t3, t4⟩ := site_tube hs
  obtain ⟨c, h1, h2, h3⟩ := hs.edge s ha
  refine ⟨twin_fit hs.ok hs.allows, by norm_num, hm.pos, ⟨s.opp, twin_shield J s⟩, hm.edgeThrough J.h s ha, t1, t3, t4,
    ⟨_, (hm.edgeBox J.h s ha).crossing c h1 h2 h3⟩, fun x₀ hx => ?_⟩
  have hex : ∀ s, ∃ y : Curve, J.e.wallValue (J.p.wall s) ≠ 0 → y ∈ (J.edge J.h s).K := fun s => by
    by_cases h : J.e.wallValue (J.p.wall s) ≠ 0
    · obtain ⟨c, h1, h2, h3⟩ := hs.edge s h
      exact ⟨_, fun _ => (hm.edgeBox J.h s h).crossing c h1 h2 h3⟩
    · exact ⟨x₀, fun k => (h k).elim⟩
  choose y hy using hex
  obtain ⟨c, h1, h2, h3⟩ := hs.mid
  have hz := (hm.midBox J.i).crossing c h1 h2 h3
  obtain ⟨ρ, q, -, h4, -⟩ := hm.routed J.i J.h J.j J.a J.b hs.ok.fits _ hz (Function.update y s x₀) (fun i hi => by
    rcases eq_or_ne i s with rfl | hne
    · rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne hne]; exact hy i hi)
  have h5 := h4 s ha
  rw [Function.update_self] at h5
  exact ⟨q s, h5⟩

variable {J : Junction} {n : ℝ} {r₀ : ℝ} {K₁ U S₀ : Set Sph}

theorem Spot.last (hs : Spot J n) : J.e.near (n * J.L) ⊆ (J.box .redraw).X.broad.patch ((J.box .redraw).X.broad.n - 1) := hs.thr.ends.2.1

theorem Spot.area (hs : Spot J n) : (J.box .free).F.box.area ⊆ band 0 (J.L / 2) := by
  have e : (J.box .free).F.box = (J.A.mid J.i).B := hs.fit.box.box
  rw [e]; exact hs.fit.band

/-- The crossing starts below the last patch but one. -/
theorem tip_early (hs : Spot J n) {x₀ : Curve} (hx : x₀ ∈ (J.box .redraw).F.K) :
    x₀.run 0 ∉ (J.box .redraw).X.broad.patch ((J.box .redraw).X.broad.n - 2) := by
  have hL := hs.fit.pos
  intro h
  have h1 := hs.reach h
  have h3 : x₀.run 0 ∈ (J.box .free).F.box.area := by
    obtain ⟨z, hz, e⟩ := cross_sub hs.fit.box.valid hx ⟨0, I0, rfl⟩
    exact ⟨z, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩, e⟩
  have h4 : x₀.run 0 ∈ J.e.near J.L := near_sub J.e (by nlinarith [hs.low]) h1
  exact N11_4Rfl.near_bey h4 (N11_4Rfl.band_bey (by linarith) (hs.area h3))

/-- **A route for every crossing**, in the hull of the fronts. -/
theorem routeS (hs : Spot J n) (D : FreeDomain J r₀ K₁ U S₀) {x₀ : Curve} (hx : x₀ ∈ (J.box .redraw).F.K) :
    ∃ ρ : Curve, Route (J.box .redraw).X.broad J.e (J.box .redraw).X.B J.δ x₀ ρ ∧ ρ.trace ⊆ S₀ ∧ (J.box .redraw).X.broad.follows ρ := by
  have hbox := hs.fit.box
  obtain ⟨ρ, hR⟩ := hs.route x₀ hx
  have hxs : x₀.start ∈ half := cross_half hbox.valid hx ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hcl : ρ.trace ⊆ closure half := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with rfl | h0
    · exact subset_closure ((show ρ.run 0 = x₀.start from hR.start) ▸ hxs)
    rcases hu.2.eq_or_lt with rfl | h1
    · exact (show ρ.run 1 = _ from hR.finish) ▸ D.hull_half D.base
    · exact subset_closure (hR.inside ⟨u, ⟨h0, h1⟩, rfl⟩)
  have hfol : (J.box .redraw).X.broad.follows ρ := by
    obtain ⟨al, hal, h⟩ := hR.room
    refine ⟨al, hal, fun i hi z hz => h i hi z hz ⟨?_, hcl ?_⟩⟩
    · show sdist z z < J.δ
      rw [CurveBorel.sdist_self]; exact hs.gap
    · have h1 := div_mem hal i hi.le
      have h2 := div_mem hal (i + 1) hi
      have h3 : (ρ.part (al i) (al (i + 1))).trace = ρ.run '' uIcc (al i) (al (i + 1)) :=
        N11_3Fin.seg_trace (N11_3Fin.run_cont ρ) h1 h2
      rw [h3] at hz
      obtain ⟨w, hw, e⟩ := hz
      exact ⟨w, ordConnected_Icc.uIcc_subset h1 h2 hw, e⟩
  refine ⟨ρ, hR, D.outer ρ ?_ ?_ hcl, hfol⟩
  · have e : (J.mid J.i).outer = (J.A.mid J.i).broad := hbox.outer
    show (J.mid J.i).outer.follows ρ
    rw [e]; exact hfol
  · rw [hR.start]
    exact (hbox.valid.2.2.2.2.2.2.2.1 x₀ hx).2.1

end IGBlueprint.Lib.N11_4Sdp.Rr
