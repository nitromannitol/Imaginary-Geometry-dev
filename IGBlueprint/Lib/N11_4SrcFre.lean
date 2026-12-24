import IGBlueprint.Lib.N11_4SrcPth

/-! # Node 11.4, the middle of a walk, `SiteStepA`: the path at an end without a box

`Bed`: the curve `Y` on which the path runs, with its arc. `Sit.bed`: it exists. `Sit.on_path`: a point of `Y` which is reached inside the window is on the path.
`Sit.out_free`: the path before the crossing lies in `N`. `Sit.stroke_free`: the strokes lie in `C`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Src
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Sqg (HullA Sound outer Arc Ini famY arcY)
open IGBlueprint.Lib.N12_2Fin (tip)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph} {Y : Curve}

/-- The curve along which the path runs at an end without a box. -/
structure Bed (Φ : Strand A) (N C : Set Sph) (z : Pt) (Y : Curve) : Prop where
  simple : Y.Simple
  chord : halfChord Y
  flank : Flank Φ N C Y (arcY Φ (key Φ z))
  ini : Ini (famY Φ.J₀ Φ.i Φ.s) (arcY Φ (key Φ z))
  same : ∀ p ∈ wnd Φ Φ.a, p ∈ Y.trace ↔ p ∈ wal Φ z.y
  flat : Flat Φ.i Φ.a Φ.u → Y.trace = closure Φ.s.physicalRay
  twin : Twin Φ.i Φ.a Φ.u → Y = z.y

namespace Sit

variable (T : Sit Φ N₀ B₀ z N C)
include T

theorem sofar (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) : Sofar Φ z.y z.u z.m ∧ z.d.launch ∉ wnd Φ Φ.a := by
  have h := T.r.1
  cases hz : z.μ with
  | fresh => exact absurd (h.fresh hz).1 hb
  | launch =>
    obtain ⟨e, -, h1, h2, -⟩ := h.launch hz
    exact ⟨h2, fun k => h1 (Or.inl (e ▸ k))⟩
  | idle =>
    obtain ⟨-, -, -, -, -, h1, h2⟩ := h.idle hz
    exact ⟨h2, fun k => h1 (Or.inl k)⟩

theorem tip_P : tip Φ.a ∈ z.P.trace := N11_4Sqf.tip_eq Φ.a ▸ N11_4Sqf.start_P T.r.1

theorem launch_P : z.d.launch ∈ z.P.trace := by
  have h := T.r.1
  obtain ⟨-, -, e, -⟩ := N11_4Ssn.thr h.way.simple (N11_4Ssa.way_trace h (N11_4Ssa.launch_mem h)) (N11_4Ssa.launch_ne T.geo h)
  exact e ▸ ⟨1, I1, rfl⟩

theorem on_wal (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) {p : Sph} (hp : p ∈ z.P.trace) (hw : p ∈ wnd Φ Φ.a) : p ∈ wal Φ z.y := by
  have h := T.r.1
  exact N11_4Sha.way_wal T.geo T.S.b₀ (N11_4Ssa.first_of h) h.way (N11_4Ssa.way_half h) h.link hb (T.sofar hb).1 ⟨N11_4Scw.P_sub hp, hw⟩

theorem not_twin (hf : Flat Φ.i Φ.a Φ.u) : ¬Twin Φ.i Φ.a Φ.u := fun h => act_flat hf (act_twin h).1

theorem flat_le (hf : Flat Φ.i Φ.a Φ.u) : Φ.i = false → Φ.a.wallValue Φ.u ≤ 0 := fun hi => by
  unfold Flat at hf; rw [hi] at hf; exact le_of_eq hf

theorem bed (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) : ∃ Y, Bed Φ N C z Y := by
  have h := T.r.1
  rcases (states Φ.i Φ.a Φ.u).resolve_left hb with hf | ht
  · have nt := T.not_twin hf
    have e1 : arcY Φ (key Φ z) = N11_4Sqg.rayArc Φ.J₀ Φ.s := by unfold arcY; rw [ite_eq_right hb, ite_eq_right nt]
    refine ⟨alongRay Φ.s, N7_3Fin.alongRay_simple _, N9_4Fin.ray_chord _, e1 ▸ T.flank_ray, ?_, fun p hp => ?_, fun _ => N11_4Sdy.ray_tr _, fun k => absurd k nt⟩
    · rw [e1]; unfold famY
      rw [ite_eq_right (by rw [T.S.b₀.at_, T.S.b₀.prof]; exact hb), ite_eq_right (by rw [T.S.b₀.at_, T.S.b₀.prof]; exact nt)]
      exact ⟨_, rfl, N10_6.prefix_refl _⟩
    · have e := N11_4Sha.ray_wal (N11_4Ssa.first_of h) (e := Φ.a) (T.flat_le hf)
      rw [N11_4Sdy.ray_tr]
      exact ⟨fun k => (e.superset ⟨k, hp⟩).1, fun k => (e.subset ⟨k, hp⟩).1⟩
  · have hy := h.around.first ht.1
    obtain ⟨f1, f2⟩ := T.flank_twin ht
    exact ⟨z.y, hy.1, hy.2.1, f1, f2, fun p _ => by rw [N11_4Sha.wal_down ht.1], fun k => absurd ht (T.not_twin k), fun _ => rfl⟩

/-- A point of the bed before `C` is on the path. -/
theorem on_path (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) (Y' : Bed Φ N C z Y) {p : Sph} (hp : p ∈ Y.trace) (hn : zt Φ p ∉ C) : p ∈ z.P.trace := by
  have cr := N11_3Fin.run_cont Y
  obtain ⟨u, hu, rfl, hw⟩ := Y'.flank.run p hp hn
  refine cover (F := fr Φ Y) (dir_cont cr) (dir_inj Y'.simple) (isPreconnected_Icc.image _ (N11_3Fin.run_cont z.P)) (N10_9Fin.isOpen_near _ _) ?_ T.launch_P (T.sofar hb).2 ?_ hu hw
  · rw [show fr Φ Y 0 = tip Φ.a from (dir_ends (i := true) cr (seg_run Y) Y'.chord).1]; exact T.tip_P
  · rintro q ⟨h1, h2⟩
    rw [fr_trace]; exact (Y'.same q h2).2 (T.on_wal hb h1 h2)

/-- The strokes. -/
theorem stroke_free (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) (hi : z.μ ≠ .idle) {σ : Curve} (s : Stroke Φ z σ) : ∀ p ∈ σ.trace, zt Φ p ∈ C := by
  have h := T.r.1
  obtain ⟨Y, B⟩ := T.bed hb
  intro p hp
  by_contra hn
  have hw := T.near_wnd (N11_4Sqm.stroke_half h s hp) hn
  obtain ⟨d, hd, off, fl, tw⟩ := s.sofar.free hb
  have h1 : p ∈ (z.m.join σ).trace := by rw [N7_3Fin.trace_join (join_ok h hi s)]; exact Or.inr hp
  obtain ⟨e1, e2⟩ := N64_2Fin.join_after hd
  rw [← e1, N7_3Fin.trace_join e2] at h1
  have h2 : p ∈ d.trace := h1.resolve_right fun k => disjoint_left.1 off k hw
  have h3 : p ∈ Y.trace := by
    rcases (states Φ.i Φ.a Φ.u).resolve_left hb with hf | ht
    · rw [B.flat hf]; exact fl hf h2
    · rw [B.twin ht, ← N11_4Sha.out_tr Φ.a]
      obtain ⟨f1, f2⟩ := N64_2Fin.join_after (N11_4Scw.cut_prefix (Φ.a.outward z.y) (Φ.W Φ.a))
      rw [← f1, N7_3Fin.trace_join f2]
      exact Or.inr (N11_4Scw.pre_sub (tw ht) h2)
  have h4 : p = σ.start := s.meet ⟨hp, T.on_path hb B h3 hn⟩
  exact (T.sofar hb).2 (s.start ▸ h4 ▸ hw)

/-- The path before the crossing. -/
theorem out_free (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) : ∀ p ∈ z.u.2.trace, zt Φ p ∈ N := by
  have h := T.r.1
  have G := T.geo
  have eo : z.u.2 = Φ.out (way z.u z.m) := (congrArg Prod.snd h.way.front).symm
  rcases (states Φ.i Φ.a Φ.u).resolve_left hb with hf | ht
  · set w := way z.u z.m with hwd
    have cr := N11_3Fin.run_cont w
    obtain ⟨σ, τ, K⟩ := N11_4Ssa.cut_front G h.way.front
    obtain ⟨t, ht, wt, ot, e1⟩ := path_times G h.way.dep.hit
    have eW : Φ.W Φ.a = extendedLevel Φ.a (Φ.h Φ.a) := (V_flat (act_flat hf)).2
    have w0 : w.run 0 = tip Φ.a := h.way.start.trans (turn_zero _)
    have t0 : 0 < t := lt_of_le_of_ne ht.1 fun e => by
      rw [← e, w0, eW] at wt; exact N11_4Ssa.tip_level _ _ wt
    have nr : ∀ u ∈ Ico 0 t, w.run u ∈ Φ.a.near (Φ.h Φ.a) := fun u hu => by
      by_contra k
      have uI : u ∈ I := ⟨hu.1, hu.2.le.trans ht.2⟩
      obtain ⟨v, hv, h5⟩ := meets' cr w0 uI k
      exact ot v (mem_I I0 uI hv) (hv.2.trans_lt hu.2) (eW ▸ h5)
    have cl : ∀ u ∈ Icc 0 t, w.run u ∈ closure (Φ.a.near (Φ.h Φ.a)) := fun u hu => by
      have c1 : ContinuousOn w.run (closure (Ico 0 t)) := by rw [closure_Ico t0.ne]; exact cr.mono (Icc_subset_Icc le_rfl ht.2)
      have := c1.image_closure (mem_image_of_mem w.run (by rw [closure_Ico t0.ne]; exact hu : u ∈ closure (Ico 0 t)))
      exact closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact nr v hv) this
    intro p hp
    have h1 : p ∈ (Φ.path w).trace := by
      rw [K.snd] at hp
      obtain ⟨u, hu, rfl⟩ := (seg_mem cr I0 (mem_I I0 K.hτ K.hσ) K.hσ.1).1 hp
      rw [K.path]; exact (seg_mem cr I0 K.hτ K.hτ.1).2 ⟨u, ⟨hu.1, hu.2.trans K.hσ.2⟩, rfl⟩
    have h2 := h.way.dep.flat hf h1
    rw [e1] at h1
    obtain ⟨u, hu, rfl⟩ := (seg_mem cr I0 ht ht.1).1 h1
    have H := T.H.flat (by rw [T.S.b₀.at_, T.S.b₀.prof]; exact hf)
    rw [T.S.b₀.at_] at H
    refine H ⟨ray_zm.2 h2, ?_⟩
    refine map_mem_closure (zm_cont _ _) (cl u hu) fun q hq => (zt_near Φ q 0).2 (by rw [add_zero]; exact hq)
  · have hy := h.around.first ht.1
    have ea := T.S.b₀.at_
    have g1 := (act_twin ht).1
    have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [T.S.b₀.prof, ea]; exact (act_twin ht).2
    have hf := (hy.2.2.2 Φ.a ht.2).1
    rw [show ((A Φ.a).edge (Φ.C.h Φ.a) Φ.s) = Φ.J₀.A.edge Φ.J₀.h Φ.s from T.S.ok.tied₀.edges Φ.s] at hf
    have hU : Uses (Φ.J₀.A.edge Φ.J₀.h Φ.s) Φ.J₀.e (zoomEnd Φ.J₀.e (Φ.h Φ.a) z.y) := by
      rw [ea]
      exact ⟨N6_5.halfChord_map_dilation hy.2.1 (Real.exp_pos _), N11_4ProtectedStroke.simple_zoom _ _ hy.1, hf⟩
    have k1 := (T.H.twin (by rw [ea, T.S.b₀.prof]; exact ht)).1 _ hU
    rw [ea, zoom_outward] at k1
    have e2 : Φ.out (way z.u z.m) = Φ.out (Φ.a.outward z.y) := by
      unfold Strand.out; rw [h.way.dep.twin ht]
    obtain ⟨f1, -, f3⟩ := front_zoom T.S g1 (Φ.a.outward z.y)
    have b := T.S.b₀.ok.models.edgeBox Φ.J₀.h Φ.s hw'
    rw [f1, toV_toW b.valid.1, b.box] at f3
    intro p hp
    rw [eo, e2] at hp
    refine k1 (f3 ▸ ?_)
    rw [N11_4Srd.zoom_trace]; exact ⟨p, hp, rfl⟩

end Sit

end IGBlueprint.Lib.N11_4Src
