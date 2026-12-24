import IGBlueprint.Lib.N11_4SrcBnk
import IGBlueprint.Lib.N11_4SrbRoot
import IGBlueprint.Lib.N11_4SqmTop

/-! # Node 11.4, the middle of a walk, `SiteStepA`: the banks at a state

`Sit`: a state with the sets of the first end. `Flank c a`: the curve `c` lies in `N`, on the arc `a` and in `C`; the arc is seen in the window.
`flank_x`: the middle. `flank_ray`: the wall. `flank_twin`: the first walk, where the second one follows it. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Src

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Scw (Rdy)
open IGBlueprint.Lib.N11_4Sdj (oth dir dir_cont dir_inj dir_ends mem_I meets' zcont oth_A Geo)
open IGBlueprint.Lib.N12_2Fin (tip tip_near near_iff level_iff level_near)
open IGBlueprint.Lib.N11_4Srb (moved_eq not_level val_of geo_of deep_offs offs_ge near_eq zoom_zero zm_add)
open IGBlueprint.Lib.N11_4Sqm (mem_up zm_half)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph} {c a : Curve}

/-- From the picture to the coordinates of the shields at the first end. -/
abbrev zt (Φ : Strand A) (p : Sph) : Sph := zm Φ.a (Φ.h Φ.a) p

/-- The path which runs away from the first end. -/
abbrev fr (Φ : Strand A) (c : Curve) : ℝ → Sph := dir true Φ.a c.run

/-- A state with the sets of the first end. -/
structure Sit (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z : Pt) (N C : Set Sph) : Prop where
  S : Sound Φ
  H : HullA Φ.J₀ Φ.i Φ.s N C
  r : Rdy Φ N₀ B₀ z

/-- The curve `c` in the coordinates of the shields lies in `N`, on `a`, in `C`; and `c` reaches the points of `a`,
and all its points before `C`, inside the window. -/
structure Flank (Φ : Strand A) (N C : Set Sph) (c a : Curve) : Prop where
  arc : Arc N C a
  cov : ∀ p ∈ c.trace, zt Φ p ∈ N ∨ zt Φ p ∈ C ∨ zt Φ p ∈ a.trace
  reach : ∀ q ∈ a.trace, ∃ u ∈ I, zt Φ (fr Φ c u) = q ∧ ∀ v ∈ Icc 0 u, fr Φ c v ∈ wnd Φ Φ.a
  run : ∀ p ∈ c.trace, zt Φ p ∉ C → ∃ u ∈ I, fr Φ c u = p ∧ ∀ v ∈ Icc 0 u, fr Φ c v ∈ wnd Φ Φ.a

theorem fr_trace (Φ : Strand A) (c : Curve) : fr Φ c '' I = c.trace := by
  have cF : ContinuousOn (fr Φ c) I := dir_cont (N11_3Fin.run_cont c)
  rw [← N12_2Fin.out_trace Φ.a c, N11_4Srb.out_run, seg_trace cF I0 I1, uIcc_of_le zero_le_one]

theorem Flank.sub (F : Flank Φ N C c a) {q : Sph} (hq : q ∈ a.trace) : ∃ p ∈ c.trace, zt Φ p = q := by
  obtain ⟨u, hu, e, -⟩ := F.reach q hq
  exact ⟨_, fr_trace Φ c ▸ mem_image_of_mem _ hu, e⟩

theorem Flank.back (F : Flank Φ N C c a) {p : Sph} (hp : zt Φ p ∈ a.trace) : p ∈ c.trace := by
  obtain ⟨q, hq, e⟩ := F.sub hp
  exact zm_inj _ _ e ▸ hq

theorem zt_near (Φ : Strand A) (p : Sph) (r : ℝ) : zt Φ p ∈ Φ.a.near r ↔ p ∈ Φ.a.near (Φ.h Φ.a + r) := zoom_mem_near _ _ _ _

theorem zt_tip (Φ : Strand A) (e : End) : zt Φ (tip e) = tip e := N11_4Ssa.zm_tip _ _ _

theorem ray_zm {e : End} {h : ℝ} {s : Side} {p : Sph} : zm e h p ∈ closure s.physicalRay ↔ p ∈ closure s.physicalRay :=
  N10_9Fin.dl_ray (h := e.sign * h)

theorem tip_half (e : End) : tip e ∈ closure half := by
  have h := N9_4Fin.ray_chord .left
  cases e
  · have h1 : (alongRay .left).start ∈ closure half := h.2.2 ⟨0, I0, rfl⟩
    rw [h.1] at h1; exact h1
  · have h1 : (alongRay .left).finish ∈ closure half := h.2.2 ⟨1, I1, rfl⟩
    rw [h.2.1] at h1; exact h1

theorem tip_nhalf (e : End) : tip e ∉ half := by
  cases e
  · intro h
    have := (N11_4FrD.half_eq (0 : ℂ)).1 h
    simp at this
  · exact N15_6P.pole_not_half

namespace Sit

variable (T : Sit Φ N₀ B₀ z N C)
include T

theorem L0 : 0 < Φ.L := N11_4Srb.pos_of T.S

theorem geo : Geo Φ := geo_of T.S

theorem h_eq : Φ.h Φ.a = Φ.J₀.deep Φ.D₀ := T.S.ok.tied₀.deep

theorem deep {p : Sph} (hp : p ∈ closure half) (h : p ∈ Φ.a.near (11 / 2 * Φ.L)) : p ∈ N := by
  have := T.H.deep
  rw [T.S.b₀.at_, T.S.b₀.len] at this
  exact this ⟨hp, subset_closure h⟩

theorem low {p : Sph} (hp : p ∈ closure half) (h : p ∉ Φ.a.near (-(6 * Φ.L))) : p ∈ C := by
  have := T.H.far
  rw [T.S.b₀.at_, T.S.b₀.len] at this
  exact this ⟨hp, h⟩

/-- Off the window the picture lies in `C`. -/
theorem out {p : Sph} (hp : p ∈ closure half) (h : p ∉ wnd Φ Φ.a) : zt Φ p ∈ C := by
  have L0 := T.L0
  exact T.low (zm_half _ _ hp) fun k => h (N10_9Fin.near_mono (by linarith) ((zt_near _ _ _).1 k))

theorem near_wnd {p : Sph} (hp : p ∈ closure half) (h : zt Φ p ∉ C) : p ∈ wnd Φ Φ.a := by
  by_contra k; exact h (T.out hp k)

theorem tipN : tip Φ.a ∈ N := T.deep (tip_half _) (tip_near _ _)

theorem tipC : tip Φ.b ∈ C := T.low (tip_half _) fun k => by
  have h := N11_4Ssa.tip_far Φ.b (-(6 * Φ.L))
  rw [show oth Φ.b = Φ.a from N11_4Sdj.oth_B _] at h
  exact h k

theorem disj {p : Sph} (h : p ∈ N) (h' : p ∈ C) : False := disjoint_left.1 T.H.pair.disj h h'

/-- A bank with times gives a flank. -/
theorem flank_of (hs : c.Simple) (hh : c.trace ⊆ closure half) {σ x : ℝ} (B : Bank Φ.a Φ.L (fun u => zt Φ (fr Φ c u)) a σ x)
    (hN : ∀ u ∈ Icc 0 σ, zt Φ (fr Φ c u) ∈ N) : Flank Φ N C c a := by
  have L0 := T.L0
  have cr := N11_3Fin.run_cont c
  have cF : ContinuousOn (fr Φ c) I := dir_cont cr
  have iF : InjOn (fr Φ c) I := dir_inj hs
  have cG := zcont Φ.a (Φ.h Φ.a) cF
  have iG : InjOn (fun u => zt Φ (fr Φ c u)) I := fun u hu v hv h => iF hu hv (zm_inj _ _ h)
  have hG : ∀ u ∈ I, zt Φ (fr Φ c u) ∈ closure half := fun u hu => zm_half _ _ (hh (fr_trace Φ c ▸ mem_image_of_mem _ hu))
  have hσ : σ ∈ I := mem_I I0 B.hi B.lo
  have inC : ∀ u ∈ Icc x 1, zt Φ (fr Φ c u) ∈ C := fun u hu => T.low (hG u (mem_I B.hi I1 hu)) (B.late u hu)
  have mem : ∀ q, q ∈ a.trace ↔ ∃ u ∈ Icc σ x, zt Φ (fr Φ c u) = q := fun q => by
    rw [B.eq, seg_trace cG hσ B.hi, uIcc_of_le B.lt.le]; exact Iff.rfl
  have win : ∀ u ∈ Icc 0 x, ∀ v ∈ Icc 0 u, fr Φ c v ∈ wnd Φ Φ.a := fun u hu v hv =>
    N10_9Fin.near_mono (by linarith) ((zt_near _ _ _).1 (B.first v ⟨hv.1, hv.2.trans hu.2⟩))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun p hp => ?_, fun q hq => ?_, fun p hp hn => ?_⟩
  · rw [B.eq]; exact N11_4Sdj.simple_part iG cG hσ B.hi B.lt
  · intro q hq
    obtain ⟨u, hu, rfl⟩ := (mem q).1 hq
    exact hG u (mem_I hσ B.hi hu)
  · rw [B.eq, (seg_ends cG hσ B.hi).1]; exact hN σ ⟨B.lo.1, le_rfl⟩
  · rw [B.eq, (seg_ends cG hσ B.hi).2]; exact inC x ⟨le_rfl, B.hi.2⟩
  · rw [← fr_trace Φ c] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    rcases le_total u σ with h | h
    · exact Or.inl (hN u ⟨hu.1, h⟩)
    rcases le_total x u with h' | h'
    · exact Or.inr (Or.inl (inC u ⟨h', hu.2⟩))
    · exact Or.inr (Or.inr ((mem _).2 ⟨u, ⟨h, h'⟩, rfl⟩))
  · obtain ⟨u, hu, rfl⟩ := (mem q).1 hq
    exact ⟨u, mem_I hσ B.hi hu, rfl, win u ⟨hσ.1.trans hu.1, hu.2⟩⟩
  · rw [← fr_trace Φ c] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    exact ⟨u, hu, rfl, win u ⟨hu.1, (not_lt.1 fun k => hn (inC u ⟨k.le, hu.2⟩))⟩⟩

omit T in
theorem opp_ne : Φ.s.opp ≠ Φ.s := by cases Φ.s <;> decide

/-- **The middle.** -/
theorem flank_x : Flank Φ N C z.x (arcX Φ (key Φ z)) ∧ Ini (famX Φ.J₀) (arcX Φ (key Φ z)) := by
  have L0 := T.L0
  have hx := T.r.1.around.mid
  have hs := hx.1.2.1
  have hh := hx.1.1
  have bas := T.S.b₀
  have ea := bas.at_
  have va := (val_of T.S Φ.a).1 (Φ.C.i Φ.a)
  have hf := hx.2 Φ.a
  rw [← deep_offs T.S] at hf
  have eLab : Φ.C.label false Φ.a = Φ.J₀.A.mid Φ.J₀.i := T.S.ok.tied₀.label
  rw [show ((A Φ.a).mid (Φ.C.i Φ.a)) = Φ.J₀.A.mid Φ.J₀.i from eLab] at va
  rw [eLab] at hf
  have hU : Uses (Φ.J₀.A.mid Φ.J₀.i) Φ.a (zoomEnd Φ.a (Φ.J₀.deep Φ.D₀ + offs Φ.J₀) z.x) :=
    ⟨N6_5.halfChord_map_dilation hh (Real.exp_pos _), N11_4ProtectedStroke.simple_zoom _ _ hs, hf⟩
  have cen := bas.ok.central
  have st := cen.midArc Φ.J₀.i (zoomEnd Φ.a (Φ.J₀.deep Φ.D₀ + offs Φ.J₀) z.x) (by rw [ea]; exact hU)
  have sg : ∀ y ∈ Φ.J₀.midK Φ.J₀.i, Staged Φ.a Φ.L y := fun y hy => by
    have := ((cen.midCompact Φ.J₀.i).2 y hy).2.2.2.2.1
    rwa [ea, bas.len] at this
  rw [ea, bas.len] at st
  have o0 : offs Φ.J₀ ≤ 0 := by
    unfold offs
    have : (Φ.J₀.a : ℝ) ≤ ((max Φ.J₀.a Φ.J₀.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    nlinarith [bas.ok.pos]
  obtain ⟨σ, x, t, h1, h2, h3, B, h4⟩ := label_bank va L0 hs hh hf sg st ⟨offs_ge T.S, o0⟩
  have cF : ContinuousOn (fr Φ z.x) I := dir_cont (N11_3Fin.run_cont z.x)
  have e1 : (key Φ z).1.1 Φ.s.opp = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) z.x := by
    show Φ.J₀.nearArc _ (flk Φ z.x z.y Φ.s.opp) = _
    unfold flk; rw [ite_eq_right opp_ne]
  have ex : arcX Φ (key Φ z) = zoomEnd Φ.a (-offs Φ.J₀) ((Φ.J₀.A.mid Φ.J₀.i).B.fromV (zoomEnd Φ.a (offs Φ.J₀)
      ((Φ.a.outward (zoomEnd Φ.a (Φ.J₀.deep Φ.D₀) z.x)).through (extendedLevel Φ.a (-(20 * Φ.L)))))) := by
    unfold arcX
    rw [e1, moved_eq, moved_eq, neg_neg, near_eq T.S]
  rw [← ex, ← T.h_eq] at B
  have hσ : σ ∈ I := mem_I I0 B.hi B.lo
  have shift : ∀ p : Sph, dilation (Real.exp (Φ.a.sign * offs Φ.J₀)) (zm Φ.a (Φ.J₀.deep Φ.D₀ + offs Φ.J₀) p) = zt Φ p := fun p => by
    have h5 : dilation (Real.exp (Φ.a.sign * offs Φ.J₀)) (zm Φ.a (Φ.J₀.deep Φ.D₀ + offs Φ.J₀) p) =
        zm Φ.a (-offs Φ.J₀) (zm Φ.a (Φ.J₀.deep Φ.D₀ + offs Φ.J₀) p) := by
      unfold zm; rw [mul_neg, neg_neg]
    show _ = zm Φ.a (Φ.h Φ.a) p
    rw [h5, zm_add, T.h_eq]; congr 1; ring
  refine ⟨T.flank_of hs hh.2.2 B fun u hu => ?_, ?_⟩
  · have h5 := T.H.mid (zoomEnd Φ.a (Φ.J₀.deep Φ.D₀ + offs Φ.J₀) z.x) (by rw [ea]; exact hU)
    rw [ea] at h5
    refine h5 ?_
    rw [show (movedTo Φ.a (offs Φ.J₀) _).trace = _ from N7_1C.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _)), h4]
    exact ⟨_, ⟨u, hu, rfl⟩, shift _⟩
  · refine ⟨_, ⟨_, h3, rfl⟩, ?_⟩
    have tI : σ ≤ t := B.lt.le.trans h1
    have e5 : movedTo Φ.J₀.e (offs Φ.J₀) (seg (fun u => zm Φ.a (Φ.J₀.deep Φ.D₀ + offs Φ.J₀) (fr Φ z.x u)) σ t) = seg (fun u => zt Φ (fr Φ z.x u)) σ t := by
      rw [ea, moved_eq, zoom_seg Φ.a (-offs Φ.J₀) (zcont _ _ cF) hσ h2]
      congr 1; funext u; show _ = zm Φ.a (Φ.h Φ.a) _; rw [zm_add, T.h_eq]; congr 1; ring
    rw [e5, B.eq]
    exact (N11_4Sdj.prefix_seg (zcont _ _ cF) hσ h2 tI).2 ⟨x, ⟨B.lt.le, h1⟩, rfl⟩

/-- **The wall.** -/
theorem flank_ray : Flank Φ N C (alongRay Φ.s) (N11_4Sqg.rayArc Φ.J₀ Φ.s) := by
  have L0 := T.L0
  have bas := T.S.b₀
  obtain ⟨x, B⟩ := ray_bank bas.ok.pos (J := Φ.J₀) Φ.s
  rw [bas.at_, bas.len] at B
  obtain ⟨cF, iF, F0, F1, tr⟩ := ray_dir Φ.a Φ.s
  set F := dir true Φ.a (alongRay Φ.s).run with hF
  have half' : ∀ q ∈ closure Φ.s.physicalRay, q ∈ closure half := fun q hq => (N9_4Fin.ray_chord Φ.s).2.2 (N11_4Sdy.ray_tr Φ.s ▸ hq)
  have on : ∀ u ∈ I, F u ∈ closure Φ.s.physicalRay := fun u hu => tr ▸ mem_image_of_mem F hu
  have mem : ∀ q, q ∈ (N11_4Sqg.rayArc Φ.J₀ Φ.s).trace ↔ ∃ u ∈ Icc 0 x, F u = q := fun q => by
    rw [B.eq, seg_trace cF I0 B.hi, uIcc_of_le B.lt.le]; exact Iff.rfl
  have inC : ∀ u ∈ Icc x 1, F u ∈ C := fun u hu => T.low (half' _ (on u (mem_I B.hi I1 hu))) (B.late u hu)
  have win : ∀ v ∈ I, ∀ u ∈ Icc 0 x, zt Φ (F v) = F u → ∀ w ∈ Icc 0 v, F w ∈ wnd Φ Φ.a := fun v hv u hu e w hw => by
    refine ray_mono Φ.a Φ.s ⟨hw.1, hw.2.trans hv.2⟩ hv hw.2 ?_
    have h2 := B.first u hu
    rw [← e] at h2
    exact N10_9Fin.near_mono (by linarith) ((zt_near _ _ _).1 h2)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun p hp => ?_, fun q hq => ?_, fun p hp hn => ?_⟩
  · rw [B.eq]; exact N11_4Sdj.simple_part iF cF I0 B.hi B.lt
  · intro q hq
    obtain ⟨u, hu, rfl⟩ := (mem q).1 hq
    exact half' _ (on u (mem_I I0 B.hi hu))
  · rw [B.eq, (seg_ends cF I0 B.hi).1, F0]; exact T.tipN
  · rw [B.eq, (seg_ends cF I0 B.hi).2]; exact inC x ⟨le_rfl, B.hi.2⟩
  · rw [N11_4Sdy.ray_tr] at hp
    have h1 : zt Φ p ∈ closure Φ.s.physicalRay := ray_zm.2 hp
    rw [← tr] at h1
    obtain ⟨u, hu, e⟩ := h1
    rw [← e]
    rcases le_total u x with h | h
    · exact Or.inr (Or.inr ((mem _).2 ⟨u, ⟨hu.1, h⟩, rfl⟩))
    · exact Or.inr (Or.inl (inC u ⟨h, hu.2⟩))
  · obtain ⟨u, hu, rfl⟩ := (mem q).1 hq
    have h1 : N11_4Sqg.up Φ Φ.a (F u) ∈ closure Φ.s.physicalRay := by
      refine ray_zm.1 (?_ : zt Φ _ ∈ _)
      show zm Φ.a _ (dilation _ _) ∈ _
      rw [zm_dil]; exact on u (mem_I I0 B.hi hu)
    rw [← tr] at h1
    obtain ⟨v, hv, e⟩ := h1
    have e' : zt Φ (F v) = F u := by
      rw [e]; exact zm_dil _ _ _
    exact ⟨v, hv, e', win v hv u hu e'⟩
  · rw [N11_4Sdy.ray_tr] at hp
    have h1 : zt Φ p ∈ closure Φ.s.physicalRay := ray_zm.2 hp
    rw [← tr] at h1 hp
    obtain ⟨u, hu, e⟩ := h1
    obtain ⟨v, hv, rfl⟩ := hp
    exact ⟨v, hv, rfl, win v hv u ⟨hu.1, not_lt.1 fun k => hn (e ▸ inC u ⟨k.le, hu.2⟩)⟩ e.symm⟩

/-- **The first walk, where the second one follows it.** -/
theorem flank_twin (ht : Twin Φ.i Φ.a Φ.u) : Flank Φ N C z.y (arcY Φ (key Φ z)) ∧ Ini (famY Φ.J₀ Φ.i Φ.s) (arcY Φ (key Φ z)) := by
  have L0 := T.L0
  have hy := T.r.1.around.first ht.1
  have hs := hy.1
  have hh := hy.2.1
  have bas := T.S.b₀
  have ea := bas.at_
  have hu : 0 < Φ.a.wallValue (Φ.p.wall Φ.s) := ht.2
  have hw : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [ea, bas.prof]; exact hu.ne'
  have nb : ¬Boxed Φ.i Φ.a Φ.u := fun hb => by
    unfold N11_4Sde.Boxed at hb; rw [ht.1, ite_eq_right Bool.false_ne_true] at hb
    exact absurd ht.2 (not_lt.2 hb.le)
  have va := (val_of T.S Φ.a).2.1 (Φ.C.h Φ.a) Φ.s hu.ne'
  have hf := (hy.2.2.2 Φ.a hu).1
  have eLab : Φ.C.edges Φ.a Φ.s = Φ.J₀.A.edge Φ.J₀.h Φ.s := T.S.ok.tied₀.edges Φ.s
  rw [show ((A Φ.a).edge (Φ.C.h Φ.a) Φ.s) = Φ.J₀.A.edge Φ.J₀.h Φ.s from eLab] at va hf
  rw [show Φ.C.shieldHeight Φ.L Φ.D Φ.a = Φ.J₀.deep Φ.D₀ + 0 from T.S.ok.tied₀.deep.trans (add_zero _).symm] at hf
  have hU : Uses (Φ.J₀.A.edge Φ.J₀.h Φ.s) Φ.a (zoomEnd Φ.a (Φ.J₀.deep Φ.D₀ + 0) z.y) :=
    ⟨N6_5.halfChord_map_dilation hh (Real.exp_pos _), N11_4ProtectedStroke.simple_zoom _ _ hs, hf⟩
  have cen := bas.ok.central
  have st := cen.edgeArc Φ.J₀.h Φ.s hw (zoomEnd Φ.a (Φ.J₀.deep Φ.D₀ + 0) z.y) (by rw [ea]; exact hU)
  have sg : ∀ y ∈ Φ.J₀.edgeK Φ.J₀.h Φ.s, Staged Φ.a Φ.L y := fun y hy => by
    have := ((cen.edgeCompact Φ.J₀.h Φ.s hw).2 y hy).2.2.2.1
    rwa [ea, bas.len] at this
  rw [ea, bas.len] at st
  obtain ⟨σ, x, t, h1, h2, h3, B, h4⟩ := label_bank va L0 hs hh hf sg st ⟨by linarith, le_rfl⟩
  have cF : ContinuousOn (fr Φ z.y) I := dir_cont (N11_3Fin.run_cont z.y)
  have e1 : (key Φ z).1.1 Φ.s = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) z.y := by
    show Φ.J₀.nearArc _ (flk Φ z.x z.y Φ.s) = _
    unfold flk; rw [ite_eq_left rfl, ht.1]; rfl
  have ex : arcY Φ (key Φ z) = (Φ.J₀.A.edge Φ.J₀.h Φ.s).B.fromV ((Φ.a.outward (zoomEnd Φ.a (Φ.J₀.deep Φ.D₀) z.y)).through (extendedLevel Φ.a (-(20 * Φ.L)))) := by
    unfold arcY
    rw [ite_eq_right nb, ite_eq_left ht, e1, near_eq T.S]
  rw [neg_zero, zoom_zero, zoom_zero, ← ex, ← T.h_eq] at B
  have hσ : σ ∈ I := mem_I I0 B.hi B.lo
  rw [add_zero, ← T.h_eq] at h3 h4
  refine ⟨T.flank_of hs hh.2.2 B fun u hu => ?_, ?_⟩
  · have h5 := (T.H.twin (by rw [ea, bas.prof]; exact ht)).1 (zoomEnd Φ.a (Φ.h Φ.a) z.y) (by rw [ea, T.h_eq]; rw [add_zero] at hU; exact hU)
    rw [ea] at h5
    exact h5 (h4 ▸ ⟨u, hu, rfl⟩)
  · unfold famY
    rw [ite_eq_right (by rw [ea, bas.prof]; exact nb), ite_eq_left (by rw [ea, bas.prof]; exact ht)]
    refine ⟨_, ⟨h3, ?_⟩, ?_⟩
    · rw [seg_trace (zcont _ _ cF) hσ h2, uIcc_of_le (B.lt.le.trans h1)]
      rintro _ ⟨u, hu', rfl⟩
      exact zm_half _ _ (hh.2.2 (fr_trace Φ z.y ▸ mem_image_of_mem _ (mem_I hσ h2 hu')))
    · rw [B.eq]
      exact (N11_4Sdj.prefix_seg (zcont _ _ cF) hσ h2 (B.lt.le.trans h1)).2 ⟨x, ⟨B.lt.le, h1⟩, rfl⟩

end Sit

end IGBlueprint.Lib.N11_4Src
