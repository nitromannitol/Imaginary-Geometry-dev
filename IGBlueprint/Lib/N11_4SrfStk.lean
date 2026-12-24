import IGBlueprint.Lib.N11_4SrfBox
import IGBlueprint.Lib.N11_4SrfRay
import IGBlueprint.Lib.N11_4SqqSea
import IGBlueprint.Lib.N11_4SrcPth

/-! # Node 11.4, the middle of a walk, `OrderStepBox`: the times of the path at a boxed end

`PathT`: the crossing is the path on `[a, b]`; before it the path lies in `N`, after it in `C`. `sd_eq`: the side of the gate. `far_ray`: the path of `box_path` ends off the wall. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Srb
open IGBlueprint.Lib.N11_4Sqg (Sound HullA offs inner outer sideOf)
open IGBlueprint.Lib.N11_4Scw (Rdy)
open IGBlueprint.Lib.N11_4Sdj (dir dir_cont dir_inj mem_I)
open IGBlueprint.Lib.N12_2Fin (tip near_iff level_iff near_anti level_near)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

theorem got_A {J : Junction} {i : Bool} {s : Side} (H : HullA J i s N C) (hb : N11_4Sde.Boxed i J.e (J.p.wall s)) : Got J s N C where
  disj := H.pair.disj
  far := H.far
  mid := H.mid
  front := H.front hb
  box := H.box hb
  cen := fun c hc hs r₀ h0 t ht h1 h2 h3 h4 => H.cen hb c hc hs r₀ h0 t ht h1 h2 fun r hr => ⟨h3 r ⟨h0.1.trans hr.1, hr.2⟩, h4 r hr⟩

theorem strip_frame {w : ℂ} (h : w ∈ EndBox.strip) : w ∈ EndBox.frame := h.1

/-- The path at a boxed end. -/
structure PathT (Φ : Strand A) (z : Pt) (N C : Set Sph) (a b : ℝ) : Prop where
  pos : 0 ≤ a
  lt : a < b
  hi : b ≤ 1
  arc : z.u.1 = seg z.P.run a b
  inN : ∀ r ∈ Icc 0 a, zm Φ.a (Φ.h Φ.a) (z.P.run r) ∈ N
  inC : ∀ r ∈ Icc b 1, zm Φ.a (Φ.h Φ.a) (z.P.run r) ∈ C
  box : ∀ r ∈ Icc a b, zm Φ.a (Φ.h Φ.a) (z.P.run r) ∈ cross (Φ.J₀.edge Φ.J₀.h Φ.s)
  fin : ∃ z₀ ∈ EndBox.strip, z₀.re = 2 ∧ (Φ.J₀.edge Φ.J₀.h Φ.s).box.F z₀ = zm Φ.a (Φ.h Φ.a) (z.P.run b)

theorem path_times (S : Sound Φ) (H : HullA Φ.J₀ Φ.i Φ.s N C) (hz : Rdy Φ N₀ B₀ z) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : ∃ a b, PathT Φ z N C a b := by
  have T : N11_4Src.Sit Φ N₀ B₀ z N C := ⟨S, H, hz⟩
  have h := hz.1
  have B := T.box hb
  have hi : z.μ ≠ .idle := fun hz => (h.idle hz).1 hb
  have eP := (N11_4Sqf.P_eq h hi).1
  have cr := N11_3Fin.run_cont (way z.u z.m)
  obtain ⟨a, b, K⟩ := N11_4Ssa.cut_front (geo_of S) h.way.front
  have aI : a ∈ I := ⟨K.hσ.1, K.hσ.2.trans K.hτ.2⟩
  have hb' := T.boxJ hb
  have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [S.b₀.prof, S.b₀.at_]; exact (N11_4Sdj.act_box hb).2
  have V := (S.b₀.ok.models.edgeBox Φ.J₀.h Φ.s hw').valid
  have inK : zoomEnd Φ.a (Φ.h Φ.a) z.u.1 ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).K := by
    have e1 : z.u.1 = Φ.cross (way z.u z.m) := (congrArg Prod.fst h.way.front).symm
    rw [e1, (N11_4Src.front_zoom S (N11_4Sdj.act_box hb).1 _).2.1]
    exact (N11_4Srd.front_out (geo_of S) S.ok S.b₀ h hb).1.2.2.1
  have Cr : N11_4R.Crosses (Φ.J₀.edge Φ.J₀.h Φ.s).box _ := V.2.2.2.2.2.2.2.1 _ inK
  have e2 : (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).finish = zm Φ.a (Φ.h Φ.a) z.u.1.finish := N62_6Fin.finish_map' (zm_cont _ _).continuousOn
  have e3 : (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).start = zm Φ.a (Φ.h Φ.a) z.u.1.start := N62_6Fin.start_map' (zm_cont _ _).continuousOn
  have ne : a ≠ b := fun k => by
    have k1 : z.u.1.start = z.u.1.finish := by rw [K.fst, (seg_ends cr aI K.hτ).1, (seg_ends cr aI K.hτ).2, k]
    have k2 := Cr.2.1
    have k3 := Cr.2.2.1
    rw [e3, k1] at k2; rw [e2] at k3
    exact disjoint_left.1 (N11_3Fin.vw_disjoint V.1) k2 k3
  refine ⟨a, b, K.hσ.1, lt_of_le_of_ne K.hσ.2 ne, K.hτ.2, eP ▸ K.fst, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_⟩
  · refine B.out _ ?_
    rw [K.snd, eP]; exact (seg_mem cr I0 aI K.hσ.1).2 ⟨r, hr, rfl⟩
  · refine T.run_box hb _ ?_
    rw [eP]; exact K.later h.way.simple rfl h.link.symm hr
  · refine Cr.2.2.2 ?_
    rw [N11_4Srd.zoom_trace]
    refine mem_image_of_mem _ ?_
    rw [K.fst, eP]; exact (seg_mem cr aI K.hτ K.hσ.2).2 ⟨r, hr, rfl⟩
  · have k3 := Cr.2.2.1
    rw [e2, K.fin] at k3
    obtain ⟨w, ⟨w1, w2⟩, w3⟩ := k3
    obtain ⟨w', ⟨w4, -⟩, w5⟩ := Cr.2.2.2 ⟨1, I1, rfl⟩
    have w6 : w' = w := V.1.2.1 (strip_frame w4) w1 (w5.trans ((e2.trans (by rw [K.fin])).trans w3.symm))
    exact ⟨w, w6 ▸ w4, w2, by rw [w3, eP]⟩

/-- The side of the gate `1` is the side of the middle. -/
theorem sd_eq (Φ : Strand A) : sideOf Φ 1 = sd Φ := by
  unfold sideOf sd N11_4Ssr.tau Strand.a N11_4Sdp.chartSide endA departSide
  cases Φ.i <;> cases Φ.s <;> simp [Side.opp]

theorem up_rays (Φ : Strand A) {t : Side} {p : Sph} (h : p ∈ realPt '' t.ray) : N11_4Sqg.up Φ Φ.a p ∈ realPt '' t.ray := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨Real.exp (Φ.a.sign * Φ.h Φ.a) * r, ?_, ?_⟩
  · have h1 : 0 < t.sign * r := hr
    show 0 < t.sign * (_ * r)
    rw [mul_left_comm]; exact mul_pos (Real.exp_pos _) h1
  · show realPt _ = dilation _ (pt _)
    rw [N6_5.dilation_pt]; simp [realPt]

/-- On the window the wall misses the half plane and the other ray. -/
theorem wall_wnd (h : Ready Φ N₀ B₀ z) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) {p : Sph} (hp : p ∈ wnd Φ Φ.a) :
    (p ∈ half → p ∉ wal Φ z.y) ∧ (p ∈ realPt '' Φ.s.opp.ray → p ∉ wal Φ z.y) := by
  have key : p ∈ wal Φ z.y → p ∈ closure Φ.s.physicalRay := fun k =>
    ((N11_4Sha.ray_wal h.around.first (N11_4Sqq.boxed_le hb)).subset ⟨k, hp⟩).1
  refine ⟨fun k k' => N11_4Sqq.ray_flat (key k') k, ?_⟩
  rintro ⟨r, hr, rfl⟩ k'
  have hr' : 0 < Φ.s.opp.sign * r := hr
  have r0 : r ≠ 0 := by rintro rfl; simp at hr'
  rcases N14_1.closure_physicalRay Φ.s (key k') with e | ⟨x, hx, e⟩
  · exact OnePoint.coe_ne_infty _ e
  · have e1 : x = r := by simpa [realPt, pt] using e
    subst e1
    have h1 : 0 ≤ Φ.s.sign * x := hx
    cases hs : Φ.s <;> rw [hs] at h1 hr' <;> simp only [Side.sign, Side.opp] at h1 hr' <;> linarith

end IGBlueprint.Lib.N11_4Srf
