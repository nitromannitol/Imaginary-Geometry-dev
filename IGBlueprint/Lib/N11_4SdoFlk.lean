import IGBlueprint.Lib.N11_4SdoPth
import IGBlueprint.Lib.N11_4SdyCut
import IGBlueprint.Lib.N7_4FinS

/-! # Node 11.4, the end of a side: the two flanks at the end where the walk arrives

`flat_b`: at a boxed end the flank on the side of the walk lies on the wall in the window. `flanks_b`: the clause `flanks` of `OKV`. `ray_b`: near the end this flank is the ray itself
(clause `ray` of `FineV`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N12_2Fin (tip)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {Dm : ℝ}

/-- **A chord which lies on the wall near `0` follows the ray up to every level there.** -/
theorem flat_hit {a : Curve} {s : Side} {r d : ℝ} (ha : a.Simple) (hh : halfChord a) (hr : r < d) (hw : a.trace ∩ End.bottom.near r ⊆ closure s.physicalRay) :
    a.through (extendedLevel .bottom d) = (alongRay s).through (extendedLevel .bottom d) := by
  have key : ∀ b : Curve, b.Simple → halfChord b → b.trace ∩ End.bottom.near r ⊆ closure s.physicalRay →
      ∃ t ∈ I, 0 < t ∧ b.run t ∈ extendedLevel .bottom d ∧ (∀ u ∈ Icc 0 t, b.run u ∈ closure s.physicalRay) ∧ b.through (extendedLevel .bottom d) = seg b.run 0 t := by
    intro b hb hc hn
    obtain ⟨t, E, h1⟩ := endAt_flat' (e := .bottom) (h := d) hb (hc.1.trans (turn_zero .bottom)) (by rw [hc.2.1]; exact pole_far .bottom d) hr hn
    have br := N11_3Fin.run_cont b
    have h2 := hit_up br I0 I1 E.mem (level_closed .bottom d) (fun u hu _ h => E.w_off u hu h) E.at_w
    rw [← seg_run b] at h2
    refine ⟨t, E.mem, lt_of_le_of_ne E.mem.1 fun h0 => ?_, E.at_w, h1, h2⟩
    have h3 := E.at_w
    rw [← h0, show b.run 0 = pt 0 from hc.1] at h3
    exact (N12_2Fin.level_iff.1 h3).1 (turn_zero .bottom)
  obtain ⟨t, tI, t0, tl, tr, te⟩ := key a ha hh hw
  obtain ⟨t', tI', -, tl', tr', te'⟩ := key (alongRay s) (N7_3Fin.alongRay_simple s) (N11_4Sdy.ray_half s) (fun q hq => N11_4Sdy.ray_tr s ▸ hq.1)
  have e := N12_2Fin.ray_unique (tr t ⟨t0.le, le_rfl⟩) (tr' t' ⟨tI'.1, le_rfl⟩) tl tl'
  rw [te, te']
  refine (N11_4Sdy.back ha (N11_3Fin.run_cont (alongRay s)) (N7_3Fin.alongRay_simple s) ((N11_4Sdy.ray_half s).1.trans hh.1.symm) t0 tI.2 (fun u hu => ?_) ⟨t0.le, le_rfl⟩ tI' e).symm
  have h1 := tr u hu
  rw [← N11_4Sdy.ray_tr] at h1
  exact h1

/-- At a boxed end the flank on the side of the walk lies on the wall. -/
theorem flat_b (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) (hy : Before Φ y) {ρ : ℝ} (hρ : Φ.h Φ.b - 40 * Φ.L ≤ ρ) :
    (flk Φ x y Φ.s).trace ∩ Φ.b.near ρ ⊆ closure Φ.s.physicalRay := by
  unfold flk; rw [ite_eq_left rfl]
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [ite_eq_left hi, N11_4Sdy.ray_tr]
    exact inter_subset_left
  · rw [hi, ite_eq_right Bool.false_ne_true]
    have h0 : Φ.b.wallValue (Φ.p.wall Φ.s) ≤ 0 := by
      unfold N11_4Sde.Boxed at hb; rw [hi, ite_eq_right Bool.false_ne_true] at hb; exact hb.le
    have h1 := ((hy hi).2.2.1 Φ.b h0).1
    have e1 : (Φ.b.outward y).trace = y.trace := by
      cases Φ.b
      · rfl
      · exact N14_1.trace_rev_eq y
    rw [e1] at h1
    exact (inter_subset_inter_right _ (N10_9Fin.near_mono hρ)).trans h1

theorem flk_opp (Φ : Strand A) (x y : Curve) {t : Side} (h : t ≠ Φ.s) : flk Φ x y t = x := by unfold flk; rw [ite_eq_right h]

/-- **The flanks at the far end.** -/
theorem flanks_b (G : Geo Φ) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm) (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) (hy : Before Φ y) (hx : x ∈ Φ.mids false) (t : Side) :
    Φ.J₁.flankOK (Φ.J₁.flank (.walk Φ.s) t) t Φ.D₁ (ht Φ) (flk Φ x y t) := by
  have eh : ht Φ = Φ.h Φ.b := ok.tied₁.deep.symm
  by_cases h : t = Φ.s
  · subst h
    have : Φ.J₁.flank (.walk Φ.s) Φ.s = none := ite_eq_left rfl
    rw [this]
    show _ ∩ Φ.J₁.e.near (ht Φ - 20 * Φ.J₁.L) ⊆ _
    rw [B₁.at_, B₁.len, eh]
    exact flat_b hb hy (by linarith [G.pos])
  · have : Φ.J₁.flank (.walk Φ.s) t = some Φ.J₁.midPiece := ite_eq_right h
    rw [this, flk_opp Φ x y h]
    have hf := hx.2 Φ.b
    rw [ok.tied₁.label, ok.tied₁.height, ← B₁.at_] at hf
    have hU : Uses (Φ.J₁.A.mid Φ.J₁.i) Φ.J₁.e (zoomEnd Φ.J₁.e (Φ.D₁ + Φ.J₁.a * Φ.J₁.L) x) :=
      ⟨N11_4.half_zoom hx.1.1 _ _, N11_4.simple_zoom hx.1.1 hx.1.2.1 _ _, hf⟩
    exact ⟨hU, B₁.ok.central.midArc _ _ hU⟩

/-- **Near the end the flank on the side of the walk is the ray.** -/
theorem ray_b (G : Geo Φ) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm) (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) (hy : Before Φ y) :
    Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ x y Φ.s) = Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (alongRay Φ.s) := by
  have eh : Φ.J₁.deep Φ.D₁ = Φ.h Φ.b := ok.tied₁.deep.symm
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · unfold flk; rw [ite_eq_left rfl, ite_eq_left hi]
  have ey : flk Φ x y Φ.s = y := by unfold flk; rw [ite_eq_left rfl, hi]; rfl
  have fl := flat_b (x := x) hb hy le_rfl
  rw [ey] at fl ⊢
  have eb : Φ.b = .bottom := by unfold Strand.b; rw [hi]; rfl
  have fy := (firstTest_iff y).1 (hy hi)
  have L0 := G.pos
  unfold Junction.nearArc
  rw [eh, B₁.at_, B₁.len, eb]
  show (zoomEnd .bottom _ y).through _ = (zoomEnd .bottom _ (alongRay Φ.s)).through _
  rw [show zoomEnd .bottom (Φ.h .bottom) (alongRay Φ.s) = alongRay Φ.s from N7_4Fin.ray_dil Φ.s (Real.exp_pos _)]
  refine flat_hit (r := -(40 * Φ.L)) (N11_4.simple_zoom fy.2.1 fy.1 _ _) (N11_4.half_zoom fy.2.1 _ _) (by linarith) ?_
  rintro q ⟨hq, hn⟩
  have hq' : q ∈ dilation (Real.exp (-(End.bottom.sign * Φ.h .bottom))) '' y.trace :=
    (N62_6Fin.trace_map' (N11_4ProtectedStroke.cont_zoom .bottom _).continuousOn) ▸ hq
  obtain ⟨p, hp, rfl⟩ := hq'
  have hn' := (N11_4.zoom_mem_near .bottom (Φ.h .bottom) _ _).1 hn
  have h1 := fl ⟨hp, by rw [eb]; exact N10_9Fin.near_mono (by linarith) hn'⟩
  have h2 : dilation (Real.exp (-(End.bottom.sign * Φ.h .bottom))) p ∈ ((alongRay Φ.s).map (dilation (Real.exp (-(End.bottom.sign * Φ.h .bottom))))).trace := by
    rw [N62_6Fin.trace_map' (N11_4ProtectedStroke.cont_zoom .bottom _).continuousOn, N11_4Sdy.ray_tr]
    exact mem_image_of_mem _ h1
  rwa [N7_4Fin.ray_dil Φ.s (Real.exp_pos _), N11_4Sdy.ray_tr] at h2

end IGBlueprint.Lib.N11_4Sdo
