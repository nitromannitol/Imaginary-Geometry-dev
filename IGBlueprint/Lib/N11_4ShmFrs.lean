import IGBlueprint.Lib.N11_4ShbPth
import IGBlueprint.Lib.N11_4SglTop
import IGBlueprint.Lib.N11_4ShmPas

/-! # Node 11.4, `EnvStep`: the strand `frs Φ`

`frs Φ` has the box of the first end as its far box, with the second gate as gate. `gt_frs`, `box_frs`, `off_frs`: what `ae_under` asks of it. `under_ae`: almost every walk
which comes to the second gate at a boxed first end is there within a stroke. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Sch (frs shBox fp leg)
open IGBlueprint.Lib.N11_4Sdj (Geo Before act_box V_act mem_gateW lbl)
open IGBlueprint.Lib.N12_2Fin (bp bp_cont)
open IGBlueprint.Lib.N9_3Fin (Rim)
open IGBlueprint.Lib.N11_4Strokes (upLaw)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {x y c : Curve} {w : Wall} {φ : SphereMap} {Dm : ℝ}

theorem sh_maps {z : ℂ} (hz : z ∈ EndBox.frame) : (⟨2 + z.re/2, z.im⟩ : ℂ) ∈ EndBox.frame := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  exact ⟨⟨by show (-4 : ℝ) ≤ 2 + z.re/2; linarith, by show 2 + z.re/2 ≤ (5 : ℝ); linarith⟩, h3⟩

theorem sh_valid {B : EndBox} (h : B.valid) : (shBox B).valid := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.comp (Continuous.continuousOn ?_) fun z hz => sh_maps hz, fun z hz z' hz' e => ?_, ?_⟩
  · have : (fun z : ℂ => (⟨2 + z.re/2, z.im⟩ : ℂ)) = fun z : ℂ => ((2 + z.re/2 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
      funext z; apply Complex.ext <;> simp
    rw [this]
    fun_prop
  · have h4 := h2 (sh_maps hz) (sh_maps hz') e
    have h5 := congrArg Complex.re h4
    have h6 := congrArg Complex.im h4
    change 2 + z.re/2 = 2 + z'.re/2 at h5
    exact Complex.ext (by linarith) h6
  · rintro _ ⟨z, hz, rfl⟩
    exact h3 (mem_image_of_mem _ (sh_maps hz))

theorem sh_v (B : EndBox) : (shBox B).v = B.w := by
  ext q
  constructor
  · rintro ⟨z, ⟨hz, h0⟩, rfl⟩
    exact ⟨_, ⟨sh_maps hz, by show 2 + z.re/2 = 2; rw [h0]; norm_num⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h0⟩, rfl⟩
    refine ⟨⟨0, z.im⟩, ⟨⟨⟨by norm_num, by norm_num⟩, hz.2⟩, rfl⟩, ?_⟩
    show B.F ⟨2 + 0/2, z.im⟩ = B.F z
    congr 1
    exact Complex.ext (by show (2 : ℝ) + 0/2 = z.re; rw [h0]; norm_num) rfl

theorem hw_a (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (hb : Boxed Φ.i Φ.a Φ.u) : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by
  rw [B₀.at_, B₀.prof]; exact (act_box hb).2

/-- Heights and gate of `frs Φ`. -/
theorem gt_frs (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (ok : Φ.OK Dm) (hb : Boxed Φ.i Φ.a Φ.u) : ht (frs Φ) = Φ.h Φ.a ∧ Φ.W Φ.a = gt (frs Φ) := by
  have h1 : ht (frs Φ) = Φ.h Φ.a := ok.tied₀.deep.symm
  have k : Φ.F₀.F.box = (lbl Φ Φ.a).B := by
    rw [show lbl Φ Φ.a = Φ.J₀.A.edge Φ.J₀.h Φ.s from ok.tied₀.edges Φ.s]
    exact (B₀.ok.models.edgeBox Φ.J₀.h Φ.s (hw_a B₀ hb)).box
  refine ⟨h1, ?_⟩
  rw [(V_act (act_box hb).1).2]
  ext q
  have e : q ∈ gt (frs Φ) ↔ dilation (Real.exp (-(Φ.J₀.e.sign * ht (frs Φ)))) q ∈ (shBox Φ.F₀.F.box).v := Iff.rfl
  rw [e, sh_v, mem_gateW, k, h1, B₀.at_]
  rfl

theorem box_frs (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (hb : Boxed Φ.i Φ.a Φ.u) :
    (frs Φ).F₁.F.outer.valid ∧ (frs Φ).F₁.F.box.valid ∧ (frs Φ).F₁.F.box.v ⊆ half := by
  have V := (B₀.ok.models.edgeBox Φ.J₀.h Φ.s (hw_a B₀ hb)).valid
  have W : (shBox Φ.F₀.F.box).valid := sh_valid V.1
  exact ⟨V.2.2.1, W, (image_mono fun _ h => h.1).trans W.2.2⟩

theorem clear_a (S : N11_4Sch.Site Φ Dm) : Φ.p.clearEnds (Φ.h Φ.a - 40 * Φ.L) ∧ Φ.p.clearEnds (Φ.h Φ.b - 40 * Φ.L) := by
  have L0 := S.geo.pos
  have h : ∀ e, Φ.D ≤ Φ.h e := fun e => (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L0.le)).trans (le_max_left _ _)
  exact ⟨N11_4Sdj.clear_mono S.ok.clear (sub_le_sub_right (h _) _), N11_4Sdj.clear_mono S.ok.clear (sub_le_sub_right (h _) _)⟩

/-- In the tube of the first end the pass is not stopped, and the second gate does not meet the flank. -/
theorem off_frs (S : N11_4Sch.Site Φ Dm) (hb : Boxed Φ.i Φ.a Φ.u) (hx : Middle x) (hy : Before Φ y) (B : BedOf Φ x y w φ) : Off (frs Φ) (sd Φ) w φ := by
  obtain ⟨e1, e2⟩ := gt_frs S.base₀ S.ok hb
  have L0 := S.geo.pos
  have O := S.geo.tube Φ.a (act_box hb).2
  have hd := (clear_a S).1
  have K := lane hy hx B
  have hF : Φ.F₀.F.outer = (lbl Φ Φ.a).broad := by
    rw [show lbl Φ Φ.a = Φ.J₀.A.edge Φ.J₀.h Φ.s from S.ok.tied₀.edges Φ.s]
    exact (S.base₀.ok.models.edgeBox Φ.J₀.h Φ.s (hw_a S.base₀ hb)).outer
  constructor
  · intro r hr hv i hi hm
    change i < Φ.F₀.F.outer.n at hi
    change dilation (Real.exp (-(Φ.J₀.e.sign * ht (frs Φ)))) (φ (bp (sd Φ) r)) ∈ Φ.F₀.F.outer.patch i at hm
    rw [hF] at hi hm
    rw [S.base₀.at_, e1] at hm
    have hc : N11_4Rdn.zm Φ.a (Φ.h Φ.a) (φ (bp (sd Φ) r)) ∈ closure half := N7_4.mapsTo_dilation (Real.exp_pos _) (maps K (realPt_mem _))
    have h1 := (N11_4.zoom_mem_near _ _ _ _).1 (O.broad i hi ⟨hm, hc⟩)
    have h2 := (bank_box S.hp hd hx hy B hb hr (N11_4Rdn.near_mono (by linarith) h1)).2
    linarith
  · intro r hr hm
    rw [← e2] at hm
    have h1 := (bank_box S.hp hd hx hy B hb hr ((N11_4Shb.gate_wnd S.geo Φ.a).2 hm)).1
    rw [(V_act (act_box hb).1).2, mem_gateW] at hm
    refine N11_4Sgs.rim_not_half h1 ?_
    exact (dilationHomeo_mem_half (Real.exp_pos _) _).1 (O.box.2.2 (image_mono (fun _ h => h.1) hm))

/-- **At the second gate of a boxed first end a stroke is under way.** -/
theorem under_ae (S : N11_4Sch.Site Φ Dm) (hb : Boxed Φ.i Φ.a Φ.u) (hx : x ∈ Φ.mids false) (hy : Before Φ y) (B : BedOf Φ x y w φ) :
    ∀ᵐ c ∂N11_4Shb.wlk Φ w φ, c ∈ Hit (frs Φ) → ∃ c' z b d, Under (sd Φ) w φ (frs Φ) (c.through (gt (frs Φ))) c' z b d := by
  obtain ⟨b1, b2, b3⟩ := box_frs S.base₀ hb
  have H : N11_4Sgl.Hyp (frs Φ) (sd Φ) w φ := ⟨S.hk, B.valid, B.cht, by rw [B.zero]; exact tip_off _, N11_4Sgl.pole_off hx B, b1, b2, b3, off_frs S hb hx.1 hy B⟩
  exact N11_4Sgl.ae_under H

end IGBlueprint.Lib.N11_4Shm

end
