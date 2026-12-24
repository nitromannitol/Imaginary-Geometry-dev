import IGBlueprint.Lib.N11_4SglTop
import IGBlueprint.Lib.N11_4SglUnd
import IGBlueprint.Lib.N11_4SgsOff
import IGBlueprint.Lib.N11_4SchCde

/-! # Node 11.4, the middle of a walk, `MarkStep`: the second gate at the first end

`hyp_frs`: the pass satisfies the hypotheses `N11_4Sgl.Hyp` for the strand `frs Φ`, whose far gate is the second gate of the box at the first end. The proof is that
of `N11_4Sgs.offStep` at the other end. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Sgs IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N9_3Fin (Rim)
open IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N11_4Sdj (Geo Before V_act act_box mem_gateW lbl)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {x y : Curve} {w : Wall} {φ : SphereMap}

/-- Near a boxed end the flank of the pass is the wall, and the pass is not stopped there. -/
theorem flank_near {e : End} (hp : Φ.p.valid) (hd : Φ.p.clearEnds (Φ.h e - 40 * Φ.L)) (hb : Boxed Φ.i e Φ.u) (hx : x ∈ Φ.mids false) (hy : Before Φ y)
    (B : BedOf Φ x y w φ) {r : ℝ} (hr : 0 < r) : φ (realPt ((sd Φ).sign * r)) ∈ closure half ∧
      (φ (realPt ((sd Φ).sign * r)) ∈ e.near (Φ.h e - 40 * Φ.L) → φ (realPt ((sd Φ).sign * r)) ∈ Rim Φ.s ∧ 0 < w.val r) := by
  cases hi : Φ.i
  · obtain ⟨a, v, Be, rfl, rfl⟩ := B.down hi
    have es : sd Φ = Φ.s.opp := by unfold sd; rw [hi]; rfl
    have h' : e.wallValue (Φ.p.wall Φ.s) < 0 := by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact hb
    obtain ⟨T, hT, -⟩ := exists_disk hx.1 Φ.s
    have hS := (side1_incident ⟨Be.chord.1, Be.chord.2.2, Be.off⟩ Be.simple Be.chord.2.1).2
    rw [es]
    refine ⟨hT.cht.maps ((hS.emb.cht.comp N9_3Fin.cht_exchange).maps (realPt_mem _)), fun hn => ?_⟩
    refine near_down hp hd hx.1 h' Be ?_ hr hn
    have := ((hy hi).2.2.1 e h'.le).1
    rwa [N11_4Rdn.trace_outward] at this
  · obtain ⟨rfl, rfl⟩ := B.up hi
    have es : sd Φ = Φ.s := by unfold sd; rw [hi]; rfl
    have h' : 0 < e.wallValue (Φ.p.wall Φ.s) := by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact hb
    rw [es]
    have h1 := disk_rim (s := Φ.s) hx.1 hr.le
    exact ⟨N9_3Fin.rim_sub _ h1, fun hn => ⟨h1, near_up hp hd hx.1 h' hr hn⟩⟩

theorem shBox_v (B : EndBox) : (shBox B).v = B.w := by
  ext q
  constructor
  · rintro ⟨z, ⟨hz, h0 : z.re = 0⟩, rfl⟩
    refine ⟨⟨2, z.im⟩, ⟨⟨⟨by norm_num, by norm_num⟩, hz.2⟩, rfl⟩, ?_⟩
    show B.F _ = B.F ⟨2 + z.re/2, z.im⟩
    rw [h0]; norm_num
  · rintro ⟨z, ⟨hz, h0 : z.re = 2⟩, rfl⟩
    refine ⟨⟨0, z.im⟩, ⟨⟨⟨by norm_num, by norm_num⟩, hz.2⟩, rfl⟩, ?_⟩
    show B.F ⟨2 + (0:ℝ)/2, z.im⟩ = B.F z
    congr 1; exact Complex.ext (by simp [h0]) rfl

theorem gateW_near {B : ArcLabel} {L d : ℝ} {e : End} (O : N11_4Rdn.TubeOK B e L) : N11_4Sdj.gateW B e d ⊆ e.near (d - 40 * L) := by
  intro q hq
  have hq' := N11_4Sdj.mem_gateW.1 hq
  have ha : N11_4Rdn.zm e d q ∈ B.B.area := image_mono (fun _ h => h.1) hq'
  have h1 := O.area ha
  have L0 := O.pos
  have h2 : N11_4Rdn.zm e d q ∈ half := O.box.2.2 ha
  have h3 : N11_4Rdn.zm e d q ∈ e.near (-(40 * L)) := by
    obtain ⟨z, -, hz⟩ := h2
    have hz0 : N11_4Rdn.zm e d q ≠ pt 0 := fun h => half_not_zero (h ▸ O.box.2.2 ha)
    have hzp : N11_4Rdn.zm e d q ≠ pole := by rw [← hz]; exact OnePoint.coe_ne_infty z
    refine N12_2Fin.near_iff.2 (Or.inr ⟨hz0, hzp, ?_⟩)
    have h4 : ¬(0 + L / 2 < level (N11_4Rdn.zm e d q)) := fun h => h1.1 (Or.inr ⟨hz0, h⟩)
    have h5 : ¬(level (N11_4Rdn.zm e d q) < 0 - L / 2) := fun h => h1.2 (Or.inr ⟨hzp, h⟩)
    cases e <;> simp only [End.sign] <;> linarith
  exact N12_2Fin.near_anti (by linarith) ((N11_4.zoom_mem_near _ _ _ _).1 h3)

/-- The gate of `frs Φ`. -/
theorem gt_frs (T : N11_4Sch.Site Φ Dm) (hb : Boxed Φ.i Φ.a Φ.u) : ht (frs Φ) = Φ.h Φ.a ∧ Φ.W Φ.a = gt (frs Φ) := by
  have h1 : ht (frs Φ) = Φ.h Φ.a := T.ok.tied₀.deep.symm
  obtain ⟨g1, g2⟩ := act_box hb
  refine ⟨h1, ?_⟩
  have hF : (lbl Φ Φ.a).B = Φ.F₀.F.box := by
    have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := wall₀ T.base₀ hb
    rw [show lbl Φ Φ.a = Φ.J₀.A.edge Φ.J₀.h Φ.s from T.ok.tied₀.edges Φ.s]
    exact (T.base₀.ok.models.edgeBox Φ.J₀.h Φ.s hw').box.symm
  have e0 : (frs Φ).J₁.e = Φ.a := T.base₀.at_
  rw [(V_act g1).2]
  ext q
  rw [mem_gateW]
  show _ ↔ dilation (Real.exp (-((frs Φ).J₁.e.sign * ht (frs Φ)))) q ∈ (shBox Φ.F₀.F.box).v
  rw [shBox_v, e0, h1, hF]; rfl

theorem hyp_frs (T : N11_4Sch.Site Φ Dm) (hb : Boxed Φ.i Φ.a Φ.u) (hx : x ∈ Φ.mids false) (hy : Before Φ y) (B : BedOf Φ x y w φ) : N11_4Sgl.Hyp (frs Φ) (sd Φ) w φ := by
  have G := T.geo
  obtain ⟨e1, e2⟩ := gt_frs T hb
  have L0 := G.pos
  have hw := (act_box hb).2
  have O := G.tube Φ.a hw
  have hd : Φ.p.clearEnds (Φ.h Φ.a - 40 * Φ.L) := N11_4Sdj.clear_mono T.ok.clear (sub_le_sub_right
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L0.le)).trans (le_max_left _ _)) _)
  have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [T.base₀.at_, T.base₀.prof]; exact hw
  have V := (T.base₀.ok.models.edgeBox Φ.J₀.h Φ.s hw').valid
  have hF : (frs Φ).F₁.F.outer = (N11_4Sdj.lbl Φ Φ.a).broad := by
    rw [show N11_4Sdj.lbl Φ Φ.a = Φ.J₀.A.edge Φ.J₀.h Φ.s from T.ok.tied₀.edges Φ.s]
    exact (T.base₀.ok.models.edgeBox Φ.J₀.h Φ.s hw').outer
  have bv := frs_valid T hb
  have key := fun r (hr : 0 < r) => flank_near T.hp hd hb hx hy B hr
  refine ⟨T.hk, B.valid, B.cht, by rw [B.zero]; exact tip_off _, N11_4Sgl.pole_off hx B, V.2.2.1, bv, (image_mono fun _ h => h.1).trans bv.2.2, ?_, ?_⟩
  · intro r hr hv i hi hm
    obtain ⟨k1, k2⟩ := key r hr
    rw [hF] at hi hm
    have e0 : (frs Φ).J₁.e = Φ.a := T.base₀.at_
    rw [e0, e1] at hm
    have hc : N11_4Rdn.zm Φ.a (Φ.h Φ.a) (φ (realPt ((sd Φ).sign * r))) ∈ closure half := N7_4.mapsTo_dilation (Real.exp_pos _) k1
    have h1 := (N11_4.zoom_mem_near _ _ _ _).1 (O.broad i hi ⟨hm, hc⟩)
    have h2 := (k2 (N11_4Rdn.near_mono (by linarith) h1)).2
    linarith
  · intro r hr hm
    have hh : φ (realPt ((sd Φ).sign * r)) ∈ half := (dilationHomeo_mem_half (Real.exp_pos _) _).1 ((image_mono fun _ h => h.1).trans bv.2.2 hm)
    rw [← e2] at hm
    rw [(V_act (act_box hb).1).2] at hm
    exact rim_not_half ((key r hr).2 (gateW_near O hm)).1 hh

end IGBlueprint.Lib.N11_4Shl
