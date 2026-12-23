import IGBlueprint.Lib.S2_N11_4ProtectedRead
import IGBlueprint.Lib.N11_4RdnTimes
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N6_3FinFront

/-!
# Node 11.4: `ReadingsDown`

A chord drawn as a stroke with the longer tubes, whose record is that of a chord of the broad test, passes the longer
test and has that record.  The two walls have to be required (`p.one = none`, a hypothesis of 11.4): then almost every
chord of the reference stays inside the half plane, which `mTest` asks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4ProtectedStroke

local notation "I" => unitInterval

/-- A chord off both walls runs inside. -/
theorem middle_of_isMiddle {p : Profile} (hw : p.one = none) {c : Curve} (h : p.isMiddle c) : Middle c := by
  obtain ⟨hc, hs, -, hr⟩ := h
  refine ⟨hc, hs, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
  have h0 : c.run t ≠ pt 0 := fun e => ht.1.ne' (hs htI I0 (e.trans hc.1.symm))
  have h1 : c.run t ≠ pole := fun e => ht.2.ne (hs htI I1 (e.trans hc.2.1.symm))
  have h2 : c.run t ∈ closure half := hc.2.2 ⟨t, htI, rfl⟩
  have h3 : ∀ s : Side, c.run t ∉ s.physicalRay := fun s =>
    disjoint_left.1 (hr s (Or.inl hw)) ⟨t, htI, rfl⟩
  generalize c.run t = q at h0 h1 h2 h3
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z =>
    have h4 : 0 ≤ z.im := N6_3Fin.closure_half_coe h2
    rcases h4.lt_or_eq with h5 | h5
    · exact ⟨z, h5, rfl⟩
    · exfalso
      have e : (pt z : Sph) = realPt z.re := by
        show pt z = pt (z.re : ℂ)
        congr 1
        exact Complex.ext rfl (by simpa using h5.symm)
      have hz : z.re ≠ 0 := fun h => h0 (by
        show pt z = pt 0
        rw [show z = 0 from Complex.ext h h5.symm])
      rcases lt_or_gt_of_ne hz with h6 | h6
      · exact h3 .left ⟨z.re, by simpa [Side.ray, Side.sign] using h6, e.symm⟩
      · exact h3 .right ⟨z.re, by simpa [Side.ray, Side.sign] using h6, e.symm⟩

theorem tubeOK_of {J : Junction} (h : J.OK) : TubeOK (J.A.mid J.i) J.e J.L := by
  obtain ⟨v1, v2, -, -, -, -, v7⟩ := h.valid.1 J.i
  have b := h.models.midBox J.i
  have t := h.models.midThrough J.i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b12, b13, -⟩ := b.valid
  rw [b.box, b.outer] at b12 b13
  exact ⟨h.pos, v1, v2, (v7 rfl).2.1, t.1.banks, t.2.banks, h.models.narrower J.i, b12, b13⟩

/-- **The converse reading** (`ReadingsDown` of team/s2, in its words). -/
theorem readingsDown {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) :
    ReadingsDown k p := by
  intro c
  refine Eventually.of_forall fun L => ?_
  intro A J₀ J₁ hE he₀ he₁ hpJ hJL hA₀ hA₁
  refine ⟨22 * L, fun C hC D hD out D₀ D₁ h0 h1 l0 l1 e0 e1 => ?_⟩
  have O₀ := tubeOK_of hE.ok₀
  have O₁ := tubeOK_of hE.ok₁
  have o0 : 0 ≤ (J₀.box .free).off := mul_nonneg (Nat.cast_nonneg _) hE.ok₀.pos.le
  have o1 : 0 ≤ (J₁.box .free).off := mul_nonneg (Nat.cast_nonneg _) hE.ok₁.pos.le
  have hh : 44 * L ≤ h₀ J₀ D₀ + h₁ J₁ D₁ := by unfold h₀ h₁; linarith
  have hJL1 : J₁.L = L := hE.scale.symm.trans hJL
  rw [he₀, hJL] at O₀
  rw [he₁, hJL1] at O₁
  have bx0 : (box₀ J₀).box = (J₀.A.mid J₀.i).B := (hE.ok₀.models.midBox J₀.i).box
  have bx1 : (box₁ J₁).box = (J₁.A.mid J₁.i).B := (hE.ok₁.models.midBox J₁.i).box
  have hmid : ∀ᵐ x ∂p.reference k, Middle x :=
    (N7_2Pocket.ae_isMiddle_reference hk hp).mono fun x hx => middle_of_isMiddle hw hx
  filter_upwards [hmid] with x hx
  intro w u μ z hst m harc hm _ hY hR
  obtain ⟨x', hx', hR⟩ := hR
  have hc := N11_3Fin.run_cont x
  -- the first box
  set F : ℝ → Sph := fun v => zm .bottom (h₀ J₀ D₀) (x.run v) with hF
  have hFc : ContinuousOn F I := (zm_cont _ _).comp_continuousOn hc
  have zs0 : ∀ a ∈ I, ∀ b ∈ I, zoomEnd J₀.e (h₀ J₀ D₀) (seg x.run a b) = seg F a b := fun a ha b hb => by
    rw [he₀]; exact zoom_seg _ _ hc ha hb
  have ew : w = seg F 0 1 := by
    show zoomEnd J₀.e (h₀ J₀ D₀) x = _
    rw [← zs0 0 I0 1 I1, ← seg_run x]
  obtain ⟨σ, T, hσ, hT, -, -, a1, a2, a3, a4⟩ := cut_times (F := F) O₀.box hFc
  have hσI : σ ∈ I := ⟨hσ.1, hσ.2.trans hT.2⟩
  obtain ⟨-, -, -, s4, s5⟩ := hst
  change (J₀.A.mid J₀.i).longer.follows ((box₀ J₀).box.toV ((box₀ J₀).box.toW w)).rev at s4
  change (box₀ J₀).box.exterior ((box₀ J₀).box.toV ((box₀ J₀).box.toW w)) at s5
  rw [bx0, toV_toW O₀.box, ew, a3] at s4 s5
  rw [seg_rev hFc I0 hσI] at s4
  have v0 : F σ ∈ (J₀.A.mid J₀.i).B.v := by
    have := s5.1
    rwa [(seg_ends hFc I0 hσI).2] at this
  have ec : zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u) = seg x.run σ T := by
    show zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing ((box₀ J₀).box.toW w)) = _
    rw [bx0, crossing_toW O₀.box, ew, a2, ← zs0 σ hσI T hT, zoom_cancel_neg]
  have eμ : μ = seg x.run T 1 := by
    show zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.fromW w) = _
    rw [bx0, ew, a4, ← zs0 T hT 1 I1, zoom_cancel_neg]
  -- the arc
  obtain ⟨τ, hτ, em⟩ : ∃ τ ∈ Icc T 1, m = seg x.run T τ := by
    rw [eμ] at hm
    obtain ⟨r, hr, e⟩ := (N11_1FinFin.prefix_iff (seg_cont hc hT I1)).1 hm
    refine ⟨T + (1 - T) * r, ⟨by nlinarith [hr.1, hT.2], by nlinarith [hr.2, hT.2]⟩, ?_⟩
    rw [e, ← seg_upTo, seg_seg, mul_zero, add_zero]
  have hτI : τ ∈ I := ⟨hT.1.trans hτ.1, hτ.2⟩
  -- the second box
  set G : ℝ → Sph := fun v => zm .top (h₁ J₁ D₁) (x.run v) with hG
  have hGc : ContinuousOn G I := (zm_cont _ _).comp_continuousOn hc
  have hGi : InjOn G I := fun a ha b hb e => hx.2.1 ha hb (zm_inj _ _ e)
  have zs1 : ∀ a ∈ I, ∀ b ∈ I, zoomEnd J₁.e (h₁ J₁ D₁) (seg x.run a b) = seg G a b := fun a ha b hb => by
    rw [he₁]; exact zoom_seg _ _ hc ha hb
  have f1 : (zoomEnd J₁.e (h₁ J₁ D₁) m).finish ∈ (box₁ J₁).box.v := harc.finish
  have f2 : (zoomEnd J₁.e (h₁ J₁ D₁) m).trace ∩ (box₁ J₁).box.v ⊆ {(zoomEnd J₁.e (h₁ J₁ D₁) m).finish} := harc.first
  rw [em, zs1 T hT τ hτI, bx1, (seg_ends hGc hT hτI).2] at f1 f2
  have ez : z = seg G T 1 := by
    show zoomEnd J₁.e (h₁ J₁ D₁) μ = _
    rw [eμ, zs1 T hT 1 I1]
  have et : z.after (z.through (box₁ J₁).box.v) = seg G τ 1 := by
    rw [ez, bx1, hit_up hGc hT I1 hτ (v_closed O₁.box) (fun t ht h2 h3 h4 => ?_) f1, rest_up hGc hT I1 hτ]
    have h5 : G t = G τ := f2 ⟨(seg_mem hGc hT hτI hτ.1).2 ⟨t, ⟨h2, h3.le⟩, rfl⟩, h4⟩
    exact h3.ne (hGi ht hτI h5)
  rw [et] at hY
  -- the record
  have eR : (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m = seg x.run σ τ := by
    rw [ec, em]
    exact seg_join' hc hσI hτI ⟨hσ.2, hτ.1⟩
  rw [eR] at hR ⊢
  have u0 := hx'.2 .bottom
  have u1 := hx'.2 .top
  rw [l0, e0] at u0
  rw [l1, e1] at u1
  have g0 : C.mCut L D out .bottom = (J₀.A.mid J₀.i).gate .bottom (h₀ J₀ D₀) := by
    show (C.label out .bottom).gate .bottom (C.height L D out .bottom) = _
    rw [l0, e0]
  have g1 : C.mCut L D out .top = (J₁.A.mid J₁.i).gate .top (h₁ J₁ D₁) := by
    show (C.label out .top).gate .top (C.height L D out .top) = _
    rw [l1, e1]
  obtain ⟨r0, r1, r2⟩ := down_core O₀ O₁ hh g0 g1 hx.1 hx.2.1 hx'.1.1 hx'.1.2.1 u0 u1 hσ.1 (hσ.2.trans hτ.1) hτ.2
    v0 s4 f1 hY hR
  refine ⟨⟨hx, fun e => ?_⟩, r2⟩
  cases e
  · rw [l0, e0]; exact r0
  · rw [l1, e1]; exact r1

end IGBlueprint.Lib.N11_4Rdn

#print axioms IGBlueprint.Lib.N11_4Rdn.readingsDown
