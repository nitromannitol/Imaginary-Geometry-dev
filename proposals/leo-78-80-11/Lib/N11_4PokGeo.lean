import IGBlueprint.Lib.N11_4PokSlit
import IGBlueprint.Lib.S2_N11_4ProtectedMid

/-!
# Node 11.4, `pastOk`: the protected chord past any simple departure is admissible

`past_ok`: at large heights let `u` be a departure accepted at the first box which, in the coordinates of the chords,
is a simple path `P` from `0` into the half plane.  Then the chord with the walls of the protected chord and the past
`P` is admissible with the constants of the protected chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Pok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.StrongMarkov

theorem stub_closure {P : Curve} (hP : Stub P) : P.trace ⊆ closure half := by
  rintro _ ⟨r, hr, rfl⟩
  rcases hr.1.eq_or_lt with h | h
  · rw [← h, show P.run 0 = pt 0 from hP.start]
    have := N9_8.realPt_mem_closure_half 0
    simpa [realPt] using this
  · exact subset_closure (hP.sub ⟨r, ⟨h, hr.2⟩, rfl⟩)

/-- **The protected chord past a simple departure.** -/
theorem past_ok {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) {L : ℝ} (hL0 : 0 < L) {J₀ J₁ : Junction}
    (hE : MidChord.Ends J₀ J₁) (hbot : J₀.e = .bottom) (htop : J₁.e = .top) (hJp : J₀.p = p) (hJL : J₀.L = L)
    {D₀ D₁ : ℝ} (h0 : 100 * L + |J₀.H| + |J₁.H| + 1 ≤ D₀) (h1 : 100 * L + |J₀.H| + |J₁.H| + 1 ≤ D₁)
    (c0 : p.clearEnds (D₀ - 40 * L)) (c1 : p.clearEnds (D₁ - 40 * L)) {u P : Curve} (hfu : (box₀ J₀).front u)
    (hPu : P = zoomEnd J₀.e (-(h₀ J₀ D₀)) u) (hP : Stub P) :
    (⟨D₀, D₁, ⟨segWord (p.protectedWord k) P, segChart P⟩, rayC, P⟩ : MidChord).OK J₀ J₁ .free
      (fun s => (p.protectedWord k).cum s 0) (fun s => (p.protectedWord k).total s)
      (wallReading (p.protectedWord k)) (sizeN (p.protectedWord k)) (sizeB (p.protectedWord k)) := by
  obtain ⟨good, hleg, hdep⟩ := depart_ok hp hk
  set w := p.protectedWord k with hw
  obtain ⟨c, t, hc, hm, ht, hys, hsw, xgood, xbd, xtip, xgoal, -⟩ := past_facts hleg good hP
  set F : BoxData := box₀ J₀ with hF
  have hV : N11_4R.boxValid F J₀.N J₀.H := (hE.ok₀.models.midBox J₀.i).valid
  have hV1 : N11_4R.boxValid (box₁ J₁) J₁.N J₁.H := (hE.ok₁.models.midBox J₁.i).valid
  set h : ℝ := h₀ J₀ D₀ with hh
  have hdc : Continuous (dilation (Real.exp h)) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have huz : u = zoomEnd J₀.e h P := by rw [hPu, zoom_neg_cancel]
  have huy' : u = P.map (dilation (Real.exp h)) := by
    rw [huz, zoom_apply, hbot]
    show P.map (dilation (Real.exp (-((-1) * h)))) = _
    rw [neg_one_mul, neg_neg]
  have huc : u.trace ⊆ closure half := by
    rw [huy', N62_6Fin.trace_map' hdc.continuousOn]
    rintro _ ⟨q, hq, rfl⟩
    have hm' : MapsTo (dilation (Real.exp h)) half half := (extended_dil (Real.exp_pos h)).1.2.2.1.mapsTo
    exact hm'.closure hdc (stub_closure hP hq)
  have o0 : 0 ≤ (J₀.box .free).off := mul_nonneg (Nat.cast_nonneg _) hE.ok₀.pos.le
  have o1 : 0 ≤ (J₁.box .free).off := mul_nonneg (Nat.cast_nonneg _) hE.ok₁.pos.le
  have hD0 : D₀ ≤ h := le_add_of_nonneg_right o0
  have hD1 : D₁ ≤ h₁ J₁ D₁ := le_add_of_nonneg_right o1
  have a0 := abs_nonneg J₀.H
  have a1 := abs_nonneg J₁.H
  have b0 := le_abs_self J₀.H
  have b1 := le_abs_self J₁.H
  have hpos : 0 ≤ h := by linarith
  -- the size of the departure
  have hbroad : ∀ i, i < F.outer.n → F.outer.patch i ∩ closure half ⊆ End.bottom.near (-(4 * L)) := by
    have e : F.outer = (J₀.A.mid J₀.i).broad := (hE.ok₀.models.midBox J₀.i).outer
    have T := ((hE.ok₀.models.midThrough J₀.i).1).banks
    rw [hbot, hJL] at T
    rw [e]
    exact T
  set R : ℝ := Real.exp (max (4 * L) J₀.H) with hRd
  have ybound : ∀ q ∈ (c.segment t).trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ R := by
    intro q hq
    rw [← hys] at hq
    have h9 : dilation (Real.exp h) q ∈ u.trace := by
      rw [huy', N62_6Fin.trace_map' hdc.continuousOn]
      exact mem_image_of_mem _ hq
    obtain ⟨z, hz, hn⟩ := front_bound hV hbroad hfu huc _ h9
    have hn : ‖z‖ ≤ R := hn.trans (max_le (Real.exp_le_exp.2 (le_max_left _ _)) (Real.exp_le_exp.2 (le_max_right _ _)))
    induction q using OnePoint.rec with
    | infty => exact absurd hz.symm (OnePoint.coe_ne_infty z)
    | coe q =>
      have e : ((Real.exp h : ℝ) : ℂ) * q = z := OnePoint.coe_injective hz
      refine ⟨q, rfl, le_trans ?_ hn⟩
      rw [← e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos h).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hpos)
  -- the end of the departure
  obtain ⟨η, hη, -, hpatch0, hfin⟩ := (hE.ok₀.models.midInner J₀.i).corridor
  have hpatch : F.small.patch 0 = F.box.F '' tipPatch η := hpatch0
  have hsmall : F.small.valid := hV.2.2.2.2.1
  set O : Set Sph := F.box.F '' tipPatch η with hOd
  have hOo : IsOpen O := by
    rw [← hpatch]
    exact hsmall.2 0 hsmall.1
  have hOa : O ⊆ (J₀.box .free).F.box.area := by
    refine image_mono fun z hz => ?_
    obtain ⟨⟨r0, r1⟩, i0⟩ := hz
    have : 0 ≤ |z.im| := abs_nonneg _
    have hη' : |z.im| < 1 - η := i0
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    linarith [hη.1]
  have hOm : dilation (Real.exp h) (c.segment t).finish ∈ O := by
    have e : F.box.toW u = u := hfu.1.symm
    have ecr : F.box.crossing u = (u.rev.through F.box.v).rev := by
      simp only [EndBox.crossing, e]
    have hcf : (F.box.crossing u).finish = u.finish := by
      rw [ecr, N9_4Fin.finish_rev', N37_4Fin.through_start]
      exact N1_1J.part_start u 1 0
    have h9 := hfin _ hfu.2.2.1
    have h8 : (F.box.crossing u).finish ∈ O := by
      rw [← hpatch]
      exact h9
    rw [hcf, huy', N62_6Fin.finish_map' hdc.continuousOn, hys] at h8
    exact h8
  set x : MidChord := ⟨D₀, D₁, ⟨segWord w P, segChart P⟩, rayC, P⟩ with hx
  have hxd : x.d = ⟨c.reword w t, segChart (c.segment t)⟩ := by
    show (⟨segWord w P, segChart P⟩ : ChordData) = _
    rw [hsw, ← hys]
  have hJL1 : J₁.L = L := hE.scale.symm.trans hJL
  have hM : max (4 * L) J₀.H ≤ h₁ J₁ D₁ - 20 * J₁.L := by
    rw [hJL1]
    exact max_le (by linarith) (by linarith)
  have hM' : max (4 * L) J₀.H < h₁ J₁ D₁ - J₁.H := max_lt (by linarith) (by linarith)
  have hg := mid_geom hp k (J₀ := J₀) (J₁ := J₁) hbot htop (x := x) hc hm ht hxd hys rfl
    (h0 := h) (h1 := h₁ J₁ D₁) (M := J₁.H) (R := R) (E₀ := D₀ - 40 * L) (E₁ := D₁ - 40 * L)
    rfl rfl (Real.exp_pos _).le ybound c0 c1 (by rw [hJL]; linarith) (by rw [hJL1]; linarith)
    (Real.exp_le_exp.2 hM) (Real.exp_lt_exp.2 hM') hV1.2.1 hV1.1 hOo hOa hOm
  have dep := hdep J₀ hE.ok₀ hbot hJp D₀ (by linarith) (by rw [hJL]; exact c0)
  exact
    { apart := by
        show 40 * J₀.L ≤ (D₀ + (J₀.box .free).off) + (D₁ + (J₁.box .free).off)
        rw [hJL]
        linarith
      good := xgood
      bounded := xbd _ _ dep.bounded
      path_simple := hP.simple
      path_half := stub_closure hP
      tip := xtip
      goal := by
        rw [htop]
        exact xgoal.trans N17_2Ends.exchange_pt_zero.symm
      front := by
        show F.front (zoomEnd J₀.e h P)
        rw [← huz]
        exact hfu
      flanks₀ := fun t => by
        show (rayC t).trace ∩ _ ⊆ closure t.physicalRay
        exact inter_subset_left.trans (rayC_sub_closure t)
      flanks₁ := fun t => by
        show (rayC t).trace ∩ _ ⊆ closure t.physicalRay
        exact inter_subset_left.trans (rayC_sub_closure t)
      region := hg.region
      banks := hg.banks
      meets₀ := hg.meets₀
      meets₁ := hg.meets₁
      readings₀ := hg.readings₀
      readings₁ := hg.readings₁
      off_path := hg.off_path
      off_flanks := hg.off_flanks
      clean₀ := hg.clean₀
      clean₁ := hg.clean₁ }

end IGBlueprint.Lib.N11_4Pok

end
