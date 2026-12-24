import IGBlueprint.Lib.N11_4RdmDep
import IGBlueprint.Lib.N11_4RdmBank

/-!
# Node 11.4: the redrawn chord after its departure is an admissible chord of the middle stroke

`mid_ok`: all clauses of `MidChord.OK` for the domain after a departure of the redrawn chord. The two flanks at the two
ends are given, and one point of the region between the shields lies on the middle box of the other end. The last
condition is really needed: nothing in the labels puts that box between the shields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Rdm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.StrongMarkov
open IGBlueprint.R11w.Crl IGBlueprint.Lib.N11_4Pok

/-- The region after the departure is the region of the chord without the path. -/
theorem region_minus {f : SphereMap} (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {y P : Curve}
    (hy : Stub y) (e : P.trace = f '' y.trace) {X : Set Sph} (hX : IsComp X (f '' half)) :
    f '' (half \ y.trace) = f '' half \ P.trace ∧ IsComp (X \ P.trace) (f '' (half \ y.trace)) := by
  have e1 : f '' (half \ y.trace) = f '' half \ P.trace := by
    ext q
    constructor
    · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
      refine ⟨mem_image_of_mem f hz, fun h => ?_⟩
      rw [e] at h
      obtain ⟨z', hz', h⟩ := h
      exact hn (hi (stub_closure hy hz') (subset_closure hz) h ▸ hz')
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      exact ⟨z, ⟨hz, fun h => hn (e ▸ mem_image_of_mem f h)⟩, rfl⟩
  refine ⟨e1, ?_⟩
  obtain ⟨z₀, hz₀, hX'⟩ := hX
  have hsub : f '' half ⊆ X := hX' ▸ connectedComponentIn_subset _ _
  have hpre : IsPreconnected (f '' (half \ y.trace)) :=
    (diff_conn hy).image _ (hc.mono (diff_subset.trans subset_closure))
  obtain ⟨g, r, hs⟩ := exists_slit hy
  have hne : (half \ y.trace).Nonempty := by
    rw [← hs.chart.1.1.2.2.1.image_eq]
    exact ⟨_, mem_image_of_mem _ (⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩ : pt Complex.I ∈ half)⟩
  obtain ⟨q, hq⟩ := hne
  have hq1 : f q ∈ f '' (half \ y.trace) := mem_image_of_mem f hq
  have hq2 := e1 ▸ hq1
  have hq3 : f q ∈ X \ P.trace := ⟨hsub hq2.1, hq2.2⟩
  refine ⟨f q, hq3, Subset.antisymm ?_ ?_⟩
  · exact hpre.subset_connectedComponentIn hq1 fun p hp => by
      have := e1 ▸ hp
      exact ⟨hsub this.1, this.2⟩
  · intro p hp
    rw [e1]
    refine ⟨?_, (connectedComponentIn_subset _ _ hp).2⟩
    exact N11_4GateGeom.sub_comp ⟨z₀, hz₀, hX'⟩ isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans diff_subset) ⟨f q, mem_connectedComponentIn hq3, hq2.1⟩ hp

/-- **The redrawn chord after a departure.** -/
theorem mid_ok {J₀ J₁ : Junction} (hE : MidChord.Ends J₀ J₁) (hbot : J₀.e = .bottom) (htop : J₁.e = .top)
    {S : Shields} (hS : usable S) {a b : ℝ} (hgood : (between a b S).good) {D₀ D₁ : ℝ}
    (h0 : 100 * J₀.L + |J₀.H| + |J₁.H| + 1 ≤ D₀) (h1 : 100 * J₀.L + |J₀.H| + |J₁.H| + 1 ≤ D₁)
    (fl₀ : ∀ t, J₀.flankOK (J₀.flank .redraw t) t D₀ (h₀ J₀ D₀) (t.select S.1 S.2))
    (fl₁ : ∀ t, J₁.flankOK (J₁.flank .redraw t) t D₁ (h₁ J₁ D₁) (t.select S.1 S.2))
    (hq : ∃ q ∈ (between a b S).region, dilation (Real.exp (-h₁ J₁ D₁)) q ∈ (box₁ J₁).box.area)
    {u : Curve} {d : ChordData} (hdep : Departed J₀ (between a b S) D₀ u d)
    (hst' : N13_1Fin.Stub (zoomEnd J₀.e (-(h₀ J₀ D₀)) u)) :
    (⟨D₀, D₁, d, fun t => t.select S.1 S.2, zoomEnd J₀.e (-(h₀ J₀ D₀)) u⟩ : MidChord).OK J₀ J₁ .redraw
      (fun s => s.select a b) (fun s => s.select a b) (fun s _ => s.select a b) 1 (|a| + |b|) := by
  obtain ⟨hfu, dgood, dl, dg, dbd, c, t, hc, hm, ht, hst, hde, hPt, hPf⟩ := hdep
  have B := btw_of_usable hS
  set f := betweenChart S.1 S.2 with hf
  set P := zoomEnd J₀.e (-(h₀ J₀ D₀)) u with hP
  set y := c.segment t with hy
  set ψ := segChart y with hψ
  have hord : (Word.adjacent a b).ordered := hgood.1.1
  change P.trace = f '' y.trace at hPt
  have hfc : ContinuousOn f (closure half) := B.emb.cont
  have hfi : InjOn f (closure half) := B.emb.inj
  obtain ⟨U, hU, hch⟩ := segChart_chord hc ht
  rw [← hy] at hU hch
  rw [← hψ] at hch
  have hψc : ContinuousOn ψ (closure half) := hch.1.2
  have him : ψ '' half = half \ y.trace := hch.1.1.2.2.1.image_eq.trans (comp_all hst hU)
  have hψm : MapsTo ψ (closure half) (closure half) := by
    have h : MapsTo ψ half half := fun q hq => ((him ▸ mem_image_of_mem ψ hq : ψ q ∈ half \ y.trace)).1
    exact h.closure_of_continuousOn hψc
  have hdf : d.f = f ∘ ψ := by rw [hde]; rfl
  have hdw : d.w = c.reword (Word.adjacent a b) t := by rw [hde]; rfl
  have hreg : d.region = f '' (half \ y.trace) := by
    show d.f '' half = _
    rw [hdf, image_comp, him]
  obtain ⟨hreg', hcomp⟩ := region_minus hfc hfi hst hPt (between_region (a := a) (b := b) hS)
  have hPc : P.trace ⊆ closure half := by
    rw [hPt]
    rintro _ ⟨q, hq, rfl⟩
    have h : MapsTo f half half := B.emb.up
    exact h.closure_of_continuousOn hfc (stub_closure hst hq)
  -- numbers
  have L0 := hE.ok₀.pos
  have o0 : 0 ≤ (J₀.box .free).off := mul_nonneg (Nat.cast_nonneg _) hE.ok₀.pos.le
  have o1 : 0 ≤ (J₁.box .free).off := mul_nonneg (Nat.cast_nonneg _) hE.ok₁.pos.le
  have hD0 : D₀ ≤ h₀ J₀ D₀ := le_add_of_nonneg_right o0
  have hD1 : D₁ ≤ h₁ J₁ D₁ := le_add_of_nonneg_right o1
  have a0 := abs_nonneg J₀.H
  have a1 := abs_nonneg J₁.H
  have b0 := le_abs_self J₀.H
  have b1 := le_abs_self J₁.H
  have hLL : J₁.L = J₀.L := hE.scale.symm
  have bd := depart_bound hE.ok₀ hbot (h := h₀ J₀ D₀) (by linarith) hfu hP hPc
  have hM : max (4 * J₀.L) J₀.H ≤ h₁ J₁ D₁ - 20 * J₁.L := by
    rw [hLL]
    exact max_le (by linarith) (by linarith)
  have hM' : max (4 * J₀.L) J₀.H < h₁ J₁ D₁ - J₁.H := max_lt (by linarith) (by linarith)
  -- the two zooms
  have ez0 : ∀ q, dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) q = dilation (Real.exp (h₀ J₀ D₀)) q := by
    intro q
    rw [hbot]
    show dilation (Real.exp (-((-1) * h₀ J₀ D₀))) q = _
    rw [neg_one_mul, neg_neg]
  have ez1 : ∀ q, dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) q = dilation (Real.exp (-h₁ J₁ D₁)) q := by
    intro q
    rw [htop]
    show dilation (Real.exp (-(1 * h₁ J₁ D₁))) q = _
    rw [one_mul]
  -- the readings
  have offP : ∀ q ∈ closure half, f (ψ q) ∉ P.trace → ψ q ∉ y.trace := fun q _ h h' =>
    h (hPt ▸ mem_image_of_mem f h')
  have read : ∀ (s : Side) (v : ℝ), v ∈ s.ray → f (ψ (realPt v)) ∉ P.trace →
      (c.reword (Word.adjacent a b) t).cum s |v| = s.select a b := by
    intro s v hv h
    obtain ⟨x₀, -, -, e⟩ := N11_4GateGeom.bank_reading hord hc hm ht s hv (offP _ (N7_3Fin.realPt_mem v) h)
    rw [e, adjacent_cum a b s (abs_nonneg _)]
  have hbk : ∀ s : Side, bank f s = (s.select S.1 S.2).openTrace := by
    intro s; cases s
    exacts [B.left, B.right]
  have open_sub : ∀ s : Side, (s.select S.1 S.2).openTrace ⊆ (s.select S.1 S.2).trace := fun s =>
    image_mono Ioo_subset_Icc_self
  have rayc : ∀ s : Side, closure s.physicalRay ⊆ closure half := fun s =>
    closure_minimal (by rintro _ ⟨v, -, rfl⟩; exact N7_3Fin.realPt_mem v) isClosed_closure
  have flk : ∀ (s : Side) (v : ℝ), v ∈ s.ray → f (ψ (realPt v)) ∉ (⋃ t : Side, (t.select S.1 S.2).trace) →
      (c.reword (Word.adjacent a b) t).cum s |v| = 0 := by
    intro s v hv h
    refine beyond_zero hord hc hm ht hv fun h' => h (mem_iUnion.2 ⟨s, ?_⟩)
    have h2 := (hfc.mono (rayc s)).image_closure (mem_image_of_mem f h')
    refine closure_minimal ?_ (N4_1.isCompact_trace _).isClosed h2
    have : f '' s.physicalRay = (s.select S.1 S.2).openTrace := hbk s
    rw [this]
    exact open_sub s
  have topP : ∀ q, dilation (Real.exp (-h₁ J₁ D₁)) q ∈ J₁.e.near (-(20 * J₁.L)) → q ∉ P.trace := by
    intro q h h'
    obtain ⟨z, rfl, hz⟩ := bd q h'
    rw [htop] at h
    have h7 := window_top (Real.exp_pos _) h
    have : Real.exp (h₁ J₁ D₁ - 20 * J₁.L) < ‖z‖ := by
      calc Real.exp (h₁ J₁ D₁ - 20 * J₁.L) = Real.exp (h₁ J₁ D₁) * Real.exp (-(20 * J₁.L)) := by
              rw [← Real.exp_add]; congr 1
        _ < Real.exp (h₁ J₁ D₁) * (Real.exp (-h₁ J₁ D₁) * ‖z‖) := mul_lt_mul_of_pos_left h7 (Real.exp_pos _)
        _ = ‖z‖ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    exact absurd (this.trans_le hz) (Real.exp_le_exp.2 hM).not_gt
  have base : ∀ m ∈ d.w.marks, m ≠ 0 → d.f (realPt m) = pt 0 := by
    intro m hmm hm0
    rw [hdw] at hmm
    rw [hdf]
    show f (ψ (realPt m)) = pt 0
    rw [show ψ (realPt m) = pt 0 from marks_base hord hc hm ht hst hmm hm0, B.zero]
  have dil0 : ∀ r : ℝ, dilation r (pt 0) = pt 0 := fun r => by
    show pt ((r : ℂ) * 0) = pt 0
    rw [mul_zero]
  have past : zoomEnd J₀.e (h₀ J₀ D₀) P = u := by rw [hP, zoom_neg_cancel]
  exact
    { apart := by
        show 40 * J₀.L ≤ (D₀ + (J₀.box .free).off) + (D₁ + (J₁.box .free).off)
        linarith
      good := dgood
      bounded := by
        refine dbd 1 _ fun s => ⟨by cases s <;> exact le_rfl, fun r hr => ?_⟩
        show |(Word.adjacent a b).cum s r| ≤ _
        rw [adjacent_cum a b s hr]
        cases s
        · exact le_add_of_nonneg_right (abs_nonneg b)
        · exact le_add_of_nonneg_left (abs_nonneg a)
      path_simple := hst'.simple
      path_half := hPc
      tip := dl
      goal := by
        rw [htop]
        exact dg.trans N17_2Ends.exchange_pt_zero.symm
      front := by
        show (box₀ J₀).front (zoomEnd J₀.e (h₀ J₀ D₀) P)
        rw [past]
        exact hfu
      flanks₀ := fl₀
      flanks₁ := fl₁
      region := by
        rw [← Set.diff_diff]
        show IsComp _ d.region
        rw [hreg]
        exact hcomp
      banks := by
        rintro s _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have hs : departSide J₀.e s = s := by rw [hbot]; rfl
        rw [hs]
        show d.f (realPt v) ∈ (s.select S.1 S.2).trace ∪ P.trace
        rw [hdf]
        by_cases h : f (ψ (realPt v)) ∈ P.trace
        · exact Or.inr h
        obtain ⟨x₀, hx₀, he, -⟩ := N11_4GateGeom.bank_reading hord hc hm ht s hv (offP _ (N7_3Fin.realPt_mem v) h)
        refine Or.inl (open_sub s ?_)
        rw [← hbk s]
        exact ⟨realPt x₀, ⟨x₀, hx₀, rfl⟩, congrArg f he.symm⟩
      meets₀ := by
        obtain ⟨O, hO, hOa, hOm⟩ := tip_open hE.ok₀ hfu
        have hcd : Continuous (dilation (Real.exp (h₀ J₀ D₀))) := N17_2Rev.continuous_dilation (Real.exp_pos _)
        have hcont : ContinuousOn (fun q => dilation (Real.exp (h₀ J₀ D₀)) (f (ψ q))) (closure half) :=
          hcd.comp_continuousOn (hfc.comp hψc hψm)
        have hat : dilation (Real.exp (h₀ J₀ D₀)) (f (ψ (pt 0))) ∈ O := by
          have e1 : f (ψ (pt 0)) = P.finish := by
            rw [hch.2.1]
            exact hPf.symm
          rw [e1, ← ez0]
          have e2 : (zoomEnd J₀.e (h₀ J₀ D₀) P).finish = _ :=
            N62_6Fin.finish_map' (cont_zoom J₀.e (h₀ J₀ D₀)).continuousOn
          rw [← e2, past]
          exact hOm
        have hne : (𝓝[half] (pt 0 : Sph)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_mem
        have hev : ∀ᶠ q in 𝓝[half] (pt 0 : Sph), dilation (Real.exp (h₀ J₀ D₀)) (f (ψ q)) ∈ O ∧ q ∈ half :=
          (((hcont _ zero_mem).mono subset_closure).eventually (hO.mem_nhds hat)).and self_mem_nhdsWithin
        obtain ⟨q, hq, hqh⟩ := hev.exists
        refine ⟨_, ⟨q, hqh, ?_⟩, hOa hq⟩
        show dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) (d.f q) = _
        rw [ez0, hdf]
        rfl
      meets₁ := by
        obtain ⟨q, hqr, hqa⟩ := hq
        have hV1 : N11_4R.boxValid (box₁ J₁) J₁.N J₁.H := (hE.ok₁.models.midBox J₁.i).valid
        have hqP : q ∉ P.trace := by
          intro h
          obtain ⟨z, rfl, hz⟩ := bd q h
          have hne : dilation (Real.exp (-h₁ J₁ D₁)) (pt z) ≠ pt 0 := fun h => (hV1.2.1 hqa).2 (Or.inl h)
          obtain ⟨z', hz', -, hlo, -⟩ := pt_of_band (hV1.2.1 hqa) hne
          have ez : ((Real.exp (-h₁ J₁ D₁) : ℝ) : ℂ) * z = z' := OnePoint.coe_injective hz'
          rw [← ez, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hlo
          have : Real.exp (h₁ J₁ D₁ - J₁.H) ≤ ‖z‖ := by
            calc Real.exp (h₁ J₁ D₁ - J₁.H) = Real.exp (h₁ J₁ D₁) * Real.exp (-J₁.H) := by
                    rw [sub_eq_add_neg, Real.exp_add]
              _ ≤ Real.exp (h₁ J₁ D₁) * (Real.exp (-h₁ J₁ D₁) * ‖z‖) :=
                    mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
              _ = ‖z‖ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          exact absurd (this.trans hz) (Real.exp_lt_exp.2 hM').not_ge
        have hqd : q ∈ d.region := by
          rw [hreg, hreg']
          exact ⟨hqr, hqP⟩
        obtain ⟨q', hq', e⟩ := hqd
        refine ⟨_, ⟨q', hq', ?_⟩, hqa⟩
        show dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) (d.f q') = _
        rw [ez1, e]
      readings₀ := by
        intro s v hv _
        show (d.f (realPt v) ∉ P.trace → d.w.cum s |v| = _) ∧ (d.f (realPt v) ∉ _ → d.w.cum s |v| = 0)
        rw [hdf, hdw]
        exact ⟨read s v hv, flk s v hv⟩
      readings₁ := by
        intro s v hv h
        have h' : dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) (d.f (realPt v)) ∈ J₁.e.near (-(20 * J₁.L)) := h
        rw [ez1] at h'
        have h2 := topP _ h'
        show d.w.cum s |v| = _
        rw [hdf] at h2
        rw [hdw]
        exact read s v hv h2
      off_path := by
        intro s v hv
        show d.f (realPt v) ∉ P.trace → d.w.cum s |v| = _
        rw [hdf, hdw]
        exact read s v hv
      off_flanks := by
        intro s v hv
        show d.f (realPt v) ∉ _ → d.w.cum s |v| = 0
        rw [hdf, hdw]
        exact flk s v hv
      clean₀ := by
        intro m hmm hm0 _
        left
        show dilation _ (d.f (realPt m)) = _
        rw [base m hmm hm0, dil0, hbot]
        rfl
      clean₁ := by
        intro m hmm hm0 h
        have h' : dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) (d.f (realPt m)) ∈ J₁.e.near (-(20 * J₁.L)) := h
        rw [base m hmm hm0, dil0, htop] at h'
        have h2 : dilation 1 (pt 0) ∈ End.top.near (-(20 * J₁.L)) := by rwa [dil0]
        have := window_top one_pos h2
        rw [norm_zero, mul_zero] at this
        exact absurd this (Real.exp_pos _).not_gt }

end IGBlueprint.R11w.Rdm

end
