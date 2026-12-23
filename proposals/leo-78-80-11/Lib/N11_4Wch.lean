import IGBlueprint.Lib.S2_WallChange
import IGBlueprint.Lib.N11_4WchNull
import IGBlueprint.Lib.N11_4WchSlit
import IGBlueprint.Lib.N11_4WchOff

/-!
# Node 11.4: `wallChange`

After the same departure, a set of records which the chord with the walls of the protected chord does not charge is not charged by the redrawn
chord. The two chords agree near their start (`N11_4WchSlit.near_exists`), and the arc of a record is the path up to the first visit of a closed
set, inside the region of the redrawn chord, so `N11_4WchNull.Near.null` applies. The records need not be measurable: `fibre_rec` gives a measurable
null set of paths which contains the arcs. The comparison of 11.1 enters through the gate lemma of 14.1 (`cutLU`), so the hypothesis `N11_1W`
of the statement is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Wall

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.R11w.Redrawn IGBlueprint.Root11_4Redraw IGBlueprint.Lib.StrongMarkov

/-- Zooming out and back. -/
theorem dil_back (e : End) (h : ℝ) (p : Sph) :
    dilation (Real.exp (-(e.sign * -h))) (dilation (Real.exp (-(e.sign * h))) p) = p := by
  rw [dil_dil, ← Real.exp_add, show -(e.sign * -h) + -(e.sign * h) = 0 by ring, Real.exp_zero, dil_one]

/-- **A null set of arcs.** `a` is the redrawn chord and `b` the other one. The arcs `A` are simple beginnings of paths up to the first visit
of the closed set `V`, inside the region of `a`. -/
theorem arcs_null {k : ℝ} (hk : ordinary k) {a b : ChordData} {φ : SphereMap} {ℓ : ℝ} (n : N11_4Wch.Near a b φ ℓ)
    (hin : ∀ᵐ c ∂a.law k, c.trace ⊆ insert a.launch (insert a.goal a.region)) {V : Set Sph} (hV : IsClosed V) (hgV : a.goal ∉ V)
    {A : Set Curve} (hA : ∀ m ∈ A, m.Simple ∧ m.finish ∈ V ∧ m.trace ∩ V ⊆ {m.finish} ∧ m.openTrace ⊆ a.region ∧ m.start = a.launch)
    (h0 : b.law k {μ | ∃ m ∈ A, m.Prefix μ} = 0) : a.law k {μ | ∃ m ∈ A, m.Prefix μ} = 0 := by
  have : IsProbabilityMeasure (b.law k) := N11_3Fin.law_prob hk n.good'
  have mR : Measurable fun c : Curve => c.through V := N37_3.measurable_through hV
  set E : Set Curve := toMeasurable (b.law k) {μ | ∃ m ∈ A, m.Prefix μ} with hE
  have mE : MeasurableSet E := measurableSet_toMeasurable _ _
  have E0 : b.law k E = 0 := (measure_toMeasurable _).trans h0
  obtain ⟨Rec, mRec, h1, h2⟩ := fibre_rec (b.law k) mR mE.compl
  have thr : ∀ m ∈ A, ∀ μ : Curve, m.Prefix μ → μ.through V = m := fun m hm μ hp =>
    have h := hA m hm; through_eq_of_first hp h.1 hV h.2.1 h.2.2.1
  have hG : ∀ m ∈ A, m ∈ Recᶜ := fun m hm hr => by
    obtain ⟨x, hx, e⟩ := h1 m hr
    exact hx (subset_toMeasurable _ _ ⟨m, hm, by rw [← e]; exact N11_3Fin.through_pre x V⟩)
  have hb : b.law k {c | c.through V ∈ Recᶜ} = 0 := by
    refine measure_mono_null (t := E ∪ (Eᶜ ∩ (fun c : Curve => c.through V) ⁻¹' Recᶜ)) (fun c hc => ?_) (measure_union_null E0 h2)
    by_cases h : c ∈ E
    · exact .inl h
    · exact .inr ⟨h, hc⟩
  have hnull := n.null hk hV mRec.compl hb
  refine le_antisymm ((measure_mono_ae ?_).trans hnull.le) zero_le
  filter_upwards [hin] with μ hμ
  rintro ⟨m, hm, hp⟩
  have hmA := hA m hm
  have e := thr m hm μ hp
  show μ.through V ∈ Recᶜ ∧ (μ.through V).finish ∈ V ∧ (μ.through V).trace ⊆ insert a.launch a.region
  rw [e]
  refine ⟨hG m hm, hmA.2.1, ?_⟩
  have sub : m.trace ⊆ μ.trace := by rw [← e]; exact N14_1FinTrcFwd.thr_sub μ V
  rintro q hq
  rcases hμ (sub hq) with h | h | h
  · exact .inl h
  · -- the goal is not in `V`, so it is no point of the arc
    obtain ⟨t, ht, rfl⟩ := hq
    rcases ht.1.eq_or_lt with h3 | h3
    · left; rw [← h3]; exact hmA.2.2.2.2
    · rcases ht.2.eq_or_lt with h4 | h4
      · refine absurd ?_ hgV
        rw [← h, h4]; exact hmA.2.1
      · exact .inr (hmA.2.2.2.1 ⟨t, ⟨h3, h4⟩, rfl⟩)
  · exact .inr h

/-- **The change of walls.** -/
theorem wallChange : WallChangeStmt := by
  intro _ k hk p hp hw
  obtain ⟨good, hleg, -⟩ := depart_ok hp hk
  refine Eventually.of_forall fun L A _ J₀ J₁ hE _ _ _ _ _ _ => ⟨0, fun D₀ D₁ _ _ => ?_⟩
  intro C _ D _ out _ _ _ _ w hwT c
  have hus : usable (shields w) := hwT.1.1
  obtain ⟨rgood, rleg, rl, rg⟩ := redraw_good hk hp hus
  have hrw : ∀ s, p.redrawWeight k s = avoid k := fun s => ite_eq_left (Or.inl hw)
  set d₀ : ChordData := redrawData k p (shields w) with hd₀
  have ed : d₀ = ⟨.adjacent (avoid k) (avoid k), betweenChart (shields w).1 (shields w).2⟩ := by
    rw [hd₀]; unfold redrawData; rw [hrw, hrw]
  have dw : d₀.w = .adjacent (avoid k) (avoid k) := by rw [ed]
  have df : d₀.f = betweenChart (shields w).1 (shields w).2 := by rw [ed]
  have hin : ∀ᵐ c ∂d₀.law k, N11_4Pok.Inner c := by rw [ed]; exact N11_4Pok.between_inner hk hus
  have hi : InjOn d₀.f (closure half) := by rw [df]; exact (N13_1Fin.btw_of_usable hus).emb.inj
  have hcum : ∀ s r, 0 ≤ r → avoid k ≤ d₀.w.cum s r := fun s r _ => by
    rw [dw]
    cases s
    · exact N11_4Wch.one_cum (x := 0) rfl (N11_4Wch.avoid_nonpos hk)
    · exact N11_4Wch.one_cum (x := 0) rfl (N11_4Wch.avoid_nonpos hk)
  filter_upwards [N11_4Pok.departure hk rgood rleg rl rg hin hE.ok₀ D₀, N11_4Wch.front_stage hk rgood rleg rl rg hcum hE.ok₀ D₀] with u h1 h2 _ Z _ hb
  obtain ⟨-, hP, hlau, hreg⟩ := h1
  obtain ⟨ga, la, hst, hyc, hyu, htr⟩ := h2
  set a : ChordData := sd k J₀ d₀ D₀ u with ha
  set y : Curve := gateBack k (dz J₀ d₀ D₀) (box₀ J₀).box.w u with hy
  set P : Curve := zoomEnd J₀.e (-(h₀ J₀ D₀)) u with hPd
  have hz := cont_zoom J₀.e (-(h₀ J₀ D₀))
  have dc : ContinuousOn d₀.f (closure half) := rgood.2.1.2
  have ddc : ContinuousOn (dz J₀ d₀ D₀).f (closure half) := (cont_zoom J₀.e (h₀ J₀ D₀)).comp_continuousOn dc
  have ef : ∀ q, a.f q = d₀.f (segChart y q) := fun q => dil_back J₀.e (h₀ J₀ D₀) _
  have ey : y.map d₀.f = P := by
    rw [hPd, zoom_apply, ← hyu, N17_2Chart.map_map (K := closure half) (L := univ) isClosed_closure.isCompact isCompact_univ hyc ddc
      (mapsTo_univ _ _) hz.continuousOn]
    congr 1
    funext q; exact (dil_back J₀.e (h₀ J₀ D₀) _).symm
  have hPin : P.trace ⊆ insert (pt 0) d₀.region := by
    rw [hPd, zoom_apply, N62_6Fin.trace_map' hz.continuousOn]
    rintro _ ⟨q, hq, rfl⟩
    rcases htr hq with h | h | ⟨r, hr, h⟩
    · left; rw [h]
      show dilation _ (dilation _ d₀.launch) = _
      rw [dil_back, rl]
    · exfalso
      have h3 : dilation (Real.exp (-(J₀.e.sign * -(h₀ J₀ D₀)))) q = pole := by
        rw [h]
        show dilation _ (dilation _ d₀.goal) = _
        rw [dil_back, rg]
      have h4 : pole ∈ P.trace := by rw [hPd, zoom_apply, N62_6Fin.trace_map' hz.continuousOn]; exact ⟨q, hq, h3⟩
      rw [N13_1Fin.Stub.trace_eq hP] at h4
      rcases h4 with h4 | h4
      · exact OnePoint.coe_ne_infty _ h4.symm
      · exact N15_1.pole_notMem_half (hP.sub h4)
    · right
      rw [← h]
      show dilation _ (dilation _ (d₀.f r)) ∈ _
      rw [dil_back]; exact ⟨r, hr, rfl⟩
  obtain ⟨φ, ℓ, n⟩ := N11_4Wch.near_exists (d₀ := d₀) (y := y) (w := p.protectedWord k) ga la rfl ef rgood hi rg hst hyc ey hP hPin hreg hleg good
  -- the redrawn chord does not touch its walls
  have acum : ∀ s r, 0 ≤ r → avoid k ≤ a.w.cum s r := fun s r _ => by
    obtain ⟨c₁, t₁, -, -, -, e1, -⟩ := hst
    show avoid k ≤ (segWord d₀.w y).cum s r
    rw [e1, dw]; exact N11_4Wch.rest_cum hk c₁ t₁ s r
  have hains := N11_4Wch.law_inside hk ga la acum
  -- the closed set of the first visit
  set B : EndBox := (J₁.box .redraw).F.box with hB
  have hBv : B.valid := (hE.ok₁.models.midBox J₁.i).valid.1
  set x : MidChord := xm k J₀ d₀ (flanks w) D₀ D₁ u with hx
  set ζ : SphereMap := dilation (Real.exp (-(J₁.e.sign * x.height₁ J₁ .redraw))) with hζ
  have hζc : Continuous ζ := cont_zoom J₁.e _
  set V : Set Sph := ζ ⁻¹' B.v with hVd
  have hV : IsClosed V := (N11_3Fin.v_closed hBv).preimage hζc
  have agoal : a.goal = pole := by
    show a.f pole = pole
    have h3 : segChart y pole = pole := by
      obtain ⟨c₁, t₁, hc₁, -, ht₁, -, e2⟩ := hst
      obtain ⟨U, -, hch⟩ := segChart_chord hc₁ ht₁
      rw [e2]; exact hch.2.2
    rw [ef, h3]; exact rg
  have hgV : a.goal ∉ V := by
    rw [agoal]; intro h
    exact N15_1.pole_notMem_half ((N12_2Fin.v_half hBv).1 h)
  set 𝒜 : Set Curve := {m | x.Arc J₀ J₁ .redraw m ∧ (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m ∈ Z} with hA
  have e𝒜 : redrawArcs k p J₀ J₁ w D₀ D₁ Z u = {μ | ∃ m ∈ 𝒜, m.Prefix μ} := by
    ext μ
    exact ⟨fun ⟨m, m1, m2, m3⟩ => ⟨m, ⟨m1, m3⟩, m2⟩, fun ⟨m, ⟨m1, m3⟩, m2⟩ => ⟨m, m1, m2, m3⟩⟩
  rw [e𝒜] at hb ⊢
  refine arcs_null hk n hains hV hgV (fun m hm => ?_) hb
  obtain ⟨hm, -⟩ := hm
  have f1 : (zoomEnd J₁.e (x.height₁ J₁ .redraw) m).finish = ζ m.finish := by
    rw [zoom_apply, N62_6Fin.finish_map' hζc.continuousOn]
  have f2 : (zoomEnd J₁.e (x.height₁ J₁ .redraw) m).trace = ζ '' m.trace := by
    rw [zoom_apply, N62_6Fin.trace_map' hζc.continuousOn]
  refine ⟨hm.simple, ?_, ?_, hm.inside, hm.start⟩
  · show ζ m.finish ∈ B.v
    rw [← f1]; exact hm.finish
  · rintro q ⟨hq, hqV⟩
    have h3 := hm.first ⟨f2 ▸ mem_image_of_mem ζ hq, hqV⟩
    rw [f1] at h3
    exact inj_zoom J₁.e _ h3

end IGBlueprint.R11w.Wall

end
