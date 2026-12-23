import IGBlueprint.Lib.N14_1PocketAssemble
import IGBlueprint.Lib.N14_1PocketJoint
import IGBlueprint.Lib.N14_1CoupledPockets
import IGBlueprint.Lib.N14_1InitialPair
import IGBlueprint.Lib.N7_4OpenTwoAngle
import IGBlueprint.Lib.N5_3CellMatchData

/-!
# Node 14.1, existence at four: the opening of the two lines

IG.tex 6775-6792. The launch agreement of a global flow line with the flow line of the pocket
comes from the opening agreement of node 7.4, compared with the raywise word of the same initial
heights. Node 5.3 then removes the choice of the pocket chart.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

theorem matchesOn_symm' {N : Nest} {k : ℝ} {A B : Launch} (h : A.matchesOn N k B) :
    B.matchesOn N k A := by
  intro x hx
  obtain ⟨h1, ⟨a, ha, hb⟩, h3⟩ := h x hx
  exact ⟨h1.symm, ⟨a, hb, ha⟩, fun hn => (h3 fun hm => hn (h1.1 hm)).symm⟩

/-- Two words read at one pocket from holders with equal cumulatives have equal cumulatives. -/
theorem cum_eq_of_readsWord {p : Pocket} {w w' u v : Word} {b : ℝ} (hu : p.readsWord w u b)
    (hv : p.readsWord w' v b) (h : ∀ r, 0 ≤ r → w.cum p.side r = w'.cum p.side r) :
    ∀ s r, 0 ≤ r → u.cum s r = v.cum s r := by
  have hs : ∀ r, 0 < r → u.cum p.side r = v.cum p.side r := by
    intro r hr
    have hx : p.side.sign * r ∈ p.side.ray := by
      show 0 < p.side.sign * (p.side.sign * r)
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]
      exact hr
    have habs : |p.side.sign * r| = r := by
      rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr]
    have h1 := hu.2.2 _ hx
    have h2 := hv.2.2 _ hx
    rw [habs] at h1 h2
    rw [h1, h2]
    exact h _ (abs_nonneg _)
  intro s r hr
  by_cases hsd : s = p.side
  · subst hsd
    rcases hr.lt_or_eq with h0 | h0
    · exact hs r h0
    · rw [← h0]
      exact cum_zero_of_pos hs
  · have : s = p.side.opp := by
      revert hsd
      cases s <;> cases p.side <;> simp [Side.opp]
    rw [this, hu.2.1 r hr, hv.2.1 r hr]

/-- A recharted word keeps the cumulative at the tip. -/
theorem pocket_cum_zero {w : Word} (hw : w.ordered) {c : Curve} (hc : N4_5I.Good c) {s : Side}
    (hav : Disjoint c.realTrace s.ray) {p : Pocket} (hp : p.ofChord c) (hps : p.side = s) :
    (pocketWord w p.chart s).cum s 0 = w.cum s 0 := by
  have hbase : p.base = s.physicalRay := base_eq hc hav hp hps
  have hbank : bank p.chart s = s.physicalRay := by rw [← hps] at hbase ⊢; exact hbase
  have hfl := first_last hc.1 hc.2.1 hc.2.2.1 hp (hps ▸ hav)
  have hSC : StripChart p.chart (onSphere p.dom) (pt 0) pole := by
    have := hp.2.2.2.2.1
    rwa [hfl.1, hfl.2, hc.2.1, hc.2.2.1] at this
  have e : (pocketWord w p.chart s).atSide s = w.rechart p.chart s := by cases s <;> rfl
  rw [cum_list', cum_list', e]
  unfold Word.rechart
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => if_congr ?_ rfl rfl
  change |if m.1 = 0 then (0 : ℝ) else preMark p.chart s (realPt m.1)| ≤ 0 ↔ |m.1| ≤ 0
  by_cases h0 : m.1 = 0
  · rw [if_pos h0, h0]
  rw [if_neg h0, abs_nonpos_iff, abs_nonpos_iff]
  refine iff_of_false ?_ h0
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
  cases s with
  | left =>
    have h1 : (w.left[i]'hi).1 ≤ 0 := hw.2.1 ⟨i, hi⟩
    exact (preMark_spec hSC hbank (lt_of_le_of_ne h1 h0)).1.ne
  | right =>
    have h1 : 0 ≤ (w.right[i]'hi).1 := hw.2.2.2 ⟨i, hi⟩
    exact (preMarkR_spec hSC hbank (lt_of_le_of_ne h1 (Ne.symm h0))).1.ne'

theorem two_lp_four : 2 * IGBlueprint.lp 4 = 2 * lam 4 := by
  rw [N7_4.two_lp_eq_half_k_lam (by norm_num : (0 : ℝ) < 4)]
  ring

/-- **The opening at four**, for one pocket chart of each chord: the pocket flow line starts as
the chart image of the global flow line of the other word. -/
theorem ae_launch_incident (sd : Side) {w wA wB : Word} (hw : w.legal) (hwA : wA.legal)
    (hwB : wB.legal)
    (hmatch : ∀ v : Word, v = Word.adjacent (w.cum .left 0) (w.cum .right 0) →
      ∀ N : Nest, (N37_3.idLaunch (w.more 0 2)).matchesOn N 4 (N37_3.idLaunch (v.more 0 2)) →
      (N37_3.idLaunch (w.more 2 0)).matchesOn N 4 (N37_3.idLaunch (v.more 2 0)) →
      (N37_3.idLaunch (if sd = .right then v.more 0 2 else v.more 2 0)).matchesOn N 4
          (N37_3.idLaunch wA) ∧
        (N37_3.idLaunch (if sd = .right then v.more 2 0 else v.more 0 2)).matchesOn N 4
          (N37_3.idLaunch wB))
    (hlawAB : (wA.field 4).map (fun h => shift h (-sd.sign * (2 * lam 4))) = wB.field 4)
    (hcumB : ∀ r, 0 ≤ r → wB.cum sd r = w.cum sd r)
    {μ : Measure Curve} {K : Curve → Measure HField}
    (hpush : ∀ Q : HField → Prop, (∀ᵐ h ∂wA.field 4, Q h) → ∀ᵐ c ∂μ, ∀ᵐ H ∂K c, Q H)
    (hfib : ∀ᵐ c ∂μ, ∀ᵐ H ∂K c, graphPath 4 wA H = c)
    (hcurve : ∀ᵐ c ∂μ, N4_5I.Good c ∧ Disjoint c.realTrace sd.ray)
    (hfield : ∀ᵐ c ∂μ, ∀ p : Pocket, p.ofChord c → p.side = sd →
      (pocketWord wB p.chart sd).legal ∧
        HasLawOn (K c) (fun H => p.inPocket 4 (shift H (-sd.sign * (2 * lam 4))))
          ((pocketWord wB p.chart sd).field 4)) :
    ∀ᵐ c ∂μ, ∀ p : Pocket, p.ofChord c → p.side = sd → p = IGBlueprint.incident c sd.sign →
      ∀ᵐ H ∂K c, ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1,
        ((graphPath 4 (pocketWord wB p.chart sd)
          (p.inPocket 4 (shift H (-sd.sign * (2 * lam 4))))).part 0 t₀).map p.chart =
          (graphPath 4 wB (shift H (-sd.sign * (2 * lam 4)))).part 0 s₀ := by
  have hk : ordinary (4 : ℝ) := ⟨by norm_num, le_rfl⟩
  let v := Word.adjacent (w.cum .left 0) (w.cum .right 0)
  obtain ⟨ρ, hρ, hN, -, -, -, -, hm02, hm20⟩ := exists_initial_pair_matching_launch hw 4
  obtain ⟨hv, hr02, hr20⟩ := initial_word_raywise hw
  have hm := hmatch v rfl (N6_3Nest.semiNest ρ) hm02 hm20
  have hwL := legal_more' hv le_rfl zero_le_two
  have hwR := legal_more' hv zero_le_two le_rfl
  have hdiff : DiffBy 4 (2 * IGBlueprint.lp 4) (v.more 0 2) (v.more 2 0) := by
    rw [two_lp_four]; exact diffBy_more 4 v
  have hshift : (wA.field 4).map (fun h => shift h (-sd.sign * (2 * IGBlueprint.lp 4))) = wB.field 4 := by
    rw [two_lp_four]; exact hlawAB
  have hwAr : wA.ready := N5_2.ready_of_legal hwA
  have hwBr : wB.ready := N5_2.ready_of_legal hwB
  obtain ⟨G1, G2, G0, Good, -, -, -, hG0, hG1, hG2, hGood, hopen⟩ :=
    N7_4.opening_two_angle_trace_sub hk hρ sd hwL hwR hr02 hr20 hdiff hwAr hwBr hm.1 hm.2 hshift
  set T : HField → HField := fun H => shift H (-sd.sign * (2 * lam 4)) with hTdef
  have hT : Measurable T := measurable_shift_c _
  have hTlp : ∀ H : HField, shift H (-sd.sign * (2 * IGBlueprint.lp 4)) = T H := by
    intro H
    rw [two_lp_four]
  have hAchord : ∀ᵐ h ∂wA.field 4, (graphPath 4 wA h).through
      (N6_3Nest.semiNest ρ).inner.edge.trace
        = G1 ((N37_3.idLaunch wA).localField (N6_3Nest.semiNest ρ) 4 h) := by
    filter_upwards [ae_field_of_paired hk.1 hwA.1 hG1] with h hh
    exact hh.symm
  have hBpaired : ∀ᵐ f ∂wB.field 4, (graphPath 4 wB f).through
      (N6_3Nest.semiNest ρ).inner.edge.trace
        = G2 ((N37_3.idLaunch wB).localField (N6_3Nest.semiNest ρ) 4 f) ∧
      N4_5I.Good (graphPath 4 wB f) := by
    filter_upwards [ae_field_of_paired hk.1 hwB.1 hG2,
      ae_field_of_chordal hk.1 hwB.1 (N4_5I.C3a 4 _ hk hwBr hwB)] with f h1 h2
    exact ⟨h1.symm, h2⟩
  have hlawT : (wA.field 4).map T = wB.field 4 := by
    rw [hTdef]; exact hlawAB
  have hB : ∀ᵐ h ∂wA.field 4, (graphPath 4 wB (T h)).through
      (N6_3Nest.semiNest ρ).inner.edge.trace
        = G2 ((N37_3.idLaunch wB).localField (N6_3Nest.semiNest ρ) 4 (T h)) ∧
      N4_5I.Good (graphPath 4 wB (T h)) :=
    ae_of_ae_map hT.aemeasurable (hlawT.symm ▸ hBpaired)
  have hA := hpush _ ((hGood.and hAchord).and hB)
  filter_upwards [hA, hfib, hcurve, hfield] with c hcA hcfib hc hcf p hp hs hpq
  subst hpq
  set q := IGBlueprint.incident c sd.sign with hq
  obtain ⟨hu, hlaw⟩ := hcf q hp hs
  set u := pocketWord wB q.chart sd with hudef
  have hur : u.ready := N5_2.ready_of_legal hu
  have hcsd : u.cum sd 0 = (if sd = .right then v.more 2 0 else v.more 0 2).cum sd 0 := by
    rw [hudef, pocket_cum_zero hwB.1 hc.1 hc.2 hp hs, hcumB 0 le_rfl]
    have hv0 : v.cum sd 0 = w.cum sd 0 := by
      rw [cum_list' v]
      cases sd <;> simp [v, Word.adjacent, Word.atSide, Side.select]
    cases sd
    · rw [if_neg (by simp), cum_more' v 0 2 .left le_rfl, ← hv0]
      simp [Side.select]
    · rw [if_pos rfl, cum_more' v 2 0 .right le_rfl, ← hv0]
      simp [Side.select]
  have hcopp : u.cum sd.opp 0 = avoid 4 := by
    have h0 : avoid (4 : ℝ) = 0 := by unfold avoid; norm_num
    rw [h0, hudef, cum_list']
    cases sd <;> simp [pocketWord, Word.atSide, Side.opp, Side.select]
  have hG0' : ∀ᵐ f ∂u.field 4, ∀ (η : ℚ) (hη : 0 < η),
      let N' := N6_3Nest.semiNest (η : ℝ)
      let qγ := IGBlueprint.incident (N7_4.radialExtend (c.through
        (N6_3Nest.semiNest ρ).inner.edge.trace)) sd.sign
      let Ψ : SphereMap := InverseOn q.chart (closure half) ∘ qγ.chart
      let L : Launch := ⟨u, Ψ, fun z => qγ.arg z - q.arg (localCoord Ψ z)⟩
      L.valid N' → (N37_3.idLaunch (Word.adjacent
          (if sd = .left then (if sd = .right then v.more 2 0 else v.more 0 2).cum .left 0
            else avoid 4)
          (if sd = .right then (if sd = .right then v.more 2 0 else v.more 0 2).cum .right 0
            else avoid 4))).matchesOn N' 4 L →
        G0 η hη (L.localField N' 4 f) = L.segment N' (graphPath 4 u f) := by
    refine ae_all_iff.2 fun η => ?_
    by_cases hη : 0 < η
    swap
    · exact Filter.Eventually.of_forall fun _ h => absurd h hη
    let N' := N6_3Nest.semiNest (η : ℝ)
    let qγ := IGBlueprint.incident (N7_4.radialExtend (c.through
      (N6_3Nest.semiNest ρ).inner.edge.trace)) sd.sign
    let Ψ : SphereMap := InverseOn q.chart (closure half) ∘ qγ.chart
    let L : Launch := ⟨u, Ψ, fun z => qγ.arg z - q.arg (localCoord Ψ z)⟩
    by_cases hL : L.valid N' ∧ (N37_3.idLaunch (Word.adjacent
        (if sd = .left then (if sd = .right then v.more 2 0 else v.more 0 2).cum .left 0
          else avoid 4)
        (if sd = .right then (if sd = .right then v.more 2 0 else v.more 0 2).cum .right 0
          else avoid 4))).matchesOn N' 4 L
    · filter_upwards [ae_field_of_paired hk.1 hu.1 ((hG0 η hη).2 _ hL.1 hL.2)] with f hf
      exact fun _ _ _ => hf
    · exact Filter.Eventually.of_forall fun _ _ h1 h2 => absurd ⟨h1, h2⟩ hL
  have hM : ∀ᵐ f ∂u.field 4, N4_5I.Good (graphPath 4 u f) :=
    ae_field_of_chordal hk.1 hu.1 (N4_5I.C3a 4 _ hk hur hu)
  filter_upwards [hcA, hcfib, ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hG0'),
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hM)] with H hH hfibH hG hMH
  obtain ⟨⟨hgood, hthrA⟩, hthrB, hCB⟩ := hH
  rw [hfibH] at hthrA
  have hres := hopen H c (graphPath 4 wB (T H)) (graphPath 4 u (q.inPocket 4 (T H))) u
    hgood hc.1.1 (halfChord_of_good hc.1) hc.2 hthrA hCB.1
    (halfChord_of_good hCB).1 (by rw [hTlp]; exact hthrB) hMH.1
    (halfChord_of_good hMH).1 (halfChord_of_good hMH).2.2
    (by rw [(halfChord_of_good hMH).2.1]; exact (OnePoint.coe_ne_infty 0).symm) hur hcsd hcopp
    (fun η hη => by
      intro N' qU qγ Ψ L hL hm'
      rw [hTlp]
      exact hG η hη hL hm')
  exact hres

/-- **The launch agreement at four**, in every chart of the pocket. -/
theorem ae_map_of_opening (sd : Side) {w wA wB : Word} (hw : w.legal) (hwA : wA.legal)
    (hwB : wB.legal)
    (hmatch : ∀ v : Word, v = Word.adjacent (w.cum .left 0) (w.cum .right 0) →
      ∀ N : Nest, (N37_3.idLaunch (w.more 0 2)).matchesOn N 4 (N37_3.idLaunch (v.more 0 2)) →
      (N37_3.idLaunch (w.more 2 0)).matchesOn N 4 (N37_3.idLaunch (v.more 2 0)) →
      (N37_3.idLaunch (if sd = .right then v.more 0 2 else v.more 2 0)).matchesOn N 4
          (N37_3.idLaunch wA) ∧
        (N37_3.idLaunch (if sd = .right then v.more 2 0 else v.more 0 2)).matchesOn N 4
          (N37_3.idLaunch wB))
    (hlawAB : (wA.field 4).map (fun h => shift h (-sd.sign * (2 * lam 4))) = wB.field 4)
    (hcumB : ∀ r, 0 ≤ r → wB.cum sd r = w.cum sd r)
    (hdiff : DiffBy 4 (sd.sign * (2 * lam 4)) wA wB)
    {μ : Measure Curve} {K : Curve → Measure HField}
    (hpush : ∀ Q : HField → Prop, (∀ᵐ h ∂wA.field 4, Q h) → ∀ᵐ c ∂μ, ∀ᵐ H ∂K c, Q H)
    (hfib : ∀ᵐ c ∂μ, ∀ᵐ H ∂K c, graphPath 4 wA H = c)
    (hcurve : ∀ᵐ c ∂μ, N4_5I.Good c ∧ Disjoint c.realTrace sd.ray)
    (hPF : ∀ᵐ c ∂μ, PocketFields 4 wA c (K c))
    (hprob : ∀ᵐ c ∂μ, IsProbabilityMeasure (K c))
    (hfield : ∀ᵐ c ∂μ, ∀ p : Pocket, p.ofChord c → p.side = sd →
      (pocketWord wB p.chart sd).legal ∧
        HasLawOn (K c) (fun H => p.inPocket 4 (shift H (-sd.sign * (2 * lam 4))))
          ((pocketWord wB p.chart sd).field 4) ∧
        p.readsWord wB (pocketWord wB p.chart sd) 0) :
    ∀ᵐ c ∂μ, ∀ p : Pocket, p.ofChord c → p.side = sd → ∀ᵐ H ∂K c,
      graphPath 4 wB (shift H (-sd.sign * (2 * lam 4))) =
        (graphPath 4 (pocketWord wB p.chart sd)
          (p.inPocket 4 (shift H (-sd.sign * (2 * lam 4))))).map p.chart := by
  have hk : ordinary (4 : ℝ) := ⟨by norm_num, le_rfl⟩
  have hfield' : ∀ᵐ c ∂μ, ∀ p : Pocket, p.ofChord c → p.side = sd →
      (pocketWord wB p.chart sd).legal ∧
        HasLawOn (K c) (fun H => p.inPocket 4 (shift H (-sd.sign * (2 * lam 4))))
          ((pocketWord wB p.chart sd).field 4) := by
    filter_upwards [hfield] with c hc p hp hs
    exact ⟨(hc p hp hs).1, (hc p hp hs).2.1⟩
  have hinc := ae_launch_incident sd hw hwA hwB hmatch hlawAB hcumB hpush hfib hcurve hfield'
  have hmain : ∀ᵐ c ∂μ, ∀ p : Pocket, p.ofChord c → p.side = sd →
      p = IGBlueprint.incident c sd.sign → ∀ᵐ H ∂K c,
      graphPath 4 wB (shift H (-sd.sign * (2 * lam 4))) =
        (graphPath 4 (pocketWord wB p.chart sd)
          (p.inPocket 4 (shift H (-sd.sign * (2 * lam 4))))).map p.chart := by
    refine ae_map_of_launch hk hwB sd (fun c p => p = IGBlueprint.incident c sd.sign)
      (μ := μ) (K := K) (T := fun H => shift H (-sd.sign * (2 * lam 4))) ?_ hcurve hfield' hinc
    intro Q hQ
    refine hpush _ ?_
    refine ae_of_ae_map (measurable_shift_c _).aemeasurable ?_
    rw [hlawAB]
    exact hQ
  filter_upwards [hmain, hcurve, hfield, hPF, hprob] with c hc hcv hcf hPFc hpr p hp hs
  have hsign : realPt sd.sign ∉ c.trace := by
    intro h
    refine Set.disjoint_left.1 hcv.2 (show sd.sign ∈ c.realTrace from h) ?_
    show 0 < sd.sign * sd.sign
    rw [N4_5G.sign_sq]
    exact one_pos
  have hh := halfChord_of_good hcv.1
  have hin := N9_8.incident_spec (N6_6Pocket.exists_ispec hcv.1.1 hcv.1.2.1 hcv.1.2.2.1 hh.2.2
    hsign)
  set q := IGBlueprint.incident c sd.sign with hqdef
  have hqs : q.side = sd := by
    have h1 := N6_6.ispec_sign hin
    revert h1
    cases q.side <;> cases sd <;> simp [Side.sign] <;> norm_num
  have hq := hc q hin.1 hqs hqdef
  have hdom : p.dom = q.dom := pocket_dom_unique hcv.1 hcv.2 hp hin.1 hs hqs
  letI := hpr
  have hsep : p.side.sign * lam 4 - sd.sign * (2 * lam 4) = -p.side.sign * lam 4 * (1 + 0) := by
    rw [hs]; ring
  have hchart := N5_3.actual_pocket_graph_chart hk.1 hwA hwB hdiff ⟨hcv.1.1, hh⟩ hp hin.1 hdom
    (by rw [hs, hqs]) (b := 0) (by norm_num) hsep hPFc
  have hsame : ∀ r : Pocket, r.ofChord c → r.side = sd →
      graphPath 4 (N5_3.secondPocketWord 4 (sd.sign * (2 * lam 4)) 0 wA r) =
        graphPath 4 (pocketWord wB r.chart sd) := by
    intro r hr hrs
    obtain ⟨hl1, hread1⟩ := N5_3.secondPocketWord_reads hk.1 hwA.1 hwB hdiff hr
      (b := 0) (by norm_num)
    obtain ⟨hl2, -, hread2⟩ := hcf r hr hrs
    exact (same_word_data hk.1 hl1.1 hl2.1
      (cum_eq_of_readsWord hread1 hread2 fun _ _ => rfl)).2
  have e : ∀ H : HField, shift H (-(sd.sign * (2 * lam 4))) = shift H (-sd.sign * (2 * lam 4)) := by
    intro H; rw [neg_mul]
  filter_upwards [hq, hchart] with H h1 h2
  unfold N5_3.secondPocketPath at h2
  rw [hsame p hp hs, hsame q hin.1 hqs, e] at h2
  rw [h1, h2]

/-- **Existence at four.** For every legal word there is a two line law with the two chordal
marginals. -/
theorem exists_bichord_at_four {w : Word} (hw : w.legal) :
    ∃ ν, Bichord 4 w ν ∧ ν.map Prod.fst = chordal 4 (w.more 0 2) ∧
      ν.map Prod.snd = chordal 4 (w.more 2 0) := by
  have hk : ordinary (4 : ℝ) := ⟨by norm_num, le_rfl⟩
  obtain ⟨K, hK, hf⟩ := given_right_graph_field hk hw
  obtain ⟨K', hK', hf'⟩ := given_left_graph_field hk hw
  have hwL := legal_more' hw le_rfl zero_le_two
  have hwR := legal_more' hw zero_le_two le_rfl
  have hmapT : ((w.more 0 2).field 4).map (fun g => shift g (-(2*lam 4))) =
      (w.more 2 0).field 4 := by
    rw [field_more]
  have h1 := pair_given_right_of_pocket_graph hk hw hK' hf' (by
    have hmapF : ((w.more 0 2).field 4).map (pathL 4 w) = chordal 4 (w.more 0 2) := by
      rw [← (pair_marginals hk.1 hw.1).1, pairLaw, Measure.map_map measurable_fst
        ((measurable_pathL hk.1 hw.1).prodMk (measurable_pathR hk.1 hw.1))]
      rfl
    have hs : -Side.right.sign * (2 * lam 4) = -(2 * lam 4) := by simp [Side.sign]
    have hfib : ∀ᵐ c ∂chordal 4 (w.more 0 2), ∀ᵐ H ∂K' c, graphPath 4 (w.more 0 2) H = c := by
      rw [← hmapF]
      exact ae_kernel_fiber hK' (U := graphPath 4 (w.more 0 2))
        (N15_6.fieldGraph_graphPath hk.1 hwL.1).1 (Filter.Eventually.of_forall fun _ => rfl)
    have hprob : ∀ᵐ c ∂chordal 4 (w.more 0 2), IsProbabilityMeasure (K' c) := by
      have h := hK'.2.2.2.1
      rwa [hmapF] at h
    have hmain := ae_map_of_opening .right (w := w) (wA := w.more 0 2) (wB := w.more 2 0)
      (μ := chordal 4 (w.more 0 2)) (K := K') hw hwL hwR
      (fun v _ N h1 h2 => by
        rw [if_pos rfl, if_pos rfl]
        exact ⟨matchesOn_symm' h1, matchesOn_symm' h2⟩)
      (by rw [hs]; exact hmapT)
      (fun r hr => by rw [cum_more' w 2 0 .right hr]; simp [Side.select])
      (by
        have : Side.right.sign * (2 * lam 4) = 2 * lam 4 := by simp [Side.sign]
        rw [this]
        exact diffBy_more 4 w)
      (fun Q hQ => by
        rw [← hmapF]
        refine ae_kernel_of_ae hK' (U := id) measurable_id ?_
        change ∀ᵐ z ∂((w.more 0 2).field 4).map (fun g => g), Q z
        rw [Measure.map_id']
        exact hQ)
      hfib
      (by
        filter_upwards [ae_left_path hk hw] with c hc
        exact ⟨hc.1, hc.2.1⟩)
      hf'
      hprob
      (by
        filter_upwards [ae_left_path hk hw, hf', hprob] with c hc hPF hpr p hp hps
        letI := hpr
        obtain ⟨-, -, hfield⟩ := right_pocket_shifted_fieldLaw hw hc.1 hc.2.1 hPF hp hps
        have hm := (right_pocket_shifted_GFF hPF ⟨hp, Or.inr (Or.inl hwL)⟩ hps).1
        obtain ⟨hl, he, -⟩ := pocketWord_more_right hk.1 hw hc.1 hc.2.1 hp hps
        refine ⟨hl, ?_, (right_pocket_word hwR hc.1 hc.2.1 hp hps).2⟩
        rw [hs, he]
        exact ⟨hm.aemeasurable, hfield⟩)
    filter_upwards [hmain, ae_left_path hk hw] with c hc hg p hp hps
    filter_upwards [hc p hp hps] with H hH
    rw [hs, (pocketWord_more_right hk.1 hw hg.1 hg.2.1 hp hps).2.2] at hH
    exact hH)
  have h2 := pair_given_left_of_pocket_graph hk hw hK hf (by
    have hmapF : ((w.more 0 2).field 4).map (pathR 4 w) = chordal 4 (w.more 2 0) := by
      rw [← (pair_marginals hk.1 hw.1).2, pairLaw, Measure.map_map measurable_snd
        ((measurable_pathL hk.1 hw.1).prodMk (measurable_pathR hk.1 hw.1))]
      rfl
    have hs : -Side.left.sign * (2 * lam 4) = 2 * lam 4 := by simp [Side.sign]
    have hfib : ∀ᵐ c ∂chordal 4 (w.more 2 0), ∀ᵐ H ∂K c, graphPath 4 (w.more 2 0) H = c := by
      rw [← hmapF]
      exact ae_kernel_fiber hK (U := graphPath 4 (w.more 2 0))
        (N15_6.fieldGraph_graphPath hk.1 hwR.1).1 (Filter.Eventually.of_forall fun _ => rfl)
    have hmapB : ((w.more 2 0).field 4).map (fun g => shift g (2*lam 4)) =
        (w.more 0 2).field 4 := by
      have : (fun g : HField => shift g (2*lam 4)) ∘ (fun g => shift g (-(2*lam 4))) = id := by
        funext g
        change shift (shift g (-(2*lam 4))) (2*lam 4) = g
        rw [N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero]
      rw [← hmapT, Measure.map_map (measurable_shift_c _) (measurable_shift_c _), this,
        Measure.map_id]
    have hprob : ∀ᵐ c ∂chordal 4 (w.more 2 0), IsProbabilityMeasure (K c) := by
      have h := hK.2.2.2.1
      rwa [hmapF] at h
    have hmain := ae_map_of_opening .left (w := w) (wA := w.more 2 0) (wB := w.more 0 2)
      (μ := chordal 4 (w.more 2 0)) (K := K) hw hwR hwL
      (fun v _ N h1 h2 => by
        rw [if_neg (by simp), if_neg (by simp)]
        exact ⟨matchesOn_symm' h2, matchesOn_symm' h1⟩)
      (by rw [hs]; exact hmapB)
      (fun r hr => by rw [cum_more' w 0 2 .left hr]; simp [Side.select])
      (by
        have : Side.left.sign * (2 * lam 4) = -(2 * lam 4) := by simp [Side.sign]
        rw [this]
        intro x hx
        have h := diffBy_more 4 w x (by rwa [union_comm])
        linarith)
      (fun Q hQ => by
        rw [← hmapF]
        refine ae_kernel_of_ae hK (U := id) measurable_id ?_
        change ∀ᵐ z ∂((w.more 0 2).field 4).map (fun g => shift g (-(2*lam 4))), Q z
        rw [hmapT]
        exact hQ)
      hfib
      (by
        filter_upwards [ae_right_path hk hw] with c hc
        exact ⟨hc.1, hc.2.1⟩)
      hf
      hprob
      (by
        filter_upwards [ae_right_path hk hw, hf, hprob] with c hc hPF hpr p hp hps
        letI := hpr
        obtain ⟨-, -, hfield⟩ := left_pocket_shifted_fieldLaw hw hc.1 hc.2.1 hPF hp hps
        have hm := (left_pocket_shifted_GFF hPF ⟨hp, Or.inr (Or.inl hwR)⟩ hps).1
        obtain ⟨hl, he, -⟩ := pocketWord_more_left hk.1 hw hc.1 hc.2.1 hp hps
        refine ⟨hl, ?_, (left_pocket_word hwL hc.1 hc.2.1 hp hps).2⟩
        rw [hs, he]
        exact ⟨hm.aemeasurable, hfield⟩)
    filter_upwards [hmain, ae_right_path hk hw] with c hc hg p hp hps
    filter_upwards [hc p hp hps] with H hH
    rw [hs, (pocketWord_more_left hk.1 hw hg.1 hg.2.1 hp hps).2.2] at hH
    exact hH)
  exact ⟨pairLaw 4 w, pairLaw_bichord_of_conditionals hk hw h2 h1, pair_marginals hk.1 hw.1⟩

end IGBlueprint.Lib.N14_1
