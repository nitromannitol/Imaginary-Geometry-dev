import IGBlueprint.Lib.N78_MzqWit
import IGBlueprint.Lib.N78_MzqChd
import IGBlueprint.Lib.N78_MzfTxt
import IGBlueprint.Lib.N78_TrlFinLvl
import IGBlueprint.Lib.N78_MylGod
import IGBlueprint.Lib.N78_MtoGeo
import IGBlueprint.Lib.N78_MpkAsm

/-!
# Node 78.1, `SeenStep`: the assembly

`seenStep_of : ObsStepJ → EdgeStepJ → SeenStep`: the readings `V` and `Tr` from `exists_V` and `exists_T`, a witness from `seen_core`, a flow line of the last chamber from
`chord_rest` and `chord_land`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxt
open IGBlueprint.Lib.N78_Muf (wOf deep_cut)
open IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Mzf
open IGBlueprint.Lib.N78_SlnFin (phys)

attribute [-instance] IGBlueprint.curveTopology

theorem fin_meas' : Measurable fun c : Curve => c.finish := N79_1FedBev.run_meas measurable_id measurable_const

theorem lev_meas (u D : ℝ) : Measurable fun o : OuterObservation => u - (cutLevel u D o : ℝ) :=
  measurable_const.sub ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp (level_meas u D))

/-- The reading of the stub is measurable. -/
theorem stub_meas (F M : Curve) (ρ : ℝ) (j : Bool) (S : Stop) {g : Sph → Sph} (hg : Continuous g) (u D : ℝ) :
    Measurable (stubR F M ρ j S g fun o => u - (cutLevel u D o : ℝ)) := by
  have hl : ∀ A : Curve, Measurable fun y : OuterObservation × Curve => orderedPrefix A (u - (cutLevel u D y.1 : ℝ)) := fun A =>
    (measurable_from_nat (f := fun n : ℕ => orderedPrefix A (u - (n : ℝ)))).comp ((level_meas u D).comp measurable_fst)
  have hm : Measurable fun y : OuterObservation × Curve => y.2.map g := (map_meas hg).comp measurable_snd
  unfold stubR
  split_ifs
  exacts [hl F, hl M, hm, CurveMeas.measurable_join.comp (measurable_const.prodMk hm)]

/-- The moving crossing of a success. -/
theorem cxC_suc {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {x : DirectedPair} {γ : Ray × Ray} (h : Succeeds e δ u D x γ) :
    ∀ o, o = obs e δ x γ → ∀ k, k = cutLevel u D o →
      cxC j (trialMap e δ u D x γ 0) = pr (Classical.epsilon (crossProp (cut o x (u - (k : ℝ))) x)) (!j) := by
  rintro o rfl k rfl
  unfold trialMap
  rw [dite_eq_left h]
  rfl

theorem phys_congr {l l' : Lens} (h : l.dom = l'.dom) : phys l = phys l' := by
  unfold phys Lens.physical; rw [h]

/-- **`SeenStep` from the observation and the edge.** -/
theorem seenStep_of (hObs : N78_Myu.ObsStepJ) (hEdge : N78_Myu.EdgeStepJ) : SeenStep := by
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := hObs p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₂, c₂, o₂⟩ := hEdge p P hp hP u hu δ hm hf ht e D j
  have c₃ : Conull p P e {q | Base e q.1 q.2 → DecorGood p e δ q.1 q.2} := fun S => by
    filter_upwards [goodOn_of_pieces p P hp hP δ ht P rfl e S] with ω a using a
  have hq : flowing p.q := hp.1
  refine ⟨((G₁ ∩ G₂) ∩ N78_Myx.goodSet p u j) ∩ ({z | N78_Myw.Gx z.1} ∩ {q | Base e q.1 q.2 → DecorGood p e δ q.1 q.2}),
    conull_inter (conull_inter (conull_inter c₁ c₂) (N78_Myx.goodSet_conull hp hP hu j e)) (conull_inter (N78_Myw.gx_conull hP e) c₃), ?_⟩
  filter_upwards [o₁, o₂, N78_Myw.gx_ae hP, N78_Myw.full_ae hP j] with x a₁ a₂ hx hF hs Cn hCn S hS
  obtain ⟨O, mO, hO⟩ := a₁ hs Cn hCn
  have ho := N78_Myw.ov hx j
  have hM : pr x (!j) ∈ properCurves := by cases j; exacts [hx.second, hx.first]
  have hMg : j = true → stubGeometry (pr x (!j)) := by rintro rfl; exact hx.st
  obtain ⟨hl, -, i, el, et, ed, hseed⟩ := N78_Myw.seed_lens ho hF hs.1
  obtain ⟨s, t, Sp⟩ := N78_Mxt.span ho i
  obtain ⟨φ, ψ, hc⟩ := N77_5FinFst.Len.exists_clk ho.2.1
  set g : Sph → Sph := fun q => look (Lf (pr x j) i) (N6_3.fold q) with hg
  have cg : Continuous g := (N78_Myw.look_cont' ho (i := i)).comp_continuous N6_3.continuous_fold N6_3.fold_mem
  have eg : EqOn g (look (Lf (pr x j) i)) (closure half) := fun q hq => by rw [hg]; dsimp only; rw [N6_3.fold_of_mem hq]
  obtain ⟨V, mV, hV⟩ := exists_V j (pr x j) (pr x (!j)) (φ s) (S ≠ none) (stub_meas (pr x j) (pr x (!j)) (φ s) j S cg u D) (lev_meas u D)
  obtain ⟨T, mT, hT⟩ := exists_T cg
  have mV' : Measurable fun r : Three × Curve => V (O r.1, r.2) := mV.comp ((mO.comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun r => V (O r.1, r.2), fun z => T (((V (O z.1.1, z.1.2)).1.1, (V (O z.1.1, z.1.2)).2.finish), z.2), mV',
    mT.comp (((mV'.comp measurable_fst).fst.fst.prodMk (fin_meas'.comp (mV'.comp measurable_fst).snd)).prodMk measurable_snd), ?_⟩
  filter_upwards [hO, a₂ hs Cn hCn, (N7_4Fin.ae_chordal hq.1 (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j)).1).1
    (N78_Mxh.ae_sees hq (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j)))] with h b₁ b₂ hsee hboth x' γ hW
  intro w E r hal hfit hTD
  have hO' : obs e δ x' γ = O (threeAt p e j x Cn h) := b₁ hboth.1 x' γ (witness_mono (fun _ h => h.1.1.1) hW)
  have hEd := (b₂ hboth.1 x' γ (witness_mono (fun _ h => h.1.1.2) hW)).2
  obtain ⟨⟨⟨-, hgd⟩, hx', hdec⟩, hsuc, he, hch, hXt, -⟩ := hW
  have hdec := hdec hsuc.1
  obtain ⟨g0, g1, g2, g3, g4, g5, hB⟩ := deep_cut hsuc.2
  have hB := Classical.epsilon_spec hB
  have hw : w = _ := N78_Mwd.wOf_suc hsuc _ rfl _ rfl
  have hC := cxC_suc (j := j) hsuc _ rfl _ rfl
  have hEE : E = edgeOf (Lf (pr x j) i) (obs e δ x' γ) := N78_Myw.edge_congr el _
  have hgd' := hgd (cutLevel u D (obs e δ x' γ))
  have h0 : pt 0 ∈ (obs e δ x' γ).region := by rw [← g0]; exact (N78_Myx.zero_mem g3).1
  have ho' : Ov (pr x j) (pr x' (!j)) := he ▸ N78_Myw.ov hx' j
  have hfirst := N78_Myx.first_exit (δ := δ) hsuc.1 h0 (!j)
  have hL := N78_Mza.lands_of (j := !j) hsuc.1 hdec
  have harr : (pr x' (!j)).run (arrive e x' γ (!j)) ∈ phys (Lf (pr x j) i) := by
    rw [(N78_Mxi.arr hsuc.1 (!j)).2.1, ← phys_congr ed]
    exact N78_Myx.arr_phys δ hsuc.1 he hs.1 ho'
  have hXe : lensPart (pr x j) (Lf (pr x j) i) (pr x' (!j)) = lineAt p j h := (et _).symm.trans hXt
  have hXf : (lineAt p j h).finish = pole := by
    obtain ⟨a', c', Si⟩ := N78_Mxt.span ho' i
    obtain ⟨χ, Hc⟩ := N77_5FinFst.Len.exists_cht (fam ho' hF) (lift ho') Si
    have := (N77_5FinFst.Len.cht_chord (fam ho' hF) (lift ho') Si Hc).2.2.1
    rw [← hXe]; exact this
  have hch' : ∀ m : lensIdx (pr x j), m ≠ i → lensPart (pr x j) (Lf (pr x j) m) (pr x (!j)) = lensPart (pr x j) (Lf (pr x j) m) (pr x' (!j)) := fun m hm =>
    (hch (Lf (pr x j) m) (Lf_inc m).1 (Lf_inc m).2 (fun e' => hm ((fam ho hF).inj (e'.trans ed)))).symm
  obtain ⟨D₁, hD₁, hl₁, ent, -⟩ := hTD
  have hfit' : TipFits (Lf (pr x j) i) w.1.stub S (lineAt p j h) := by
    have := hfit; unfold TipFits at this ⊢; rwa [el] at this
  have hr2 : S ≠ none → r.2 = S.head (lineAt p j h) := fun hne => by
    cases S with
    | none => exact absurd rfl hne
    | some S =>
      obtain ⟨d1, d2⟩ := N78_Myx.head_some hal hEd.1
      show (Stop.head (some S) (lineAt p j h)).through _ = _
      rw [d1]; exact d2
  have hdef : cxT p j (trialMap e δ u D x' γ 0) = (w, (cxC j (trialMap e δ u D x' γ 0)).through {(cxTerm p j w).1},
    (cxC j (trialMap e δ u D x' γ 0)).after ((cxC j (trialMap e δ u D x' γ 0)).through {(cxTerm p j w).1})) := rfl
  rw [hdef, hC, ent]
  clear hdef
  clear_value w
  subst hw
  rw [hEE] at hal ⊢
  dsimp only at hD₁ hl₁ hfit' ⊢
  generalize hJ : cut (obs e δ x' γ) x' (u - (cutLevel u D (obs e δ x' γ) : ℝ)) = J at *
  generalize Classical.epsilon (crossProp J x') = B at *
  have hog : J.outer.good := by rw [g0]; exact hdec.1
  rw [← g0] at hal hfirst hL
  rw [← hfirst] at hL harr
  obtain ⟨k1, k2, k3⟩ := seen_core hF ho hM hMg he hx' hgd' hch' Sp hc (I := J) (B := B) (D₁ := D₁) hog g1 g2 g3 g4 g5 hB hD₁ hl₁
    harr hL hS hXe hsee hXf hal hfit' (g := g) eg (lev := fun o => u - (cutLevel u D o : ℝ)) (hd := r.2) (by rw [g0]) hr2
  have hVr : V (O r.1, r.2) = ((J, pr B j), (pr B (!j)).through {D₁.enter}) := by
    have h2 := hV _ _ k1
    rw [g0, hO'] at h2; exact h2
  have hfin : ((pr B (!j)).through {D₁.enter}).finish = D₁.enter :=
    (N60_4Fin.part_finish _ _ _).trans (N17_2Step.firstTime_spec k3).2
  rw [g0] at k2
  constructor
  · rw [hVr, hfin, hT _ _ k2]
  · intro D₀ hD₀ hl₀ v hv T' tip F hCF
    have hO : J.ordered (if (!j) then (pr B j, pr B (!j)) else (pr B (!j), pr B j)) := by cases j; exacts [hB.1.1, hB.1.1]
    have hsame := N78_Mto.last_same g3 hO hD₀ hD₁ hl₀ hl₁
    filter_upwards [N78_Mxh.ae_sees hq hv.1] with c hsc
    obtain ⟨b, ζ, hcd⟩ := exists_chd g3 hO hD₀ hl₀ hCF hsc
    refine ⟨fun hrec => ?_, ?_⟩
    · have := chord_land g3 hcd hrec
      rwa [g0] at this
    · rw [hVr, hfin, ← hsame.2]
      exact hT _ _ (chord_rest g3 hcd (by rw [show look (lensM e j x) = look (Lf (pr x j) i) from el]; exact eg))

end IGBlueprint.Lib.N78_Mzq
