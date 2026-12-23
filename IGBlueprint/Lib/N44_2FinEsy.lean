import IGBlueprint.Lib.N44_2FinDefs
import IGBlueprint.Lib.N44_1Fin
import IGBlueprint.Lib.N36_2FinPhy
import IGBlueprint.Lib.N36_2FinChd

/-!
# Node 44.2: the end, the projection without holes, the bounded domain

`endStep`: the pole lies on the later side of every pair of arms. `lastStep`: a projection without holes moves in each interval of
time. `physStep`: the argument of 36.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Prj Sv projects_iff isClosed_past past_mono exists_cell)

local notation "I" => unitInterval

theorem endStep : EndStep := by
  intro z a c L F
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  refine Subset.antisymm (fun t ht => ?_) (by rintro _ rfl; exact ⟨h1I, F.cross.2.1⟩)
  by_contra hne
  have hlt : t < 1 := lt_of_le_of_ne ht.1.2 hne
  obtain ⟨i, hi⟩ := N44_1Fin.Cod.time_between F.visits.2 ht.1.1 hlt le_rfl
  set T := c.firstTime {pt (z i)} with hT
  obtain ⟨-, hp, -⟩ := F.past i
  have h2 : pole ∈ (c.part 0 T).trace := by
    rw [N15_1.trace_part c le_rfl (ht.1.1.trans hi.1.le) hi.2.le]
    exact ⟨t, ⟨ht.1.1, hi.1.le⟩, ht.2⟩
  rw [hp] at h2
  obtain ⟨S, -, h1⟩ := L.split_all i
  have h3 : ContinuousWithinAt cayley (closure half) pole := N5_3Fin.continuousOn_toRound _ N1_1.pole_mem_closure_half
  have h4 : cayley ⁻¹' N44_1Fin.aft a i ∈ 𝓝[closure half] pole :=
    h3 (S.openC.mem_nhds (by rw [show cayley pole = 1 from N5_3Fin.toRound_pole]; exact h1))
  obtain ⟨O, hO, h5⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h4
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 h2 O hO
  exact disjoint_left.1 S.disj hx'.2 (h5 ⟨hx, subset_closure hx'.1⟩)

theorem lastStep : LastStep := by
  intro z a c b L F ht hn hp
  have hv : pole ∈ closure half := N1_1.pole_mem_closure_half
  have hv0 : pole ≠ pt 0 := OnePoint.infty_ne_coe _
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨Q, P⟩ := (projects_iff (by rw [F.cross.2.2]; exact hv) (by rw [F.cross.1]; exact hv0)).1 hp
  have h1 : c.firstTime {pole} = 1 := by
    have : c.firstTime {pole} ∈ c.times pole := ⟨⟨P.pos.le, P.le⟩, P.at_⟩
    rw [ht] at this; exact this
  rw [h1] at P
  have hb1 : ∀ {q : ℝ}, q ∈ I → pole ∉ Past b q → Sv (Past b q) pole = half \ Past b q := fun {q} hq hm => by
    have hq1 : q < 1 := lt_of_le_of_ne hq.2 fun e => hm (by rw [e]; exact ⟨1, h1I, P.fin⟩)
    have h := exists_cell (isClosed_past b q) hv hm
    obtain ⟨y, hy⟩ := h.nonempty
    have e1 : half \ (b.part 0 q).trace = half \ Past b q := by rw [N15_1.trace_part b le_rfl hq.1 hq.2]; rfl
    have h2 := (e1 ▸ hn q ⟨hq.1, hq1⟩).isPreconnected
    rw [h.comp_eq hy]
    exact h2.connectedComponentIn (h.sub hy)
  have inj : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, t < u → Q t ≠ Q u := by
    intro t ht u hu htu e
    have e1 := (P.inj t ht u hu).1 e
    obtain ⟨i, hi⟩ := N44_1Fin.Cod.time_between F.visits.2 ht.1 htu hu.2
    have hat : pt (z i) ∉ Past c t := by
      rintro ⟨s, hs, e2⟩
      obtain ⟨r, -, hr⟩ := F.visits.1 i
      have h2 : c.firstTime {pt (z i)} = r := hr _ (N17_2Step.firstTime_spec (z := pt (z i)) ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, e2⟩)
      have h3 : s = r := hr _ ⟨⟨hs.1, hs.2.trans ht.2⟩, e2⟩
      linarith [hs.2, hi.1]
    have hau : pt (z i) ∈ Past c u := by
      have hx : pt (z i) ∈ c.trace := by rw [F.cross.2.2]; exact subset_closure ⟨_, L.seeds.1.1 ⟨i, rfl⟩, rfl⟩
      exact ⟨_, ⟨(ht.1.trans hi.1.le), hi.2.le⟩, (N17_2Step.firstTime_spec hx).2⟩
    have hpb : pole ∉ Past b (Q t) := fun h => P.not_mem (htu.trans_le hu.2) (P.past_sub ht h)
    have h2 : pt (z i) ∈ Sv (Past c u) pole := by
      rw [← e1, P.sv t ht, hb1 (P.mapsQ ht) hpb]
      exact ⟨⟨_, L.seeds.1.1 ⟨i, rfl⟩, rfl⟩, fun h => hat (P.past_sub ht h)⟩
    unfold Sv activeRegion at h2
    split_ifs at h2 with h3
    · exact h2
    · exact h2.1.2 hau
  have hQm : StrictMonoOn Q (Icc 0 1) := fun t ht u hu htu => lt_of_le_of_ne (P.mono ht hu htu.le) (inj t ht u hu htu)
  have hmem : ∀ t : I, Q t ∈ I := fun t => P.mapsQ t.2
  have hsm : StrictMono fun t : I => (⟨Q t, hmem t⟩ : I) := fun t u htu => hQm t.2 u.2 htu
  have hsu : Function.Surjective fun t : I => (⟨Q t, hmem t⟩ : I) := fun x => by
    obtain ⟨t, ht, e⟩ := P.img.symm.subset x.2
    exact ⟨⟨t, ht⟩, Subtype.ext e⟩
  set e : I ≃o I := hsm.orderIsoOfSurjective _ hsu with he
  have hrun : ∀ t : I, c.rep t = b.rep (e t) := fun t => by
    rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep]
    exact P.run t t.2 fun s hs u hu h2 h3 => inj s hs u hu (h2.trans h3)
  have h2 : c.rep = b.rep.comp ⟨e, e.continuous⟩ := ContinuousMap.ext hrun
  rw [← CurveMeas.ofRaw_rep c, ← CurveMeas.ofRaw_rep b, h2]
  exact Quot.sound (N5_2.matchCost_comp_zero _ e.continuous e.monotone (map_bot e) (map_top e))

section Phys

open IGBlueprint.Lib.N33_1Fin (Grows transportStep clockStep readStep chartStep nonempty_of_chart ae_map_of_leftInv)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans)
open IGBlueprint.Lib.N36_2Fin (Once Phy.ae_once Phy.grows_of Phy.closure_map Phy.ae_map_inv Phy.projects_map)

theorem physStep : PhysStep := by
  intro K w G U x y f hb hf ⟨hG, hF⟩ hR hT
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K _
  have hc : ContinuousOn f (closure half) := hf.1.1.2
  have hU : f '' half = onSphere U := hf.1.1.1.2.2.1.image_eq
  have hne := nonempty_of_chart hf
  obtain ⟨z, hz, -⟩ := N44_1Fin.list_through (v := Complex.I) (by show 0 < Complex.I.im; simp)
  have htr : ∀ᵐ h ∂w.field K, (G h).trace = closure half := (hF z hz).mono fun h hh => hh.2.cross.2.2
  have hon : ∀ v ∈ H, ∀ᵐ h ∂w.field K, Once (G h) v := fun v hv => by
    obtain ⟨z, hz, m, rfl⟩ := N44_1Fin.list_through hv
    exact (hF z hz).mono fun h hh => hh.2.visits.1 m
  have hgr : ∀ᵐ h ∂w.field K, Grows U ((G h).map f) := by
    filter_upwards [htr, Phy.ae_once hG hon, hF z hz] with h h1 h2 h3
    exact transportStep U x y f hf _ h1.subset (Phy.grows_of h1 h2 hz h3.2.visits)
  have hcl : ∀ᵐ h ∂w.field K, ((G h).map f).trace = closure (onSphere U) := htr.mono fun h h1 => by
    rw [N19_2.trace_map_eq h1.subset hc, h1, ← hU, Phy.closure_map hc Subset.rfl]
  obtain ⟨⟨g, hgm, hg⟩, h7⟩ := chartStep K U x y f hf
  have hYm : AEMeasurable (fun h => (G h).map f) (w.field K) := by
    have h8 := N17_2Chart.aemeasurable_map (P := (w.field K).map G) (g := f) (K := closure half) isClosed_closure.isCompact
      hc ?_
    · exact h8.comp_measurable hG
    · have hm : MeasurableSet {c : Curve | c.trace ⊆ closure half} := N12_1Fin.measurableSet_sub
      exact (ae_map_iff hG.aemeasurable hm).2 (htr.mono fun h h1 => h1.subset)
  have hYG : Recovers (w.field K) (fun h => (G h).map f) G := ⟨hYm, g, hgm, htr.mono fun h h1 => hg _ h1.subset⟩
  have hYi : Recovers (w.field K) (fun h => (G h).map f) id := Recovers.trans hYG hR
  have hiY : Recovers (w.field K) id fun h => (G h).map f := by
    obtain ⟨F, hF, hFe⟩ := hYm
    exact ⟨aemeasurable_id, F, hF, hFe.mono fun h hh => hh.symm⟩
  refine ⟨?_, ?_, hYi, fun a ha => ?_, fun v hv => ?_⟩
  · refine AEMeasurable.comp_aemeasurable (readStep U hb hne _ ?_) hYm
    obtain ⟨-, g', hg', hge⟩ := hYi
    exact Phy.ae_map_inv hYm hg' hge (p := fun c => onSphere U ⊆ c.trace ∧ Grows U c) (by
      filter_upwards [hcl, hgr] with h h1 h2 using ⟨h1.symm ▸ subset_closure, h2⟩)
  · filter_upwards [hcl, hgr] with h h1 h2
    exact ⟨h1, clockStep U hb hne _ (h1.symm ▸ subset_closure) h2, h2.1⟩
  · obtain ⟨hAm, B, hBm, hB⟩ := h7 a ha
    have h9 : Recovers (w.field K) id (fieldIn U f a K) := ⟨aemeasurable_id, _, hAm, ae_of_all _ fun _ => rfl⟩
    have h10 : Recovers (w.field K) (fieldIn U f a K) id := ⟨hAm.aemeasurable, B, hBm, ae_of_all _ fun x => hB x⟩
    exact ⟨Recovers.trans hYi h9, Recovers.trans h10 hiY⟩
  · filter_upwards [hT v hv, htr] with h h1 h2
    rw [← hU]
    exact Phy.projects_map hc hf.2 h2.subset h1

end Phys

end IGBlueprint.Lib.N44_2Fin
