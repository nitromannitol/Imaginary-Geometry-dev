import IGBlueprint.Lib.N10_7Count

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # The past of the far leg is a measurable variable on the stochastic event (node 10.7). -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass

/-- The first step, read from the records of a pass, at which the pass is done. -/
def count107 (F : ℕ → Curve × Word × Bool × SphereMap) : ℕ :=
  sInf {n : ℕ | (F n).2.2.1 = true}

theorem lt_sInf_nat {S : Set ℕ} {i : ℕ} : i < sInf S ↔ S.Nonempty ∧ ∀ m ≤ i, m ∉ S := by
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty] at h0
      rw [h0, Nat.sInf_empty] at h
      exact Nat.not_lt_zero _ h
    refine ⟨hne, fun m hm hmS => ?_⟩
    exact absurd ((Nat.sInf_le hmS).trans hm) (not_le.2 h)
  · rintro ⟨hne, h⟩
    by_contra h0
    exact h _ (not_lt.1 h0) (Nat.sInf_mem hne)

theorem measurableSet_stochastic107 (j : ℕ) :
    MeasurableSet {F : ℕ → Curve × Word × Bool × SphereMap |
      j < count107 F ∧ (F j).2.1.ready} := by
  have hdone : ∀ n, MeasurableSet
      {F : ℕ → Curve × Word × Bool × SphereMap | (F n).2.2.1 = true} := fun n =>
    (measurable_pi_apply n).snd.snd.fst (MeasurableSet.singleton true)
  have heq : {F : ℕ → Curve × Word × Bool × SphereMap | j < count107 F ∧ (F j).2.1.ready} =
      ((⋃ n, {F | (F n).2.2.1 = true}) ∩ ⋂ m, ⋂ _ : m ≤ j, {F | (F m).2.2.1 = true}ᶜ) ∩
        (fun F => (F j).2.1) ⁻¹' {w : Word | w.ready} := by
    ext F
    simp only [count107, mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_iInter, mem_compl_iff,
      mem_preimage, lt_sInf_nat, Set.Nonempty]
  rw [heq]
  exact ((MeasurableSet.iUnion hdone).inter
    (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hdone m).compl)).inter
    (measurableSet_word_ready.preimage (measurable_pi_apply j).snd.fst)

theorem measurable_some107 {α : Type} [MeasurableSpace α] :
    Measurable (some : α → Option α) := by
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · have h : (some : α → Option α) ⁻¹' {none} = ∅ := by
      ext x; simp
    rw [h]; exact MeasurableSet.empty
  · rw [Set.preimage_image_eq _ (Option.some_injective α)]
    exact hA

/-- The arc of a pass, read from its records. -/
def arc107 (F : ℕ → Curve × Word × Bool × SphereMap) : Curve := (F (count107 F)).1

theorem measurable_arc107 : Measurable arc107 := measurable_arcOf

/-- A chart cut to the closed half-plane. -/
def cut107 (f : SphereMap) : SphereMap := fun z => if z ∈ closure half then f z else pole

theorem measurable_cut107 {X : Type} [MeasurableSpace X] {g : X → SphereMap}
    (hg : ∀ z ∈ closure half, Measurable fun x => g x z) :
    Measurable fun x => cut107 (g x) := by
  refine measurable_pi_iff.2 fun z => ?_
  unfold cut107
  by_cases hz : z ∈ closure half
  · simp only [if_pos hz]; exact hg z hz
  · simp only [if_neg hz]; exact measurable_const

/-- The chart of an incident pocket is Borel. -/
theorem measurable_chart107 {c : Curve} {s : Side} {x : ℝ} {p : Pocket} (hx : x ∈ s.ray)
    (hp : N9_8.ispec c x p) : Measurable p.chart := by
  have h : p.chart = N7_3Pocket.fillChart (N7_3Pocket.wallChartAt s x c) := by
    funext z
    by_cases hz : z ∈ closure half
    · exact (N7_3Pocket.wallChartAt_spec hx hp hz).symm
    · rw [hp.2.2.2.1 z hz]
      unfold N7_3Pocket.fillChart
      rw [dif_neg hz]
  rw [h]
  exact N7_3Pocket.measurable_fillChart_joint.comp (measurable_const.prodMk measurable_id)

theorem past107 (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall) (hu : u.valid)
    (r : SideRun) (d : ℝ) (h : Input107 k s e u r d) (T : TailPlan) (i : Leg)
    (hi : i.away e) :
    IsProbabilityMeasure r.law ∧ NullMeasurableSet {h | r.stochastic h i} r.law ∧
      AEMeasurable (fun h => T.past r e i h) (r.law.restrict {h | r.stochastic h i}) := by
  have hk' : ordinary r.k := h.1.symm ▸ hk
  have hvalid := input_wall_valid h
  have hM : Middle r.M := h.2.2.2.2.2.2.1
  have hfresh := N7_3.n7_3_strict r.k r.s (r.u.inSide r.disk) hk' hvalid
  obtain ⟨-, -, hgood, -, hfresh2, -⟩ := hfresh
  have hgiven := hfresh2.2.1
  have hup : AEMeasurable (fun h => (r.up h).endHistory) r.law := hgiven.fst
  have hdn : AEMeasurable (fun h => (r.up h).down.endHistory) r.law := hgiven.snd.fst
  have hE : AEMeasurable (fun h => (r.pass h i).endHistory) r.law := by
    unfold SideRun.pass
    split_ifs
    exacts [hdn, hup]
  have hgood' : ∀ᵐ h ∂r.law, (r.up h).good := Filter.Eventually.mono hgood fun _ hh => hh.1
  refine ⟨input_law_isProbability hk h, ?_, ?_⟩
  · have heq : {h | r.stochastic h i} = (fun h => (r.pass h i).endHistory) ⁻¹'
        {F : ℕ → Curve × Word × Bool × SphereMap | i.2 < count107 F ∧ (F i.2).2.1.ready} := rfl
    rw [heq]
    exact hE.nullMeasurable (measurableSet_stochastic107 i.2)
  · refine AEMeasurable.restrict ?_
    -- the disk chart
    have hsign : ∀ t : Side, t.sign ∈ t.ray := N7_3OnePass.sign_mem_ray
    have hdisjM : Disjoint r.M.trace r.s.physicalRay := by
      rw [Set.disjoint_left]
      rintro z hz ⟨x, hxr, rfl⟩
      have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxr
      obtain ⟨t, ht, htz⟩ := hz
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · have h1 : pt 0 = realPt x := hM.1.1.symm.trans htz
        exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · have h1 : pole = realPt x := hM.1.2.1.symm.trans htz
          exact OnePoint.coe_ne_infty _ h1.symm
        · have hhalf : realPt x ∈ half := htz ▸ hM.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
          obtain ⟨w, hw, hwx⟩ := hhalf
          have hw' : w = (x : ℂ) := OnePoint.coe_injective hwx
          have h0 : 0 < w.im := hw
          rw [hw', Complex.ofReal_im] at h0
          exact absurd h0 (lt_irrefl _)
    have hdisk : Measurable r.disk.chart :=
      measurable_chart107 (hsign r.s)
        (N7_3Pocket.full_ray_pocket (s := r.s) hM.2.1 hM.1 hdisjM).1
    have hex : Measurable exchange := by
      haveI : BorelSpace Sph := ⟨rfl⟩
      exact N17_2Rev.continuous_exchange.measurable
    -- the history before the launch
    have hpre : AEMeasurable (fun h => r.pre i h) r.law := by
      have hhist : Measurable fun F : ℕ → Curve × Word × Bool × SphereMap =>
          fun j : ℕ => F (min j i.2) :=
        measurable_pi_iff.2 fun j => measurable_pi_apply _
      have h2 : AEMeasurable (fun h => (r.pass h i).history i.2) r.law :=
        hhist.comp_aemeasurable hE
      have h1 : AEMeasurable
          (fun h => if i.1 then some (r.up h).endHistory else none) r.law := by
        split_ifs
        · exact measurable_some107.comp_aemeasurable hup
        · exact aemeasurable_const
      exact h1.prodMk h2
    have hcut : AEMeasurable (fun h => if i.away e then Curve.const (pt 0)
        else (T.cut i h).cut (r.stage h i).path) r.law := by
      simp only [if_pos hi]
      exact aemeasurable_const
    have hgaps : AEMeasurable (fun h => T.gaps r e i h) r.law := by
      unfold TailPlan.gaps
      simp only [if_pos hi]
      exact aemeasurable_const
    have hchart : AEMeasurable (fun h => T.chart r e i h) r.law := by
      have hT : ∀ h, T.chart r e i h = cut107 (r.launchMap h i) := fun h => by
        unfold TailPlan.chart
        simp only [if_pos hi]
        rfl
      simp only [hT]
      have hrec : ∀ h, ∀ z ∈ closure half,
          (r.here h i).chart z = ((r.pass h i).endHistory i.2).2.2.2 z := fun h z hz =>
        (if_pos hz).symm
      have heval : ∀ z : Sph, Measurable fun F : ℕ → Curve × Word × Bool × SphereMap =>
          (F i.2).2.2.2 z := fun z =>
        (measurable_pi_apply z).comp (measurable_pi_apply i.2).snd.snd.snd
      cases hi1 : i.1 with
      | false =>
        have hG : Measurable fun F : ℕ → Curve × Word × Bool × SphereMap =>
            cut107 (fun z => r.disk.chart ((F i.2).2.2.2 z)) :=
          measurable_cut107 fun z _ => hdisk.comp (heval z)
        refine (hG.comp_aemeasurable hE).congr (Eventually.of_forall fun h => ?_)
        funext z
        show cut107 (fun z => r.disk.chart (((r.pass h i).endHistory i.2).2.2.2 z)) z =
          cut107 (r.launchMap h i) z
        unfold cut107
        split_ifs with hz
        · simp only [SideRun.launchMap, SideRun.frame, hi1, Bool.false_eq_true, if_false,
            Function.comp_apply, hrec h z hz]
        · rfl
      | true =>
        have harc : AEMeasurable (fun h => (r.up h).arc) r.law :=
          measurable_arc107.comp_aemeasurable hup
        have hA : AEMeasurable (fun h => N7_3Pocket.wallChartAt r.s.opp r.s.opp.sign (r.up h).arc)
            r.law := (N7_3Pocket.measurable_wallChartAt _ _).comp_aemeasurable harc
        have hG : Measurable fun q : N3_2.BankMap × (ℕ → Curve × Word × Bool × SphereMap) =>
            cut107 (fun z => r.disk.chart
              (N7_3Pocket.fillChart q.1 (exchange ((q.2 i.2).2.2.2 z)))) :=
          measurable_cut107 fun z _ => hdisk.comp (N7_3Pocket.measurable_fillChart_joint.comp
            (measurable_fst.prodMk (hex.comp ((heval z).comp measurable_snd))))
        refine (hG.comp_aemeasurable (hA.prodMk hE)).congr ?_
        filter_upwards [hgood'] with h hg
        have hspec : N9_8.ispec (r.up h).arc r.s.opp.sign (r.up h).retained :=
          (N7_3Pocket.full_ray_pocket (s := r.s.opp) hg.2.2.1 hg.2.1 hg.2.2.2.1).1
        have hret : ∀ w, (r.up h).retained.chart w = N7_3Pocket.fillChart
            (N7_3Pocket.wallChartAt r.s.opp r.s.opp.sign (r.up h).arc) w := fun w => by
          by_cases hw : w ∈ closure half
          · exact (N7_3Pocket.wallChartAt_spec (hsign _) hspec hw).symm
          · rw [hspec.2.2.2.1 w hw]
            unfold N7_3Pocket.fillChart
            rw [dif_neg hw]
        funext z
        show cut107 (fun z => r.disk.chart (N7_3Pocket.fillChart
            (N7_3Pocket.wallChartAt r.s.opp r.s.opp.sign (r.up h).arc)
              (exchange (((r.pass h i).endHistory i.2).2.2.2 z)))) z =
          cut107 (r.launchMap h i) z
        unfold cut107
        split_ifs with hz
        · simp only [SideRun.launchMap, SideRun.frame, hi1, if_true,
            Function.comp_apply, hrec h z hz, hret]
        · rfl
    exact hpre.prodMk (hcut.prodMk (hchart.prodMk hgaps))

end IGBlueprint.Lib.N10_7
