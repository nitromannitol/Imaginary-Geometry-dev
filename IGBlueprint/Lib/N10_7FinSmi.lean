import IGBlueprint.Lib.N10_7FinSmp

/-!
# Node 10.7: the conditional laws of the samples after a cut
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.StrongMarkov (GoodSt rpathAt cutM cl cl_mem cl_mono part_zero_one')
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (bk fill_bk measurable_bk bk_congr arcH measurable_arcH)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange cht_congr dnMap
  measurable_dnMap Two)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- A live cut happens before the end of the stage. -/
theorem es_of_live {S : PrefixStop} (hS : S.Valid) {a : Stage} (ha : a ∈ Gd) (hl : 0 < a.life)
    (hp : a.path ∈ S.live) : a ∈ ES S := by
  have hg := Gd.gst ha
  obtain ⟨u, hu, hue⟩ := (hS.2.2 _ hp.1).1
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h1 => hp.2 (by rw [← hue, h1, part_zero_one'])
  obtain ⟨s, hs⟩ := exists_cl_eq hg hl hu.1 hu1
  have hseg : a.segment s = S.cut a.path := by rw [seg_part hg hl, hs, hue]
  have hsl : (s : ℝ≥0∞) < a.life := by
    by_contra hle
    have hle := not_lt.1 hle
    have hfin : a.life ≠ ⊤ := fun h => by rw [h] at hle; exact absurd hle (by simp)
    have hT : 0 < a.life.toNNReal := ENNReal.toNNReal_pos hl.ne' hfin
    have h1 : a.segment a.life.toNNReal = a.path :=
      longer_segment (w := default) (η := a.η) hg.1 hT (ENNReal.coe_toNNReal hfin).symm
        (N2_5.continuous_eta_of_generated hg.1) fun _ _ => rfl
    have h2 : cl a a.life.toNNReal = 1 := by
      have e := congrArg N1_1.Lc h1
      rw [seg_part hg hl, N1_1.Lc_part _ (cl_mem a _)] at e
      exact mul_right_cancel₀ (Lc_pos hg hl).ne' (e.trans (one_mul _).symm)
    have h3 := cl_mono a (ENNReal.coe_le_coe.1 ((ENNReal.coe_toNNReal hfin).le.trans hle))
    rw [h2, hs] at h3
    exact absurd hu1 (not_lt.2 h3)
  have hh : S.cut a.path ∈ S.hits := ((hS.2.2 _ hp.1).2 _ ⟨1, ⟨zero_le_one, le_rfl⟩, part_zero_one' _⟩).1
  exact (of_hit hS ha hsl (by rw [hseg]; exact hh)).1

theorem live_of_es {S : PrefixStop} (hS : S.Valid) {a : Stage} (ha : a ∈ ES S) : a.path ∈ S.live := by
  obtain ⟨h1, h2, h3, -⟩ := ES_spec hS ha
  exact live_of_attained (Gd.gst ha.1) h1 h2 h3

variable {r : SideRun} {e : End} {b : Bool} {n : ℕ}

/-- The chart of a piece in the family of a pass. -/
abbrev chr (r : SideRun) (e : End) (b : Bool) (n : ℕ) (h : HField) : SphereMap :=
  chm (prr r b) (fun h => psg r h b) id (outF r.s (f0 r e)) n h

theorem pch_eq (h : HField) (b : Bool) (n : ℕ) :
    EqOn (pch r.s (f0 r e) n (r.pre (b, n) h)) (chr r e b n h) (closure half) := by
  intro x hx
  show fillChart (outF r.s (f0 r e) (r.pre (b, n) h).1) (((r.pre (b, n) h).2 n).2.2.2 x) = _
  rw [rec_eq]
  show fillChart _ (if x ∈ closure half then ((psg r h b).cursor n).chart x else pole) = _
  rw [ite_eq_left hx]; rfl

theorem word_eq (h : HField) (b : Bool) (n : ℕ) : ((r.pre (b, n) h).2 n).2.1 = ((psg r h b).cursor n).w := by
  rw [rec_eq]; rfl

theorem sd_eq (q : Par) (hs : q.s = r.s) (h : HField) (b : Bool) (n : ℕ) : q.sd (b, n) = (psg r h b).side := by
  rw [psg_side]; unfold Par.sd; rw [hs]

/-- The chart of a cut piece from its past and the chart of the cut. -/
def Cq (s : Side) (f : BankMap) (n : ℕ) (z : Pr) (g : BankMap) : SphereMap := fun x =>
  if x ∈ closure half then fillChart (outF s f z.1) (fillChart (bk (z.2 n).2.2.2) (fillChart g x)) else pole

theorem measurable_Cq (s : Side) (f : BankMap) (n : ℕ) : Measurable fun z : Pr × BankMap => Cq s f n z.1 z.2 := by
  refine Measurable.of_eval fun x => ?_
  unfold Cq
  by_cases hx : x ∈ closure half
  · simp only [hx, ite_true]
    refine N7_3Fin.measurable_fillChart.comp (((measurable_outF s f).comp
      (measurable_fst.comp measurable_fst)).prodMk (N7_3Fin.measurable_fillChart.comp (Measurable.prodMk ?_
        (N7_3Fin.measurable_fillChart.comp (measurable_snd.prodMk measurable_const)))))
    exact measurable_bk.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      ((measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)))))
  · simp only [hx, ite_false]; exact measurable_const

theorem rec_cont {h : HField} (H : RunOK r e h) (hn : ((psg r h b).cursor n).done = false) :
    ContinuousOn ((r.pre (b, n) h).2 n).2.2.2 (closure half) := by
  have hT := (st_all (H.ord b) (H.val b) (H.reg b) n hn).1.trav.emb
  rw [rec_eq]
  exact hT.cont.congr fun x hx => ite_eq_left hx

variable {q : Par}

/-- A cut is planned when a scale is admissible. -/
theorem go_iff (hs : q.s = r.s) (hf : q.f = f0 r e) (he : q.e = e) (hon : q.on) (h : HField) (n : ℕ) :
    q.go (!aw e, n) (r.pre (!aw e, n) h) ↔ ∃ i, Gate (psg r h (!aw e)).side q.R (q.rr n) (chr r e (!aw e) n h)
      ((psg r h (!aw e)).cursor n).w (bs i) := by
  have hna : ¬ Leg.away (!aw e, n) q.e := fun h => by
    rw [he] at h; exact absurd ((away_iff _ _).1 h) (by simp)
  unfold Par.go
  rw [and_iff_right hon, and_iff_right hna, sd_eq q hs h, hs, hf]
  refine exists_congr fun i => ?_
  rw [gate_congr (pch_eq h _ _), word_eq]

theorem sc_eq (hs : q.s = r.s) (hf : q.f = f0 r e) (h : HField) (hgo : q.go (!aw e, n) (r.pre (!aw e, n) h)) :
    q.sc (!aw e, n) (r.pre (!aw e, n) h) = bsel (psg r h (!aw e)).side q.R (q.rr n) (chr r e (!aw e) n h)
      ((psg r h (!aw e)).cursor n).w := by
  unfold Par.sc
  rw [ite_eq_left hgo, sd_eq q hs h, hs, hf, bsel_congr (pch_eq h _ _), word_eq]

/-- **The samples after a cut.** -/
theorem given_in {P : Measure (HField × (Leg → Curve))} (hk : ordinary r.k) [IsProbabilityMeasure r.law]
    (hP : P.map Prod.fst = r.law) (hr : ∀ᵐ h ∂r.law, RunOK r e h) {θ : Kernel HField Curve}
    (hθ : ∀ S : Set (HField × Curve), MeasurableSet S →
      P {p | (p.1, p.2 (!aw e, n)) ∈ S} = ∫⁻ h, θ h (Prod.mk h ⁻¹' S) ∂r.law)
    {B : ℝ} {G : Set (List ℝ)} {N₀ : ℕ} {s : Side}
    (hF : Fam r.k s B G N₀ r.law (prr r (!aw e)) (fun h => psg r h (!aw e)) id (outF r.s (f0 r e)))
    (hs : q.s = r.s) (hf : q.f = f0 r e) (he : q.e = e) (hon : q.on) (hε : 0 < q.ε) (hR : 2 ≤ q.R)
    {sel : Ob (Option (ℕ → Rc)) → ℕ} {A : Set (Ob (Option (ℕ → Rc)))} (hsel : Measurable sel)
    (hgs : ∀ᵐ h ∂r.law, Act (psg r h (!aw e)) n →
      ((ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h ∈ A ↔ ∃ i, Gate s q.R (q.rr n) (chr r e (!aw e) n h)
          ((psg r h (!aw e)).cursor n).w (bs i)) ∧
        (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h ∈ A →
          First s q.R (q.rr n) (chr r e (!aw e) n h) ((psg r h (!aw e)).cursor n).w
            (sel (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h)) ∧
          bsel s q.R (q.rr n) (chr r e (!aw e) n h) ((psg r h (!aw e)).cursor n).w =
            bs (sel (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h)))))
    (hE' : NullMeasurableSet {h | Act (psg r h (!aw e)) n ∧ (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h,
      stg (psg r h (!aw e)) n) ∈ EE A sel q.ε q.R q.j} r.law)
    {Γ : ℕ → Curve → ℝ × ℝ} (hΓm : ∀ i, Measurable (Γ i))
    (hΓ : ∀ i, ∀ a ∈ ES (gst (bs i) q.ε q.R q.j), Γ i (cutM (gst (bs i) q.ε q.R q.j) a) =
        (sI W0 (bs i) (Tm (gst (bs i) q.ε q.R q.j) a) a).2)
    {a₁ a₂ : ℝ} (ha₁ : a₁ = (r.outside (!aw e, n)).select (-2 + |e.displacement r.u|) (avoid r.k))
    (ha₂ : a₂ = (r.outside (!aw e, n)).select (avoid r.k) (-2 + |e.displacement r.u|))
    (hrect : ∀ (A' : Set (Ob (Option (ℕ → Rc)) × Curve)) (D : Set Curve), MeasurableSet A' → MeasurableSet D →
      ∫⁻ h in (fun h => (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h, cc sel q.ε q.R q.j
          (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h, stg (psg r h (!aw e)) n))) ⁻¹' A', θ h D
          ∂r.law.restrict {h | Act (psg r h (!aw e)) n ∧ (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h,
            stg (psg r h (!aw e)) n) ∈ EE A sel q.ε q.R q.j} =
        ∫⁻ h in (fun h => (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h, cc sel q.ε q.R q.j
          (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h, stg (psg r h (!aw e)) n))) ⁻¹' A',
          K2 r.k a₁ a₂ (Γ (sel (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h)) (cc sel q.ε q.R q.j
          (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h, stg (psg r h (!aw e)) n))) D
          ∂r.law.restrict {h | Act (psg r h (!aw e)) n ∧ (ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n h,
            stg (psg r h (!aw e)) n) ∈ EE A sel q.ε q.R q.j}) :
    Given (P.restrict {p | (q.plan r).available r e (!aw e, n) p.1}) (fun p => (q.plan r).past r e (!aw e, n) p.1)
      (fun p => p.2 (!aw e, n)) (fun z => TailPlan.reference r e (!aw e, n) z.2.2.2) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set i : Leg := (!aw e, n) with hi
  set O : HField → Ob (Option (ℕ → Rc)) := ob (prr r (!aw e)) (fun h => psg r h (!aw e)) n with hO
  set E' : Set HField := {h | Act (psg r h (!aw e)) n ∧ (O h, stg (psg r h (!aw e)) n) ∈ EE A sel q.ε q.R q.j}
    with hE'd
  have hna : ¬ Leg.away i e := fun h => absurd ((away_iff _ _).1 h) (by simp [hi])
  have hact := null_act hk hF.fresh hF.hk hF.hs n
  -- facts of a planned cut
  have hlife : ∀ᵐ h ∂r.law, Act (psg r h (!aw e)) n → 0 < (stg (psg r h (!aw e)) n).life := by
    have h3 : r.law {h | Act (psg r h (!aw e)) n ∧ (O h, stg (psg r h (!aw e)) n) ∈
        {z : Ob (Option (ℕ → Rc)) × Stage | ¬ 0 < z.2.life}} ≤ 0 :=
      stage_le hk hF.fresh hF.hk hF.hs n (measurable_snd
        (measurableSet_lt measurable_const PathMeasurable.measurable_life).compl)
        (Eventually.of_forall fun h hA' => le_of_eq (ae_iff.1 (N6_2Assembly.ae_life_pos hk hA'.2)))
    refine ae_iff.2 (le_antisymm (le_trans (measure_mono fun h hω => ?_) h3) bot_le)
    simpa only [mem_ofPred_eq, Classical.not_imp] using hω
  have hGd := (ae_restrict_iff'₀ hact).1 (hF.ae_act hk n)
  have hcut : ∀ᵐ h ∂r.law, Act (psg r h (!aw e)) n → O h ∈ A →
      (q.plan r).cut i h = gst (bs (sel (O h))) q.ε q.R q.j ∧ (q.plan r).scale i h = bs (sel (O h)) := by
    filter_upwards [hgs] with h hg ha hA
    obtain ⟨g1, g2⟩ := hg ha
    have hsd : (psg r h (!aw e)).side = s := hF.hs h
    have hgo := (go_iff hs hf he hon h n).2 (by rw [hsd]; exact g1.1 hA)
    have h2 := sc_eq (n := n) hs hf h hgo
    rw [hsd, (g2 hA).2] at h2
    refine ⟨?_, h2⟩
    show q.ct i (r.pre i h) = _
    unfold Par.ct
    rw [ite_eq_left hgo, h2]
  have hE : {h | (q.plan r).available r e i h} =ᵐ[r.law] E' := by
    filter_upwards [hr, hgs, hcut, hlife, hGd] with h H hg hc hl hG
    refine propext ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have ha := (stoch_iff H _ _).1 h1.1
      have h2 := h1.2.resolve_left hna
      rw [stage_eq] at h2
      have hA : O h ∈ A := by
        refine (hg ha).1.2 ?_
        have hgo : q.go i (r.pre i h) := by
          by_contra hgo
          have h3 : (q.plan r).cut i h = triv := by
            show q.ct i (r.pre i h) = _
            unfold Par.ct; rw [ite_eq_right hgo]
          rw [h3] at h2
          exact h2.1
        have := (go_iff hs hf he hon h n).1 hgo
        rwa [show (psg r h (!aw e)).side = s from hF.hs h] at this
      rw [(hc ha hA).1] at h2
      exact ⟨ha, hA, es_of_live (gst_valid _ _ _ _) (hG ha).2.2.2.2.2.1 (hl ha) h2⟩
    · obtain ⟨ha, hA, h2⟩ := h1
      refine ⟨(stoch_iff H _ _).2 ha, Or.inr ?_⟩
      rw [stage_eq, (hc ha hA).1]
      exact live_of_es (gst_valid _ _ _ _) h2
  -- the observation determines the past
  choose Z hZm hZ using fun i => exists_zipcut (gst_valid (bs i) q.ε q.R q.j) fun a ha => (gst_good ha).1
  set o : HField → Ob (Option (ℕ → Rc)) × Curve := fun h => (O h, cc sel q.ε q.R q.j (O h, stg (psg r h (!aw e)) n))
    with ho
  have hEA : r.law.restrict E' ≤ r.law.restrict {h | Act (psg r h (!aw e)) n} :=
    Measure.restrict_mono (fun _ h => h.1) le_rfl
  have hom : AEMeasurable o (r.law.restrict E') :=
    (measurable_fst.prodMk (measurable_cc hsel q.ε q.R q.j)).comp_aemeasurable
      ((ae_ob_act hF.fresh hF.hk n).mono_measure hEA)
  have hpr : Measurable fun z : Ob (Option (ℕ → Rc)) × Curve => ((z.1.1, z.1.2.1) : Pr) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hΓs : Measurable fun z : Ob (Option (ℕ → Rc)) × Curve => Γ (sel z.1) z.2 :=
    measurable_sel (f := Γ) hΓm hsel
  have hZs : Measurable fun z : Ob (Option (ℕ → Rc)) × Curve => Z (sel z.1) z.2 :=
    measurable_sel (f := Z) hZm hsel
  refine given_fact (o := o) (g := fun z => (((z.1.1, z.1.2.1) : Pr), z.2,
      Cq r.s (bk r.disk.chart) n (z.1.1, z.1.2.1) (Z (sel z.1) z.2), Γ (sel z.1) z.2))
    (κ' := fun z => K2 r.k a₁ a₂ z.2.2.2) (N := {z | 0 < z.2.2.2.1 ∧ 0 < z.2.2.2.2}) hP hθ hE hE' hom ?_ ?_
    ((measurable_K2 hk.1 a₁ a₂).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) ?_ ?_
    (fun z hz => ?_) (fun z hz => ?_) hrect
  · exact hpr.prodMk (measurable_snd.prodMk (((measurable_Cq r.s (bk r.disk.chart) n).comp
      (hpr.prodMk hZs)).prodMk hΓs))
  · filter_upwards [ae_restrict_of_ae hr, ae_restrict_of_ae hcut, ae_restrict_mem₀ hE'] with h H hc hh
    obtain ⟨ha, hA, h2⟩ := hh
    obtain ⟨c1, c2⟩ := hc ha hA
    obtain ⟨t1, -, t3⟩ := gst_cut (bs_pos _) h2
    have hz := hZ _ _ h2
    have hq : (q.plan r).chart r e i h = Cq r.s (bk r.disk.chart) n (r.pre i h)
        (Z (sel (O h)) (cc sel q.ε q.R q.j (O h, stg (psg r h (!aw e)) n))) := by
      funext x
      show (if x ∈ closure half then (if Leg.away i e then _ else _ : SphereMap) x else pole) =
        if x ∈ closure half then _ else pole
      by_cases hx : x ∈ closure half
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_right hna, stage_eq, c1, t1]
        have hzp := zp_stage (Gd.gst h2.1) (gst_good h2).1 (ES_spec (gst_valid _ _ _ _) h2).1
        have hx' : (stg (psg r h (!aw e)) n).zipChart (Tm (gst (bs (sel (O h))) q.ε q.R q.j)
            (stg (psg r h (!aw e)) n)) x ∈ closure half := hzp.1.maps hx
        show r.launchMap h i (Stage.zipChart _ _ x) = fillChart _ (fillChart (bk _) (fillChart _ x))
        rw [show fillChart (Z (sel (O h)) (cc sel q.ε q.R q.j (O h, stg (psg r h (!aw e)) n))) x = _ from hz hx,
          fill_bk (rec_cont H ha.1) hx']
        exact (launch_eq H ha.1 hx').symm
      · rw [ite_eq_right hx, ite_eq_right hx]
    have h5 : (q.plan r).gaps r e i h = Γ (sel (O h)) (cc sel q.ε q.R q.j (O h, stg (psg r h (!aw e)) n)) := by
      unfold TailPlan.gaps
      rw [ite_eq_right hna, stage_eq, c1, c2, t3]
      exact (hΓ _ _ h2).symm
    show (r.pre i h, _, (q.plan r).chart r e i h, (q.plan r).gaps r e i h) = _
    rw [hq, h5, ite_eq_right hna, c1, stage_eq, ← cutM_eq h2.1, pre_eq]
    rfl
  · have h2 : Measurable fun z : Pr × Curve × SphereMap × ℝ × ℝ => z.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact (measurableSet_lt measurable_const (measurable_fst.comp h2)).inter
      (measurableSet_lt measurable_const (measurable_snd.comp h2))
  · refine (ae_restrict_iff'₀ hE').2 (Eventually.of_forall fun h hh => ?_)
    have h3 := gaps_cut hε (mul_pos (bs_pos _) (Real.sqrt_pos.2 (by linarith))) (gst_good hh.2.2).2
    rw [← hΓ _ _ hh.2.2] at h3
    exact ⟨h3.1, h3.2.1⟩
  · show TailPlan.reference r e i z.2.2.2 = _
    rw [K2_eq hk.1 _ _ hz.1 hz.2, ha₁, ha₂]
    rfl
  · show IsProbabilityMeasure (chordal _ _)
    exact StageLaw.isProbabilityMeasure_chordal hk.1 (two_ordered hz.1 hz.2)

end IGBlueprint.Lib.N10_7Fin
