import IGBlueprint.Lib.N11_4ShlNxt

/-! # Node 11.4, the middle of a walk, `MarkStep`: the mode `launch`

The state is a cursor of the pass with a ready word: its path is the path so far, and the next stroke of the pass is the chord of the domain. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sgl IGBlueprint.Lib.N11_4Shb
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Ready Stroke strokeLaw Way)
open IGBlueprint.Lib.N11_4Sdg (sd Cht)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Shk (Cvs Cnd Path)
open IGBlueprint.Lib.N8_1Fin (Reg st)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ}

/-- The path so far and the stroke, read from the state of the cursor. -/
def lP (φ : SphereMap) (x : Cst × Curve) : Curve := mt φ x.1.1
def lR (φ : SphereMap) (x : Cst × Curve) : Curve := mt φ (N8_1Fin.imgB (x.1.2.2, x.2))

section
attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem meas_mt' (cφ : ContinuousOn φ (closure half)) : Measurable (mt φ) := N14_4.measurable_mapOnTrace half_cpt cφ

theorem meas_lP (cφ : ContinuousOn φ (closure half)) : Measurable (lP φ) := (meas_mt' cφ).comp measurable_fst.fst
theorem meas_lR (cφ : ContinuousOn φ (closure half)) : Measurable (lR φ) :=
  (meas_mt' cφ).comp (N8_1Fin.measurable_imgB.comp (measurable_fst.snd.snd.prodMk measurable_snd))
theorem meas_lG : MeasurableSet {x : Cst × Curve | x.1.2.1.ready} := measurable_fst.snd.fst measurableSet_rdy
end

theorem lR_eq (cφ : ContinuousOn φ (closure half)) {k : ℝ} {t : Side} {h : HField} {c : Cursor} (S : St k t w h c) {q : Curve} (hq : q.start = pt 0)
    (hs : q.trace ⊆ closure half) : lR φ (st c, q) = q.map (φ ∘ c.chart) := by
  obtain ⟨-, -, w3, w4⟩ := whole_join cφ S hq hs
  show mt φ (N8_1Fin.imgB (N8_1Fin.bk c.chart, q)) = _
  rw [imgB_chart S hs, mt_apply φ w4, w3]

/-- The stroke of the state is the path of a fine stage of the domain. -/
theorem path_same {t : Side} {c c' : Cursor} {a : Stage} (hF : Fit t c.w a) (hp : 0 < a.life) (ho : c'.w.ordered) (hE : EqOn c'.chart c.chart (closure half)) :
    Path (tidyData φ c') (a.path.map (φ ∘ c.chart)) := by
  obtain ⟨b, hb, -, e1, e2⟩ := any_word hF hp (tidy_ordered ho)
  refine ⟨b, hb, ?_⟩
  rw [(path_congr e1 e2 0).1]
  exact N17_2Chart.map_congr hF.walk.sub fun p hp => congrArg φ (hE hp)

/-- **What is asked of the mode `launch`.** -/
theorem sees_launch (T : N11_4Sch.Site Φ Dm) (Sp : Spot Φ n B x y w φ) {S : Set Qt} {Z : Qt → Pt}
    (hZ : ∀ q ∈ S, Live Φ w φ x y q.1 q.2 (Z q) ∧ (Z q).μ = .launch) : Sees Φ x y w φ S Z {x | x.1.2.1.ready} (lP φ) (lR φ) := by
  have hk := T.hk
  have hw := Sp.bd.bed.valid
  have hφ := Sp.bd.bed.cht
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  have mode : ∀ q ∈ S, ∃ c, N11_4Sdg.Runs Φ.k (sd Φ) w c ∧ c.w.ready ∧ strokePath φ c = wy q ∧ (Z q).d = tidyData φ c := fun q hq => by
    obtain ⟨L, h⟩ := hZ q hq
    rcases L.mode with ⟨h1, -⟩ | ⟨-, -, -, c, h1⟩
    · rw [h] at h1; exact absurd h1 (by decide)
    · exact ⟨c, h1⟩
  have ph : ∀ {h : HField}, Nice Φ.k (sd Φ) w h → ∀ {n}, (pc Φ.k (sd Φ) w h n).done = false → lP φ (sn Φ.k (sd Φ) w n h) = (pc Φ.k (sd Φ) w h n).past.map φ :=
    fun hN n hd => mt_past (hN.st hk hw hd)
  refine ⟨meas_lG, meas_lP cφ, meas_lR cφ, fun _ h => h, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_nice (t := sd Φ) hk hw] with h hN q hq hp
    obtain ⟨c, h1, h2, h3, -⟩ := mode q hq
    obtain ⟨m, a1, a2, a3⟩ := exists_launch hk hw hφ hN h1 h2 (by rw [h3]; exact hp)
    exact ⟨m, a1, a2, by rw [ph hN a1, a3, h3]⟩
  · filter_upwards [ae_nice (t := sd Φ) hk hw] with h hN n m hn hm rn rm e
    rw [ph hN hn, ph hN hm] at e
    exact pic_ne hk hw hφ hN hn rn hm rm e
  · filter_upwards [ae_nice (t := sd Φ) hk hw] with h hN n hn _
    rw [ph hN hn]
    exact N11_1Rep.prefix_map (past_arc hN hk hw _) (cφ.mono (arc_sub hN hk hw))
  · filter_upwards [ae_nice (t := sd Φ) hk hw] with h hN n hn rn q hq e σ
    obtain ⟨L, hμ⟩ := hZ q hq
    obtain ⟨c, h1, h2, h3, h4⟩ := mode q hq
    have rn : (pc Φ.k (sd Φ) w h n).w.ready := rn
    have S := hN.st hk hw hn
    have hF : Fit (sd Φ) (pc Φ.k (sd Φ) w h n).w (sg Φ.k (sd Φ) w h n) := hN.fit n hn rn
    rw [ph hN hn] at e
    obtain ⟨d1, d2⟩ := N11_4Sch.launch_det hk hw hφ h1 h2 (hN.runs hk hw n hn) rn (h3.trans e.symm)
    obtain ⟨w1, w2, w3, w4⟩ := whole_join cφ S hF.walk.start hF.walk.sub
    obtain ⟨p1, p2⟩ := whole_end hk hw cφ hN hn rn
    have eR : lR φ (sn Φ.k (sd Φ) w n h) = (sg Φ.k (sd Φ) w h n).path.map (φ ∘ (pc Φ.k (sd Φ) w h n).chart) := by
      rw [sn_two hN hn rn]; exact lR_eq cφ S hF.walk.start hF.walk.sub
    have cc : ContinuousOn (φ ∘ (pc Φ.k (sd Φ) w h n).chart) (closure half) := cφ.comp S.trav.emb.cont S.trav.emb.maps
    rw [w1, e] at p1 p2
    rw [e] at w2
    rw [eR]
    refine next_of T Sp L (by rw [hμ]; decide) ?_ ?_ w2 p1 ?_ σ
    · rw [h4]
      obtain ⟨h', S'⟩ := N11_4Sdg.runs_st hk hw h1
      exact path_same hF (reg_more (hN.reg n hn rn)).2.2.2.1 S'.ord d1
    · exact simple_pic hF.simple hF.walk.sub cc (hφ.inj.comp S.trav.emb.inj S.trav.emb.maps)
    · rcases p2 with h5 | ⟨r, r1, r2, r3⟩
      · exact Or.inl h5
      · exact Or.inr ⟨r, r1, by rw [(map_facts hF.walk.sub cc).2.1]; exact r2, r3⟩
  · intro c h hR hS hr F ψ mF mψ hψ
    have eP : ∀ a, lP φ (st c, pth a) = c.past.map φ := fun a => mt_past hS
    simp only [eP]
    by_cases hq : qf Φ (c.past.map φ) ∈ S ∧ wy (qf Φ (c.past.map φ)) = c.past.map φ
    · set q := qf Φ (c.past.map φ) with hqd
      obtain ⟨L, hμ⟩ := hZ q hq.1
      obtain ⟨c', h1, h2, h3, h4⟩ := mode q hq.1
      obtain ⟨d1, d2⟩ := N11_4Sch.launch_det hk hw hφ h1 h2 hR hr (h3.trans hq.2)
      have Rd := N11_4Sha.live_ready T Sp.mid Sp.bef Sp.dum Sp.bd L
      have gd : (tidyData φ c').good := h4 ▸ Rd.good
      obtain ⟨h', S'⟩ := N11_4Sdg.runs_st hk hw h1
      have hc : Cls Φ.k (sd Φ) c.w := ⟨hS.ord, fun r hr' => hS.hgt.cum_opp hk hS.ord hr'⟩
      have hprob := StageLaw.isProbabilityMeasure_stageLaw hk.1 hS.ord
      have law : (Z q).d.law Φ.k = (stageLaw Φ.k c.w).map (pic (tidyData φ c')) := by
        rw [h4]
        refine chord_push hk gd hr ?_
        show _ = chordal Φ.k (tidy c'.w)
        rw [d2]; exact (tidy_same hk.1 hS.ord).1.symm
      have mFq : MeasurableSet {x : Curve | (q, x) ∈ F} := measurable_prodMk_left mF
      have e2 : ∫⁻ a, (if (st c, pth a) ∈ {x : Cst × Curve | x.1.2.1.ready} ∧ q ∈ S ∧ wy q = c.past.map φ then ψ q else 0) ∂stageLaw Φ.k c.w = ψ q := by
        rw [lintegral_congr fun a => ite_eq_left ⟨hr, hq.1, hq.2⟩, lintegral_const, measure_univ, mul_one]
      rw [e2, hψ q hq.1, law, Measure.map_apply (meas_pic gd) mFq, ← lintegral_indicator_one (meas_pic gd mFq)]
      refine lintegral_congr_ae ((ae_smp_fit hk hr hc).mono fun a ha => ?_)
      have eR : lR φ (st c, pth a) = pic (tidyData φ c') a := by
        have sub := ha.2.walk.sub
        show _ = N14_4.mapOnTrace (closure half) (φ ∘ c'.chart) (pth a)
        rw [pth_eq ha.1, lR_eq cφ hS ha.2.walk.start sub, N14_4.mapOnTrace_apply sub]
        exact N17_2Chart.map_congr sub fun p hp => congrArg φ (d1 hp).symm
      beta_reduce
      rw [eR]
      by_cases hh : (q, pic (tidyData φ c') a) ∈ F
      · rw [ite_eq_left ⟨hr, hq.1, hq.2, hh⟩]; exact (indicator_of_mem (s := pic (tidyData φ c') ⁻¹' {x | (q, x) ∈ F}) hh (1 : Stage → ℝ≥0∞)).symm
      · rw [ite_eq_right fun h => hh h.2.2.2]; exact (indicator_of_notMem (s := pic (tidyData φ c') ⁻¹' {x | (q, x) ∈ F}) hh (1 : Stage → ℝ≥0∞)).symm
    · refine lintegral_congr fun a => ?_
      rw [ite_eq_right fun h => hq ⟨h.2.1, h.2.2.1⟩, ite_eq_right fun h => hq ⟨h.2.1, h.2.2⟩]

end IGBlueprint.Lib.N11_4Shl
