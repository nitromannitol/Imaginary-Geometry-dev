import IGBlueprint.Lib.N6_3Reg
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N17_2

/-!
# Node 6.3: charts keeping the target, tested on curves from the target (`hgerm`)

The explicit chart identifies `z` with `z̄`, so pulling back a germ set by it gives a germ set
only among curves from the target. Both laws in the terminal identification charge only such
curves:
* a reversed chord of a legal word starts at `pole` (`ae_finish_legal`, `start_rev`);
* the terminal reference, an exchanged adjacent chord, starts at `pole` (`ae_start_termRef`).

So the restart route goes through with the germ condition tested on `S0 = {c | c.start = pole}`
(`KeepsTarget0`, `chart_ident0`, `hker_run0`, `n6_3_of_read_run0`).

For curves from `pole`, a chart that fixes `pole` and sends no other point to it moves stubs to
stubs (`stub_map`): `(c.map f).stub r' = ((c.stub r).map f).stub r'` for small `r'`
(`proper_of`). So the germ half of `hgerm` holds for every such chart (`germ_pole`), in
particular along runs for the explicit chart (`germ_run`). The node then needs only `hid` and
the null half (`n6_3_of_hid_null`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.StageMarkov

local notation "I" => unitInterval

/-! ### Curves from the target -/

/-- The curves from the target. -/
def S0 : Set Curve := {c | c.start = pole}

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem measurableSet_S0 : MeasurableSet S0 :=
  N4_3Start.continuous_start.measurable (measurableSet_singleton pole)

end

theorem start_rev (c : Curve) : c.rev.start = c.finish := by
  rw [N17_2Rev.rev_eq, N4_3Rep.start_ofRaw, N17_2Rev.revRaw_apply, unitInterval.symm_zero]
  have h := N1_2.run_eq_rep c 1
  exact h.symm

theorem start_stub (c : Curve) (r : ℝ) : (c.stub r).start = c.start := by
  show (c.through _).start = _
  rw [N37_3.through_eq, N4_3Rep.start_ofRaw, start_eq_rep]
  show c.rep (N37_3.scaleMap (c.firstTime _) 0) = c.rep 0
  congr 1
  apply Subtype.ext
  show ((projIcc 0 1 zero_le_one (c.firstTime _ * 0) : I) : ℝ) = 0
  rw [mul_zero, projIcc_left]

/-- A reversed chord of a legal word starts at the target. -/
theorem ae_finish_legal {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, c.finish = pole := by
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  have hch := chordal_eq_raw hk hw.1 hR
  have hlife := life_eq_top_of_legal hw hR
  obtain ⟨hXm, -, hae⟩ := hR
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [hch]
  refine (ae_map_iff hmeas.aemeasurable N15_3.measurableSet_finish_pole).2 ?_
  filter_upwards [hlife, hae] with ω hl hfg
  exact N15_2.finish_of_life hfg.2 hl

/-- The terminal reference starts at the target. -/
theorem ae_start_termRef {k : ℝ} (hk : 0 < k) (u v : ℝ) :
    ∀ᵐ c ∂termRef k u v, c ∈ S0 := by
  have hs := N4_3Start.ae_start hk (ordered_adjacent u v)
    (PathMeasurable.aemeasurable_path hk (ordered_adjacent u v))
  show ∀ᵐ c ∂(adjLaw k u v).map (fun c : Curve => c.map exchange), c ∈ S0
  have e0 : (fun c : Curve => c.map exchange) = N1_1.cmap iso_exchange :=
    funext (N1_1.map_eq_cmap iso_exchange)
  rw [e0]
  refine (ae_map_iff (N1_1.measurable_cmap iso_exchange).aemeasurable measurableSet_S0).2 ?_
  filter_upwards [hs] with c hc
  show (N1_1.cmap iso_exchange c).start = pole
  rw [start_cmap, hc]
  have e : realPt 0 = pt 0 := by simp [realPt]
  rw [e, exchange_zero]

/-! ### The route tested on curves from the target -/

/-- **A chart keeping the target, tested on curves from the target.** -/
def KeepsTarget0 (k u v : ℝ) (f : SphereMap) : Prop :=
  Continuous f ∧ ∀ G, Germ stubSeq G →
    Germ stubSeq (S0 ∩ (fun c : Curve => c.map f) ⁻¹' G) ∧
    (termRef k u v G = 0 → termRef k u v ((fun c : Curve => c.map f) ⁻¹' G) = 0)

theorem chart_ident0 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) {w' : Word}
    (hw' : w'.legal) (hid : TermIdent k w') (hL : w'.total .left = w.total .left)
    (hR : w'.total .right = w.total .right) {f : SphereMap}
    (hf : KeepsTarget0 k (w.total .right) (w.total .left) f) (G : Set Curve)
    (hG : Germ stubSeq G) :
    chordal k w' ((fun x : Curve => x.rev.map f) ⁻¹' G) =
      termRef k (w.total .right) (w.total .left) G := by
  obtain ⟨hfc, hft⟩ := hf
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw'.1
  haveI := isProbabilityMeasure_ref (a := w.total .right) (b := w.total .left) hk.1
  have h01 := zeroOne_exchange fun T hT =>
    adj_germ_zeroOne k _ _ hk.1 (total_gt hw .right) (total_gt hw .left) T hT
  have hm : Measurable fun x : Curve => x.rev.map f :=
    (N61_1.measurable_cmap hfc).comp N17_2Rev.continuous_rev.measurable
  haveI : IsProbabilityMeasure ((chordal k w').map fun x : Curve => x.rev.map f) :=
    inferInstance
  have hval : ∀ G, Germ stubSeq G → ((chordal k w').map fun x : Curve => x.rev.map f) G =
      termRef k (w.total .right) (w.total .left) ((fun c : Curve => c.map f) ⁻¹' G) := by
    intro G hG
    have hGf := (hft G hG).1
    rw [Measure.map_apply hm (germ_measurable (measurable_stub _) hG)]
    have e1 : chordal k w' ((fun x : Curve => x.rev.map f) ⁻¹' G) =
        chordal k w' (Curve.rev ⁻¹' (S0 ∩ (fun c : Curve => c.map f) ⁻¹' G)) := by
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [ae_finish_legal hk.1 hw'] with c hc
      simp only [mem_preimage, mem_inter_iff, S0, mem_setOf_eq, start_rev, hc, true_and]
    have e2 : termRef k (w.total .right) (w.total .left) (S0 ∩ (fun c : Curve => c.map f) ⁻¹' G) =
        termRef k (w.total .right) (w.total .left) ((fun c : Curve => c.map f) ⁻¹' G) := by
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [ae_start_termRef hk.1 (w.total .right) (w.total .left)] with c hc
      simp only [mem_inter_iff, hc, true_and]
    rw [e1, hid _ hGf, hL, hR, e2]
  have h := eq_of_null h01 (fun G hG h0 => by rw [hval G hG]; exact (hft G hG).2 h0) G hG
  rw [← h, Measure.map_apply hm (germ_measurable (measurable_stub _) hG)]

theorem hker_run0 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) {t : ℝ≥0} (ht : 0 < t)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hlegal : ∀ᵐ a ∂stageLaw k w, (t : ℝ≥0∞) < a.life → (a.reword w t).legal)
    (Θ : Stage → Curve → Curve)
    (hchart : RunAe k w fun a => ∃ f : SphereMap,
      KeepsTarget0 k (w.total .right) (w.total .left) f ∧ ∀ x, Θ a x = x.rev.map f) :
    RunAe k w fun a => ∀ G, Germ stubSeq G →
      rker hk.1 w t a (Θ a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G := by
  refine ((((RunAe.of_ae hlife).and (RunAe.of_ae hlegal)).and hchart).and
    (RunAe.of_ae (ae_rker hk.1 hw.1 ht))).mono ?_
  rintro a ⟨⟨⟨hl, hleg⟩, hch⟩, hr⟩ G hG
  have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  obtain ⟨f, hf, hΘ⟩ := hch
  have e : Θ a = fun x : Curve => x.rev.map f := funext hΘ
  rw [← hr htl, e]
  exact chart_ident0 k w hk hw (hleg htl) (hid _ (hleg htl)) (total_reword a w t .left)
    (total_reword a w t .right) hf G hG

theorem n6_3_of_read_run0 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (Θ : ℝ≥0 → Stage → Curve → Curve)
    (hΘ : ∀ t : ℝ≥0, 0 < t →
      Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => Θ t p.1 p.2)
    (hpath : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ Θ t a (rpath w t a) ∈ G))
    (hchart : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∃ f : SphereMap,
      KeepsTarget0 k (w.total .right) (w.total .left) f ∧ ∀ x, Θ t a x = x.rev.map f) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  have hlife := ae_life_legal hk.1 hw
  refine n6_3_of_term k w hk hw fun N E hE hs => ?_
  have ht : 0 < (rad N ^ 2).toNNReal := Real.toNNReal_pos.2 (pow_pos (rad_pos N) 2)
  exact hterm_run k w hk hw N ht le_rfl hlife (Θ _) (hΘ _ ht) (hpath _ ht)
    (hker_run0 k w hk hw ht hlife hid (ae_legal_reword hk.1 hw _ hlife) (Θ _)
      (hchart _ ht)) E hE hs

/-! ### Stubs of mapped curves from the target -/

theorem continuous_sdist_map {f : Sph → Sph} (hf : Continuous f) (y : Sph) :
    Continuous fun x : Sph => sdist y (f x) :=
  CurveRepMeasurable.continuous_sdist.comp (continuous_const.prodMk hf)

/-- A chart that sends no point but `pole` to `pole` keeps a small ball inside a given one. -/
theorem proper_of {f : SphereMap} (hf : Continuous f) (hp : ∀ x, f x = pole → x = pole)
    {r : ℝ} (hr : 0 < r) : ∃ r' > 0, ∀ x, sdist pole (f x) < r' → sdist pole x < r := by
  have hK : IsCompact (outside pole r) := (isClosed_outside pole r).isCompact
  have hg : Continuous fun x => sdist pole (f x) := continuous_sdist_map hf pole
  rcases (outside pole r).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    by_contra h
    have hx : x ∈ outside pole r := by rw [outside_eq]; exact not_lt.1 h
    rw [he] at hx
    exact hx
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
    have hpos : 0 < sdist pole (f x₀) := by
      rcases (IGBlueprint.Lib.sdist_nonneg pole (f x₀)).lt_or_eq with h | h
      · exact h
      · have h1 : pole = f x₀ := N1_2.eq_of_sdist_eq_zero h.symm
        have h2 := hp x₀ h1.symm
        rw [outside_eq, mem_setOf_eq, h2, CurveBorel.sdist_self] at hx₀
        linarith
    refine ⟨_, hpos, fun x hx => ?_⟩
    by_contra h
    have hxK : x ∈ outside pole r := by rw [outside_eq]; exact not_lt.1 h
    have hle : sdist pole (f x₀) ≤ sdist pole (f x) := isMinOn_iff.1 hmin x hxK
    exact absurd hle (not_le.2 hx)

/-- **Stubs of a mapped curve from the target.** -/
theorem stub_map {f : SphereMap} (hf : Continuous f) (hp : f pole = pole) {r r' : ℝ}
    (hr' : 0 < r') (hprop : ∀ x, sdist pole (f x) < r' → sdist pole x < r) {c : Curve}
    (hc : c.start = pole) : (c.map f).stub r' = ((c.stub r).map f).stub r' := by
  set p := c.rep with hpdef
  have hc' : Curve.ofRaw p = c := N17_2Chart.ofRaw_rep c
  have hp0 : p 0 = pole := by rw [← start_eq_rep]; exact hc
  have hmap : ∀ q : RawCurve, (Curve.ofRaw q).map f =
      Curve.ofRaw (N17_2Chart.comp f q (K := univ) hf.continuousOn fun _ => mem_univ _) :=
    fun q => N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hf.continuousOn
  by_cases hex : ∃ u, p u ∈ outside pole r
  · obtain ⟨σ, hσ, hmin⟩ := exists_first_raw p (isClosed_outside pole r) hex
    have hσr : r ≤ sdist pole (p σ) := by rw [outside_eq] at hσ; exact hσ
    have hne : p σ ≠ p 0 := fun h => by
      rw [h, hp0, CurveBorel.sdist_self] at hσr
      have := hprop pole (by rw [hp, CurveBorel.sdist_self]; exact hr')
      rw [CurveBorel.sdist_self] at this
      linarith
    have hσpos : 0 < (σ : ℝ) := by
      rcases eq_or_lt_of_le σ.2.1 with h | h
      · exact absurd (by rw [show σ = 0 from Subtype.ext h.symm]) hne
      · exact h
    have hstub : c.stub r = Curve.ofRaw (N6_3.cutR p σ) := by
      rw [← hc']
      show (Curve.ofRaw p).through (outside (Curve.ofRaw p).start r) = _
      rw [N4_3Rep.start_ofRaw, hp0]
      exact through_ofRaw (clock_pos_of_ne hne) hσ hmin
    set q := N17_2Chart.comp f (N6_3.cutR p σ) (K := univ) hf.continuousOn fun _ => mem_univ _
      with hq
    -- the clock `u ↦ min (u / σ) 1`
    set χ : I → I := fun u => projIcc 0 1 zero_le_one ((u : ℝ) / σ) with hχ
    have hχc : Continuous χ :=
      continuous_projIcc.comp (continuous_subtype_val.div_const _)
    have hχm : Monotone χ := fun u u' h =>
      monotone_projIcc zero_le_one (div_le_div_of_nonneg_right h hσpos.le)
    have hχ0 : χ 0 = 0 := by
      show projIcc 0 1 zero_le_one (((0 : I) : ℝ) / σ) = 0
      simp
    have hχ1 : χ 1 = 1 := by
      show projIcc 0 1 zero_le_one (((1 : I) : ℝ) / σ) = 1
      rw [projIcc_of_right_le _ (by rw [Set.Icc.coe_one, le_div_iff₀ hσpos, one_mul]; exact σ.2.2)]
      rfl
    set p₂ : RawCurve := q.comp ⟨χ, hχc⟩ with hp₂
    have hq2 : Curve.ofRaw p₂ = Curve.ofRaw q :=
      ofRaw_comp_mono hχc hχm hχ0 hχ1 fun _ => rfl
    have heq : ∀ u ≤ σ, (N17_2Chart.comp f p (K := univ) hf.continuousOn fun _ => mem_univ _) u =
        p₂ u := by
      intro u hu
      show f (p u) = f (p (N2_9.tmul σ (χ u)))
      congr 2
      apply Subtype.ext
      have hle : (u : ℝ) / σ ≤ 1 := (div_le_one hσpos).2 hu
      show (u : ℝ) = σ * (projIcc 0 1 zero_le_one ((u : ℝ) / σ) : ℝ)
      rw [projIcc_of_mem _ ⟨div_nonneg u.2.1 hσpos.le, hle⟩]
      field_simp
    have hhit : r' ≤ sdist (f (p 0)) (f (p σ)) := by
      rw [hp0, hp]
      by_contra h
      exact absurd (hprop _ (not_le.1 h)) (not_lt.2 hσr)
    have hs := stub_congr hr' heq ⟨σ, le_rfl, by
      show r' ≤ sdist (f (p 0)) (f (p σ))
      exact hhit⟩
    rw [hstub, hmap, ← hq, ← hq2, ← hs, ← hmap, hc']
  · have hall : ∀ u : I, c.rep u ∉ outside c.start r := by
      intro u hu
      rw [hc] at hu
      exact hex ⟨u, hu⟩
    have h1 : c.stub r = c := by
      rw [stub_eq, N2_9.firstTime_eq_one hall]
      exact N1_1.part_zero_one c
    rw [h1]

/-- **The germ half of `hgerm`**, for every chart that fixes the target and sends no other
point to it. -/
theorem germ_pole {f : SphereMap} (hf : Continuous f) (hp : f pole = pole)
    (hp' : ∀ x, f x = pole → x = pole) (G : Set Curve) (hG : Germ stubSeq G) :
    Germ stubSeq (S0 ∩ (fun c : Curve => c.map f) ⁻¹' G) := by
  intro M
  obtain ⟨r', hr', hprop⟩ := proper_of hf hp' (rad_pos M)
  obtain ⟨M', hM'⟩ := exists_nat_one_div_lt hr'
  have hprop' : ∀ x, sdist pole (f x) < rad M' → sdist pole x < rad M := fun x hx =>
    hprop x (lt_trans hx hM')
  obtain ⟨B, hB, hBG⟩ := MeasurableSpace.measurableSet_comap.1 (hG M')
  refine MeasurableSpace.measurableSet_comap.2
    ⟨S0 ∩ (fun y : Curve => (y.map f).stub (rad M')) ⁻¹' B,
      measurableSet_S0.inter ((measurable_stub _).comp (N61_1.measurable_cmap hf) hB), ?_⟩
  ext c
  simp only [mem_preimage, mem_inter_iff, S0, mem_setOf_eq, stubSeq, start_stub]
  rw [← hBG]
  simp only [mem_preimage, stubSeq]
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, by rw [stub_map hf hp (rad_pos M') hprop' hc]; exact h⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, by rw [← stub_map hf hp (rad_pos M') hprop' hc]; exact h⟩

/-- Along runs the explicit chart has the germ half. -/
theorem germ_run {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.legal) {t : ℝ≥0} (ht : 0 < t) :
    RunAe k w fun a => ∀ G, Germ stubSeq G → Germ stubSeq
      (S0 ∩ (fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) := by
  refine (uzChart_cont_run hk hw ht).mono fun a hc G hG => germ_pole hc rfl (fun x hx => ?_) G hG
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact absurd hx (OnePoint.coe_ne_infty _)

/-- **Node 6.3 from the target identification and the null half of the germ invariance.** -/
theorem n6_3_of_hid_null (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hnull : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      termRef k (w.total .right) (w.total .left) G = 0 →
        termRef k (w.total .right) (w.total .left)
          ((fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) = 0) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_read_run0 k w hk hw hid regRead (fun _ ht => measurable_regRead w ht)
    (fun _ ht => ((hpath_run hk.1 hw ht).and (regRead_run hk.1 hw ht)).mono fun _ h G hG => by
      rw [h.2]
      exact h.1 G hG)
    (fun t ht => ((((uzChart_cont_run hk.1 hw ht).and (germ_run hk.1 hw ht)).and
      (hnull t ht)).and (regRead_run hk.1 hw ht)).mono fun _ h =>
        ⟨_, ⟨h.1.1.1, fun G hG => ⟨h.1.1.2 G hG, h.1.2 G hG⟩⟩, fun x => by rw [h.2]; rfl⟩)

end IGBlueprint.Lib.N6_3
