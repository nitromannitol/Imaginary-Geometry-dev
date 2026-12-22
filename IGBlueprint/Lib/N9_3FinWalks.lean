import IGBlueprint.Lib.N9_3FinPass
import IGBlueprint.Lib.N9_3FinMarks
import IGBlueprint.Lib.N8_1FinSum
import IGBlueprint.Lib.N8_1FinLaw

/-!
# Node 9.3: the shield near an outside point

`shield_bound`: the shield drawn on the side `s` of a middle path is unlikely to come close to a real
point of the other shore, uniformly in the path, in the wall (with bounded size and values) and, after
scaling, in the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont wallChart measurable_fill
  wallChart_spec)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk measurable_bk emb_congr arcH measurable_arcH mvU mvU_valid
  mvU_val inSide_eq_mv)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- What is used of the two passes along `u`: fresh fields and regular stages. -/
structure Two (k : ℝ) (s : Side) (u : Wall) : Prop where
  up : Pass.fresh ((passWord k s u).field k) k (fun _ => ()) (upPass k s u)
  dn : Pass.fresh ((passWord k s u).field k) k (fun h => (upPass k s u h).endHistory)
    (fun h => (upPass k s u h).down)
  meas : AEMeasurable (bothPasses k s u) ((passWord k s u).field k)
  regU : ∀ᵐ h ∂(passWord k s u).field k, Regular (upPass k s u h)
  regD : ∀ᵐ h ∂(passWord k s u).field k, Regular (upPass k s u h).down

theorem cht_congr {f g : SphereMap} (h : Cht f) (he : EqOn g f (closure half)) : Cht g where
  cont := h.cont.congr he
  inj := h.inj.congr he.symm
  up := h.up.congr (he.mono subset_closure).symm
  diff := h.diff.congr fun z hz => by
    show value (g (pt z)) = value (f (pt z))
    rw [he (subset_closure ⟨z, hz, rfl⟩)]

theorem cht_exchange : Cht exchange where
  cont := N17_2Rev.continuous_exchange.continuousOn
  inj := N7_1C.exchange_injective.injOn
  up := N17_2Raw.mapsTo_exchange_half
  diff := by
    have h1 : ∀ z ∈ H, localCoord exchange z = -z⁻¹ := by
      intro z hz
      have h0 : z ≠ 0 := by
        rintro rfl
        exact lt_irrefl (0 : ℝ) hz
      show value (exchange (pt z)) = _
      rw [N17_2Raw.exchange_pt h0]
      show ((-1 : ℝ) : ℂ) * z⁻¹ = _
      push_cast
      ring
    refine DifferentiableOn.congr (fun z hz => ?_) h1
    have h0 : z ≠ 0 := by
      rintro rfl
      exact lt_irrefl (0 : ℝ) hz
    exact (differentiableAt_inv h0).neg.differentiableWithinAt

theorem exchange_rim {s : Side} {p : Sph} (h : p ∈ Rim s.opp) : exchange p ∈ Rim s := by
  rcases rim_cases h with rfl | ⟨x, hx, rfl⟩
  · exact Or.inl N17_2Ends.exchange_pole
  · by_cases h0 : x = 0
    · rw [h0, realPt_zero, N17_2Ends.exchange_pt_zero]
      exact Or.inr (Or.inl rfl)
    · have e : exchange (realPt x) = realPt (-x⁻¹) := by
        show exchange (pt (x : ℂ)) = pt ((-x⁻¹ : ℝ) : ℂ)
        rw [N17_2Raw.exchange_pt (Complex.ofReal_ne_zero.2 h0)]
        push_cast
        ring_nf
      rw [e]
      refine rim_real ?_
      rw [sign_opp] at hx
      have h1 : 0 ≤ (s.sign * -x⁻¹) * (x * x) := by
        have : (s.sign * -x⁻¹) * (x * x) = -s.sign * x := by field_simp
        rw [this]
        exact hx
      exact nonneg_of_mul_nonneg_left h1 (mul_self_pos.2 h0)

/-- The points of the shore of one side are far from a point of the other shore. -/
theorem rim_far {s : Side} {x : ℝ} (hx : x ∈ s.opp.ray) {p : Sph} (hp : p ∈ Rim s) :
    p ∉ pt '' ball (x : ℂ) |x| := by
  rintro ⟨z, hz, e⟩
  rcases rim_cases hp with rfl | ⟨y, hy, rfl⟩
  · exact OnePoint.coe_ne_infty z e
  · have h1 : z = (y : ℂ) := OnePoint.coe_injective e
    rw [h1, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hz
    have h2 : 0 < s.opp.sign * x := hx
    rw [sign_opp] at h2
    cases s
    · simp only [Side.sign] at h2 hy
      rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)] at hz
      linarith
    · simp only [Side.sign] at h2 hy
      rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)] at hz
      linarith

theorem measurable_fillChart (f : BankMap) : Measurable (fillChart f) := by
  have hm : MeasurableSet (closure half : Set Sph) := isClosed_closure.measurableSet
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · have h : (closure half : Set Sph).domRestrict (fillChart f) = f :=
      funext fun z => fill_at f z.2
    rw [h]
    exact f.continuous.measurable
  · have h : (closure half : Set Sph)ᶜ.domRestrict (fillChart f) = fun _ => pole :=
      funext fun z => dite_eq_right z.2
    rw [h]
    exact measurable_const

/-- The outer chart of the second pass as a function of the first arc. -/
def dnMap (s : Side) (f : BankMap) (a : Curve) : BankMap :=
  bk (fillChart f ∘ fillChart (wallChart s.opp a) ∘ exchange)

theorem measurable_dnMap (s : Side) (f : BankMap) : Measurable (dnMap s f) :=
  measurable_bk.comp (Measurable.of_eval fun q =>
    (measurable_fillChart f).comp (measurable_fill s.opp (exchange q)))

theorem inSide_facts {s : Side} {u : Wall} {M : Curve} (hM : Middle M) (hu : u.valid) {n : ℕ}
    {B : ℝ} (hb : u.bounded n B) : (u.inSide (incident M s.sign)).valid ∧
      (u.inSide (incident M s.sign)).bounded n B := by
  obtain ⟨T, h0, hT⟩ := inSide_eq_mv hM s
  rw [hT u hu]
  refine ⟨mvU_valid h0 hu, ?_, fun r hr => ?_⟩
  · show (N8_1Fin.mvM T u.steps).length ≤ n
    unfold N8_1Fin.mvM
    rw [List.length_map]
    exact hb.1
  · have h1 : mvU T u = mvU T u := rfl
    have h2 : (mvU T u).val r = u.val (T.symm r) := by
      rw [← mvU_val T u (T.symm r), T.apply_symm_apply]
    rw [h2]
    refine hb.2 _ ?_
    have h3 : T.symm 0 = 0 := by rw [← h0, T.symm_apply_apply, h0]
    rw [← h3]
    exact T.symm.monotone hr

/-- **The shield near an outside point.** -/
theorem shield_bound {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ {s : Side} {u : Wall} {M : Curve} {x : ℝ}, u.valid →
      u.bounded n B → Middle M → x ∈ s.opp.ray → Two k s (u.inSide (incident M s.sign)) →
      shieldLaw k s u M {d | ¬ Disjoint d.trace (pt '' closedBall (x : ℂ) (η * |x|))} ≤
        ENNReal.ofReal ε := by
  have hN1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hN2 : (0 : ℝ) < ((4 * n + 11 : ℕ) : ℝ) := by positivity
  obtain ⟨η₁, h1, h1', hP1⟩ := pass_bound hk hB (ε := ε / 2 / ((n + 2 : ℕ) : ℝ)) (by positivity)
  obtain ⟨η₂, h2, h2', hP2⟩ := pass_bound hk hB (ε := ε / 2 / ((4 * n + 11 : ℕ) : ℝ)) (by positivity)
  refine ⟨η₂ * η₁, by positivity, by nlinarith, fun {s u M x} hu hb hM hx hT => ?_⟩
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hx0 : 0 < |x| := abs_pos.2 (by rintro rfl; simp [Side.ray] at hx)
  obtain ⟨hv, hb'⟩ := inSide_facts (s := s) hM hu hb
  set r := incident M s.sign with hr
  set u' := u.inSide r with hu'
  set P := (passWord k s u').field k with hPd
  have hProb : IsProbabilityMeasure P := N7_1F.isProb_word k _
  -- the chart of the pocket of the path
  have hS1 := middle_side1 hM s.opp
  rw [opp_opp, ← hr] at hS1
  have hφ : Cht r.chart := hS1.emb.cht
  set f : BankMap := bk r.chart with hf
  have hff : EqOn (fillChart f) r.chart (closure half) := fill_bk hS1.emb.cont
  have hfc : Cht (fillChart f) := cht_congr hφ hff
  have hrim : ∀ p ∈ Rim s, r.chart p ∈ Rim s := by
    intro p hp
    rcases hp with rfl | rfl | hp
    · exact Or.inl hS1.ends.1
    · exact Or.inr (Or.inl hS1.ends.2)
    · have h3 := hS1.base
      rw [Pocket.base, bank, hS1.side, opp_opp] at h3
      exact Or.inr (Or.inr (h3 ▸ mem_image_of_mem _ hp))
  -- the first pass
  have hE1 := hP1 (P := P) (s := s) hT.up (fun _ => rfl) (fun _ => rfl) (e := fun z : Unit => z)
    measurable_id (φ := fun _ => f) measurable_const (A := univ) MeasurableSet.univ (n := n + 2)
    (x := x) (r := |x|) hx0 (by
      filter_upwards [hT.regU] with h hh
      refine ⟨hh, hv, Nat.add_le_add_right hb'.1 2, fun t ht => (le_abs_self _).trans (hb'.2 t ht),
        fun _ => ⟨hfc, fun p hp => ?_⟩⟩
      rw [hff (rim_sub s hp)]
      exact rim_far hx (hrim p hp))
  -- the second pass
  set A : Set Curve := {a | a.trace ⊆ closure half ∧
    Disjoint (img (f, a)).trace (pt '' closedBall (x : ℂ) (η₁ * |x|))} with hA
  have hAm : MeasurableSet A :=
    ((N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet).inter
      ((N4_1.measurableSet_disjoint_trace (isCompact_near x _)).preimage
        (measurable_img.comp (measurable_const.prodMk measurable_id)))
  have hreg : ∀ᵐ h ∂P, (upPass k s u' h).good := by
    filter_upwards [hT.regU] with h hh
    obtain ⟨m, h3, h4⟩ := exists_end (p := upPass k s u' h) hk hv hh
    exact (end_at (p := upPass k s u' h) hk hv hh h3 h4).1
  have hret : ∀ h, (upPass k s u' h).good → Side1 s (upPass k s u' h).arc (upPass k s u' h).retained ∧
      EqOn (fillChart (dnMap s f (upPass k s u' h).arc))
        (r.chart ∘ (upPass k s u' h).retained.chart ∘ exchange) (closure half) := by
    intro h hg
    have hwalk : Walk s (upPass k s u' h).arc := ⟨hg.2.1.1, hg.2.1.2.2, hg.2.2.2.1⟩
    obtain ⟨h3, h4⟩ := side1_incident hwalk hg.2.2.1 hg.2.1.2.1
    refine ⟨h4, ?_⟩
    have h5 : EqOn (fillChart (wallChart s.opp (upPass k s u' h).arc)) (upPass k s u' h).retained.chart
        (closure half) := wallChart_spec h3
    have h6 := h4.emb
    have h7 : EqOn (fillChart f ∘ fillChart (wallChart s.opp (upPass k s u' h).arc) ∘ exchange)
        (r.chart ∘ (upPass k s u' h).retained.chart ∘ exchange) (closure half) := by
      intro q hq
      have h8 := N17_2Raw.mapsTo_exchange hq
      show fillChart f (fillChart _ (exchange q)) = r.chart ((upPass k s u' h).retained.chart (exchange q))
      rw [h5 h8]
      exact hff (h6.maps h8)
    have h8 : ContinuousOn (r.chart ∘ (upPass k s u' h).retained.chart ∘ exchange) (closure half) :=
      ((hφ.comp h6.cht).comp cht_exchange).cont
    exact (fill_bk (h8.congr h7)).trans h7
  have hE2 := hP2 (P := P) (s := s.opp) hT.dn (fun _ => rfl) (fun _ => rfl) (e := arcH) measurable_arcH
    (φ := dnMap s f) (measurable_dnMap s f) hAm (n := 4 * n + 11) (x := x) (r := η₁ * |x|)
    (by positivity) (by
      filter_upwards [hT.regU, hT.regD, hreg] with h h3 h4 h5
      have hrv : (upPass k s u' h).remaining.valid := h5.2.2.2.2.2.2.1.1
      have hrl := remaining_length (p := upPass k s u' h) hk hv h3
      refine ⟨h4, N8_1Fin.flip_valid hrv, ?_, fun t ht => ?_, fun ha => ?_⟩
      · show (upPass k s u' h).remaining.flip.steps.length + 2 ≤ _
        have h6 : (upPass k s u' h).remaining.flip.steps.length =
            (upPass k s u' h).remaining.steps.length := by
          rw [N8_1Fin.flip_eq hrv]; simp
        have h7 : (upPass k s u' h).data.steps.length ≤ n := hb'.1
        rw [h6]
        omega
      · exact (le_abs_self _).trans (flip_val hrv (fun t ht =>
          remaining_val h5 hB (fun t ht => hb'.2 t ht) ht) ht)
      · obtain ⟨h6, h7⟩ := hret h h5
        change (upPass k s u' h).arc ∈ A at ha
        refine ⟨cht_congr ((hφ.comp h6.emb.cht).comp cht_exchange) h7, fun p hp hp' => ?_⟩
        have hpc := rim_sub s.opp hp
        change fillChart (dnMap s f (upPass k s u' h).arc) p ∈ _ at hp'
        rw [h7 hpc] at hp'
        have h8 : (upPass k s u' h).retained.chart (exchange p) ∈ (upPass k s u' h).arc.trace := by
          rcases rim_cases (exchange_rim hp) with h9 | ⟨y, hy, h9⟩
          · rw [h9, h6.ends.2, ← h6.fin]
            exact finish_mem _
          · rw [h9]
            exact h6.right hy
        refine disjoint_left.1 ha.2 ?_ (image_mono ball_subset_closedBall hp')
        rw [img_trace ha.1]
        exact ⟨_, h8, hff (ha.1 h8)⟩)
  -- the shield
  set C := pt '' closedBall (x : ℂ) (η₂ * η₁ * |x|) with hC
  have hCc : IsCompact C := isCompact_near x _
  have hEm : MeasurableSet {d : Curve | ¬ Disjoint d.trace C} :=
    (N4_1.measurableSet_disjoint_trace hCc).compl
  have hgeo : ∀ᵐ h ∂P, (upPass k s u' h).arc.trace ⊆ closure half ∧
      (upPass k s u' h).down.arc.trace ⊆ closure half ∧ (upPass k s u' h).downArc.trace =
        ((upPass k s u' h).retained.chart ∘ exchange) '' (upPass k s u' h).down.arc.trace ∧
      (upPass k s u' h).downArc.trace ⊆ closure half := by
    filter_upwards [hreg, hT.regD] with h h3 h4
    obtain ⟨h6, h7⟩ := hret h h3
    have hrv : (upPass k s u' h).remaining.valid := h3.2.2.2.2.2.2.1.1
    have hdg : (upPass k s u' h).down.good := by
      obtain ⟨m, h8, h9⟩ := exists_end (p := (upPass k s u' h).down) hk (N8_1Fin.flip_valid hrv) h4
      exact (end_at (p := (upPass k s u' h).down) hk (N8_1Fin.flip_valid hrv) h4 h8 h9).1
    have hd : (upPass k s u' h).down.arc.trace ⊆ closure half := hdg.2.1.2.2
    have hda : (upPass k s u' h).downArc.trace =
        ((upPass k s u' h).retained.chart ∘ exchange) '' (upPass k s u' h).down.arc.trace :=
      (map_facts hd (h6.emb.cht.comp cht_exchange).cont).2.2
    refine ⟨h3.2.1.2.2, hd, hda, ?_⟩
    rw [hda]
    rintro _ ⟨q, hq, rfl⟩
    exact h6.emb.maps (N17_2Raw.mapsTo_exchange (hd hq))
  have hmap : shieldLaw k s u M {d | ¬ Disjoint d.trace C} =
      P {h | ¬ Disjoint (shield (img (f, (upPass k s u' h).arc),
        img (f, (upPass k s u' h).downArc))).trace C} := by
    have hshm : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
    let F' : WalkPair → WalkPair := fun ab => (img (f, ab.1), img (f, ab.2))
    have hF' : Measurable F' := (measurable_img.comp (measurable_const.prodMk measurable_fst)).prodMk
      (measurable_img.comp (measurable_const.prodMk measurable_snd))
    have hFF : (fun ab : WalkPair => (ab.1.map r.chart, ab.2.map r.chart)) =ᵐ[P.map (bothPasses k s u')]
        F' := by
      have hcl := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
      have hS : MeasurableSet {ab : WalkPair | ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half} :=
        (measurable_fst hcl).inter (measurable_snd hcl)
      have h3 : ∀ᵐ ab ∂P.map (bothPasses k s u'), ab ∈ {ab : WalkPair | ab.1.trace ⊆ closure half ∧
          ab.2.trace ⊆ closure half} := by
        refine (ae_map_iff hT.meas hS).2 ?_
        filter_upwards [hgeo] with h hh using ⟨hh.1, hh.2.2.2⟩
      have h4 : ∀ {d : Curve}, d.trace ⊆ closure half → d.map r.chart = img (f, d) := fun hd => by
        unfold img
        rw [ite_eq_left hd]
        exact (N17_2Chart.map_congr hd hff).symm
      filter_upwards [h3] with ab hab
      exact Prod.ext (h4 hab.1) (h4 hab.2)
    show ((P.map (bothPasses k s u')).map _).map shield _ = _
    rw [Measure.map_congr hFF, Measure.map_map hshm hF',
      AEMeasurable.map_map_of_aemeasurable (hshm.comp hF').aemeasurable hT.meas,
      Measure.map_apply_of_aemeasurable ((hshm.comp hF').comp_aemeasurable hT.meas) hEm]
    rfl
  rw [hmap]
  have hsum : P {h | ¬ Disjoint (shield (img (f, (upPass k s u' h).arc),
      img (f, (upPass k s u' h).downArc))).trace C} ≤
      ((n + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ε / 2 / ((n + 2 : ℕ) : ℝ)) +
        ((4 * n + 11 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ε / 2 / ((4 * n + 11 : ℕ) : ℝ)) := by
    refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add hE1 hE2))
    filter_upwards [hreg, hgeo] with h h3 ⟨harc, hd, hda, hdas⟩ h5
    obtain ⟨h6, h7⟩ := hret h h3
    obtain ⟨z, hz, hzC⟩ := not_disjoint_iff.1 h5
    have hz1 : z ∈ (img (f, (upPass k s u' h).downArc)).trace := by
      have h8 : z ∈ (img (f, (upPass k s u' h).downArc)).rev.trace := hz
      rwa [N14_1.trace_rev_eq] at h8
    rw [img_trace hdas, hda] at hz1
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hz1
    by_cases ha : (upPass k s u' h).arc ∈ A
    · refine Or.inr ⟨ha, q, hq, ?_⟩
      show fillChart (dnMap s f (upPass k s u' h).arc) q ∈ pt '' closedBall (x : ℂ) (η₂ * (η₁ * |x|))
      rw [h7 (hd hq), ← mul_assoc]
      have h9 : ((upPass k s u' h).retained.chart ∘ exchange) q ∈ closure half :=
        h6.emb.maps (N17_2Raw.mapsTo_exchange (hd hq))
      rw [hff h9] at hzC
      exact hzC
    · refine Or.inl ⟨mem_univ _, ?_⟩
      have h8 : ¬ Disjoint (img (f, (upPass k s u' h).arc)).trace
          (pt '' closedBall (x : ℂ) (η₁ * |x|)) := fun h9 => ha ⟨harc, h9⟩
      rw [img_trace harc, not_disjoint_iff] at h8
      obtain ⟨_, ⟨q', hq', rfl⟩, h9⟩ := h8
      exact ⟨q', hq', h9⟩
  refine hsum.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

end IGBlueprint.Lib.N9_3Fin
