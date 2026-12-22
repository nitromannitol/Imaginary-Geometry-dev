import IGBlueprint.Lib.N39_2FinOne

/-!
# Node 39.2: the assembly

`n39_2_of_steps`: the frozen statement from the four steps of `N39_2FinDefs`. The law of the test in the ring `A` and the law of
the test in the plane are equivalent (25.2, on the ring `V`), so a good fork has positive probability in `A`, and on a smaller
event the density is bounded, which gives the one-point bound.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

theorem mem_base {A : RingDomain} {z : ℂ} : z ∈ points A.base ↔ A.lo < ‖z‖ ∧ ‖z‖ < A.hi := by
  have ho : IsOpen {z : ℂ | ‖z - 0‖ ∈ Ioo (1 * A.lo) (1 * A.hi)} := isOpen_Ioo.preimage (by fun_prop)
  change z ∈ interior {z : ℂ | ‖z - 0‖ ∈ Ioo (1 * A.lo) (1 * A.hi)} ↔ _
  rw [ho.interior_eq]
  simp

/-- The pinned local field in a ring and in the plane have equivalent laws. -/
theorem loc_equiv {U V : Window} (hU : Greenian U) (hV : insideCompactly V U) :
    Equivalent ((gffLaw U 0).map ((Gauge.turns (sd 2).r).localize V))
      ((plaw (sd 2)).map ((Gauge.turns (sd 2).r).localize V)) := by
  have hr := r_pos
  have h1 := N25_2.clause_one (g := .turns (sd 2).r) hr hU (m := 0) (fun _ _ => InnerProductSpace.harmonicAt_const 0) hV
  have hne : (points V).Nonempty ∨ ¬ (points V).Nonempty := em _
  have hLp : Measurable ((Gauge.turns (sd 2).r).localize V : PlaneField → Fld V) := by
    rcases hne with h | h
    · exact (N25_2Pin.measurable_pin (g := .turns (sd 2).r) h hr).comp (N2_3R.measurable_restrictField le_top)
    · have := N25_2.subsingleton_fld h
      exact measurable_of_subsingleton_codomain _
  have h7 : (plaw (sd 2)).map ((Gauge.turns (sd 2).r).localize V) = (Gauge.turns (sd 2).r).planeLaw V := by
    unfold plaw
    rw [N28_3.plane_background_law (good hk2), Measure.map_map hLp (N21_2.measurable_rep hr)]
    rfl
  rw [h7]; exact h1

section Law

variable {ob : ℂ × Patch → Option Fork} {W B : Window} {σ : Measure ℂ}

/-- The law of the test for the field `μ`. -/
def tlaw (ob : ℂ × Patch → Option Fork) (W : Window) (σ : Measure ℂ) {B : Window} (μ : Measure (Fld B)) : Measure TrialRecord :=
  (σ.prod μ).map fun x => (x.1, tst ob W x.1 x.2)

theorem tlaw_loc (hm : Measurable ob) (hW0 : (points W).Nonempty)
    (hmod : ∀ (z : ℂ) (W : Window) (h h' : Fld W), reduceField (sd 2).r h = reduceField (sd 2).r h' →
      ob (z, ⟨W, h⟩) = ob (z, ⟨W, h'⟩)) (hW : W ≤ B) (μ : Measure (Fld B)) [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] :
    tlaw ob W σ μ = tlaw ob W σ (μ.map ((Gauge.turns (sd 2).r).localize W)) := by
  have hL : Measurable ((Gauge.turns (sd 2).r).localize W : Fld B → Fld W) :=
    (N25_2Pin.measurable_pin (g := .turns (sd 2).r) hW0 r_pos).comp (N2_3R.measurable_restrictField hW)
  have h1 : σ.prod (μ.map ((Gauge.turns (sd 2).r).localize W)) =
      (σ.prod μ).map (Prod.map id ((Gauge.turns (sd 2).r).localize W)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hL, Measure.map_id]
  unfold tlaw
  rw [h1, Measure.map_map (measurable_fst.prodMk (measurable_tst hm le_rfl)) (measurable_id.prodMap hL)]
  congr 1
  funext x
  exact Prod.ext rfl (tst_pin r_pos hW0 hmod hW x.1 x.2)

theorem tlaw_ac (hm : Measurable ob) {μ ν : Measure (Fld W)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure σ] (h : μ ≪ ν) : tlaw ob W σ μ ≪ tlaw ob W σ ν :=
  (Measure.AbsolutelyContinuous.rfl.prod h).map (measurable_fst.prodMk (measurable_tst hm le_rfl))

theorem tlaw_apply (hm : Measurable ob) (hW : W ≤ B) (μ : Measure (Fld B)) [IsProbabilityMeasure μ] {S : Set TrialRecord}
    (hS : MeasurableSet S) : tlaw ob W σ μ S = ∫⁻ z, μ {h | (z, tst ob W z h) ∈ S} ∂σ := by
  have h1 : Measurable fun x : ℂ × Fld B => (x.1, tst ob W x.1 x.2) := measurable_fst.prodMk (measurable_tst hm hW)
  unfold tlaw
  rw [Measure.map_apply h1 hS, Measure.prod_apply (h1 hS)]
  rfl

end Law

theorem ite_congr_dec {α : Type} {p : Prop} {i j : Decidable p} (a b : α) : @ite α p i a b = @ite α p j a b := by
  congr

/-- A Borel set of pairs, with the second entry marked. -/
theorem meas_opt_fib {S : Set (ℂ × Fork)} (hS : MeasurableSet S) :
    MeasurableSet {x : TrialRecord | x.2 ∈ some '' {Y | (x.1, Y) ∈ S}} := by
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic t ht =>
    obtain ⟨A, hA, B, hB, rfl⟩ := ht
    convert (measurable_fst (show MeasurableSet A from hA)).inter (measurable_snd (meas_some_image (show MeasurableSet B from hB))) using 1
    ext ⟨z, o⟩
    constructor
    · rintro ⟨Y, ⟨h1, h2⟩, h3⟩; exact ⟨h1, Y, h2, h3⟩
    · rintro ⟨h1, Y, h2, h3⟩; exact ⟨Y, ⟨h1, h2⟩, h3⟩
  | compl t _ ih =>
    convert ih.compl.inter (measurable_snd (meas_none.compl)) using 1
    ext ⟨z, o⟩
    cases o with
    | none => simp
    | some Y => simp
  | iUnion f _ _ ih =>
    convert MeasurableSet.iUnion ih using 1
    ext ⟨z, o⟩
    cases o with
    | none => simp
    | some Y => simp

theorem meas_geo {G : Set Fork} (hG : MeasurableSet G) (z₀ : ℂ) (ρ : ℝ) :
    MeasurableSet {x : TrialRecord | x.1 ∈ ball z₀ ρ ∧ x.2 ∈ some '' {Y | trF (z₀ - x.1) Y ∈ G}} := by
  have h1 : MeasurableSet {x : ℂ × Fork | trF (z₀ - x.1) x.2 ∈ G} :=
    (measurable_trF.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)) hG
  refine (measurable_fst measurableSet_ball).inter ?_
  exact meas_opt_fib h1

/-- **The assembly.** -/
theorem n39_2_of_steps (h1 : ReaderStep) (h2 : WallStep) (h3 : PocketStep) (h4 : PointStep) :
    ∀ θ : ℝ, ∃ d : AnnularTrial, d.setup θ ∧ d.onePoint := by
  intro θ
  obtain ⟨b, hb, z₀, T, lo, hi, G, hlo, hz1, hz2, hGm, hG, F, hF, hpos⟩ := h3 θ
  obtain ⟨ob, hob⟩ := h1 (ang θ b) T
  set η : ℝ := (lo - 1) / 8 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hlo' : lo = 1 + 8 * η := by rw [hη]; ring
  let V : RingDomain := ⟨lo - η, hi + η⟩
  let A : RingDomain := ⟨lo - 2 * η, hi + 2 * η⟩
  let O : RingDomain := ⟨lo - 3 * η, hi + 3 * η⟩
  have hlh : lo < hi := hz1.trans hz2
  -- the records with a good fork
  let geo : Set TrialRecord := {x | x.1 ∈ ball z₀ (η / 2) ∧ x.2 ∈ some '' {Y | trF (z₀ - x.1) Y ∈ G}}
  have hgm : MeasurableSet geo := meas_geo hGm z₀ (η / 2)
  have hgeo : ∀ z Y, (z, some Y) ∈ geo ↔ z ∈ ball z₀ (η / 2) ∧ trF (z₀ - z) Y ∈ G := fun z Y =>
    and_congr_right fun _ => ⟨fun ⟨Y', h, e⟩ => Option.some_injective _ e ▸ h, fun h => ⟨Y, h, rfl⟩⟩
  -- a fork whose translate is in G
  have hback : ∀ z ∈ ball z₀ (η / 2), ∀ Y, trF (z₀ - z) Y ∈ G → Good z T Y ∧ Y.union ⊆ points V.base := by
    intro z hz Y hY
    obtain ⟨g1, g2⟩ := hG _ hY
    have hz' : ‖z - z₀‖ < η / 2 := by rwa [mem_ball, dist_eq_norm] at hz
    have e1 : trF (z - z₀) (trF (z₀ - z) Y) = Y := by
      rw [trF_trF, show z₀ - z + (z - z₀) = 0 by ring, trF_zero]
    constructor
    · have g3 := good_tr (a := z - z₀) g1 (fun v hv => (g2 hv).1) (by linarith)
      rwa [e1, add_sub_cancel] at g3
    · intro v hv
      rw [← e1, union_tr] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      have h5 := g2 hw
      refine mem_base.2 ⟨?_, ?_⟩
      · change lo - η < _
        have := norm_sub_le (w + (z - z₀)) (z - z₀)
        rw [add_sub_cancel_right] at this
        linarith [h5.1]
      · change _ < hi + η
        linarith [norm_add_le w (z - z₀), h5.2]
  have hVAm : V.base ≤ A.base := fun v hv => by
    have := mem_base.1 hv
    exact mem_base.2 ⟨by change lo - 2 * η < _; have : lo - η < ‖v‖ := this.1; linarith,
      by change _ < hi + 2 * η; have : ‖v‖ < hi + η := this.2; linarith⟩
  have hclV : closure (points V.base) ⊆ {v | lo - η ≤ ‖v‖ ∧ ‖v‖ ≤ hi + η} := by
    refine closure_minimal (fun v hv => ?_) ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    have := mem_base.1 hv
    exact ⟨this.1.le, this.2.le⟩
  have hbd : ∀ R : RingDomain, Bornology.IsBounded (points R.base) := fun R =>
    isBounded_iff_forall_norm_le.2 ⟨R.hi, fun v hv => (mem_base.1 hv).2.le⟩
  have hin : insideCompactly V.base A.base := by
    refine ⟨(hbd V).isCompact_closure, fun v hv => ?_⟩
    have := hclV hv
    exact mem_base.2 ⟨by change lo - 2 * η < _; linarith [this.1], by change _ < hi + 2 * η; linarith [this.2]⟩
  have hV0 : (points V.base).Nonempty := ⟨z₀, mem_base.2 ⟨by change lo - η < _; linarith, by change _ < hi + η; linarith⟩⟩
  have hVc : (points V.base)ᶜ.Nonempty := ⟨0, fun h => by
    have h' : lo - η < ‖(0 : ℂ)‖ := (mem_base.1 h).1
    rw [norm_zero] at h'
    linarith⟩
  have hAG : Greenian A.base := ⟨hV0.mono hVAm, LQGMetric.zbAdmissible_of_isBounded (hbd A)⟩
  have hr := r_pos
  have i0 := sig_prob z₀ (half_pos hη0)
  have i1 : IsProbabilityMeasure (plaw (sd 2)) := isProb_plaw (good hk2)
  have i2 : IsProbabilityMeasure (gffLaw A.base 0) :=
    N25_2.isProbabilityMeasure_gffLaw hAG.2 (m := 0)
      (continuousOn_const.locallyIntegrableOn A.base.isOpen.measurableSet)
  have hmA : Measurable ((Gauge.turns (sd 2).r).localize V.base : Fld A.base → Fld V.base) :=
    (N25_2Pin.measurable_pin (g := .turns (sd 2).r) hV0 hr).comp (N2_3R.measurable_restrictField hVAm)
  have hmP : Measurable ((Gauge.turns (sd 2).r).localize V.base : PlaneField → Fld V.base) :=
    (N25_2Pin.measurable_pin (g := .turns (sd 2).r) hV0 hr).comp (N2_3R.measurable_restrictField le_top)
  have i3 : IsProbabilityMeasure ((gffLaw A.base 0).map ((Gauge.turns (sd 2).r).localize V.base)) :=
    (Measure.isProbabilityMeasure_map_iff hmA.aemeasurable).2 i2
  have i4 : IsProbabilityMeasure ((plaw (sd 2)).map ((Gauge.turns (sd 2).r).localize V.base)) :=
    (Measure.isProbabilityMeasure_map_iff hmP.aemeasurable).2 i1
  set MA := tlaw ob V.base (sig z₀ (η / 2)) (gffLaw A.base 0) with hMA
  set MP := tlaw ob V.base (sig z₀ (η / 2)) (plaw (sd 2)) with hMP
  have hle := loc_equiv hAG hin
  have hac1 : MA ≪ MP := by
    rw [hMA, hMP, tlaw_loc hob.meas hV0 hob.mod hVAm, tlaw_loc hob.meas hV0 hob.mod le_top]
    exact tlaw_ac hob.meas hle.1
  have hac2 : MP ≪ MA := by
    rw [hMA, hMP, tlaw_loc hob.meas hV0 hob.mod hVAm, tlaw_loc hob.meas hV0 hob.mod le_top]
    exact tlaw_ac hob.meas hle.2
  have hmt : Measurable fun x : ℂ × PlaneField => (x.1, tst ob V.base x.1 x.2) :=
    measurable_fst.prodMk (measurable_tst hob.meas le_top)
  have i5 : IsFiniteMeasure MP := Measure.isFiniteMeasure_map _ _
  have i6 : IsFiniteMeasure MA := Measure.isFiniteMeasure_map _ _
  have hMPpos : MP geo ≠ 0 := by
    intro h0
    have h5 : (sig z₀ (η / 2)).prod (plaw (sd 2)) {x | (x.1, tst ob V.base x.1 x.2) ∈ geo} = 0 := by
      rw [hMP, tlaw, Measure.map_apply hmt hgm] at h0
      exact h0
    obtain ⟨z, hz1, hz2⟩ := ((Measure.measure_ae_null_of_prod_null h5).and (sig_mem z₀ (η / 2))).exists
    have h6 := pf_pos (F := F) (a := ang θ b) (T := T) (G := G) z z₀ hpos
    refine h6.ne' (measure_mono_null_ae ?_ hz1)
    filter_upwards [ae_tst_plane hob hF hVc z] with g hg hgG
    have h7 := hback z hz2 _ hgG
    change (z, tst ob V.base z g) ∈ geo
    rw [hg, ite_eq_left h7.2]
    exact (hgeo _ _).2 ⟨hz2, hgG⟩
  have hMApos : 0 < MA geo := pos_iff_ne_zero.2 fun h => hMPpos (hac2 h)
  obtain ⟨G', hG'g, hG'm, hG'p, K, hK, hKN⟩ := exists_thin hac1 hgm hMApos
  let d : AnnularTrial := ⟨V, A, O, z₀, η / 2, b, fun _ => T, ob, geo, G'⟩
  refine ⟨d, ?_, ?_⟩
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, half_pos hη0, ?_, hb, hob.meas, hob.off,
      hgm, hG'm, hG'g, ?_, ?_⟩
    any_goals (simp only [d, V, A, O]; linarith)
    · refine closure_ball_subset_closedBall.trans fun v hv => ?_
      rw [mem_closedBall, dist_eq_norm] at hv
      change ‖v - z₀‖ ≤ η / 2 at hv
      refine mem_base.2 ⟨?_, ?_⟩
      · change lo - η < _
        have := norm_sub_norm_le z₀ v
        rw [norm_sub_rev] at this
        linarith
      · change _ < hi + η
        have := norm_sub_norm_le v z₀
        linarith
    · rintro ⟨z, o⟩ ⟨hz, Y, hY, rfl⟩
      have := hback z hz Y hY
      exact ⟨hz, Y, rfl, this.1.encl, this.2⟩
    · intro U W hWU _ z hz m hm Ω _ P h γ hs
      refine ⟨(hob.proper U W hWU z hz.2 m hm P h γ hs).mono fun x hx => hx.trans (ite_congr_dec _ _), fun w a ha => ?_⟩
      filter_upwards [h2 θ b T hb U m hm z hz.2 P h γ hs w a ha] with x hx
      intro Y h5 h6 h7
      have h8 := (hgeo _ _).1 h6
      exact hx h5.1 (hback z h8.1 _ h8.2).1 h7
  · have htr : d.trial ∅ 0 = MA := by
      have e : ∀ B' W' : Window, B' = A.base → W' = V.base →
          ((sig z₀ (η / 2)).prod (gffLaw B' 0)).map (fun x => (x.1, tst ob W' x.1 x.2)) = MA := by
        rintro _ _ rfl rfl; rfl
      have e2 : ∀ R : RingDomain, win (points R.base \ ∅) = R.base := fun R => by
        rw [sdiff_empty]
        exact TopologicalSpace.Opens.ext R.base.isOpen.interior_eq
      exact e _ _ (e2 A) (e2 V)
    obtain ⟨C, hC, hCn⟩ := near_plane h4 hF (ang θ b) T z₀ (half_pos hη0)
    refine ⟨by rw [htr]; exact hG'p, K * C, mul_pos hK hC, fun y t ht => ?_⟩
    rw [htr]
    have e1 : d.closeTo y t ⊆ G' ∩ nearR y t := by
      rintro x ⟨hx, Y, hY, v, hv, hvt⟩
      exact ⟨hx, Y, hY, v, hv, hvt⟩
    refine (measure_mono e1).trans ((hKN _ (meas_nearR y t)).trans ?_)
    rw [mul_assoc, ENNReal.ofReal_mul hK.le]
    gcongr
    refine le_trans ?_ (hCn y t ht.1)
    rw [hMP, tlaw_apply hob.meas le_top _ (meas_nearR y t)]
    refine lintegral_mono fun z => measure_mono_ae ?_
    filter_upwards [ae_tst_plane hob hF hVc z] with g hg hgn
    obtain ⟨Y, hY, h9⟩ := hgn
    change tst ob V.base z g = some Y at hY
    rw [hg] at hY
    split_ifs at hY with h10
    · exact Option.some_injective _ hY ▸ h9

end IGBlueprint.Lib.N39_2Fin
