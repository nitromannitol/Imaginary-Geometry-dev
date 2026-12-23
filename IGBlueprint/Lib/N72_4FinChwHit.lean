import IGBlueprint.Lib.N72_4FinChwAlm
import IGBlueprint.Lib.N6_2Germ

/-!
# Node 72.4, part 3 (the chord world): the first contact, and the facts for almost every start

* `ae_hit`: for a left pocket of the chord with its base left of `-m`, the line from almost every point of the base meets the chord first off the closed left half-line.
* `ae_lok'`: almost surely the facts `Lok` hold for almost every start.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N62_6Fin (Late meas_late)
open IGBlueprint.Lib.N62_6Fin.Qk (base_free base_cross Nea sign_mem)
open IGBlueprint.Lib.N65_1Fin

variable {k m h : ℝ} {p : Pocket} {c : Curve}

/-! ### The base -/

/-- The base of a left pocket has rational points on both sides of each of its points. -/
theorem base_rat (hp : p.ofChord c) {y : ℝ} (hb : realPt y ∈ p.base) : ∃ q₁ q₂ : ℚ, (q₁:ℝ) < y ∧ y < q₂ ∧ realPt q₁ ∈ p.base ∧ realPt q₂ ∈ p.base := by
  obtain ⟨ρ, hρ, hρe⟩ := base_point hp hb
  have key : ∀ a b : ℝ, a ∈ p.side.ray → b ∈ p.side.ray → a < b → ∃ q : ℚ, p.atReal a < q ∧ (q:ℝ) < p.atReal b ∧ realPt q ∈ p.base := by
    intro a b ha hb hab
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (atReal_mono hp ha hb hab)
    exact ⟨q, h1, h2, base_cross hp (base_atReal hp hb) ((base_free hp (base_atReal hp ha) (base_atReal hp hb)).mono_right
      (image_mono (uIcc_subset_uIcc (by rw [uIcc_of_le (h1.trans h2).le]; exact ⟨h1.le, h2.le⟩) right_mem_uIcc)))⟩
  have hs : p.side.sign = 1 ∨ p.side.sign = -1 := by cases p.side <;> simp [Side.sign]
  have hr : ∀ r : ℝ, 0 < r → p.side.sign * r ∈ p.side.ray := fun r hr => sign_mem p.side hr
  have hr' : ∀ r : ℝ, 0 < p.side.sign * r → r ∈ p.side.ray := fun r hr => hr
  obtain ⟨q₁, a1, a2, a3⟩ := key (p.side.sign * ρ - ρ/2) (p.side.sign * ρ) (hr' _ (by rcases hs with e | e <;> rw [e] <;> linarith)) (hr ρ hρ) (by linarith)
  obtain ⟨q₂, b1, b2, b3⟩ := key (p.side.sign * ρ) (p.side.sign * ρ + ρ/2) (hr ρ hρ) (hr' _ (by rcases hs with e | e <;> rw [e] <;> linarith)) (by linarith)
  rw [hρe] at a2 b1
  exact ⟨q₁, q₂, a2, b1, a3, b3⟩

theorem base_btw (hp : p.ofChord c) {x y z : ℝ} (hx : realPt x ∈ p.base) (hz : realPt z ∈ p.base) (h1 : x ≤ y) (h2 : y ≤ z) : realPt y ∈ p.base :=
  base_cross hp hz ((base_free hp hx hz).mono_right (image_mono (uIcc_subset_uIcc (by rw [uIcc_of_le (h1.trans h2)]; exact ⟨h1, h2⟩) right_mem_uIcc)))

/-! ### The first contact -/

/-- A left pocket with its base left of `-m`, which has `q₁` and `q₂` on the base. -/
def Sml (m q₁ q₂ : ℝ) (c : Curve) : Prop :=
  ∃ p : Pocket, p.ofChord c ∧ p.side = .left ∧ p.last < 1 ∧ (∀ y : ℝ, realPt y ∈ p.base → y < -m) ∧ realPt q₁ ∈ p.base ∧ realPt q₂ ∈ p.base

theorem ae_hit_one (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (q₁ q₂ ξ : ℝ) :
    ∀ᵐ z ∂paired k (cw m h), Sml m q₁ q₂ z.1 → q₁ < ξ → ξ < q₂ → Hits ξ (flk .left 0) z.1 (gr k m h ξ z.2) := by
  by_cases hξ : ξ < -m
  swap
  · refine Eventually.of_forall fun z ⟨p, hp, _, _, hb, hq₁, hq₂⟩ h3 h4 => absurd (hb ξ (base_btw hp hq₁ hq₂ h3.le h4.le)) hξ
  have hk0 := hk.1
  have h41 : Local41 k := (N4_1Final.n4_1 k hk.1).1
  have hπ := isProb_cw (m := m) (h := h) hk hm h1
  have hwl := fwc_legal (k := k) (m := m) hk0 hm h1
  have hr := lin_ready hk0 hm h1 h2 hξ
  have hB : PathOf k (lin k m h ξ) (paired k (cw m h)) (fun z => shiftField ξ z.2) fun z => gr k m h ξ z.2 := by
    have hG := (N47_2Fin.Wal.jointGraph_spec.2 k (lin k m h ξ) hk0 hr.1).1
    have hme : Measurable fun z : Curve × HField => (gr k m h ξ z.2, shiftField ξ z.2) :=
      (hG.comp ((measurable_shiftField ξ).comp measurable_snd)).prodMk ((measurable_shiftField ξ).comp measurable_snd)
    refine ⟨hme.aemeasurable, ?_⟩
    have hf : (paired k (cw m h)).map (fun z => shiftField ξ z.2) = (lin k m h ξ).field k := by
      obtain ⟨g1, g2⟩ := N62_6Fin.Qk.law_mvf hk (N7_1H.stepsOf_valid k (cw m h)) ξ 0
      rw [show (N7_1H.stepsOf k (cw m h)).word k ξ 0 = lin k m h ξ from rfl] at g2
      have e : N62_6Fin.mvf k ξ 0 = shiftField ξ := by
        funext g; unfold N62_6Fin.mvf shiftField coordField; simp only [mul_zero, zero_mul]
      rw [← g2, N43_2Fin.law_stepsOf, ← N37_3.paired_snd hk0 (cw_ordered hm), e, Measure.map_map (measurable_shiftField ξ) measurable_snd]
      rfl
    have hG' : Measurable fun g : HField => (N47_2Fin.jointGraph ((k, lin k m h ξ), g), g) := hG.prodMk measurable_id
    rw [← joint_pair hk0 hr.1, ← hf]
    exact (Measure.map_map hG' ((measurable_shiftField ξ).comp measurable_snd)).symm
  have hA : PathOf k ((N7_1H.stepsOf k (cw m h)).word k 0 0) (paired k (cw m h)) (fun z => z.2) fun z => z.1 :=
    ⟨measurable_id.aemeasurable, (Measure.map_id).trans (fwc_paired hk0 hm).symm⟩
  filter_upwards [ae_hits hk h41 (N7_1H.stepsOf_valid k (cw m h)) (u := 0) (v := ξ) (θ := 0) (N5_2.ready_of_legal hwl) (h₁ := fun z : Curve × HField => z.2)
    (h₂ := fun z => shiftField ξ z.2) (fun z => by rw [sub_zero]) hA hB ((ae_chord hk hm h1).mono fun z hz => N6_3Fin.tame_of_good hz.1)] with z hz
  rintro ⟨p, hp, hs, hl, hb, hq₁, hq₂⟩ h3 h4
  have h5 := hz p ⟨hp, Or.inl hl⟩ (Or.inl hl) (by rw [sub_zero]; exact base_btw hp hq₁ hq₂ h3.le h4.le) fun s x hx hxb => by
    have h6 := hb _ hxb
    cases s
    · exact lin_left hk0 hm h1 h2 hξ (abs_nonneg x)
    · have h7 : 0 < 1 * x := hx
      refine ArmS.lw_cum hk0 (cw_flat (k := k) (h := h) hm hξ) (fh_lt hk0 h1 h2) .right (abs_nonneg x) ?_
      rw [abs_of_pos (by linarith)]; linarith
  rwa [sub_zero, hs] at h5

/-- **The first contact of the line from almost every point of a small base.** -/
theorem ae_hit (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (q₁ q₂ : ℝ) :
    ∀ᵐ z ∂paired k (cw m h), Sml m q₁ q₂ z.1 → ∀ᵐ ξ : ℝ, q₁ < ξ → ξ < q₂ → Hits ξ (flk .left 0) z.1 (gr k m h ξ z.2) := by
  have hπ := isProb_cw (m := m) (h := h) hk hm h1
  have hN : MeasurableSet {x : ℝ × Curve × HField | q₁ < x.1 → x.1 < q₂ → Hits x.1 (flk .left 0) x.2.1 (gr k m h x.1 x.2.2)} :=
    (measurableSet_lt measurable_const measurable_fst).imp ((measurableSet_lt measurable_fst measurable_const).imp
      ((measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ((gr_meas hk.1).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
        (meas_hits (isClosed_flk .left 0))))
  exact ae_ae_of (A := {z : Curve × HField | Sml m q₁ q₂ z.1}) hN fun ξ => ae_hit_one hk hm h1 h2 q₁ q₂ ξ

/-! ### The facts on the line from almost every start -/

theorem nea_univ {ξ : ℝ} {d : Curve} (hd : d.Simple) :
    Nea ξ univ c d ↔ ∃ r ∈ Icc (0:ℝ) 1, (d.map (translate (ξ:ℂ))).run r ∈ c.trace := by
  obtain ⟨φ, g1, -, g3, g4, -⟩ := N62_6Fin.trn_clock hd ξ
  have hr : ∀ t : unitInterval, d.run t = d.rep t := N17_2Chart.run_coe d
  constructor
  · rintro ⟨t, h1, -⟩
    refine ⟨φ t, g1 t t.2, ?_⟩
    rw [g4 t t.2, hr, N62_6Fin.Qk.range_trace]; exact h1
  · rintro ⟨r, hr', h1⟩
    obtain ⟨u, hu, rfl⟩ := g3 r hr'
    rw [g4 u hu, N62_6Fin.Qk.range_trace] at h1
    exact ⟨⟨u, hu⟩, by rw [← hr]; exact h1, fun _ _ => mem_univ _⟩

/-- The facts, for data which depend on a parameter. -/
theorem meas_gen {X : Type} [MeasurableSpace X] {U : TestFamily} (hU : MeasurableSet U) {ξ : X → ℝ} {W : X → Word} {d c D : X → Curve} {G : X → HField}
    (hξ : Measurable ξ) (hW : Measurable W) (hd : Measurable d) (hc : Measurable c) (hD : Measurable D) (hG : Measurable G) :
    MeasurableSet {x | (W x, d x, G x) ∈ U ∧ (d x).Simple ∧ (d x).run 0 = pt 0 ∧ (d x).trace ⊆ closure half ∧ Late (c x) (D x) ∧
      (Nea (ξ x) univ (c x) (d x) → (d x).run 1 = pole)} := by
  have m1 : MeasurableSet {x | (W x, d x, G x) ∈ U} := (hW.prodMk (hd.prodMk hG)) hU
  have m2 : MeasurableSet {x | (d x).Simple} := hd N4_5I.measurableSet_simple
  have m3 : MeasurableSet {x | (d x).run 0 = pt 0} := ((N1_1.measurable_run 0).comp hd) (measurableSet_singleton _)
  have m4 : MeasurableSet {x | (d x).trace ⊆ closure half} := by
    have hcl := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
    exact hd hcl
  have m5 : MeasurableSet {x | Late (c x) (D x)} := (hc.prodMk hD) meas_late
  have m6 : MeasurableSet {x | Nea (ξ x) univ (c x) (d x)} := (hξ.prodMk (hc.prodMk hd)) (meas_nea isClosed_univ)
  have m7 : MeasurableSet {x | (d x).run 1 = pole} := ((N1_1.measurable_run 1).comp hd) (measurableSet_singleton _)
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.imp m7)))))

theorem lok_iff {U : TestFamily} {ξ : ℝ} {F : HField} : Lok k m h U ξ c F ↔ (lin k m h ξ, gr k m h ξ F, shiftField ξ F) ∈ U ∧ (gr k m h ξ F).Simple ∧
    (gr k m h ξ F).run 0 = pt 0 ∧ (gr k m h ξ F).trace ⊆ closure half ∧ Late c ((gr k m h ξ F).map (translate (ξ:ℂ))) ∧
      (Nea ξ univ c (gr k m h ξ F) → (gr k m h ξ F).run 1 = pole) := by
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩; exact ⟨a1, a2, a3, a4, a5, fun h => a6 ((nea_univ a2).1 h)⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩; exact ⟨a1, a2, a3, a4, a5, fun h => a6 ((nea_univ a2).2 h)⟩

attribute [local irreducible] gr lin

theorem map_meas (hk : 0 < k) : Measurable fun x : ℝ × HField => (gr k m h x.1 x.2).map (translate (x.1:ℂ)) :=
  N39_2Fin.measurable_map_tr.comp ((Complex.measurable_ofReal.comp measurable_fst).prodMk (gr_meas (m := m) (h := h) hk))

theorem fst_snd : Measurable fun x : ℝ × Curve × HField => (x.1, x.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)

theorem meas_lok (hk : 0 < k) {U : TestFamily} (hU : MeasurableSet U) : MeasurableSet {x : ℝ × Curve × HField | Lok k m h U x.1 x.2.1 x.2.2} := by
  have e : {x : ℝ × Curve × HField | Lok k m h U x.1 x.2.1 x.2.2} = _ := Set.ext fun x => lok_iff
  rw [e]
  exact meas_gen (X := ℝ × Curve × HField) hU (ξ := fun x => x.1) (W := fun x => lin k m h x.1) (d := fun x => gr k m h x.1 x.2.2) (c := fun x => x.2.1)
    (D := fun x => (gr k m h x.1 x.2.2).map (translate (x.1:ℂ))) (G := fun x => shiftField x.1 x.2.2) measurable_fst ((lin_meas (m := m) (h := h) hk).comp measurable_fst)
    ((gr_meas (m := m) (h := h) hk).comp fst_snd) (measurable_fst.comp measurable_snd) ((map_meas (m := m) (h := h) hk).comp fst_snd)
    (N7_4FinMK.measurable_shf.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))

/-- **The facts for almost every start.** -/
theorem ae_lok' (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) {U : TestFamily} (hU : Full k U) :
    ∀ᵐ z ∂paired k (cw m h), ∀ᵐ ξ : ℝ, ξ < -m → Lok k m h U ξ z.1 z.2 := by
  have hπ := isProb_cw (m := m) (h := h) hk hm h1
  have hN : MeasurableSet {x : ℝ × Curve × HField | x.1 < -m → Lok k m h U x.1 x.2.1 x.2.2} :=
    (measurableSet_lt measurable_fst measurable_const).imp (meas_lok hk.1 hU.1)
  filter_upwards [ae_ae_of (A := univ) hN fun ξ => (by
    by_cases hξ : ξ < -m
    · filter_upwards [ae_lok hk hm h1 h2 hU hξ] with z hz _ _ using hz
    · exact Eventually.of_forall fun _ _ h3 => absurd h3 hξ)] with z hz using hz (mem_univ _)

/-! ### The facts of the chord world -/

/-- A countable basis of the sphere. -/
def bas : Set (Set Sph) := @TopologicalSpace.countableBasis Sph _ CurveBorel.sph_secondCountable

theorem bas_countable : bas.Countable := @TopologicalSpace.countable_countableBasis Sph _ CurveBorel.sph_secondCountable

theorem bas_basis : TopologicalSpace.IsTopologicalBasis bas := @TopologicalSpace.isBasis_countableBasis Sph _ CurveBorel.sph_secondCountable

/-- The chord has almost no contacts with the real line. -/
theorem ae_nul (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) : ∀ᵐ z ∂paired k (cw m h), ∀ᵐ y : ℝ, y ≠ 0 → realPt y ∉ z.1.trace := by
  have hπ := isProb_cw (m := m) (h := h) hk hm h1
  have hw := cw_legal (m := m) hm h1
  have hr : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  have h4 : MeasurableSet {x : ℝ × Curve × HField | realPt x.1 ∈ x.2.1.trace} :=
    ((hr.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) N27_4Fin.measurableSet_mem_trace
  have hN : MeasurableSet {x : ℝ × Curve × HField | x.1 ≠ 0 → realPt x.1 ∉ x.2.1.trace} :=
    ((measurable_fst (measurableSet_singleton 0)).compl : MeasurableSet {x : ℝ × Curve × HField | x.1 ≠ 0}).imp h4.compl
  filter_upwards [ae_ae_of (A := univ) hN fun ξ => (by
    by_cases hξ : ξ = 0
    · exact Eventually.of_forall fun _ _ h3 => absurd hξ h3
    have h2 : ∀ᵐ c ∂chordal k (cw m h), realPt ξ ∉ c.trace :=
      (ae_map_iff (PathMeasurable.aemeasurable_path hk.1 hw.1) (N15_3.measurableSet_mem_trace' _).compl).2 (N63_6Fin.ae_avoid hk hw hξ)
    rw [← N15_6.paired_fst hk.1 hw.1] at h2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with p hp _ _ using hp)] with z hz using hz (mem_univ _)

/-- **The facts of the chord world**, before the plane argument. -/
structure Wld (k m h : ℝ) (U : TestFamily) (c : Curve) (F : HField) : Prop where
  good : N4_5I.Good c
  cln : Cln m c
  acc : m = 0 → ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0:ℝ) (min 1 ε), c.run t ∈ Side.left.physicalRay
  exit : ∀ q : ℚ, ∀ V ∈ bas, Ex m q (closure V) c →
    volume {ξ : ℝ | ξ < q ∧ (∃ q' : ℚ, (q':ℝ) < ξ ∧ N62_6Fin.Qk.Fre q' q c) ∧ Nic ξ (closure V) c (gr k m h ξ F)} ≠ 0
  hit : ∀ q₁ q₂ : ℚ, Sml m q₁ q₂ c → ∀ᵐ ξ : ℝ, q₁ < ξ → ξ < q₂ → Hits ξ (flk .left 0) c (gr k m h ξ F)
  lok : ∀ᵐ ξ : ℝ, ξ < -m → Lok k m h U ξ c F
  nul : ∀ᵐ y : ℝ, y ≠ 0 → realPt y ∉ c.trace

theorem ae_wld (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < k/2-2) {U : TestFamily} (hU : Full k U) :
    ∀ᵐ z ∂paired k (cw m h), Wld k m h U z.1 z.2 := by
  have h0 : h < 0 := by linarith [hk.2]
  have hw := cw_legal (m := m) hm h1
  have h3 : ∀ᵐ z ∂paired k (cw m h), m = 0 → ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0:ℝ) (min 1 ε), z.1.run t ∈ Side.left.physicalRay := by
    by_cases hm0 : m = 0
    swap
    · exact Eventually.of_forall fun _ h => absurd h hm0
    have := N6_2Germ.n6_2_full k (cw m h) .left ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal hw)
      (by rw [cw_left, hm0, neg_zero, abs_zero, ite_eq_left le_rfl]; unfold avoid; linarith)
    rw [← N15_6.paired_fst hk.1 hw.1] at this
    exact (ae_of_ae_map measurable_fst.aemeasurable this).mono fun _ h _ => h
  filter_upwards [ae_chord hk hm h1, h3, ae_all_iff.2 fun q : ℚ => (ae_ball_iff bas_countable).2
    fun V _ => ae_exit hk hm h1 h0 (q:ℝ) (isClosed_closure (s := V)), ae_all_iff.2 fun q₁ : ℚ => ae_all_iff.2 fun q₂ : ℚ => ae_hit hk hm h1 h0 (q₁:ℝ) (q₂:ℝ),
    ae_lok' hk hm h1 h0 hU, ae_nul hk hm h1] with z a1 a2 a3 a4 a5 a6
  exact ⟨a1.1, a1.2, a2, a3, a4, a5, a6⟩

end IGBlueprint.Lib.N72_4Fin.Mg
