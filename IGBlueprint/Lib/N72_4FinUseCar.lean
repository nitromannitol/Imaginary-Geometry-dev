import IGBlueprint.Lib.N72_4FinUseCht
import IGBlueprint.Lib.N62_8FinSt

/-!
# Node 72.4, the restarts: the samples at all rational times and at all landings

`Good`: the restart of the stage at each rational time and at each landing has a partner in the full set `S`, for each rational radius (`Loc`).
`ae_good`: this holds almost surely. The set of the good restarts is analytic, not Borel; for each of the countably many stopping times it is replaced by a Borel
set which is equal to it up to a null set of the law of the restart (`ae_in`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Use

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (ee)
open IGBlueprint.Lib.N62_4 (restartCarrier ae_restartCarrier landingCode measurable_landingCode landingCode_eq activeCode measurable_activeCode activeCode_eq)
open IGBlueprint.Lib.N62_8Fin (timeCarrier ae_timeCarrier CoreSet ae_coreSet core_facts Carrier)
open IGBlueprint.Lib.N42_1WordReads (rewordC measurable_rewordC measurable_lengths rewordC_eq)
open IGBlueprint.Lib.N2_3KK (wordOf)

/-- The marks and the field. -/
abbrev Obs := (ℝ × ℝ) × HField

/-- The marks of a word with one mark on each side. -/
def cd (u : Word) : ℝ × ℝ := (((u.atSide .left).getD 0 (0,0)).1, ((u.atSide .right).getD 0 (0,0)).1)

theorem measurable_cd : Measurable cd := (N42_1WordReads.measurable_getD .left 0).fst.prodMk (N42_1WordReads.measurable_getD .right 0).fst

/-- The words of the form `tw h h' a b`. -/
def Shp (h h' : ℝ) : Set Word := {u | (u.left.length, u.right.length) = (1, 1) ∧ ((u.atSide .left).getD 0 (0,0)).2 = h ∧
  ((u.atSide .right).getD 0 (0,0)).2 = h'}

variable {k h h' r a b : ℝ} {S : Set (Word × (Curve × HField))} {W : Word}

theorem measurable_shp : MeasurableSet (Shp h h') :=
  (measurable_lengths (measurableSet_singleton _)).inter
    (((N42_1WordReads.measurable_getD .left 0).snd (measurableSet_singleton h)).inter ((N42_1WordReads.measurable_getD .right 0).snd (measurableSet_singleton h')))

theorem tw_shp : tw h h' a b ∈ Shp h h' ∧ cd (tw h h' a b) = (a, b) := ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem shp_tw {u : Word} (hu : u ∈ Shp h h') : u = tw h h' (cd u).1 (cd u).2 := by
  obtain ⟨L, R⟩ := u
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨l1, l2⟩ := Prod.mk.inj h1
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 l1
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 l2
  have e1 : x.2 = h := h2
  have e2 : y.2 = h' := h3
  subst e1; subst e2; rfl

theorem measurable_nw : Measurable fun x : ℝ × ℝ => nw h h' r x.1 x.2 := by
  have he : Measurable ee := by unfold ee; fun_prop
  have e : (fun x : ℝ × ℝ => nw h h' r x.1 x.2) = fun x => wordOf (nL := 1) (nR := 1)
      ((fun _ => ee (x.1/r), fun _ => if x.2 < r then ee (x.2/r) else 0), (fun _ => h, fun _ => if x.2 < r then h' else 0)) := by
    funext x
    show nw h h' r x.1 x.2 = ⟨List.ofFn _, List.ofFn _⟩
    simp only [List.ofFn_succ, List.ofFn_zero]
    unfold nw; split_ifs <;> rfl
  rw [e]
  have h1 : MeasurableSet {x : ℝ × ℝ | x.2 < r} := measurableSet_lt measurable_snd measurable_const
  refine N4_6.measurable_wordOf.comp (Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_))
  · exact measurable_pi_iff.2 fun _ => he.comp (measurable_fst.div_const r)
  · exact measurable_pi_iff.2 fun _ => Measurable.ite h1 (he.comp (measurable_snd.div_const r)) measurable_const
  · exact measurable_const
  · exact measurable_pi_iff.2 fun _ => Measurable.ite h1 measurable_const measurable_const

/-- The projection of a Borel set along the fields. -/
def NullProj (A : Set Obs) : Prop := ∃ M : Set (Obs × HField), MeasurableSet M ∧ A = Prod.fst '' M

/-- A measurable image of a Borel set is measurable for each finite law. -/
theorem null_image {X Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] {g : Z → X} (hg : Measurable g)
    {M : Set Z} (hM : MeasurableSet M) (ν : Measure X) [IsFiniteMeasure ν] : NullMeasurableSet (g '' M) ν := by
  let _ := upgradeStandardBorel X
  exact QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet (hM.analyticSet_image hg) _

/-- The good marks and fields. -/
def Set0 (k h h' r : ℝ) (S : Set (Word × (Curve × HField))) : Set Obs :=
  {y | y.1.1 ≤ 0 ∧ -r < y.1.1 ∧ 0 ≤ y.1.2 ∧ Loc k h h' r S y.1.1 y.1.2 y.2}

theorem coord_meas {f θ : ℂ → ℂ} (F : N63_6Fin.Sym f θ) :
    Measurable (coordField (hCap 1) f (fun u => (θ u).im) (chi k) : HField → Fld (hCap 1)) := by
  have e : points (hCap 1) = halfDisk 1 := N5_2Fin.points_hCap 1
  have l := F.lift
  refine N4_1.measurable_pullAdd (by rw [e]; exact F.hol.mono inter_subset_right) (by rw [e]; exact F.inj.mono inter_subset_right)
    (by rw [e]; exact F.maps) (by rw [e]; exact fun z hz => (l.2 z hz).1) ?_
  rw [e]; exact continuousOn_const.mul l.1

theorem proj_set0 (hr : 0 < r) (hS : MeasurableSet S) : NullProj (Set0 k h h' r S) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (hCap 1)) := LQGMetric.standardBorelSpace_distOn _
  let Q : Obs × HField → Word := fun z => nw h h' r z.1.1.1 z.1.1.2
  have hQ : Measurable Q := measurable_nw.comp measurable_fst.fst
  have hJ : Measurable fun z : Obs × HField => (Q z, (jointGraph ((k, Q z), z.2), z.2)) :=
    hQ.prodMk ((N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk hQ).prodMk measurable_snd)).prodMk measurable_snd)
  have hm : MeasurableSet {z : Obs × HField | (z.1.1.1 ≤ 0 ∧ -r < z.1.1.1 ∧ 0 ≤ z.1.1.2) ∧ (Q z, (jointGraph ((k, Q z), z.2), z.2)) ∈ S ∧
      coordField (hCap 1) (ln r) (fun u => (ln' r u).im) (chi k) z.1.2 = coordField (hCap 1) le (fun u => (le' u).im) (chi k) z.2} := by
    refine MeasurableSet.inter ?_ ((hJ hS).inter (measurableSet_eq_fun ((coord_meas (symB_ln hr)).comp measurable_fst.snd) ((coord_meas symB_le).comp measurable_snd)))
    exact (measurableSet_le measurable_fst.fst.fst measurable_const).inter
      ((measurableSet_lt measurable_const measurable_fst.fst.fst).inter (measurableSet_le measurable_const measurable_fst.fst.snd))
  refine ⟨_, hm, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, h2, h3, g, h4, h5⟩
    exact ⟨(y, g), ⟨⟨h1, h2, h3⟩, h4, h5⟩, rfl⟩
  · rintro ⟨⟨y', g⟩, ⟨⟨h1, h2, h3⟩, h4, h5⟩, rfl⟩
    exact ⟨h1, h2, h3, g, h4, h5⟩

/-- **From all Borel supersets to the analytic set.** -/
theorem ae_in {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {D : Ω → Obs} (hD : Measurable D) {A : Set Obs} (hA : NullProj A)
    {M : Ω → Prop} (h : ∀ B, MeasurableSet B → A ⊆ B → ∀ᵐ x ∂μ, M x → D x ∈ B) : ∀ᵐ x ∂μ, M x → D x ∈ A := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨M', hM', rfl⟩ := hA
  have hn : NullMeasurableSet (Prod.fst '' M') (μ.map D) := null_image measurable_fst hM' _
  have h1 : ∀ᵐ y ∂μ.map D, y ∈ toMeasurable (μ.map D) (Prod.fst '' M') ↔ y ∈ Prod.fst '' M' := by
    filter_upwards [hn.toMeasurable_ae_eq] with y hy
    exact iff_of_eq hy
  filter_upwards [h _ (measurableSet_toMeasurable _ _) (subset_toMeasurable _ _), ae_of_ae_map hD.aemeasurable h1] with x h2 h3 hx
  exact h3.1 (h2 hx)

/-- The Borel test for a Borel set of marks and fields. -/
def Tst (h h' r : ℝ) (B : Set Obs) : Set (Word × (Curve × HField)) := {z | z.1 ∈ Shp h h' → -r < (cd z.1).1 → (cd z.1, z.2.2) ∈ B}

theorem tst_meas {B : Set Obs} (hB : MeasurableSet B) : MeasurableSet (Tst h h' r B) := by
  have h1 : MeasurableSet {z : Word × (Curve × HField) | z.1 ∈ Shp h h'} := measurable_fst measurable_shp
  have h2 : MeasurableSet {z : Word × (Curve × HField) | -r < (cd z.1).1} := measurableSet_lt measurable_const (measurable_cd.comp measurable_fst).fst
  have h3 : MeasurableSet {z : Word × (Curve × HField) | (cd z.1, z.2.2) ∈ B} := ((measurable_cd.comp measurable_fst).prodMk measurable_snd.snd) hB
  convert h1.compl.union (h2.compl.union h3) using 1
  ext z; simp [Tst, imp_iff_not_or]

theorem tst_full (hk : 0 < k) (hr : 0 < r) (hh : -2 < h) (hh' : -2 < h') (hS : ∀ W : Word, W.ready → ∀ᵐ u ∂paired k W, (W, u) ∈ S)
    {B : Set Obs} (hB : Set0 k h h' r S ⊆ B) {u : Word} (hu : u.ready) : ∀ᵐ z ∂paired k u, (u, z) ∈ Tst h h' r B := by
  by_cases h1 : u ∈ Shp h h' ∧ -r < (cd u).1
  · have e := shp_tw h1.1
    have ho := (N8_4Fin.ordered_iff u).1 hu.1
    have ha : (cd u).1 ≤ 0 := by
      have := (ho .left).2 ((cd u).1, h) (by rw [e]; exact List.mem_singleton_self _)
      have h2 : (0:ℝ) ≤ (-1) * (cd u).1 := this
      linarith
    have hb : 0 ≤ (cd u).2 := by
      have := (ho .right).2 ((cd u).2, h') (by rw [e]; exact List.mem_singleton_self _)
      have h2 : (0:ℝ) ≤ 1 * (cd u).2 := this
      linarith
    have h3 := ae_new hk hr hh hh' ha h1.2 hb hS
    rw [← e] at h3
    filter_upwards [h3] with z hz _ _
    exact hB ⟨ha, h1.2, hb, hz⟩
  · exact ae_of_all _ fun z a b => absurd ⟨a, b⟩ h1

/-! ### The good stages -/

/-- **The restarts of a stage have partners.** -/
structure Good (k h h' : ℝ) (S : Set (Word × (Curve × HField))) (X : Stage) (G : HField) : Prop where
  core : (Word.adjacent h h', X) ∈ CoreSet
  time : (Word.adjacent h h', (X, G)) ∈ timeCarrier k S
  land : (Word.adjacent h h', (X, G)) ∈ restartCarrier k S
  zero : (Word.adjacent h h', (X.path, G)) ∈ S ∧ ∀ r : ℚ, (0:ℝ) < r → Loc k h h' r S 0 0 G
  timeL : ∀ (q : ℚ) (t : ℝ≥0), (q:ℝ).toNNReal = t → 0 < t → (t:ℝ≥0∞) < X.life → ∀ r : ℚ, (0:ℝ) < r → ∀ a b,
    X.reword (.adjacent h h') t = tw h h' a b → -(r:ℝ) < a → Loc k h h' r S a b (X.active k G t)
  landL : ∀ s v t, X.landingEnd (.adjacent h h') s v t → ∀ r : ℚ, (0:ℝ) < r → ∀ a b,
    X.reword (.adjacent h h') t = tw h h' a b → -(r:ℝ) < a → Loc k h h' r S a b (X.active k G t)

/-- The marks and the field of the restart at the time `T`. -/
def obs (k : ℝ) (W : Word) (T : Stage → ℝ≥0) (p : Stage × HField) : Obs := (cd (rewordC p.1 W (T p.1)), activeCode k p.1 p.2 (T p.1))

attribute [local irreducible] activeCode rewordC in
theorem measurable_obs {T : Stage → ℝ≥0} (hT : Measurable T) : Measurable (obs k W T) := by
  have m0 : Measurable fun p : Stage × HField => (p.1, T p.1) := measurable_fst.prodMk (hT.comp measurable_fst)
  have m1 : Measurable fun p : Stage × HField => ((p.1, T p.1), W) := m0.prodMk measurable_const
  have m2 : Measurable fun p : Stage × HField => ((p.1, T p.1), p.2) := m0.prodMk measurable_snd
  have m3 : Measurable (cd ∘ (fun q : (Stage × ℝ≥0) × Word => rewordC q.1.1 q.2 q.1.2) ∘ fun p : Stage × HField => ((p.1, T p.1), W)) :=
    measurable_cd.comp (measurable_rewordC.comp m1)
  have m4 : Measurable ((fun q : (Stage × ℝ≥0) × HField => activeCode k q.1.1 q.2 q.1.2) ∘ fun p : Stage × HField => ((p.1, T p.1), p.2)) :=
    (measurable_activeCode k).comp m2
  exact m3.prodMk m4

/-- One family of times. -/
theorem ae_time [IsFiniteMeasure (coupled k W)] {T : Stage → ℝ≥0} (hT : Measurable T) (hr : 0 < r) (hS : MeasurableSet S) {M : Stage × HField → Prop}
    (hM : ∀ B, MeasurableSet B → Set0 k h h' r S ⊆ B → ∀ᵐ p ∂coupled k W, M p →
      (rewordC p.1 W (T p.1), (N62_4.futureCode p.1 (T p.1), activeCode k p.1 p.2 (T p.1))) ∈ Tst h h' r B) :
    ∀ᵐ p ∂coupled k W, M p ∧ rewordC p.1 W (T p.1) ∈ Shp h h' ∧ -r < (cd (rewordC p.1 W (T p.1))).1 →
      obs k W T p ∈ Set0 k h h' r S := by
  have hD := measurable_obs (k := k) (W := W) hT
  have h1 : ∀ B, MeasurableSet B → Set0 k h h' r S ⊆ B → ∀ᵐ p ∂coupled k W,
      (M p ∧ rewordC p.1 W (T p.1) ∈ Shp h h' ∧ -r < (cd (rewordC p.1 W (T p.1))).1) → obs k W T p ∈ B := fun B hB hAB =>
    (hM B hB hAB).mono fun p hp hx => hp hx.1 hx.2.1 hx.2.2
  exact ae_in hD (proj_set0 hr hS) h1

/-- All rational times. -/
theorem ae_rat (hk : 0 < k) (hw : W.ordered) (hh : -2 < h) (hh' : -2 < h') (hS : Carrier k S) (q : ℚ) (r : ℚ) (hr : (0:ℝ) < r) :
    ∀ᵐ p ∂coupled k W, (0 < (q:ℝ).toNNReal ∧ ((q:ℝ).toNNReal:ℝ≥0∞) < p.1.life) ∧ rewordC p.1 W (q:ℝ).toNNReal ∈ Shp h h' ∧
      -(r:ℝ) < (cd (rewordC p.1 W (q:ℝ).toNNReal)).1 →
      (cd (rewordC p.1 W (q:ℝ).toNNReal), activeCode k p.1 p.2 (q:ℝ).toNNReal) ∈ Set0 k h h' r S := by
  have : IsProbabilityMeasure (coupled k W) := N4_1.isProbabilityMeasure_coupled hk hw
  refine ae_time (T := fun _ => (q:ℝ).toNNReal) measurable_const hr hS.1 fun B hB hAB => ?_
  filter_upwards [ae_timeCarrier hk hw (tst_meas (h := h) (h' := h') (r := r) hB) fun u hu => tst_full hk hr hh hh' hS.2.2 hAB hu] with p hp hm
  exact (hp.2 q hm.1 hm.2).2

/-- All landings. -/
theorem ae_lnd (hk : 0 < k) (hw : W.ordered) (hh : -2 < h) (hh' : -2 < h') (hS : Carrier k S) (j : ℚ × ℕ) (r : ℚ) (hr : (0:ℝ) < r) :
    ∀ᵐ p ∂coupled k W, (0 < landingCode (j.1:ℝ).toNNReal j.2 p.1 ∧ (landingCode (j.1:ℝ).toNNReal j.2 p.1:ℝ≥0∞) < p.1.life) ∧
      rewordC p.1 W (landingCode (j.1:ℝ).toNNReal j.2 p.1) ∈ Shp h h' ∧ -(r:ℝ) < (cd (rewordC p.1 W (landingCode (j.1:ℝ).toNNReal j.2 p.1))).1 →
      (cd (rewordC p.1 W (landingCode (j.1:ℝ).toNNReal j.2 p.1)), activeCode k p.1 p.2 (landingCode (j.1:ℝ).toNNReal j.2 p.1)) ∈ Set0 k h h' r S := by
  have : IsProbabilityMeasure (coupled k W) := N4_1.isProbabilityMeasure_coupled hk hw
  refine ae_time (measurable_landingCode _ _) hr hS.1 fun B hB hAB => ?_
  filter_upwards [ae_restartCarrier hk hw (tst_meas (h := h) (h' := h') (r := r) hB) fun u hu => tst_full hk hr hh hh' hS.2.2 hAB hu] with p hp hm
  exact (hp.2 j hm.1 hm.2).2

theorem code_conv {X : Stage} {G : HField} (hX : N42_1Fin.Reg W X) {t : ℝ≥0} (e : X.reword W t = tw h h' a b) (ha : -r < a)
    (H : rewordC X W t ∈ Shp h h' ∧ -r < (cd (rewordC X W t)).1 → (cd (rewordC X W t), activeCode k X G t) ∈ Set0 k h h' r S) :
    Loc k h h' r S a b (X.active k G t) := by
  rw [rewordC_eq hX.fr, activeCode_eq hX.fr.1 hX.zero, e] at H
  exact (H ⟨tw_shp.1, ha⟩).2.2.2

theorem ae_good (hk : flowing k) (hw : (Word.adjacent h h').ready) (hS : Carrier k S) :
    ∀ᵐ p ∂coupled k (.adjacent h h'), Good k h h' S p.1 p.2 := by
  have : IsProbabilityMeasure (coupled k (.adjacent h h')) := N4_1.isProbabilityMeasure_coupled hk.1 hw.1
  have hh : -2 < h := by have := (N42_1Fin.ready_iff.1 hw).2 .left; rwa [N5_3Fin.cum_adjacent _ _ _ le_rfl] at this
  have hh' : -2 < h' := by have := (N42_1Fin.ready_iff.1 hw).2 .right; rwa [N5_3Fin.cum_adjacent _ _ _ le_rfl] at this
  set W := Word.adjacent h h' with hW
  have h2 : ∀ᵐ p ∂coupled k W, (W, p.1) ∈ CoreSet := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun a => (W, a) ∈ CoreSet) measurable_fst.aemeasurable ?_
    rw [N15_6.coupled_fst hk.1 hw.1]; exact ae_coreSet hk hw
  have h3 : ∀ᵐ p ∂coupled k W, (W, (p.1.path, p.2)) ∈ S := ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hw.1) (hS.2.2 W hw)
  have h4 : ∀ᵐ p ∂coupled k W, ∀ r : ℚ, (0:ℝ) < r → Loc k h h' r S 0 0 p.2 := ae_all_iff.2 fun r => by
    by_cases hr : (0:ℝ) < r
    · have := ae_new hk.1 hr hh hh' le_rfl (by linarith) le_rfl hS.2.2
      rw [tw_zero] at this
      exact (ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hw.1) this).mono fun p hp _ => hp
    · exact ae_of_all _ fun _ a => absurd a hr
  have h5 : ∀ᵐ p ∂coupled k W, ∀ q r : ℚ, (0:ℝ) < r → (0 < (q:ℝ).toNNReal ∧ ((q:ℝ).toNNReal:ℝ≥0∞) < p.1.life) ∧ rewordC p.1 W (q:ℝ).toNNReal ∈ Shp h h' ∧
      -(r:ℝ) < (cd (rewordC p.1 W (q:ℝ).toNNReal)).1 →
      (cd (rewordC p.1 W (q:ℝ).toNNReal), activeCode k p.1 p.2 (q:ℝ).toNNReal) ∈ Set0 k h h' r S := ae_all_iff.2 fun q => ae_all_iff.2 fun r => by
    by_cases hr : (0:ℝ) < r
    · exact (ae_rat hk.1 hw.1 hh hh' hS q r hr).mono fun p hp _ => hp
    · exact ae_of_all _ fun _ a => absurd a hr
  have h6 : ∀ᵐ p ∂coupled k W, ∀ (j : ℚ × ℕ) (r : ℚ), (0:ℝ) < r → (0 < landingCode (j.1:ℝ).toNNReal j.2 p.1 ∧
      (landingCode (j.1:ℝ).toNNReal j.2 p.1:ℝ≥0∞) < p.1.life) ∧
      rewordC p.1 W (landingCode (j.1:ℝ).toNNReal j.2 p.1) ∈ Shp h h' ∧ -(r:ℝ) < (cd (rewordC p.1 W (landingCode (j.1:ℝ).toNNReal j.2 p.1))).1 →
      (cd (rewordC p.1 W (landingCode (j.1:ℝ).toNNReal j.2 p.1)), activeCode k p.1 p.2 (landingCode (j.1:ℝ).toNNReal j.2 p.1)) ∈ Set0 k h h' r S :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun r => by
      by_cases hr : (0:ℝ) < r
      · exact (ae_lnd hk.1 hw.1 hh hh' hS j r hr).mono fun p hp _ => hp
      · exact ae_of_all _ fun _ a => absurd a hr
  filter_upwards [h2, h3, h4, h5, h6, ae_timeCarrier hk.1 hw.1 hS.1 hS.2.2, ae_restartCarrier hk.1 hw.1 hS.1 hS.2.2] with p g2 g3 g4 g5 g6 g7 g8
  have hX := (core_facts g2).2.1
  refine ⟨g2, g7, g8, ⟨g3, g4⟩, fun q t hq h0 hl r hr a b e ha => ?_, fun s v t ht r hr a b e ha => ?_⟩
  · subst hq
    exact code_conv hX e ha fun H => g5 q r hr ⟨⟨h0, hl⟩, H⟩
  · obtain ⟨t0, tl, j, hj⟩ := N4_6BoundaryFamily.exists_landing_stop_index hX.gen ht
    have hc : landingCode (j.1:ℝ).toNNReal j.2 p.1 = t := (landingCode_eq hX.cont _ _).trans hj
    subst hc
    exact code_conv hX e ha fun H => g6 j r hr ⟨⟨t0, tl⟩, H⟩

end IGBlueprint.Lib.N72_4Fin.Use
