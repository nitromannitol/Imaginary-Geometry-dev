import IGBlueprint.Lib.N34_5FinAsmO

/-!
# Node 34.5, assembly: the survey is valid and passes the tests

`Facts`: the conclusions of the steps for one setup. `valid`, `tests`: the hypotheses of node 34.2 for the survey `srv`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ} {m : ℤ}

/-- The past and the field off the disk. -/
abbrev pof (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (h : PlaneField) : Curve × Patch :=
  (pst k q j h, off k u q L R j h)

/-- The conclusions of the steps for one setup. -/
structure Facts (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (e : PlaneField → Inward) (g : ℕ → PlaneField → ℤ)
    (m : ℤ) : Prop where
  setup : Setup k u q L R e g
  ok : ∀ᵐ h ∂plaw (sd k), Ok k u q L R e h
  disk : ∀ j, Given (lawAt k u q j) (fun h => (pst k q j h, off k u q L R j h, wrd k q e g m j h))
    (fun h => (e h).diskField (ordinaryInversion k) (lev k q e j h) (fld k u L j h))
    (fun y => gffLaw dWin (y.2.2.harmonic (ordinaryInversion k).q ((ordinaryInversion k).C + (ordinaryInversion k).P)))
  proj : ∀ j, ∃ X : PlaneField → PlaneField, Measurable X ∧ X =ᵐ[lawAt k u q j] fld k u L j ∧
    ProjectionTest (lawAt k u q j) (readSigma (lawAt k u q j) (pof k u q L R j)) X 0 (fun h => (e h).survivor (tm k q j h))
  pin : ∀ i j, ∀ᵐ h ∂plaw (sd k), h ∈ act k u q i → h ∈ act k u q j →
    (L i h).groundIndex - (L j h).groundIndex = g i h - g j h
  lvl : ∀ j, Recovers (lawAt k u q j) (pst k q j) (fun h => (wal L R j h, (len k u q L R j h).chartCode,
    (e h).levels (ordinaryInversion k) (lev k q e j h) (g j h + m)))
  rcd : ∀ j, Recovers (lawAt k u q j) (pst k q j) (fun h => (ck k q j h, (sph (ctr k h) (e h)).record (ck k q j h)))
  old : ∀ j i, Recovers (lawAt k u q j) (pof k u q L R j)
    (fun h => if tm k q i h ≤ tm k q j h then some (pof k u q L R i h, g i h - g j h) else none)
  edge : ∀ j (V : Window), Recovers ((lawAt k u q j).restrict {h | insideCompactly V ((e h).U (lev k q e j h))})
    (fun h => (off k u q L R j h, (reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)).part (win (closure (points V))ᶜ)))
    (fun h => restrictField (win (closure (points V))ᶜ) (fld k u L j h))

theorem facts (s2 : SameStep) (s3 : ClockStep) (s6 : DiskStep) (s7 : ProjStep) (s8 : PinStep) (s9 : ReadStep) (s10 : EdgeStep)
    (S : Setup k u q L R e g) : ∃ m, Facts k u q L R e g m := by
  obtain ⟨m, hm⟩ := s6 k u q L R e g S
  have h8 := s8 k u q L R e g S
  have h9 := s9 s2 k u q L R e g S h8
  exact ⟨m, S, ok_ae s3 S, hm, s7 k u q L R e g S, h8, fun j => (h9 j).1 m, fun j => (h9 j).2.1, fun j => (h9 j).2.2,
    s10 k u q L R e g S⟩

namespace Facts

variable (F : Facts k u q L R e g m)
include F

theorem ok_at (j : ℕ) : ∀ᵐ h ∂lawAt k u q j, Ok k u q L R e h ∧ h ∈ act k u q j :=
  Eventually.and ((law_ac j).ae_le F.ok) (mem_act_ae F.setup.toBase j)

theorem pof_meas (j : ℕ) : AEMeasurable (pof k u q L R j) (lawAt k u q j) := by
  have h := (F.disk j).1
  exact (measurable_fst.comp_aemeasurable h).prodMk ((measurable_fst.comp measurable_snd).comp_aemeasurable h)

theorem read_pst (j : ℕ) : Recovers (lawAt k u q j) (pof k u q L R j) (pst k q j) := rec_map (F.pof_meas j) measurable_fst

/-- The word is read from the past. -/
theorem read_wrd (j : ℕ) : Recovers (lawAt k u q j) (pst k q j) (wrd k q e g m j) := by
  have h1 := Recovers.trans (F.lvl j) (rec_map (Recovers.meas (F.lvl j)) (f := fun y => y.2.2.2.2 ((⌈y.2.2.1⌉ : ℤ) : ℝ)) (by
    exact meas_after.comp (((measurable_fst).comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_snd).comp (measurable_snd.comp measurable_snd)))))
  refine rec_congr h1 (ae_of_all _ fun _ => rfl) (ae_of_all _ fun h => ?_)
  show (e h).word _ (min (lev k q e j h) ((⌈lev k q e j h⌉ : ℤ) : ℝ)) _ = _
  rw [min_eq_left (Int.le_ceil _)]
  rfl

theorem read_ck (j : ℕ) : Recovers (lawAt k u q j) (pst k q j) (ck k q j) :=
  Recovers.trans (F.rcd j) (rec_map (Recovers.meas (F.rcd j)) measurable_fst)

/-- The observation at the mark is read from the past and the field off the disk. -/
theorem read_Zc (j : ℕ) : Recovers (lawAt k u q j) (pof k u q L R j) (Zc k u q L R e g m j) := by
  have h1 := F.read_pst j
  refine Recovers.pair (Recovers.trans h1 (F.read_ck j)) (Recovers.pair ?_ (Recovers.trans h1 (F.read_wrd j)))
  exact rec_map (F.pof_meas j) (meas_some.comp (measurable_const.prodMk measurable_id))

omit F in
/-- The past and the field off the disk in the observation. -/
def dat (z : ℝ × Hst × CircleWord) : Curve × Patch := z.2.1.elim default Prod.snd

omit F in
theorem meas_dat : Measurable dat := by
  have h : Measurable fun o : Hst => o.elim (default : Curve × Patch) Prod.snd := meas_opt measurable_snd
  exact h.comp (measurable_fst.comp measurable_snd)

theorem read_pof (j : ℕ) : Recovers (lawAt k u q j) (Zc k u q L R e g m j) (pof k u q L R j) :=
  ⟨(Recovers.meas (F.read_Zc j)), dat, meas_dat, ae_of_all _ fun _ => rfl⟩

theorem Z_ae (j : ℕ) : ∀ᵐ h ∂lawAt k u q j, (srv k u q L R e g m).Z j h = Zc k u q L R e g m j h :=
  (F.ok_at j).mono fun _ h => h.1.Z_eq h.2

theorem law_eq (j : ℕ) : (srv k u q L R e g m).law (plaw (sd k)) j = lawAt k u q j :=
  Measure.restrict_congr_set (F.ok.mono fun _ o => propext (o.act_iff j))

theorem ck_le_ae (i j : ℕ) : ∀ᵐ h ∂lawAt k u q j, ck k q i h ≤ ck k q j h ↔ tm k q i h ≤ tm k q j h :=
  (F.ok_at j).mono fun _ h => h.1.ck_le

/-- The observation at an earlier mark. -/
theorem old_Z (j i : ℕ) : Recovers (lawAt k u q j) (pof k u q L R j)
    (fun h => if tm k q i h ≤ tm k q j h then some (Zc k u q L R e g m i h, g i h - g j h) else none) := by
  obtain ⟨hm, f, hf, hfe⟩ := F.read_Zc i
  have h1 := F.old j i
  have hF : Measurable fun o : Option ((Curve × Patch) × ℤ) => o.elim (none : Option ((ℝ × Hst × CircleWord) × ℤ)) fun a =>
      some (f a.1, a.2) :=
    meas_opt (meas_some.comp ((hf.comp measurable_fst).prodMk measurable_snd))
  refine rec_congr (Recovers.trans h1 (rec_map (Recovers.meas h1) hF)) (ae_of_all _ fun _ => rfl) ?_
  have h2 := (ae_act F.setup.toBase i).1 hfe
  filter_upwards [(law_ac j).ae_le h2, mem_act_ae F.setup.toBase j] with h h3 h4
  by_cases h5 : tm k q i h ≤ tm k q j h
  · have h6 : h ∈ act k u q i := lt_of_le_of_lt h5 h4
    simp only [ite_eq_left h5, Option.elim_some]
    rw [show f (pof k u q L R i h) = _ from h3 h6]
  · simp only [ite_eq_right h5, Option.elim_none]

theorem read_time : ∀ j, AEMeasurable (ck k q j) (lawAt k u q j) := fun j => (Recovers.meas (F.read_ck j))

/-- The history is read at each time before the mark. -/
theorem read_hst (j : ℕ) (t : ℝ) : ∃ G : Curve × Patch → Hst, Measurable G ∧
    ∀ᵐ h ∂lawAt k u q j, t ≤ ck k q j h → G (pof k u q L R j h) = hst k u q L R t h := by
  choose hm E hE hEe using fun i => F.old_Z j i
  let p : ℕ → Curve × Patch → Prop := fun i z => E i z ∈ some '' {y : (ℝ × Hst × CircleWord) × ℤ | y.1.1 = t}
  have hp : ∀ i, MeasurableSet {z | p i z} := fun i =>
    hE i (MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _
      ⟨_, (measurable_fst.comp measurable_fst) (measurableSet_singleton t), rfl⟩))
  let f : ℕ → Curve × Patch → Hst := fun i z => (E i z).elim none fun y => y.1.2.1
  have hf : ∀ i, Measurable (f i) := fun i => by
    have : Measurable fun o : Option ((ℝ × Hst × CircleWord) × ℤ) => o.elim (none : Hst) fun y => y.1.2.1 :=
      meas_opt (measurable_fst.comp (measurable_snd.comp measurable_fst))
    exact this.comp (hE i)
  obtain ⟨G, hG, hG0, hG1⟩ := meas_first hp hf none
  refine ⟨G, hG, ?_⟩
  filter_upwards [F.ok_at j, ae_all_iff.2 hEe] with h o h1 ht
  have key : ∀ i, p i (pof k u q L R j h) ↔ h ∈ act k u q i ∧ ck k q i h = t := fun i => by
    show E i (pof k u q L R j h) ∈ _ ↔ _
    rw [h1 i]
    constructor
    · rintro ⟨y, hy, hy'⟩
      by_cases h5 : tm k q i h ≤ tm k q j h
      · rw [ite_eq_left h5] at hy'
        obtain rfl := Option.some_injective _ hy'
        exact ⟨lt_of_le_of_lt h5 o.2, hy⟩
      · rw [ite_eq_right h5] at hy'
        exact absurd hy' (by simp)
    · rintro ⟨h2, h3⟩
      have h5 : tm k q i h ≤ tm k q j h := o.1.ck_le.1 (h3 ▸ ht)
      rw [ite_eq_left h5]
      exact ⟨_, h3, rfl⟩
  by_cases H : ∃ i, h ∈ act k u q i ∧ ck k q i h = t
  · obtain ⟨i, h2, h3⟩ := H
    rw [hG1 _ i ((key i).2 ⟨h2, h3⟩) fun i' h4 => o.1.ck_inj (((key i').1 h4).2.trans h3.symm)]
    have h5 : tm k q i h ≤ tm k q j h := o.1.ck_le.1 (h3 ▸ ht)
    show (E i (pof k u q L R j h)).elim none _ = _
    rw [h1 i, ite_eq_left h5, ← h3, o.1.hst_eq h2]
    rfl
  · rw [hG0 _ fun i h4 => H ⟨i, (key i).1 h4⟩]
    unfold hst
    rw [dite_eq_right H]

/-- **The survey is valid.** -/
theorem valid : (srv k u q L R e g m).valid (plaw (sd k)) := by
  have hk := F.setup.flow
  have B := F.setup.toBase
  refine ⟨?_, ?_, fun j => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := Ok.period_eq hk
    have h4 : ∀ r : ℝ, r = (sd k).r → HasLawOn (plaw (sd k)) (nf r u 0) (wpField r) := by
      rintro _ rfl
      exact ⟨(measurable_nf _ _ _).aemeasurable, law_nf (good hk) u 0⟩
    exact h4 _ (h1.trans h3.symm)
  · filter_upwards [F.ok] with h o
    refine ⟨o.chain, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have hab' : a < b := o.mono.lt_iff_lt.1 hab
    obtain ⟨_, _, _, G, _, _⟩ := o.geo.world
    obtain ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, h2⟩ := G.thru.dense.exists_between hab'
    have hj : h ∈ act k u q j := by
      have : b < (ctr k h).through u := by rw [o.I_eq] at hb; exact hb
      exact h2.2.trans this
    refine ⟨j, (o.act_iff j).2 hj, ?_⟩
    rw [o.time hj]
    exact ⟨o.mono h2.1, o.mono h2.2⟩
  · exact (null_act B j).congr (F.ok.mono fun _ o => propext (o.act_iff j).symm)
  · have hZ := F.Z_ae j
    have hz := F.read_pof j
    rw [F.law_eq j]
    have hZs : ∀ᵐ h ∂lawAt k u q j, Zc k u q L R e g m j h = (srv k u q L R e g m).Z j h := hZ.mono fun _ h => h.symm
    have hfld : ∀ᵐ h ∂lawAt k u q j, (srv k u q L R e g m).field j h = fld k u L j h := (F.ok_at j).mono fun _ h => h.1.field_eq j
    refine ⟨(Recovers.meas (F.read_Zc j)).congr hZs, ?_, ?_, ?_, fun i => ?_, fun t => ?_, ?_⟩
    · obtain ⟨X, hX, hXe, -⟩ := F.proj j
      exact hX.aemeasurable.congr (hXe.trans (hfld.mono fun _ h => h.symm))
    · intro V
      have hs : ∀ᵐ h ∂lawAt k u q j, (srv k u q L R e g m).s j h = lev k q e j h := (F.ok_at j).mono fun _ h => h.1.level h.2
      have hν : (lawAt k u q j).restrict {h | insideCompactly V ((sph (ctr k h) (e h)).U ((srv k u q L R e g m).s j h))} =
          (lawAt k u q j).restrict {h | insideCompactly V ((e h).U (lev k q e j h))} := by
        refine Measure.restrict_congr_set (hs.mono fun h h1 => ?_)
        refine propext ?_
        show insideCompactly V ((e h).U ((srv k u q L R e g m).s j h)) ↔ insideCompactly V ((e h).U (lev k q e j h))
        rw [h1]
      show Recovers ((lawAt k u q j).restrict {h | insideCompactly V ((sph (ctr k h) (e h)).U ((srv k u q L R e g m).s j h))})
        _ _
      rw [hν]
      have hE := F.edge j V
      have hac : (lawAt k u q j).restrict {h | insideCompactly V ((e h).U (lev k q e j h))} ≪ lawAt k u q j :=
        Measure.restrict_le_self.absolutelyContinuous
      have h1 := (Recovers.meas (F.read_Zc j)).mono_ac hac
      have h2 := h1.prodMk (measurable_snd.comp_aemeasurable hE.1)
      refine rec_congr (Recovers.trans (rec_map h2 (f := fun y => ((dat y.1).2, y.2))
        ((measurable_snd.comp (meas_dat.comp measurable_fst)).prodMk measurable_snd)) hE)
        (Eventually.mono (hac.ae_le hZs) fun h h3 => ?_) (Eventually.mono (hac.ae_le hfld) fun h h3 => ?_)
      · exact Prod.ext h3 rfl
      · show restrictField _ (fld k u L j h) = restrictField _ ((srv k u q L R e g m).field j h)
        rw [h3]
    · refine rec_congr (Recovers.trans hz (Recovers.trans (F.read_pst j) (Recovers.trans (F.rcd j)
        (rec_map (Recovers.meas (F.rcd j)) measurable_snd)))) hZs ?_
      filter_upwards [F.ok_at j] with h o
      show _ = (sph _ _).record _
      rw [o.1.time o.2]
    · have h1 := F.old_Z j i
      have hG : Measurable fun o : Option ((ℝ × Hst × CircleWord) × ℤ) => o.elim (none : Option ((ℝ × Hst × CircleWord) × ℤ × ℤ))
          fun a => some (a.1, a.2, a.2) :=
        meas_opt (meas_some.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)))
      refine rec_congr (Recovers.trans hz (Recovers.trans h1 (rec_map (Recovers.meas h1) hG))) hZs ?_
      filter_upwards [F.ok_at j, (law_ac j).ae_le (F.pin i j)] with h o hp
      show _ = if h ∈ (srv k u q L R e g m).active i ∧ (srv k u q L R e g m).time i h ≤ (srv k u q L R e g m).time j h then
        some ((srv k u q L R e g m).Z i h, (g i h + m) - (g j h + m), pn k u L i h - pn k u L j h) else none
      by_cases h5 : tm k q i h ≤ tm k q j h
      · have h6 : h ∈ act k u q i := lt_of_le_of_lt h5 o.2
        have h7 : h ∈ (srv k u q L R e g m).active i ∧ (srv k u q L R e g m).time i h ≤ (srv k u q L R e g m).time j h := by
          rw [o.1.time h6, o.1.time o.2]
          exact ⟨(o.1.act_iff i).2 h6, o.1.ck_le.2 h5⟩
        simp only [ite_eq_left h5, ite_eq_left h7, Option.elim_some]
        rw [o.1.Z_eq h6, ← hp h6 o.2]
        have e1 : g i h + m - (g j h + m) = (L i h).groundIndex - (L j h).groundIndex := by rw [hp h6 o.2]; ring
        have e2 : pn k u L i h - pn k u L j h = (L i h).groundIndex - (L j h).groundIndex := by unfold pn; ring
        rw [e1, e2]
      · have h7 : ¬ (h ∈ (srv k u q L R e g m).active i ∧
            (srv k u q L R e g m).time i h ≤ (srv k u q L R e g m).time j h) := by
          rintro ⟨h8, h9⟩
          rw [o.1.time ((o.1.act_iff i).1 h8), o.1.time o.2] at h9
          exact h5 (o.1.ck_le.1 h9)
        simp only [ite_eq_right h5, ite_eq_right h7, Option.elim_none]
    · obtain ⟨G, hG, hGe⟩ := F.read_hst j t
      have hac : (lawAt k u q j).restrict {h | t ≤ (srv k u q L R e g m).time j h} ≪ lawAt k u q j :=
        Measure.restrict_le_self.absolutelyContinuous
      have hn : NullMeasurableSet {h | t ≤ ck k q j h} (lawAt k u q j) := nullMeasurableSet_le aemeasurable_const (F.read_time j)
      have hν : (lawAt k u q j).restrict {h | t ≤ (srv k u q L R e g m).time j h} = (lawAt k u q j).restrict {h | t ≤ ck k q j h} := by
        refine Measure.restrict_congr_set ((F.ok_at j).mono fun h o => propext ?_)
        show t ≤ (srv k u q L R e g m).time j h ↔ t ≤ ck k q j h
        rw [o.1.time o.2]
      have h1 : ∀ᵐ h ∂(lawAt k u q j).restrict {h | t ≤ (srv k u q L R e g m).time j h},
          G (pof k u q L R j h) = hst k u q L R t h := by
        rw [hν, ae_restrict_iff'₀ hn]; exact hGe
      have h2 := rec_ac hz hac
      exact rec_congr (Recovers.trans h2 (rec_map (Recovers.meas h2) hG)) (hac.ae_le hZs) h1
    · filter_upwards [F.ok_at j, (law_ac j).ae_le (ae_all_iff.2 fun i => F.pin i j)] with h o hp i hi
      have h6 := (o.1.act_iff i).1 hi
      show pn k u L i h - pn k u L j h = (g i h + m) - (g j h + m)
      have e2 : pn k u L i h - pn k u L j h = (L i h).groundIndex - (L j h).groundIndex := by unfold pn; ring
      rw [e2, hp i h6 o.2]; ring

/-- **The survey passes the tests**, in the wording of the other group. -/
theorem tests : tests' (srv k u q L R e g m) (plaw (sd k)) := by
  intro j
  have hq : 0 < (ordinaryInversion k).q := div_pos (by norm_num) F.setup.flow.1
  have hZs : ∀ᵐ h ∂lawAt k u q j, Zc k u q L R e g m j h = (srv k u q L R e g m).Z j h := (F.Z_ae j).mono fun _ h => h.symm
  have hfld : ∀ᵐ h ∂lawAt k u q j, (srv k u q L R e g m).field j h = fld k u L j h := (F.ok_at j).mono fun _ h => h.1.field_eq j
  rw [F.law_eq j]
  constructor
  · obtain ⟨X, hX, hXe, hp⟩ := F.proj j
    refine ⟨X, hX, hXe.trans (hfld.mono fun _ h => h.symm), ?_⟩
    have hs : readSigma (lawAt k u q j) (pof k u q L R j) = readSigma (lawAt k u q j) ((srv k u q L R e g m).Z j) :=
      (sigma_eq (F.read_Zc j) (F.read_pof j)).trans (N42_1Fin.readSigma_congr hZs)
    rw [← hs]
    intro n v hv w
    filter_upwards [hp n v hv w, F.ok_at j] with h h1 o h2
    refine h1 fun i => ?_
    have h3 : (sph (ctr k h) (e h)).survivor ((srv k u q L R e g m).time j h) = (e h).survivor (tm k q j h) := by
      rw [o.1.time o.2]
      show points ((e h).U ((sph (ctr k h) (e h)).A (clk (ctr k h) (tm k q j h)))) = _
      rw [o.1.A_ck]; rfl
    exact (h2 i).trans h3.subset
  · have hw' : Measurable fun y : ℝ × Hst × CircleWord => y.2.2 := measurable_snd.comp measurable_snd
    have hG := F.disk j
    set K : CircleWord → Measure DiskField := fun a =>
      gffLaw dWin (a.harmonic (ordinaryInversion k).q ((ordinaryInversion k).C + (ordinaryInversion k).P)) with hK
    have hKp : ProbKernelOn (Rcp (ordinaryInversion k).ρ) K := kern_gff _ _ _ hq
    show Given (lawAt k u q j) ((srv k u q L R e g m).Z j) ((srv k u q L R e g m).chart j) fun y => K y.2.2
    refine given_word (F := fun h => (pst k q j h, off k u q L R j h, wrd k q e g m j h))
      (G := fun h => (e h).diskField (ordinaryInversion k) (lev k q e j h) (fld k u L j h)) (w := fun y => y.2.2)
      (meas_rcp _) hKp hw' hG ?_ ?_ ?_ ?_
    · refine rec_congr ?_ (ae_of_all _ fun _ => rfl) hZs
      have h1 : Recovers (lawAt k u q j) (fun h => (pst k q j h, off k u q L R j h, wrd k q e g m j h)) (pof k u q L R j) :=
        rec_map (F.disk j).1 (f := fun y => (y.1, y.2.1)) (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      exact Recovers.trans h1 (F.read_Zc j)
    · filter_upwards [F.ok_at j] with h o
      show _ = (sph (ctr k h) (e h)).diskField _ ((srv k u q L R e g m).s j h) ((srv k u q L R e g m).field j h)
      rw [o.1.level o.2, o.1.field_eq j]; rfl
    · filter_upwards [hZs] with h h1
      rw [← h1]; rfl
    · filter_upwards [hZs, F.ok_at j] with h h1 o
      rw [← h1]; exact o.1.wrd_mem o.2

end Facts

end IGBlueprint.Lib.N34_5Fin
