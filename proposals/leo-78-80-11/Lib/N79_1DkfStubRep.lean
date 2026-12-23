import IGBlueprint.Lib.N79_1DkfStubRoot
import IGBlueprint.Lib.N40_2RepStaD
import IGBlueprint.Lib.N28_3AbsoluteUniform
import IGBlueprint.Lib.N28_4FinRkB
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N25_2GffLaw

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1StubRep.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged. -/


/-!
# 79.1, piece (b): the disk field which the reader picks, in the plane

`fieldRep`: almost surely the disk field read at the capacity time one is the plane field in the chart at that time, shifted
by `-(i + N) r`, where `i` is the aligned index at the time zero and `N` counts the turns of the driver at the time one.

Proof: the pair (inward path, field in the chart) is conditionally a disk sample (restart at the time one), so the reader
returns a sample `b` with `cut = b + j r`, and `b` has bank value zero. The bank value of the plane field does not change
between the times zero and one, and at the time zero it is `i r`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N40_2Rep

noncomputable section

/-- a disk field which reads its word on the openings has bank value zero -/
theorem capBankRead_zero_of_reads {p : Seed} {w v : ℝ} (hw : (CircleWord.reciprocal w v p.ρ).legal) (K : Fld punctured)
    (hread : ∀ o : Opening, o.a = CircleWord.reciprocal w v p.ρ → o.valid → o.unforced →
      o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) K)) :
    Tendsto (fun n => capBankRead p w v K n) atTop (𝓝 0) := by
  let a := code (openingCodeIndex p.ρ w v)
  let o := PlaneTurn.before w v p.ρ (target a) (radius a) (anchor a)
  obtain ⟨hv,hu,hI⟩ := openingCodeIndex_spec hw
  have hlim := hread o rfl hv hu
  have hheight := heights_at_unforced (show o.unforced from hu) p.q
  change o.interval = _ at hI
  change Tendsto (fun n => (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) K) (bankTest _ (bumpIn o.interval) n))
    atTop (𝓝 (o.word.heights p.q o.x)) at hlim
  rw [hI] at hlim
  have h := hlim.sub_const (o.word.heights p.q o.x)
  rw [sub_self] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [hheight]
  rfl

theorem eventually_capBankMass {p : Seed} {w v : ℝ} (hw : (CircleWord.reciprocal w v p.ρ).legal) :
    ∀ᶠ n in atTop, capBankMass p w v n = 1 := by
  let a := code (openingCodeIndex p.ρ w v)
  let o := PlaneTurn.before w v p.ρ (target a) (radius a) (anchor a)
  obtain ⟨hv,-,hI⟩ := openingCodeIndex_spec hw
  have hmass := BankTest.eventually_mass_bankTest (show o.valid from hv)
  change o.interval = _ at hI
  rw [hI] at hmass
  exact hmass

/-- the bank value of the plane field is the same at the capacity times zero and one -/
theorem bank_const {p : Seed} (hp : p.good) {u v : PlanePair p → ℝ}
    (hends : ∀ᵐ x ∂entrance p,
      Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => cutBankRead p x.1 1 x.2.rep n) atTop (𝓝 (v x))) :
    ∀ᵐ x ∂entrance p, u x = v x := by
  choose R hRm hRe using fun s n => exists_measurable_cutBankRead p s n
  obtain ⟨ε,hε,τ,hτ,hInc⟩ := IGBlueprint.Lib.N28_4Fin.Rk.short_bank_increment_inMeasure hp R hRm hRe
  set c : ℝ := 1 with hc1
  have hc : 0 < c := one_pos
  let P := entrance p
  let E := fun m => bankPartitionEvent (p := p) c ε τ m
  let V := fun n (x : PlanePair p) => R c n (x.1,x.2.rep)
  let U := fun n (x : PlanePair p) => R 0 n (x.1,x.2.rep)
  haveI := N24_5.Closed.isProb_entrance hp
  have hE (m : ℕ) : MeasurableSet (E m) := measurableSet_bankPartitionEvent c ε τ m
  have hcanon := (N24_5.Closed.isEntrance hp).2.2.1
  have hcover : ∀ᵐ x ∂P, ∃ m, x ∈ E m := by
    filter_upwards [hcanon] with x hx
    exact exists_bankPartitionEvent hc hε hτ (N24_5.continuous_U_of_generated (fun t => (hx.2 t).1))
  have hUV : ∀ᵐ x ∂P, Tendsto (fun n => U n x) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => V n x) atTop (𝓝 (v x)) := by
    filter_upwards [hends,hcanon] with x hx hcan
    have he : x.1.generated := fun t => (hcan.2 t).1
    exact ⟨hx.1.congr' (Eventually.of_forall fun n => (hRe 0 n x.1 he x.2.rep).symm),
      hx.2.congr' (Eventually.of_forall fun n => (hRe c n x.1 he x.2.rep).symm)⟩
  have hlocal (m : ℕ) : ∀ᵐ x ∂P.restrict (E m), u x = v x := by
    let Z := fun n j (x : PlanePair p) => R (bankPartition c m j) n (x.1,x.2.rep)
    by_cases hw : c/(m+1 : ℕ) ≤ τ
    · have hz (j : ℕ) (hj : j < m+1) : TendstoInMeasure (P.restrict (E m))
          (fun n x => Z n (j+1) x-Z n j x) atTop (fun _ => 0) := by
        have hs := (bankPartition_mem hc.le (m := m) (j := j) hj.le).1
        have hgap := bankPartition_gap c m j
        have ht : bankPartition c m j < bankPartition c m (j+1) := by
          have hp' : 0 < c/(m+1 : ℕ) := by positivity
          linarith
        refine hInc (E m) hs ht (hgap.trans_le hw) ?_
        filter_upwards [ae_restrict_mem (hE m),ae_restrict_of_ae hcanon] with x hx hcan
        exact fun t ht' => bankPartitionEvent_osc hx (N24_5.continuous_U_of_generated (fun r => (hcan.2 r).1)) hj ht'
      have hh := tendstoInMeasure_telescoping (m+1) hz
      have ht : TendstoInMeasure (P.restrict (E m)) (fun n x => V n x-U n x) atTop (fun _ => 0) := by
        simpa only [Z,bankPartition_end,bankPartition_zero,U,V] using hh
      obtain ⟨ns,hns,hns'⟩ := ht.exists_seq_tendsto_ae
      filter_upwards [ae_restrict_of_ae hUV,hns'] with x hx h'
      have hl := tendsto_nhds_unique ((hx.2.sub hx.1).comp hns.tendsto_atTop) h'
      linarith
    · have hEmpty : E m = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => hw hx.1
      rw [hEmpty,Measure.restrict_empty,ae_zero]
      simp
  have hall : ∀ᵐ x ∂P, ∀ m, x ∈ E m → u x = v x :=
    ae_all_iff.2 fun m => (ae_restrict_iff' (hE m)).1 (hlocal m)
  filter_upwards [hall,hcover] with x hx ⟨m,hm⟩
  exact hx m hm

/-- the field read at the capacity time one is a disk sample with bank value zero -/
theorem field_sample (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ) :
    ∀ᵐ x ∂entrance (planeSeed p), ∃ b : DiskField, ∃ j : ℤ,
      restrictField punctured (stubField p ℓ (x.1.record p.ρ 1) (x.1.rechart (planeSeed p) 1 x.2)) =
        restrictField punctured b ∧
      cutExteriorField (planeSeed p) x.1 1 x.2.rep = shift (restrictField punctured b) (j * (planeSeed p).r) ∧
      Tendsto (fun n => capBankRead (planeSeed p) (x.1.w 1) (x.1.v 1) (restrictField punctured b) n) atTop (𝓝 0) := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hq : 0 < (planeSeed p).q := hgood.1
  have hr := N21_2.seed_r_pos hgood
  have := N24_5.Closed.isProb_entrance hgood
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have : StandardBorelSpace (Fld punctured) := LQGMetric.standardBorelSpace_distOn punctured
  obtain ⟨E, hE, hEa, hEg⟩ := N28_3.exists_uniform_absolute_bank_event
  obtain ⟨L', hG, hLm, hLp, hL'⟩ := exists_restart hgood 1
  let G : Set (N29_1.ExteriorRecord × DiskPair) :=
    {x | restrictField punctured (ℓ (x.1.2.2, redD (planeSeed p) x.2.2)) = restrictField punctured x.2.2 ∧
      x.2.2 - regular dWin (x.1.2.2.harmonic (planeSeed p).q (planeSeed p).C) ∈ E}
  have hGm : MeasurableSet G := by
    have h1 : Measurable fun x : N29_1.ExteriorRecord × DiskPair => x.1.2.2 := measurable_fst.snd.snd
    have h2 : Measurable fun x : N29_1.ExteriorRecord × DiskPair => restrictField punctured x.2.2 :=
      (N25_2.measurable_restrictField punctured_le).comp measurable_snd.snd
    have h3 : Measurable fun x : N29_1.ExteriorRecord × DiskPair =>
        restrictField punctured (ℓ (x.1.2.2, redD (planeSeed p) x.2.2)) :=
      (N25_2.measurable_restrictField punctured_le).comp
        (hℓ.1.comp (h1.prodMk ((measurable_redD (planeSeed p)).comp measurable_snd.snd)))
    exact (measurableSet_eq_fun h3 h2).inter
      ((measurable_subD.comp (measurable_snd.snd.prodMk ((measurable_harm (planeSeed p)).comp h1))) hE)
  have h1 := ae_exists_lift (measurable_redD (planeSeed p)) (measurableSet_redD hr) hG hLm hLp hGm (by
    filter_upwards [hL', ae_generated hgood] with x h2 he
    obtain ⟨-, hlegal⟩ := record_word hgood he 1
    rw [h2]
    set a := (x.1.record (planeSeed p).ρ 1).2.2 with ha
    have hC : (planeSeed p).C = refC p := by
      unfold Seed.C Seed.σ refC planeSeed lam InteractingSLE.sleLambda
      ring
    have hdl : L a = dlaw (planeSeed p) a := by
      change L a = diskK p.q 0 (planeSeed p).C a
      rw [hC]
      exact RepDisk.data_unique hq hlegal.1 (N24_2Fin.not_killed_of_legal hlegal) (RepDisk.data_of_kernels hL hlegal.1)
        (RepDisk.data_of_kernels (RepDisk.diskKernels_diskK hq) hlegal.1)
    have h3 : ∀ᵐ y ∂dlaw (planeSeed p) a, restrictField punctured (ℓ (a, redD (planeSeed p) y.2)) = restrictField punctured y.2 := by
      rw [← hdl]
      exact hℓ.2 a hlegal
    have h4 : ∀ᵐ y ∂dlaw (planeSeed p) a, y.2 - regular dWin (a.harmonic (planeSeed p).q (planeSeed p).C) ∈ E := by
      have hm : LocallyIntegrableOn (a.harmonic (planeSeed p).q (planeSeed p).C) (points dWin) :=
        (contOn_harmonic a (planeSeed p).q (planeSeed p).C).locallyIntegrableOn dWin.isOpen.measurableSet
      have := N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible hm
      have h5 := hEa (N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible hm)
      have h6 : (dlaw (planeSeed p) a).map Prod.snd = gffLaw dWin (a.harmonic (planeSeed p).q (planeSeed p).C) := (dlaw_coupling hq hlegal.1).2
      rw [← h6] at h5
      exact ae_of_ae_map measurable_snd.aemeasurable h5
    filter_upwards [h3, h4] with y hy3 hy4
    exact ⟨hy3, hy4⟩)
  filter_upwards [h1, ae_generated hgood] with x ⟨b, hb, hg1, hg2⟩ he
  obtain ⟨hword, hlegal⟩ := record_word hgood he 1
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 hb
  refine ⟨b, j, ?_, hj, ?_⟩
  · change restrictField punctured (ℓ ((x.1.record (planeSeed p).ρ 1).2.2, x.1.rechart (planeSeed p) 1 x.2)) = _
    have hb' : redD (planeSeed p) b = x.1.rechart (planeSeed p) 1 x.2 := hb
    rw [← hb']
    exact hg1
  · have hw : (CircleWord.reciprocal (x.1.w 1) (x.1.v 1) (planeSeed p).ρ).legal := hlegal
    refine capBankRead_zero_of_reads hw _ fun o ho hv hu => ?_
    have hX := N73_1Fin.mem_Icc_of_generated he 1
    have hword' : CircleWord.reciprocal (x.1.w 1) (x.1.v 1) (planeSeed p).ρ =
        CircleWord.reciprocal (-fracTurn (x.1.U 1)) (-(fracTurn (x.1.U 1) + x.1.X 1)) (planeSeed p).ρ := by
      congr 1
      unfold PlaneRay.v PlaneRay.w
      ring
    refine hEg (planeSeed p) hgood _ _ hX b ?_ o (ho.trans hword') hv hu
    rw [← hword']
    exact hg2

/-- **The field read at the capacity time one, in the plane.** -/
theorem fieldRep (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ) :
    ∀ᵐ x ∂entrance (planeSeed p), ∀ i N : ℤ, (x.1.addIndex i).aligned (planeSeed p) x.2.rep →
      x.1.U 1 - fracTurn (x.1.U 1) = N * fullTurn →
      restrictField punctured (stubField p ℓ (x.1.record p.ρ 1) (x.1.rechart (planeSeed p) 1 x.2)) =
        shift (cutExteriorField (planeSeed p) x.1 1 x.2.rep) (-(((i + N : ℤ) : ℝ) * (planeSeed p).r)) := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hr := N21_2.seed_r_pos hgood
  have hs := field_sample p hp L hL ℓ hℓ
  have hcanon := (N24_5.Closed.isEntrance hgood).2.2.1
  -- at the time one the bank value of the plane field is `(j - N) r`
  have h1 : ∀ᵐ x ∂entrance (planeSeed p), ∀ (b : DiskField) (j N : ℤ),
      cutExteriorField (planeSeed p) x.1 1 x.2.rep = shift (restrictField punctured b) (j * (planeSeed p).r) →
      Tendsto (fun n => capBankRead (planeSeed p) (x.1.w 1) (x.1.v 1) (restrictField punctured b) n) atTop (𝓝 0) →
      x.1.U 1 - fracTurn (x.1.U 1) = N * fullTurn →
      Tendsto (fun n => cutBankRead (planeSeed p) x.1 1 x.2.rep n) atTop (𝓝 (((j - N : ℤ) : ℝ) * (planeSeed p).r)) := by
    filter_upwards [ae_generated hgood] with x he b j N hcut hlim hN
    have hw : (CircleWord.reciprocal (x.1.w 1) (x.1.v 1) (planeSeed p).ρ).legal := (record_word hgood he 1).2
    have h2 := (hlim.add_const ((j : ℝ) * (planeSeed p).r)).add_const (-((N : ℝ) * (planeSeed p).r))
    have e : (0 : ℝ) + (j : ℝ) * (planeSeed p).r + -((N : ℝ) * (planeSeed p).r) = ((j - N : ℤ) : ℝ) * (planeSeed p).r := by push_cast; ring
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [N28_3.capBankRead_shift hw (restrictField punctured b) (j * (planeSeed p).r), eventually_capBankMass hw]
      with n hn hm
    have hft : fullTurn ≠ 0 := by unfold fullTurn; positivity
    have hN' : fracTurn (x.1.U 1) - x.1.U 1 = -(N * fullTurn) := by linarith
    unfold cutBankRead
    rw [hcut, hn, hm, hN']
    field_simp
  have h0 : ∀ᵐ x ∂entrance (planeSeed p), ∀ i : ℤ, (x.1.addIndex i).aligned (planeSeed p) x.2.rep →
      Tendsto (fun n => cutBankRead (planeSeed p) x.1 0 x.2.rep n) atTop (𝓝 ((i : ℝ) * (planeSeed p).r)) := by
    filter_upwards [hcanon] with x hcan i hi
    have he : x.1.generated := fun t => (hcan.2 t).1
    have hlim := selectedBankRead_limit_of_aligned hgood (⟨x.1,he⟩,x.2.rep) i hi
    exact hlim.congr fun n => (cutBankRead_zero he hcan.1 x.2.rep n).symm
  have hends : ∀ᵐ x ∂entrance (planeSeed p),
      Tendsto (fun n => cutBankRead (planeSeed p) x.1 0 x.2.rep n) atTop
        (𝓝 (limUnder atTop fun n => cutBankRead (planeSeed p) x.1 0 x.2.rep n)) ∧
      Tendsto (fun n => cutBankRead (planeSeed p) x.1 1 x.2.rep n) atTop
        (𝓝 (limUnder atTop fun n => cutBankRead (planeSeed p) x.1 1 x.2.rep n)) := by
    filter_upwards [hs, h0, h1, N28_4Fin.ae_entrance_aligned hgood] with x ⟨b, j, _, hcut, hlim⟩ hx0 hx1 ⟨i, hi⟩
    obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (x.1.U 1)
    have hN : x.1.U 1 - fracTurn (x.1.U 1) = n * fullTurn := by linarith
    have a0 := hx0 i hi
    have a1 := hx1 b j n hcut hlim hN
    exact ⟨tendsto_nhds_limUnder ⟨_, a0⟩, tendsto_nhds_limUnder ⟨_, a1⟩⟩
  filter_upwards [hs, h0, h1, bank_const hgood hends] with x ⟨b, j, hψ, hcut, hlim⟩ hx0 hx1 huv i N hi hN
  have a0 := hx0 i hi
  have a1 := hx1 b j N hcut hlim hN
  rw [a0.limUnder_eq, a1.limUnder_eq] at huv
  have hij : i = j - N := by exact_mod_cast mul_right_cancel₀ hr.ne' huv
  have hj : j = i + N := by omega
  rw [hψ, hcut, N25_2Pin.shift_shift, ← hj]
  have e : (j : ℝ) * (planeSeed p).r + -((j : ℝ) * (planeSeed p).r) = 0 := by ring
  rw [e, N25_2Pin.shift_zero]

end

end IGBlueprint.QLines
