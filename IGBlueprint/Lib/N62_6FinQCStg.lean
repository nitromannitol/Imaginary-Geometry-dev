import IGBlueprint.Lib.N62_6FinQCHld

/-!
# Node 62.6, `CopiesStep`: the held stages of the chords

`exists_kernel`: the conditional law of the layer `i` given the record of a regular landing. `exists_stages`: a space with a sample of the given law on which every
chord is the path of a held stage, with probes and marks which are dense near the joints.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Open62_5 trn)
open IGBlueprint.Lib.N63_6Fin (lyr Facts)

variable {K : ℝ} {w : Word} {u : ℂ} {θ : ℝ}

/-- The regular landings. -/
def Hit (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) : Set HField := {g | (outwardArrival K w u θ g).regularHit}

theorem same (g g' : HField) (h : (outwardArrival K w u θ g').record = (outwardArrival K w u θ g).record) :
    SameRecord.sameSetting (outwardArrival K w u θ g') (outwardArrival K w u θ g) := ⟨rfl, rfl, rfl, h⟩

theorem ae_facts (hK : narrow K) (hr : w.returnRange K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) : ∀ᵐ g ∂w.field K,
    let a := outwardArrival K w u θ g
    a.regularHit → Facts a ∧ ∀ j ≤ a.turns, ((a.word j, a.width), (N63_6Fin.chd a j, lyr a j)) ∈ Samp (dual K) :=
  N63_6Fin.carry N62_5Fin.n62_5 hK (N62_1Fin.branching_of hK hr) hr hu ht (meas_samp _) fun _ hw r _ => ae_samp (N56_9Fin.flowing_dual hK.1) hw r

theorem null_hits (hK : narrow K) (hu : u ∈ H) : NullMeasurableSet (Hit K w u θ) (w.field K) := by
  have h1 := N62_5Fin.null_hit (θ := θ-π) (N56_9Fin.flowing_dual hK.1) (N47_2Fin.outerSteps_valid K w) (N62_7Fin.seed_mem hu)
  rw [← N56_9Fin.out_law K w] at h1
  exact h1.preimage ⟨N56_9Fin.meas_out _, Measure.AbsolutelyContinuous.rfl⟩

/-- **The members of a landing are measurable**, and the conditional law of a layer. -/
theorem exists_kernel (hK : narrow K) (hr : w.returnRange K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) (i : ℕ) :
    let P := (w.field K).restrict (Hit K w u θ)
    let A := outwardArrival K w u θ
    AEMeasurable (fun g => (A g).record) P ∧ AEMeasurable (fun g => (A g).word i) P ∧
      (∀ᵐ g ∂P, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam) ∧
      ∃ κ : Kernel Rec HField, IsMarkovKernel κ ∧ Given P (fun g => (A g).record) (fun g => lyr (A g) i) κ ∧
        ∀ᵐ g ∂P, i ≤ (A g).turns → ((A g).word i).legal ∧ κ (A g).record = ((A g).word i).field (dual K) := by
  intro P A
  have hk := N56_9Fin.flowing_dual hK.1
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hE : NullMeasurableSet (Hit K w u θ) (w.field K) := null_hits hK hu
  have hf : ∀ᵐ g ∂P, Facts (A g) := (ae_restrict_iff'₀ hE).2 ((ae_facts hK hr hu ht).mono fun g h h1 => (h h1).1)
  have hs := hf.mono fun g h => h.slit
  obtain ⟨⟨κ, hG, hc⟩, hrec⟩ := N62_5Fin.n62_5 K w u θ hK (N62_1Fin.branching_of hK hr) hu ht
  have hrm : AEMeasurable (fun g => (A g).record) P := hG.1
  have hun : AEMeasurable (fun g => (A g).unzipped) P := measurable_snd.comp_aemeasurable (hrec hr).1.1
  have hmem := N63_6Fin.meas_mem (h := centeredOut (dual K)) (N47_2Fin.outerSteps_valid K w) hrm hun hs i
  have hl : AEMeasurable (fun g => lyr (A g) i) P := (measurable_snd.comp measurable_snd).comp_aemeasurable hmem
  refine ⟨hrm, (measurable_fst.comp measurable_fst).comp_aemeasurable hmem, hs, condDistrib (fun g => lyr (A g) i) (fun g => (A g).record) P, inferInstance,
    (N21_2Fin.givenL_of_map_eq hrm hl (compProd_map_condDistrib hrm hl).symm).given, ?_⟩
  have hG2 := (N21_2Fin.givenL_of_map_eq hrm hl (compProd_map_condDistrib hrm hl).symm).given
  have h1 := N62_5Fin.law_ae hG hG2
  have h2 := N62_5Fin.const_ae hG
  filter_upwards [h1, h2, ae_of_ae_map hrm hc, ae_of_ae_map hrm hG.2.2.2.1, hf] with g a1 a2 a3 a4 a5 hi
  refine ⟨a5.legal i hi, ?_⟩
  have : (ae (κ (A g).record)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨g', ⟨-, -, -, -, h5⟩, h6⟩ := (a3.and a2).exists
  have h7 := same g g' h6
  have h9 := (h5 hr).2 i (by rw [SameRecord.turns_eq h7]; exact hi)
  rw [SameRecord.word_eq h7 i] at h9
  have a1 : HasLawOn (κ (A g).record) (fun g => lyr (A g) i) (condDistrib (fun g => lyr (A g) i) (fun g => (A g).record) P (A g).record) := a1
  rw [← a1.2, ← N37_3.paired_snd hk.1 (a5.legal i hi).1, ← show _ = paired (dual K) ((A g).word i) from h9.2,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h9.1]
  rfl

/-- What a held stage has to be. -/
structure Stg (a : Arrival) (v : ℕ → ℝ) (i : ℕ) (D : HeldStage) : Prop where
  w : D.w = a.word i
  h : D.h = lyr a i
  life : D.X.life = ⊤
  path : D.X.path = N63_6Fin.chd a i
  probes : ∀ n, D.probes (n+1) = a.width * v n/(v n - a.width)

/-- The records of the regular landings with at least `i` turns. -/
def HitR (K : ℝ) (w : Word) (i : ℕ) : Set Rec :=
  {r | r.1.finish ≠ pole ∧ (value r.1.finish).re ∉ ((w.outerSteps K).changes : Set ℝ) ∧ i ≤ trn r.2.1}

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
theorem meas_hitR (i : ℕ) : MeasurableSet (HitR K w i) := by
  have h1 : Measurable fun r : Rec => r.1.finish := N43_3Fin.measurable_finish.comp measurable_fst
  exact ((h1 (measurableSet_singleton pole)).compl).inter (((N43_3Fin.measurable_re.comp h1) (Finset.finite_toSet _).measurableSet.compl).inter
    ((measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete (s := {m : ℤ | i ≤ trn m}))))

theorem ae_hitR (hK : narrow K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, ∀ i,
    (outwardArrival K w u θ g).record ∈ HitR K w i ↔ g ∈ Hit K w u θ ∧ i ≤ (outwardArrival K w u θ g).turns := by
  have h1 := N62_2Fin.ae_wlk (θ := θ-π) (N56_9Fin.flowing_dual hK.1) (N47_2Fin.outerSteps_valid K w) (N62_7Fin.seed_mem hu)
  rw [← N56_9Fin.out_law K w] at h1
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h1] with g ⟨q, hq⟩ i
  set a := outwardArrival K w u θ g with ha
  have hq : N62_2Fin.Wlk a.z a.ray a.stem q := hq
  constructor
  · rintro ⟨h2, h3, h4⟩
    obtain ⟨y, rfl⟩ : ∃ y : ℝ, q = realPt y := by
      rcases N43_3Fin.real_or_pole hq.front with h5 | h5
      · exact absurd (hq.finish.trans h5) h2
      · exact h5
    have hx : a.x = y := by show (value a.stem.finish).re = y; rw [hq.finish]; exact Complex.ofReal_re y
    exact ⟨⟨⟨hq.clo, hq.open_sub, by rw [hx]; exact hq.finish⟩, h3⟩, h4⟩
  · rintro ⟨h2, h3⟩
    refine ⟨fun h => ?_, h2.2, h3⟩
    have := h2.1.2.2.symm.trans h
    exact OnePoint.coe_ne_infty _ this

/-- Another version of a conditional law. -/
theorem given_version {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {κ κ' : X → Measure Y}
    (h : Given P F G κ) (hm : Measurable κ') (hp : ∀ x, IsProbabilityMeasure (κ' x)) (he : ∀ᵐ ω ∂P, κ (F ω) = κ' (F ω)) : Given P F G κ' :=
  ⟨h.1, h.2.1, hm.aemeasurable, ae_of_all _ hp, fun A B hA hB => (h.2.2.2.2 A B hA hB).trans
    (lintegral_congr_ae ((ae_restrict_of_ae he).mono fun ω hω => by show κ (F ω) B = κ' (F ω) B; rw [hω]))⟩

/-- **A held stage for the chord `i`** on a space with an independent field. -/
theorem exists_stage (hK : narrow K) (hr : w.returnRange K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) (i : ℕ) (v : ℕ → ℝ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : Ω → HField} (hq : Measurable q) (hqe : P.map q = w.field K)
    (hrec : AEMeasurable (fun ω => (outwardArrival K w u θ (q ω)).record) P) :
    ∃ D : Ω × HField → HeldStage, heldLaw (dual K) (P.prod (Word.bare.field (dual K))) D ∧ ∀ᵐ x ∂P.prod (Word.bare.field (dual K)),
      let a := outwardArrival K w u θ (q x.1)
      a.regularHit → i ≤ a.turns → Stg a v i (D x) := by
  classical
  have hk := N56_9Fin.flowing_dual hK.1
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hν : IsProbabilityMeasure (Word.bare.field (dual K)) := N7_1F.isProb_word _ _
  set ν := Word.bare.field (dual K)
  set A := outwardArrival K w u θ with hA
  set M := P.prod ν with hM
  have hE : NullMeasurableSet (Hit K w u θ) (w.field K) := null_hits hK hu
  obtain ⟨h1, h2, h3, κ, hκ, hG, h4⟩ := exists_kernel hK hr hu ht i
  -- the word and the width as functions of the record
  have hst : N22_1Fin.StdAe ((w.field K).restrict (Hit K w u θ)) := N26_1Fin.stdAe_std _
  obtain ⟨-, W, hW, hWe⟩ := N32_3Fin.recovers_std hst h1 h2 (D := univ) (ae_of_all _ fun _ => mem_univ _) fun g _ g' _ h =>
    SameRecord.word_eq (same g' g h) i
  have h5 := (N62_5Fin.place_meas (h := centeredOut (dual K)) h1 h3).1
  obtain ⟨-, wd, hwd, hwde⟩ := N32_3Fin.recovers_std hst h1 h5 (D := univ) (ae_of_all _ fun _ => mem_univ _) fun g _ g' _ h =>
    SameRecord.width_eq (same g' g h)
  obtain ⟨e, he⟩ := exists_code
  let ρ : Ω × HField → Rec := fun x => hrec.mk _ x.1
  have hρ : Measurable ρ := hrec.measurable_mk.comp measurable_fst
  have hfst : M.map Prod.fst = P := by rw [hM, Measure.map_fst_prod, measure_univ, one_smul]
  have hρe : ∀ᵐ x ∂M, ρ x = (A (q x.1)).record := by
    exact (Measure.quasiMeasurePreserving_fst.ae hrec.ae_eq_mk).mono fun x hx => hx.symm
  let pj : Ω × HField → HField := fun x => q x.1
  have hpj : Measurable pj := hq.comp measurable_fst
  have hpje : M.map pj = w.field K := by
    rw [show pj = q ∘ Prod.fst from rfl, ← Measure.map_map hq measurable_fst, hfst, hqe]
  let S : Set Rec := HitR K w i ∩ {r | (W r).ready}
  have hS : MeasurableSet S := (meas_hitR i).inter (hW N7_3Fin.measurableSet_rdy)
  let w' : Rec → Word := fun r => if r ∈ S then W r else .bare
  have hw' : Measurable w' := Measurable.ite hS hW measurable_const
  have hwr : ∀ r, (w' r).ready := fun r => by
    by_cases h : r ∈ S
    · show (if r ∈ S then W r else .bare).ready; rw [ite_eq_left h]; exact h.2
    · show (if r ∈ S then W r else .bare).ready; rw [ite_eq_right h]; exact N1_3.bare_ready
  have hpr : ∀ v : Word, IsProbabilityMeasure (v.field (dual K)) := fun v => N7_1F.isProb_word _ _
  let κ' : Kernel Rec HField := ⟨fun r => (W r).field (dual K), (N42_1Fin.measurable_wfield _).comp hW⟩
  have hκ' : IsMarkovKernel κ' := ⟨fun r => hpr _⟩
  -- what holds almost surely
  let Good : HField → Prop := fun g => (∀ i, (A g).record ∈ HitR K w i ↔ g ∈ Hit K w u θ ∧ i ≤ (A g).turns) ∧ (g ∈ Hit K w u θ →
      (i ≤ (A g).turns → ((A g).word i).legal ∧ κ (A g).record = ((A g).word i).field (dual K)) ∧
        W (A g).record = (A g).word i ∧ wd (A g).record = (A g).width ∧
          (i ≤ (A g).turns → (((A g).word i, (A g).width), (N63_6Fin.chd (A g) i, lyr (A g) i)) ∈ Samp (dual K)))
  have hall : ∀ᵐ x ∂M, Good (pj x) := by
    refine ae_of_ae_map hpj.aemeasurable ?_
    rw [hpje]
    filter_upwards [ae_hitR hK hu, (ae_restrict_iff'₀ hE).1 (h4.and (hWe.and hwde)), ae_facts hK hr hu ht] with g a1 a2 a3
    exact ⟨a1, fun hg => ⟨(a2 hg).1, (a2 hg).2.1, (a2 hg).2.2, fun hi => (a3 hg).2 i hi⟩⟩
  -- the conditional law on the event
  have hN : NullMeasurableSet (pj ⁻¹' Hit K w u θ) M := by
    rw [← hpje] at hE; exact hE.preimage ⟨hpj, Measure.AbsolutelyContinuous.rfl⟩
  have hGa : Given (M.restrict (ρ ⁻¹' S)) ρ (fun x => lyr (A (pj x)) i) κ' := by
    have b1 : Given (M.restrict (pj ⁻¹' Hit K w u θ)) (fun x => (A (pj x)).record) (fun x => lyr (A (pj x)) i) κ := by
      refine N73_1Fin.given_pull hpj.aemeasurable (F := fun g => (A g).record) (G := fun g => lyr (A g) i) ?_
      rw [N62_5Fin.map_restrict_null hpj (hpje.symm ▸ hE), hpje]; exact hG
    have b2 := given_on b1 hS
    have b3 : AEMeasurable (fun x => (A (pj x)).record) M := ⟨ρ, hρ, hρe.mono fun x hx => hx.symm⟩
    rw [Measure.restrict_restrict₀ ((b3.nullMeasurable hS).mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)),
      Measure.restrict_congr_set (t := ρ ⁻¹' S) (by
        filter_upwards [hρe, hall] with x c1 c2
        refine propext ⟨fun c3 => ?_, fun c3 => ?_⟩
        · show ρ x ∈ S; rw [c1]; exact c3.1
        · have c3 : (A (pj x)).record ∈ S := c1 ▸ c3
          exact ⟨c3, ((c2.1 i).1 c3.1).1⟩)] at b2
    refine given_version (RMk.given_congr b2 (ae_restrict_of_ae (hρe.mono fun x hx => hx.symm)) (ae_eq_refl _)) κ'.measurable (fun r => hpr _) ?_
    refine (ae_restrict_iff' (hρ hS)).2 ?_
    filter_upwards [hρe, hall] with x c1 c2 c3
    have c3 : (A (pj x)).record ∈ S := c1 ▸ c3
    obtain ⟨c4, c5⟩ := (c2.1 i).1 c3.1
    show κ (ρ x) = (W (ρ x)).field (dual K)
    rw [c1, ((c2.2 c4).1 c5).2, ← (c2.2 c4).2.1]
  have hGm := given_mix hρ hS hGa (given_snd (P := P) (ν := ν) hrec.measurable_mk)
  let prb : Rec → ℕ → ℝ := fun r n => wd r * v n/(v n - wd r)
  have hprb : Measurable prb := measurable_pi_iff.2 fun n => (hwd.mul_const _).div (measurable_const.sub hwd)
  refine ⟨_, held_of_given hk hρ hGm hw' hwr (ae_of_all _ fun r => ?_) he hprb, ?_⟩
  · by_cases h : r ∈ S
    · rw [ite_eq_left h, show w' r = W r from ite_eq_left h]; rfl
    · rw [ite_eq_right h, show w' r = .bare from ite_eq_right h]
  filter_upwards [hρe, hall] with x c1 c2 a hreg hi
  obtain ⟨c3, c4, c5, c6⟩ := c2.2 hreg
  have c7 : ρ x ∈ S := by
    rw [c1]; exact ⟨(c2.1 i).2 ⟨hreg, hi⟩, show (W (A (pj x)).record).ready by rw [c4]; exact N5_2.ready_of_legal (c3 hi).1⟩
  have c8 : w' (ρ x) = a.word i := by rw [show w' (ρ x) = W (ρ x) from ite_eq_left c7, c1]; exact c4
  have c9 : (if ρ x ∈ S then lyr (A (pj x)) i else x.2) = lyr a i := ite_eq_left c7
  have c10 := c6 hi
  refine ⟨c8, c9, ?_, ?_, fun n => ?_⟩
  · show (sampleStage (dual K, w' (ρ x), if ρ x ∈ S then lyr (A (pj x)) i else x.2)).life = ⊤
    rw [c8, c9]; exact c10.1
  · show (sampleStage (dual K, w' (ρ x), if ρ x ∈ S then lyr (A (pj x)) i else x.2)).path = _
    rw [c8, c9]; exact Samp.path c10
  · show wd (ρ x) * v n/(v n - wd (ρ x)) = _
    rw [c1, c5]

end IGBlueprint.Lib.N62_6Fin.QC
