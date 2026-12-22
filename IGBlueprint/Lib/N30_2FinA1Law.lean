import IGBlueprint.Lib.N30_2FinG

/-!
# Node 30.2, step A1: adaptedness depends on the joint law of the rays and the schedule

`adapted_of_law`: two pairs (rays, schedule) with the same joint law, on two sample spaces: if the rays are
continuous and one schedule is adapted to the full records, then so is the other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_2FinA1
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2FinG

variable {n m : ℕ} {U : Window} {z : Fin n → ℂ}

/-! ### The events of one request -/

theorem meas_seed : Measurable fun q : (Fin n → Ray) × Request n => q.2.atCut = .seed :=
  measurableSet_setOfPred.1 (measurable_cutq measurableSet_seed)

theorem meas_full : Measurable fun q : (Fin n → Ray) × Request n => q.2.atCut = .full :=
  measurableSet_setOfPred.1 (measurable_cutq measurableSet_fullCut)

theorem meas_tcv : Measurable fun q : (Fin n → Ray) × Request n => tcv q.2.atCut :=
  measurable_tcv.comp measurable_cutq

/-- The request is valid. -/
def ValidM (U : Window) (z : Fin n → ℂ) (q : (Fin n → Ray) × Request n) : Prop :=
  q.2.atCut = .seed ∨ q.2.atCut = .full ∨ ∃ k, tcv q.2.atCut ≤ endM U z k q

theorem meas_validM : Measurable (ValidM U z) :=
  meas_seed.or (meas_full.or (Measurable.exists fun k =>
    measurableSet_setOfPred.1 (measurableSet_le meas_tcv (measurable_endM U z k))))

theorem validM_iff {q : (Fin n → Ray) × Request n} (h : q.1 ∈ GFam n) :
    ValidM U z q ↔ q.2.atCut.valid (around U (z q.2.label)) (q.1 q.2.label) := by
  unfold ValidM
  simp only [endM_eq h]
  cases q.2.atCut <;> simp [RayCut.valid, Ray.live, tcv]

/-- The request has stopped by a given time. -/
def TimeM (U : Window) (z : Fin n → ℂ) (t : ℝ) (q : (Fin n → Ray) × Request n) : Prop :=
  q.2.atCut = .seed ∨ (¬ q.2.atCut = .full ∧ tcv q.2.atCut ≤ t) ∨
    (q.2.atCut = .full ∧ ¬ ∃ k, t ≤ endM U z k q)

theorem meas_timeM (t : ℝ) : Measurable (TimeM U z t) :=
  meas_seed.or ((meas_full.not.and (measurableSet_setOfPred.1 (measurableSet_le meas_tcv measurable_const))).or
    (meas_full.and (Measurable.exists fun k =>
      measurableSet_setOfPred.1 (measurableSet_le measurable_const (measurable_endM U z k))).not))

theorem timeM_iff {t : ℝ} {q : (Fin n → Ray) × Request n} (h : q.1 ∈ GFam n) :
    TimeM U z t q ↔ q.2.atCut.byTime (around U (z q.2.label)) (q.1 q.2.label) t := by
  unfold TimeM
  simp only [endM_eq h]
  cases q.2.atCut <;> simp [RayCut.byTime, Ray.live, tcv]

/-! ### Transfer -/

theorem meas_eq {X A : Type} [MeasurableSpace X] [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A]
    {f g : X → A} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x = g x := by
  have h : MeasurableSet {q : A × A | q.1 = q.2} := MeasurableSet.of_discrete
  exact measurableSet_setOfPred.1 ((hf.prodMk hg) h)

theorem meas_flag {X : Type} [MeasurableSpace X] {f : X → RayCut} (hf : Measurable f) :
    Measurable fun x => decide (f x = .seed) := by
  refine measurable_to_bool ?_
  have : (fun x => decide (f x = .seed)) ⁻¹' {true} = f ⁻¹' {c | c = .seed} := by ext x; simp
  rw [this]
  exact hf measurableSet_seed

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {γ : Ω → Fin n → Ray} {γ' : Ω' → Fin n → Ray} {s : Ω → Schedule n m} {s' : Ω' → Schedule n m}

/-- **An adapted schedule is seen on the joint law of the rays and the schedule.** -/
theorem adapted_of_law (hγ : AEMeasurable γ P) (hs : AEMeasurable s P) (hγ' : AEMeasurable γ' P')
    (hs' : AEMeasurable s' P') (he : P.map (fun x => (γ x, s x)) = P'.map fun y => (γ' y, s' y))
    (hg : ∀ᵐ x ∂P, γ x ∈ GFam n) (ha : Schedule.adapted U z P γ s .all) :
    Schedule.adapted U z P' γ' s' .all := by
  have tr : ∀ {E : (Fin n → Ray) × Schedule n m → Prop}, Measurable E → (∀ᵐ x ∂P, E (γ x, s x)) →
      ∀ᵐ y ∂P', E (γ' y, s' y) := fun {E} hE h => by
    have h1 := (ae_map_iff (hγ.prodMk hs) (measurableSet_setOfPred.2 hE)).2 h
    rw [he] at h1
    exact (ae_map_iff (hγ'.prodMk hs') (measurableSet_setOfPred.2 hE)).1 h1
  have hG : Measurable fun q : (Fin n → Ray) × Schedule n m => q.1 ∈ GFam n :=
    measurableSet_setOfPred.1 (measurable_fst measurableSet_gfam)
  have hg' : ∀ᵐ y ∂P', γ' y ∈ GFam n := tr hG hg
  refine ⟨hs', fun j => ?_⟩
  obtain ⟨h1, ⟨-, f, hf, hfe⟩, ⟨-, f', hf', hfe'⟩, h4⟩ := ha.2 j
  obtain ⟨F, hF, hFe⟩ := exists_old U z (m := m) j
  obtain ⟨N, hN, hNe⟩ := exists_now U z (m := m) j
  have hj : Measurable fun q : (Fin n → Ray) × Schedule n m => q.2 j :=
    (measurable_pi_apply j).comp measurable_snd
  have hq : Measurable fun q : (Fin n → Ray) × Schedule n m => (q.1, q.2 j) := measurable_fst.prodMk hj
  have hc : Measurable fun q : (Fin n → Ray) × Schedule n m => (q.2 j).atCut := measurable_atCut.comp hj
  have hNc : Measurable fun q : (Fin n → Ray) × Schedule n m => N (q, (q.2 j).atCut) :=
    hN.comp (measurable_id.prodMk hc)
  refine ⟨?_, ⟨?_, f, hf, ?_⟩, ⟨?_, f', hf', ?_⟩, fun t => ?_⟩
  · have h5 := tr ((meas_validM (U := U) (z := z)).comp hq) (by
      filter_upwards [hg, h1] with x h2 h3 using (validM_iff (q := (γ x, s x j)) h2).2 h3)
    filter_upwards [hg', h5] with y h2 h3 using (validM_iff (q := (γ' y, s' y j)) h2).1 h3
  · exact (hF.comp_aemeasurable (hγ'.prodMk hs')).congr (hg'.mono fun y hy => hFe _ hy _)
  · have h5 := tr (E := fun q => f (F q) = ((q.2 j).label, decide ((q.2 j).atCut = .seed)))
      (meas_eq (hf.comp hF) ((measurable_label.comp hj).prodMk (meas_flag hc))) (by
        filter_upwards [hg, hfe] with x h2 h3
        rw [hFe _ h2]; exact h3)
    filter_upwards [hg', h5] with y h2 h3
    rw [hFe _ h2] at h3; exact h3
  · exact (hNc.comp_aemeasurable (hγ'.prodMk hs')).congr (hg'.mono fun y hy => hNe _ hy _ _)
  · have h5 := tr (E := fun q => f' (N (q, (q.2 j).atCut)) = (q.2 j).showMark)
      (meas_eq (hf'.comp hNc) ((measurable_snd.comp (measurable_snd.comp (comap_measurable
        fun r : Request n => (r.label, r.atCut, r.showMark)))).comp hj)) (by
        filter_upwards [hg, hfe'] with x h2 h3
        rw [hNe _ h2]; exact h3)
    filter_upwards [hg', h5] with y h2 h3
    rw [hNe _ h2] at h3; exact h3
  · obtain ⟨C, hC, hCe⟩ := known_iff.1 (h4 t)
    refine known_iff.2 ⟨C, hC, ?_⟩
    have h5 := tr (E := fun q => TimeM U z t (q.1, q.2 j) ↔ N (q, .cut t) ∈ C)
      (((meas_timeM (U := U) (z := z) t).comp hq).iff (measurableSet_setOfPred.1
        ((hN.comp (measurable_id.prodMk measurable_const)) hC))) (by
        filter_upwards [hg, hCe] with x h2 h3
        rw [hNe _ h2]; exact (timeM_iff (q := (γ x, s x j)) h2).trans h3)
    filter_upwards [hg', h5] with y h2 h3
    rw [hNe _ h2] at h3; exact (timeM_iff (q := (γ' y, s' y j)) h2).symm.trans h3

end IGBlueprint.Lib.N30_2FinA1
