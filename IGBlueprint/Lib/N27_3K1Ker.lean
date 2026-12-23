import IGBlueprint.Lib.N27_3K1Sched
import IGBlueprint.Lib.N30_2Ker

/-!
# Node 27.3, piece K1: the kernel given two records and the mean

`exists_kernel`: the conditional law of the field given the records of two stopped rays and the mean is, in the
part of the window left open, the Gaussian law with the harmonic density of the mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K1

open IGBlueprint IGBlueprint.Lib.N27_3Fin LQGMetric
open IGBlueprint.Lib.N30_2Rec (Entry)

/-! ### The open part is measurable in the records -/

/-- The part of the window off the closures of two pasts, read from the records. -/
def restR (U : Window) (z : Fin 2 → ℂ) (r : Fin 2 → Rcd) : Window :=
  win (points U \ closure (N27_3K2.arc (z 0) (r 0) ∪ N27_3K2.arc (z 1) (r 1)))

theorem points_restR (U : Window) (z : Fin 2 → ℂ) (r : Fin 2 → Rcd) :
    points (restR U z r) = points U \ closure (N27_3K2.arc (z 0) (r 0) ∪ N27_3K2.arc (z 1) (r 1)) :=
  (U.isOpen.sdiff isClosed_closure).interior_eq

theorem meas_meets (z : ℂ) {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {r | (O ∩ N27_3K2.arc z r).Nonempty} := by
  obtain ⟨F, hF, hFO, hU, -⟩ := hO.exists_iUnion_isClosed
  have e : {r | (O ∩ N27_3K2.arc z r).Nonempty} =
      ⋃ i : ℕ, ⋃ j : ℕ, {r | Disjoint (F i ∩ closedBall 0 (j : ℝ)) (N27_3K2.arc z r)}ᶜ := by
    ext r
    simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_disjoint_iff]
    constructor
    · rintro ⟨w, h1, h2⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ▸ h1 : w ∈ ⋃ n, F n)
      obtain ⟨j, hj⟩ := exists_nat_ge ‖w‖
      exact ⟨i, j, w, ⟨hi, mem_closedBall_zero_iff.2 hj⟩, h2⟩
    · rintro ⟨i, j, w, ⟨h1, -⟩, h2⟩
      exact ⟨w, hFO i h1, h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (N27_3K2.meas_arc z ((isCompact_closedBall _ _).inter_left (hF i))).compl

theorem meas_restR (U : Window) (z : Fin 2 → ℂ) : Measurable (restR U z) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨O, hO, rfl⟩
  have e : restR U z ⁻¹' {V | (O \ points V).Nonempty} = {_r | (O \ points U).Nonempty} ∪
      ((fun r : Fin 2 → Rcd => r 0) ⁻¹' {r | (O ∩ N27_3K2.arc (z 0) r).Nonempty} ∪
        (fun r : Fin 2 → Rcd => r 1) ⁻¹' {r | (O ∩ N27_3K2.arc (z 1) r).Nonempty}) := by
    ext r
    simp only [mem_preimage, mem_ofPred_eq, mem_union, points_restR]
    constructor
    · rintro ⟨w, h1, h2⟩
      by_cases h3 : w ∈ points U
      · have h4 : w ∈ closure (N27_3K2.arc (z 0) (r 0) ∪ N27_3K2.arc (z 1) (r 1)) := by
          by_contra h5; exact h2 ⟨h3, h5⟩
        obtain ⟨v, hv, h5 | h5⟩ := mem_closure_iff.1 h4 O hO h1
        · exact .inr (.inl ⟨v, hv, h5⟩)
        · exact .inr (.inr ⟨v, hv, h5⟩)
      · exact .inl ⟨w, h1, h3⟩
    · rintro (⟨w, h1, h2⟩ | ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩)
      · exact ⟨w, h1, fun h => h2 h.1⟩
      · exact ⟨w, h1, fun h => h.2 (subset_closure (.inl h2))⟩
      · exact ⟨w, h1, fun h => h.2 (subset_closure (.inr h2))⟩
  rw [e]
  exact (MeasurableSet.const _).union (((measurable_pi_apply 0) (meas_meets _ hO)).union
    ((measurable_pi_apply 1) (meas_meets _ hO)))

theorem restR_eq {U : Window} {z : Fin 2 → ℂ} {n : ℕ} {T : Fin 2 → PlaneRay → ℝ} {e : Fin 2 → PlaneRay}
    (h : ∀ i, Past U (z i) n (T i) (e i)) :
    restR U z (fun i => rcdAt (T i) (e i)) = rest U z fun i => rcdAt (T i) (e i) := by
  unfold restR rest
  rw [closure_union, N27_3K2.closure_arc (h 0).rgood (h 0).rgeo, N27_3K2.closure_arc (h 1).rgood (h 1).rgeo]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A split mean which is known gives the Green law of the field. -/
theorem green_of_split {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Window} {m : ℂ → ℝ} (hG : G ≤ mΩ)
    {h M : Ω → Fld U} (hh : AEMeasurable h P) {A : Ω → Window} (hs : SplitMean (.proper U m) P G h A M) :
    ∃ M' : Ω → Fld U, Measurable[G] M' ∧ M =ᵐ[P] M' ∧ GreenGiven P G h M (points ∘ A) := by
  obtain ⟨M', hM', he⟩ := N30_2RecordedMean.exists_measurable_of_recorded (M := M) hs.2.2.1
  refine ⟨M', hM', he, ?_⟩
  have h0 : Measurable[G] fun _ : Ω => (0 : Fld U) := @measurable_const _ _ _ G _
  have h1 : Measurable[G] fun x => (0 : Fld U) - M' x := @measurable_sub_fld2 Ω G U (fun _ => 0) M' h0 hM'
  have h2 : (fun x => (0 : Fld U) - M x) =ᵐ[P] fun x => (0 : Fld U) - M' x := he.mono fun x hx => by
    show (0 : Fld U) - M x = 0 - M' x
    rw [hx]
  have hr : AEMeasurable (fun x => h x - M x) P := by
    refine ⟨fun x => hh.mk h x - M' x, measurable_sub_fld2 hh.measurable_mk (hM'.mono hG le_rfl), ?_⟩
    filter_upwards [he, hh.ae_eq_mk] with x a b
    show h x - M x = hh.mk h x - M' x
    rw [a, ← b]
  have h3 := green_shift hG hr h1 h2 h0 (ae_of_all _ fun _ => rfl) hs.2.2.2.2
  have e1 : (fun x => h x - M x - (0 - M x)) = h := funext fun x => by abel
  have e2 : (fun x => (0 : Fld U) - (0 - M x)) = M := funext fun x => by abel
  rw [e1, e2] at h3
  exact h3

section

variable {U : Window} {m : ℂ → ℝ} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray}
  {k : ℝ} {n : ℕ} {T : Fin 2 → PlaneRay → ℝ}

namespace Two

variable (S : Two P k U m z θ h γ n T)
include S

theorem meas_recs : AEMeasurable (fun x i => rcdAt (T i) (γ x i n)) P :=
  have := S.prob
  aemeasurable_pi_iff.2 fun i => (one_ray S.fam.1 S.data (S.fam.2.2.2.2.1 i) n (S.stop i)).1

omit S in
/-- The coarser record: the two records with the mean. -/
theorem sigma_le {M M' : Ω → Fld U} (hM : M =ᵐ[P] M') :
    readSigma P (fun x => ((fun i => rcdAt (T i) (γ x i n)), M' x)) ≤
      readSigma P fun x => (List.ofFn (ent (fun i => T i (γ x i n)) (γ x)), M x) := by
  refine N42_1Fin.readSigma_mono_of
    (f := fun q : List (Entry 2) × Fld U => ((fun i => rd n i q.1), q.2))
    ((measurable_pi_iff.2 fun i => (meas_rd n i).comp measurable_fst).prodMk measurable_snd) ?_
  filter_upwards [hM] with x hx
  rw [← hx]
  exact Prod.ext (funext fun i => (rd_ent i (γ x)).symm) rfl

omit S in
theorem sigma_le_one {M : Ω → Fld U} (i : Fin 2) :
    readSigma P (fun x => rcdAt (T i) (γ x i n)) ≤
      readSigma P fun x => (List.ofFn (ent (fun i => T i (γ x i n)) (γ x)), M x) :=
  N42_1Fin.readSigma_mono_of (f := fun q : List (Entry 2) × Fld U => rd n i q.1)
    ((meas_rd n i).comp measurable_fst) (ae_of_all _ fun x => (rd_ent i (γ x)).symm)

/-- **The Green law given two records and the mean.** -/
theorem green_recs {M M' : Ω → Fld U} (hM' : Measurable M') (he : M =ᵐ[P] M')
    (hg : GreenGiven P (readSigma P fun x => (List.ofFn (ent (fun i => T i (γ x i n)) (γ x)), M x)) h M
      (points ∘ fun x => rest U z fun i => rcdAt (T i) (γ x i n))) :
    GreenGiven P (readSigma P fun x => ((fun i => rcdAt (T i) (γ x i n)), M' x)) h M'
      (points ∘ fun x => rest U z fun i => rcdAt (T i) (γ x i n)) := by
  have := S.prob
  have hF : AEMeasurable (fun x => ((fun i => rcdAt (T i) (γ x i n)), M' x)) P := S.meas_recs.prodMk hM'.aemeasurable
  set F : Ω → (Fin 2 → Rcd) × Fld U := fun x => ((fun i => rcdAt (T i) (γ x i n)), M' x) with hFd
  have hle := sigma_le (T := T) (γ := γ) (n := n) he
  refine ⟨hM'.aemeasurable, fun B hB => ⟨M' ⁻¹' B, N22_1Fin.mem_readSigma.2 ⟨hM' hB, _, measurable_snd hB,
    ae_of_all _ fun x => Iff.rfl⟩, ae_of_all _ fun x => Iff.rfl⟩, fun φ => ?_⟩
  set w : (Fin 2 → Rcd) × Fld U → ℂ := fun q => charGaussian (q.2 φ) (greenCov (points (restR U z q.1)) φ φ)
  have hw : Measurable w := by
    have h1 : Measurable fun q : (Fin 2 → Rcd) × Fld U => q.2 φ := (measurable_distOn_apply φ).comp measurable_snd
    have h2 : Measurable fun q : (Fin 2 → Rcd) × Fld U => greenCov (points (restR U z q.1)) φ φ :=
      (N25_4Fin.measurable_gc φ).comp ((meas_restR U z).comp measurable_fst)
    show Measurable fun q : (Fin 2 → Rcd) × Fld U =>
      charGaussian (q.2 φ) (greenCov (points (restR U z q.1)) φ φ)
    unfold charGaussian
    fun_prop
  have e1 : (fun x => charGaussian (M x φ)
      (greenCov ((points ∘ fun x => rest U z fun i => rcdAt (T i) (γ x i n)) x) φ φ)) =ᵐ[P] fun x => w (F x) := by
    filter_upwards [he, S.pasts] with x h1 h2
    show charGaussian (M x φ) (greenCov (points (rest U z _)) φ φ) =
      charGaussian (M' x φ) (greenCov (points (restR U z _)) φ φ)
    rw [h1, restR_eq h2]
  have hm : StronglyMeasurable[readSigma P F] fun x => w (hF.mk F x) :=
    (hw.comp (N30_2Ker.measurable_mk_readSigma hF)).stronglyMeasurable
  have e2 : (fun x => w (F x)) =ᵐ[P] fun x => w (hF.mk F x) := hF.ae_eq_mk.mono fun x hx => by
    show w (F x) = w (hF.mk F x)
    rw [← hx]
  have h3 := condExp_condExp_of_le (μ := P) (f := fun x => cis (h x φ)) hle (N42_1Fin.readSigma_le _)
  have h4 := condExp_congr_ae (m := readSigma P F) (((hg.2.2 φ).trans e1).trans e2)
  have hi : Integrable (fun x => w (hF.mk F x)) P :=
    (integrable_condExp (μ := P) (m := readSigma P fun x => (List.ofFn (ent (fun i => T i (γ x i n)) (γ x)), M x))
      (f := fun x => cis (h x φ))).congr (((hg.2.2 φ).trans e1).trans e2)
  have h5 := condExp_of_stronglyMeasurable (μ := P) (N42_1Fin.readSigma_le F) hm hi
  refine h3.symm.trans (h4.trans ?_)
  rw [h5]
  refine e2.symm.trans ?_
  filter_upwards [S.pasts] with x h2
  show charGaussian (M' x φ) (greenCov (points (restR U z _)) φ φ) =
    charGaussian (M' x φ) (greenCov (points (rest U z _)) φ φ)
  rw [restR_eq h2]

/-- **The kernel.** -/
theorem exists_kernel {M' : Ω → Fld U} (hM' : Measurable M')
    (hg : GreenGiven P (readSigma P fun x => ((fun i => rcdAt (T i) (γ x i n)), M' x)) h M'
      (points ∘ fun x => rest U z fun i => rcdAt (T i) (γ x i n))) :
    ∃ K : (Fin 2 → Rcd) × Fld U → Measure (Fld U),
      Given P (fun x => ((fun i => rcdAt (T i) (γ x i n)), M' x)) h K ∧
      ∀ᵐ x ∂P, ∀ g : ℂ → ℝ, Harmonic (points (rest U z fun i => rcdAt (T i) (γ x i n))) g →
        Represents (M' x) (points (rest U z fun i => rcdAt (T i) (γ x i n))) g →
        (K ((fun i => rcdAt (T i) (γ x i n)), M' x)).map
          (restrictField (rest U z fun i => rcdAt (T i) (γ x i n))) =
            gffLaw (rest U z fun i => rcdAt (T i) (γ x i n)) g := by
  have := S.prob
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : Nonempty (Fld U) := ⟨0⟩
  have hF : AEMeasurable (fun x => ((fun i => rcdAt (T i) (γ x i n)), M' x)) P := S.meas_recs.prodMk hM'.aemeasurable
  have hK := N22_1Fin.given_condDistrib hF S.meas_h
  refine ⟨_, hK, ?_⟩
  have h1 := fib_law S.data.1.2 hK (A := points ∘ fun x => rest U z fun i => rcdAt (T i) (γ x i n))
    (ae_of_all _ fun x => ⟨(rest U z _).isOpen, fun w hw => (interior_subset hw).1⟩) hg
  filter_upwards [h1] with x h2 g hg1 hg2
  exact h2 _ g rfl (ContinuousOn.locallyIntegrableOn
    (fun w hw => (hg1 w hw).1.continuousAt.continuousWithinAt) (rest U z _).isOpen.measurableSet) hg2

end Two

end

end IGBlueprint.Lib.N27_3K1
