import IGBlueprint.Lib.N25_1FinGerm
import IGBlueprint.Lib.N25_1FinPos
import IGBlueprint.Lib.N25_1FinZero

/-!
# Node 25.1: assembly for a measurable field

`survey_of`: the conclusion of node 25.1 for a family of rays with a measurable field, from the
statements of nodes 21.2 and 22.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin LQGMetric LQGMetric.MarkovZB

section

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {b : Background}

theorem ae_zero_all {q : Ω → Prop} : ∀ᵐ x ∂(0 : Measure Ω), q x := by
  rw [ae_zero]; exact Filter.eventually_bot

theorem recorded_zero {X : Type} [MeasurableSpace X] (F : Ω → X) :
    Recorded (0 : Measure Ω) G F :=
  ⟨aemeasurable_zero_measure, fun _ _ => ⟨∅, @MeasurableSet.empty _ G, ae_zero_all⟩⟩

theorem splitMean_zero (h : Ω → Fld b.U) (A : Ω → Window) :
    SplitMean b (0 : Measure Ω) G h A fun _ => 0 :=
  ⟨recorded_zero _, aemeasurable_zero_measure, recorded_zero _, ae_zero_all,
    aemeasurable_zero_measure, fun _ _ => ⟨∅, @MeasurableSet.empty _ G, ae_zero_all⟩,
    fun _ => ae_zero_all⟩

/-- Nothing is asked on a null event. -/
theorem germMean_zero {E : Type} [MeasurableSpace E] (h : Ω → Fld b.U) (Z : Ω → E)
    (A : Ω → Window) : GermMean b (0 : Measure Ω) h Z A fun _ => 0 :=
  ⟨splitMean_zero h A, splitMean_zero h A⟩

theorem splitMean_congr {P : Measure Ω} {h h' : Ω → Fld b.U} (hF : h =ᵐ[P] h')
    {A : Ω → Window} {M : Ω → Fld b.U} (hM : SplitMean b P G h' A M) : SplitMean b P G h A M := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hM
  refine ⟨h1, h2, h3, h4, h5, h6, fun φ => ?_⟩
  refine (condExp_congr_ae (hF.mono fun x hx => ?_)).trans (h7 φ)
  show cis ((h x - M x) φ) = cis ((h' x - M x) φ)
  rw [hx]

end

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {p : Seed} {h : Ω → Fld b.U}

theorem proper_gff {U : Window} {m : ℂ → ℝ} {h : Ω → Fld U} (hU : U ≠ ⊤) (h1 : Greenian U)
    (h2 : Harmonic (points U) m) (hh : Measurable h)
    (hl : P.map h = (Background.proper U m).law) : GFF P h m := by
  have hm : LocallyIntegrableOn m (points U) :=
    (N25_2.continuousOn_of_harmonic h2).locallyIntegrableOn U.isOpen.measurableSet
  have e : (Background.proper U m).law = gffLaw U m := ite_eq_right hU
  exact gff_map hm (N25_2.gff_gffLaw h1.2 hm) inferInstance hh
    (hl.trans (e.trans Measure.map_id.symm))

/-- The data of the field, with the period of the gauge. -/
theorem exists_fd' (hp : p.good) (hf : b.fits p) (hh : Measurable h) (hl : P.map h = b.law) :
    ∃ r, Nonempty (Fd b P h r) ∧ Fits b r := by
  rcases bg_cases hf with ⟨hU, U, m, rfl, h1, h2, -⟩ | ⟨-, rfl⟩
  · exact ⟨0, ⟨fdProper h1 h2 (proper_gff hU h1 h2 hh hl)⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨p.r, ⟨fdPlane (N21_3Fin.r_pos hp) hh hl⟩,
      Or.inr ⟨rfl, N21_3Fin.r_pos hp, ⟨0, trivial⟩⟩⟩

/-- The zero-one law at finitely many points. -/
theorem seed_law (hp : p.good) (hf : b.fits p) (hh : Measurable h) (hl : P.map h = b.law)
    {K : Set ℂ} (hK : K.Finite) {S : Set Ω}
    (hS : ∀ m, Known P (sees b h (seedWin b.U K m)) S) : P S = 0 ∨ P Sᶜ = 0 := by
  rcases bg_cases hf with ⟨hU, U, m, rfl, h1, h2, -⟩ | ⟨-, rfl⟩
  · exact seed_proper h1 h2 (proper_gff hU h1 h2 hh hl) hK hS
  · exact seed_plane (N21_3Fin.r_pos hp) hh hl hK hS

variable {n l : ℕ} {z : Fin n → ℂ} {θ : Fin n → ℝ} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}

omit [IsProbabilityMeasure P] in
theorem recovers_record (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around b.U (z i)) (γ x i))
    (ha : Schedule.adapted b.U z P γ s .all) (d : Disclosure) :
    Recovers P (fun x => Schedule.record b.U z (γ x) (s x) d)
      fun x => Schedule.outside b.U z (γ x) (s x) := by
  obtain ⟨Ψ, hΨ, hx⟩ := record_disc hrg ha d
  refine ⟨(hΨ.comp_aemeasurable (aemeasurable_record_all ha)).congr (hx.mono fun x h => h.symm),
    N30_2Cpl.readWin b.U z, N30_2Cpl.measurable_readWin b.U z, ?_⟩
  filter_upwards [hrg, ae_valid ha] with x h1 h2
  exact (outside_eq_readWin' d h2 h1).symm

/-- **The survey of a family of rays.** -/
theorem srv_of (H1 : H21) (H2 : H22) (hp : p.good) (hf : RayFamily b p P z θ h γ)
    (hh : Measurable h) (ha : Schedule.adapted b.U z P γ s .all) :
    Srv b P h (fun x => Schedule.record b.U z (γ x) (s x) .all)
      fun x => Schedule.outside b.U z (γ x) (s x) := by
  have hrg := ae_rg H1 H2 hp hf
  refine ⟨recovers_record hrg ha .all, fun O hO => ?_⟩
  obtain ⟨N, L, W, hN, hL, hW⟩ := exists_local H1 H2 hp hf hh hO
  have key := fun (B : Set (Reports n)) (hB : MeasurableSet B) =>
    known_wall (mΩ := mΩ) (L := L) hrg (fun i => (hf.2.2.2.1 i).1) hN (fun i hi => (hW i hi).1)
      (fun i hi k => inside_around hO ((hW i hi).1.cpt k) ((hW i hi).1.sub k))
      (fun i hi => (hW i hi).2) ha hB
  exact ⟨L, hL, key⟩

/-- **Node 25.1 for a measurable field.** -/
theorem survey_of (H1 : H21) (H2 : H22) (hp : p.good) (hf : RayFamily b p P z θ h γ)
    (hh : Measurable h) (ha : Schedule.adapted b.U z P γ s .all) (d : Disclosure) :
    SurveyKernel b P h z γ s d := by
  have hrg := ae_rg H1 H2 hp hf
  have hR := recovers_record hrg ha d
  have hl : P.map h = b.law := hf.2.2.1.2
  refine ⟨hR.1, hR, ?_⟩
  show (∃ M, GermMean b (P.restrict {x | Schedule.positive (s x)}) h _ _ M) ∧
    TrivialAt (P.restrict {x | ¬ Schedule.positive (s x)})
      (germ b (P.restrict {x | ¬ Schedule.positive (s x)}) h _ _) ∧
    (P.restrict {x | ¬ Schedule.positive (s x)}).map h =
      (P.restrict {x | ¬ Schedule.positive (s x)}) univ • b.law
  rcases seeds_or_positive ha with ⟨s₀, hs, hx⟩ | hpos
  · have hn : ∀ᵐ x ∂P, ¬ Schedule.positive (s x) := hx.mono fun x h1 ⟨i, hi⟩ => by
      rw [h1] at hi; exact hi (hs i)
    have e1 : P.restrict {x | Schedule.positive (s x)} = 0 :=
      Measure.restrict_eq_zero.2 (measure_mono_null
        (t := {x | ¬ ¬ Schedule.positive (s x)}) (fun x h1 h2 => h2 h1) (ae_iff.1 hn))
    have e0 : P.restrict {x | ¬ Schedule.positive (s x)} = P :=
      Measure.restrict_eq_self_of_ae_mem hn
    rw [e1, e0]
    refine ⟨⟨_, germMean_zero _ _ _⟩, ?_, by rw [measure_univ, one_smul, hl]⟩
    exact trivial_seeds (fun i => (hf.2.2.2.1 i).1) hs hx d fun hK _ hS =>
      seed_law hp hf.1 hh hl hK hS
  · have e1 : P.restrict {x | Schedule.positive (s x)} = P :=
      Measure.restrict_eq_self_of_ae_mem hpos
    have e0 : P.restrict {x | ¬ Schedule.positive (s x)} = 0 :=
      Measure.restrict_eq_zero.2 (ae_iff.1 hpos)
    rw [e1, e0]
    obtain ⟨r, ⟨F⟩, hb⟩ := exists_fd' hp hf.1 hh hl
    obtain ⟨M, hM⟩ := exists_germMean F hb (srv_of H1 H2 hp hf hh ha)
      (reg_outside H1 H2 hp hf hpos)
    exact ⟨⟨M, hM _ hR (record_disc hrg ha d)⟩, fun B _ => Or.inl (by simp), by simp⟩

/-! ### Versions of the field -/

omit [IsProbabilityMeasure P] in
theorem known_observed_congr {X : Type} [MeasurableSpace X] {F F' : Ω → X} (hF : F =ᵐ[P] F')
    {S : Set Ω} (hS : Known P (observed F) S) : Known P (observed F') S := by
  obtain ⟨_, ⟨D, hD, rfl⟩, hSD⟩ := hS
  refine ⟨F' ⁻¹' D, ⟨D, hD, rfl⟩, ?_⟩
  filter_upwards [hSD, hF] with x h1 h2
  rw [h1]
  show F x ∈ D ↔ F' x ∈ D
  rw [h2]

omit [IsProbabilityMeasure P] in
theorem readSigma_congr {X : Type} [MeasurableSpace X] {F F' : Ω → X} (hF : F =ᵐ[P] F') :
    readSigma P F = readSigma P F' := by
  unfold readSigma
  congr 1
  ext S
  exact ⟨fun h => ⟨h.1, known_observed_congr hF h.2⟩,
    fun h => ⟨h.1, known_observed_congr hF.symm h.2⟩⟩

omit [IsProbabilityMeasure P] in
theorem germ_congr {E : Type} [MeasurableSpace E] {h' : Ω → Fld b.U} (hF : h =ᵐ[P] h')
    (Z : Ω → E) (A : Ω → Window) : germ b P h Z A = germ b P h' Z A := by
  unfold germ
  refine iInf_congr fun m => readSigma_congr (hF.mono fun x hx => ?_)
  show (Z x, germPatch b (h x) (A x) m) = (Z x, germPatch b (h' x) (A x) m)
  rw [hx]

omit [IsProbabilityMeasure P] in
theorem survey_congr {h' : Ω → Fld b.U} (hF : h =ᵐ[P] h') {d : Disclosure}
    (hS : SurveyKernel b P h' z γ s d) : SurveyKernel b P h z γ s d := by
  obtain ⟨h1, h2, ⟨M, h3, h4⟩, h5, h6⟩ := hS
  have hF1 : h =ᵐ[P.restrict {x | Schedule.positive (s x)}] h' := ae_restrict_of_ae hF
  have hF0 : h =ᵐ[P.restrict {x | ¬ Schedule.positive (s x)}] h' := ae_restrict_of_ae hF
  refine ⟨h1, h2, ⟨M, ?_, splitMean_congr hF1 h4⟩, ?_, ?_⟩
  · rw [germ_congr hF1]; exact splitMean_congr hF1 h3
  · rw [germ_congr hF0]; exact h5
  · rw [Measure.map_congr hF0]; exact h6

omit [IsProbabilityMeasure P] in
theorem given_congr_left {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {F F' : Ω → X}
    {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) (hF : F =ᵐ[P] F') : Given P F' G K := by
  have hm : P.map F' = P.map F := Measure.map_congr hF.symm
  refine ⟨h.1.congr hF, h.2.1, by rw [hm]; exact h.2.2.1, by rw [hm]; exact h.2.2.2.1,
    fun A B hA hB => ?_⟩
  have h1 := h.2.2.2.2 A B hA hB
  have e1 : P {ω | F' ω ∈ A ∧ G ω ∈ B} = P {ω | F ω ∈ A ∧ G ω ∈ B} := by
    refine measure_congr (hF.mono fun x hx => propext ?_)
    show F' x ∈ A ∧ G x ∈ B ↔ F x ∈ A ∧ G x ∈ B
    rw [hx]
  have e2 : (F' ⁻¹' A : Set Ω) =ᵐ[P] F ⁻¹' A := hF.mono fun x hx => propext (by
    show F' x ∈ A ↔ F x ∈ A
    rw [hx])
  rw [e1, h1, Measure.restrict_congr_set e2]
  refine lintegral_congr_ae ((ae_restrict_of_ae hF).mono fun x hx => ?_)
  show K (F x) B = K (F' x) B
  rw [hx]

omit [IsProbabilityMeasure P] in
/-- A family of rays with another version of the field. -/
theorem family_congr {h' : Ω → Fld b.U} (hf : RayFamily b p P z θ h γ) (hF : h =ᵐ[P] h') :
    RayFamily b p P z θ h' γ := by
  obtain ⟨h1, h2, h3, h4, K, h5, h6⟩ := hf
  have hm : P.map h' = P.map h := Measure.map_congr hF.symm
  refine ⟨h1, h2, ⟨h3.1.congr hF, hm.trans h3.2⟩, fun i => ?_, K, given_congr_left h5 hF, by
    rw [hm]; exact h6⟩
  obtain ⟨hz, hγ, hs⟩ := h4 i
  refine ⟨hz, hγ, ?_⟩
  by_cases hU : b.U = ⊤
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    refine (ite_eq_left hU).symm ▸ (?_ : ∃ e : Ω → PlaneRay, _)
    refine ⟨e, ⟨he.1.congr (hF.mono fun x hx => ?_), ?_⟩, ?_⟩
    · show (e x, reduceField p.r (moveField ⊤ (z i) (θ i * p.σ) (h x))) = _
      rw [hx]
    · rw [← he.2]
      refine Measure.map_congr (hF.mono fun x hx => ?_)
      show (e x, reduceField p.r (moveField ⊤ (z i) (θ i * p.σ) (h' x))) = _
      rw [← hx]
    · filter_upwards [hal, hF] with x h7 hx
      rw [← hx]; exact h7
  · have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    refine (ite_eq_right hU).symm ▸ (?_ : HasLawOn P _ _)
    refine ⟨hs'.1.congr (hF.mono fun x hx => ?_), ?_⟩
    · show (γ x i, moveField (around b.U (z i)) (z i) (θ i * p.σ) (h x)) = _
      rw [hx]
    · rw [← hs'.2]
      refine Measure.map_congr (hF.mono fun x hx => ?_)
      show (γ x i, moveField (around b.U (z i)) (z i) (θ i * p.σ) (h' x)) = _
      rw [← hx]

end IGBlueprint.Lib.N25_1Fin
