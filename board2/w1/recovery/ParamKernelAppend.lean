
/-- Ordered finite signed words form a Borel parameter domain. -/
theorem measurableSet_paramOrdered (N : ℕ) : MeasurableSet {u : ParamWord N | (paramWord N u).ordered} := by
  let g (i : Fin N) (u : ParamWord N) := (u.2 i).1+2*π*((u.2 i).2.2:ℝ)-u.1
  have hm (i : Fin N) : Measurable (g i) := by
    have hi := (measurable_pi_apply i).comp (measurable_snd : Measurable (fun u : ParamWord N => u.2))
    exact (hi.fst.add (measurable_const.mul ((measurable_of_countable (f := fun k : ℤ => (k:ℝ))).comp hi.snd.snd))).sub measurable_fst
  have he (u : ParamWord N) : (paramWord N u).ordered ↔
      (∀ i j : Fin N,i≤j → g i u≤g j u) ∧ ∀ i : Fin N,g i u∈Icc 0 (2*π) := by
    let E := paramLabel u
    have hGap (i : Fin N) : (paramWord N u).gap (E i)=g i u := by
      simp [CircleWord.gap,CircleWord.offset,E,g]
    unfold CircleWord.ordered Monotone
    constructor
    · rintro ⟨h,hb⟩
      exact ⟨fun i j hij => by simpa only [hGap] using h (show E i≤E j from hij),fun i => by simpa only [hGap] using hb (E i)⟩
    · rintro ⟨h,hb⟩
      refine ⟨?_,?_⟩
      · intro i j hij
        obtain ⟨i,rfl⟩ := E.surjective i
        obtain ⟨j,rfl⟩ := E.surjective j
        simpa only [hGap] using h i j (show i≤j from hij)
      · intro i
        obtain ⟨i,rfl⟩ := E.surjective i
        simpa only [hGap] using hb i
  have hMeas : Measurable (fun u : ParamWord N =>
      (∀ i j : Fin N,i≤j → g i u≤g j u) ∧ ∀ i : Fin N,g i u∈Icc 0 (2*π)) :=
    (Measurable.forall fun i => Measurable.forall fun j => measurable_const.imp
      (measurableSet_setOfPred.1 (measurableSet_le (hm i) (hm j)))).and
        (Measurable.forall fun i => measurableSet_setOfPred.1 (hm i measurableSet_Icc))
  exact measurableSet_setOfPred.2 (by simpa only [he] using hMeas)

/-- The probability laws of coded experiments have a measurable graph in
the fixed-length signed word parameters. -/
theorem measurableSet_experimentLaw (q μ : ℝ) (N : ℕ) :
    MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode | ExperimentLaw q μ (paramWord N p.1) p.2} := by
  letI : StandardBorelSpace RadialExperimentCode := StandardBorelSpace.prod
  have h1 : MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode |
      (p.2 : Measure RadialExperimentCode) {c | ¬ codeSolves q μ (paramWord N p.1) c}=0} :=
    InteractingSLE.Exist.Param12.measurableSet_ae_mem_section (measurableSet_setOfPred.2 (measurable_paramCodeSolves q μ))
  have h2 : MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode |
      (p.2 : Measure RadialExperimentCode).map Prod.fst=wienerCode} :=
    measurableSet_eq_measure ((measurable_coe_map (measurable_fst : Measurable (Prod.fst : RadialExperimentCode → PCode))).comp measurable_snd)
      measurable_const (fun _ => inferInstance)
  have h3 (j k j' k' : ℕ) : MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode |
      dyad j k≤dyad j' k' → (p.2 : Measure RadialExperimentCode).map
        (fun p => (experimentPast (dyad j k) p,experimentBrownian (dyad j' k') p-experimentBrownian (dyad j k) p)) =
        ((p.2 : Measure RadialExperimentCode).map (experimentPast (dyad j k))).prod (gaussianReal 0 (dyad j' k'-dyad j k))} := by
    by_cases hst : dyad j k≤dyad j' k'
    · simp only [hst,true_implies]
      have hO := measurable_experimentPast (dyad j k)
      have hI := (measurable_experimentBrownian (dyad j' k')).sub (measurable_experimentBrownian (dyad j k))
      exact measurableSet_eq_measure ((measurable_coe_map (hO.prodMk hI)).comp measurable_snd)
        ((measurable_prod_const _).comp ((measurable_coe_map hO).comp measurable_snd)) (fun _ => inferInstance)
    · simp [hst]
  change MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode |
      _ ∧ _ ∧ ∀ j k j' k', _}
  exact h1.inter (h2.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun j' => MeasurableSet.iInter fun k' => h3 j k j' k'))

/-- The exact radial law is a Borel kernel on all ordered signed words. -/
theorem radial_probKernelOn (q μ : ℝ) (hq : 0<q) : ProbKernelOn {a : CircleWord | a.ordered} (radial q μ) := by
  classical
  let f (a : CircleWord) := if a.ordered then radial q μ a else 0
  have hf : Measurable f := by
    apply measurable_word_of_fixedLength
    intro N
    letI : StandardBorelSpace RadialExperimentCode := StandardBorelSpace.prod
    letI : StandardBorelSpace (ℝ × ℝ × ℤ) := StandardBorelSpace.prod
    letI : StandardBorelSpace (Fin N → ℝ × ℝ × ℤ) := StandardBorelSpace.pi_countable
    letI : StandardBorelSpace (ParamWord N) := StandardBorelSpace.prod
    let D : Set (ParamWord N) := {u | (paramWord N u).ordered}
    let S : Set (ParamWord N × ProbabilityMeasure RadialExperimentCode) := {p | ExperimentLaw q μ (paramWord N p.1) p.2}
    let L := InteractingSLE.Exist.Param12.lawMapKernel (Θ := ParamWord N)
      (measurable_decodeRadial.comp (measurable_snd : Measurable (Prod.snd : RadialExperimentCode → RadialCode)))
    have hne (u : ParamWord N) (hu : u∈D) : ∃ Q, (u,Q)∈S := by
      obtain ⟨ν,hν⟩ := exists_radialLaw_all hq hu
      obtain ⟨e,F,X,B,hs,hLaw⟩ := hν
      letI : IsProbabilityMeasure e.law := hs.1
      obtain ⟨B',hm,hc,h0,hB',he⟩ := QuantumZipper.RS.exists_good_version0 hs.2.2.1.1
      have hB := filteredBrownian_hull_version hs.2.2.1 hB' hm he
      have hsol : ∀ᵐ ω ∂e.law,(X ω).solves q μ (paramWord N u) (B' · ω) := by
        filter_upwards [hs.2.2.2.2,he] with ω hw hEq
        rw [show (B' · ω)=(B · ω) from funext hEq]
        exact hw
      have hs' : RadialSDE q μ (paramWord N u) e.law (IGBlueprint.Lib.RMk.hullFilt F e.law) X B' :=
        ⟨hs.1,hs.2.1,hB,fun t => (hs.2.2.2.1 t).mono (IGBlueprint.Lib.RMk.le_hullFilt F e.law t) le_rfl,hsol⟩
      obtain ⟨Q,hQ,_⟩ := experimentLaw_of_SDE hs' hc
      exact ⟨Q,hQ⟩
    have hval (u : ParamWord N) (hu : u∈D) (Q : ProbabilityMeasure RadialExperimentCode) (hQ : (u,Q)∈S) :
        L (u,Q)=radial q μ (paramWord N u) := by
      have hQ' : ExperimentLaw q μ (paramWord N u) Q := hQ
      exact radialLaw_unique hq hQ'.radialLaw (Classical.epsilon_spec (exists_radialLaw_all hq hu))
    obtain ⟨K,hK,hK0⟩ := InteractingSLE.Exist.Param12.exists_kernel_of_unique
      (measurableSet_experimentLaw q μ N) (measurableSet_paramOrdered N) L (radial q μ ∘ paramWord N) hne hval
    have heq : f ∘ paramWord N = K := by
      funext u
      change (if (paramWord N u).ordered then radial q μ (paramWord N u) else 0)=K u
      by_cases hu : u∈D
      · rw [if_pos hu,hK u hu]
        rfl
      · rw [if_neg hu,hK0 u hu]
    rw [heq]
    exact K.measurable
  refine ⟨⟨f,hf,fun a ha => if_pos ha⟩,fun a ha => ?_⟩
  obtain ⟨e,F,X,B,hs,hLaw⟩ := Classical.epsilon_spec (exists_radialLaw_all hq ha)
  rw [← hLaw.2]
  letI : IsProbabilityMeasure e.law := hs.1
  exact Measure.isProbabilityMeasure_map hs.2.1.aemeasurable
