import IGBlueprint.Lib.N78_MxpBTrc
import IGBlueprint.Lib.N78_MxpBPin
import IGBlueprint.Lib.N78_1FinGeo

/-!
# Node 78.1: `held_trace`

Taken over from the other group, `IGBlueprint/Lib/N78_1MeansFlow.lean`, commit 82fc11e9, with proofs unchanged but for one thing: the observation of a
success is good because the cut is marked (`obs_good`), so neither `goodOn_of_trueData` nor `TrueData` is used.
`heldTrace` has the words `N78_Mhd.HeldTrace`: in the region the full path of a success is its crossing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

variable (p : PairParameters) (P : Measure DirectedPair)

/-- A self-touching stub (force point off the base): up to its first visit of the force point the second path does not
enter the region (`pinch_confines`). The crossing on the right is only spare. -/
theorem held_pinch (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      let x := S.trial δ u D ω
      x.data.logPoint (x.data.force * Complex.I) ≠ pt 0 →
        (x.full.2.through {x.data.logPoint (x.data.force * Complex.I)}).trace ∩ x.data.region ⊆
          (x.crossing.2.map (x.data.logPoint ∘ value)).trace := by
  have hgeo : ∀ᵐ ω ∂S.μ, stubGeometry (S.X ω).1 := by
    refine ae_of_ae_map (p := fun x : DirectedPair => stubGeometry x.1) S.hX ?_
    rw [S.law, hJ]
    exact (geometry_ae p P hp hP u hu).mono fun x hx => hx.2.1
  filter_upwards [hgeo] with ω hsg htst
  dsimp only
  intro hq0
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (obs_good hS) hS).1
  obtain ⟨-, -, hsep, hstub, -⟩ := hsucc
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : S.trial δ u D ω = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ (S.U ω) := by
    change trialMap e δ u D x γ (S.U ω) = _
    unfold trialMap; rw [dif_pos hS]
  obtain ⟨-, ⟨hs, -, hex, -⟩, -⟩ := (hS.2 : DeepCut u D (obs e δ x γ) x k)
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨-, hIs, -⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  have hfull : (S.trial δ u D ω).full = x := by rw [hT]; rfl
  have hdata : (S.trial δ u D ω).data = I := by rw [hT]; rfl
  rw [hdata] at hq0 hsep hstub
  rw [hfull, hdata]
  have hg : (coordinateRay x.1).generated := hsg.2.1
  have htip := through_tip hsg hs
  rw [← hIs] at htip
  set q := I.logPoint (I.force * Complex.I) with hq
  obtain ⟨m₁, m₂, ⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩, hne⟩ := hstub
  have hsep' : I.force - I.driver ∈ Ioo 0 fullTurn := hsep
  have hdf : I.driver ≤ I.force := by linarith [hsep'.1]
  have hfd : I.force ≤ I.driver + fullTurn := by linarith [hsep'.2]
  obtain ⟨hm1, e1⟩ := h1 I.force ⟨hdf, le_rfl⟩
  obtain ⟨hm2, e2⟩ := h2 I.force ⟨le_rfl, hfd⟩
  have hne' : m₁ I.force ≠ m₂ I.force := by
    rcases hne with h | ⟨h0, -⟩
    · exact h
    refine fun _ => hq0 ?_
    have hst : I.stub.start = pt 0 := by
      rw [hIs]
      exact IGBlueprint.Lib.N27_1.PrefixState.start_prefixTo hg _
    calc q = I.stub.run (m₁ I.force) := e1
      _ = I.stub.run 0 := by rw [h0]
      _ = pt 0 := hst
  have hF : x.1.firstTime {I.stub.finish} ∈ Icc (0 : ℝ) 1 := by
    refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le ⟨0, ?_⟩ (mem_insert _ _)⟩
    · rintro v (rfl | hv)
      exacts [zero_le_one, hv.1.1]
    · rintro v (rfl | hv)
      exacts [zero_le_one, hv.1.1]
  have key := pinch_confines x (liftA x) (liftB x) hS.1.2.2.1 I.stub _ hF htip.symm q hq0 _ _ hm1 hm2 hne' e1.symm
    e2.symm
  intro y hy
  have h3 : y ∈ connectedComponentIn I.stub.traceᶜ pole := by
    by_contra h
    exact hy.2.2 h
  exact ((eq_empty_iff_forall_notMem.1 key) y ⟨hy.1, h3⟩).elim

/-- Before the crossing the full path does not enter the region (for the first path this is the stub, for the second
the crossing starts at the base of the stub). -/
theorem held_through (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      let x := S.trial δ u D ω
      let A := (pr x.crossing j).map (x.data.logPoint ∘ value)
      ((pr x.full j).through {A.start}).trace ∩ x.data.region ⊆ A.trace := by
  have hgeo : ∀ᵐ ω ∂S.μ, stubGeometry (S.X ω).1 := by
    refine ae_of_ae_map (p := fun x : DirectedPair => stubGeometry x.1) S.hX ?_
    rw [S.law, hJ]
    exact (geometry_ae p P hp hP u hu).mono fun x hx => hx.2.1
  filter_upwards [hgeo, held_pinch p P hp hP u hu δ hm ht J hJ e S D]
    with ω hsg hpin htst
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (obs_good hS) hS).1
  have hpin := hpin htst
  have hpole := trial_pole e δ u D _ _ (S.U ω) hS
  obtain ⟨-, -, -, -, -, -, hcr, hl1, hl2, -, -⟩ := hsucc
  have hc : pole ∉ (S.trial δ u D ω).crossing.2.trace ∧
      (S.trial δ u D ω).crossing.2.trace ⊆ closure (S.trial δ u D ω).data.strip :=
    ⟨hpole.2, (hcr.1.1 true).2.2.2.1⟩
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : S.trial δ u D ω = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ (S.U ω) := by
    change trialMap e δ u D x γ (S.U ω) = _
    unfold trialMap; rw [dif_pos hS]
  obtain ⟨-, ⟨hs, -, hex, -⟩, -⟩ := (hS.2 : DeepCut u D (obs e δ x γ) x k)
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨-, hIs, -, hmk, -⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  have hfull : (S.trial δ u D ω).full = x := by rw [hT]; rfl
  have hdata : (S.trial δ u D ω).data = I := by rw [hT]; rfl
  have hg : (coordinateRay x.1).generated := hsg.2.1
  have hfill : I.stub.trace ⊆ I.fill := fun y hy h => connectedComponentIn_subset _ _ h hy
  have htip := through_tip hsg hs
  rw [← hIs] at htip
  have hmem : I.stub.finish ∈ x.1.trace := by
    have h1 : (x.1.through {I.stub.finish}).trace ⊆ x.1.trace := by
      refine part_trace_le x.1 ⟨le_rfl, zero_le_one⟩ ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le ⟨0, ?_⟩ (mem_insert _ _)⟩
      · rintro v (rfl | hv)
        exacts [zero_le_one, hv.1.1]
      · rintro v (rfl | hv)
        exacts [zero_le_one, hv.1.1]
    rw [htip] at h1
    exact h1 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  cases j
  · have h1 := hl1.1
    change (S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value) =
      (S.trial δ u D ω).full.1.part
        ((S.trial δ u D ω).full.1.firstTime {(S.trial δ u D ω).data.stub.finish})
        ((S.trial δ u D ω).full.1.firstTime (frontier (S.trial δ u D ω).data.outer.region)) at h1
    change (((S.trial δ u D ω).full.1.through
        {((S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value)).start}).trace ∩
      (S.trial δ u D ω).data.region ⊆ _)
    have hst : ((S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value)).start =
        I.stub.finish := by
      rw [h1, IGBlueprint.Lib.N1_1J.part_start, hfull, hdata]
      exact run_firstTime_point _ _ hmem
    rw [hst, hfull, hdata, htip]
    exact fun y hy => (hy.2.2 (hfill hy.1)).elim
  · have h1 := hl2.1
    change (S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value) =
      (S.trial δ u D ω).full.2.part
        ((S.trial δ u D ω).full.2.firstTime {(S.trial δ u D ω).data.logPoint
          ((S.trial δ u D ω).data.force * Complex.I)})
        ((S.trial δ u D ω).full.2.firstTime (frontier (S.trial δ u D ω).data.outer.region)) at h1
    change (((S.trial δ u D ω).full.2.through
        {((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).start}).trace ∩
      (S.trial δ u D ω).data.region ⊆
        ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).trace)
    have hx0 : x.2.run 0 = pt 0 := hS.1.2.1.1
    by_cases h0 : (S.trial δ u D ω).data.logPoint ((S.trial δ u D ω).data.force * Complex.I) = pt 0
    · have hst : ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).start = x.2.run 0 := by
        rw [h1, IGBlueprint.Lib.N1_1J.part_start, h0, hfull, ← hx0]
        exact run_firstTime_point _ _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      rw [hst, hfull, hdata]
      intro y hy
      have h2 : y = pt 0 := (through_start x.2 hy.1).trans hx0
      have h3 : pt 0 ∈ I.stub.trace := by
        have h4 : I.stub.start = pt 0 := by
          rw [hIs]
          exact IGBlueprint.Lib.N27_1.PrefixState.start_prefixTo hg _
        exact h4 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      exact (hy.2.2 (hfill (h2 ▸ h3))).elim
    · have hst : ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).start =
          (S.trial δ u D ω).data.logPoint ((S.trial δ u D ω).data.force * Complex.I) := by
        rw [start_map_logPoint _ (hdata ▸ hmk) _ hc.1 hc.2, hl2.2]
        rfl
      rw [hst]
      exact hpin h0

/-- Either path leaves the region at the end of its auxiliary. -/
theorem exit_eq_aux {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ)
    (hM : (obs e δ x γ).good) (j : Bool) :
    (pr x j).run ((pr x j).firstTime (frontier (obs e δ x γ).region)) = (aux e x γ j).finish := by
  obtain ⟨hp1, hp2, -, -, -, -, hj⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, htr, -, -, -, hU, -⟩ := hj.1 j
  have h0 : (pr x j).run 0 = pt 0 := by
    cases j
    exacts [hp1.1, hp2.1]
  set a := aux e x γ j with ha
  set z := a.finish with hz
  set τ := (pr x j).firstTime {z} with hτ
  have harr : arrive e x γ j = τ := rfl
  rw [harr] at hU
  have hline : line e x γ j = a.join ((pr x j).part τ 1) := rfl
  set U : Set Sph := (obs e δ x γ).region with hUdef
  have hU' : (pr x j).run '' Ico 0 τ ⊆ U := hU
  have hcont := IGBlueprint.Lib.N17_2Window.continuous_run (pr x j)
  have hS : IsClosed {t : ℝ | t ∈ unitInterval ∧ (pr x j).run t ∈ ({z} : Set Sph)} :=
    isClosed_Icc.inter (isClosed_singleton.preimage hcont)
  have hSne : {t : ℝ | t ∈ unitInterval ∧ (pr x j).run t ∈ ({z} : Set Sph)}.Nonempty := by
    obtain ⟨t, ht, h⟩ := htr
    exact ⟨t, ht, h⟩
  have hbdd : BddBelow {t : ℝ | t ∈ unitInterval ∧ (pr x j).run t ∈ ({z} : Set Sph)} :=
    ⟨0, fun t ht => ht.1.1⟩
  have hτS : τ ∈ {t : ℝ | t ∈ unitInterval ∧ (pr x j).run t ∈ ({z} : Set Sph)} := by
    have h := hS.csInf_mem hSne hbdd
    have : τ = sInf {t : ℝ | t ∈ unitInterval ∧ (pr x j).run t ∈ ({z} : Set Sph)} := by
      refine (csInf_insert hbdd hSne).trans ?_
      exact inf_eq_right.2 h.1.2
    rwa [this]
  have hrτ : (pr x j).run τ = z := hτS.2
  have hpaths : z ∈ (line e x γ j).trace := by
    rw [hline, IGBlueprint.Lib.N42_1JoinGeometry.trace_join]
    · exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · rw [IGBlueprint.Lib.N1_1J.part_start, hrτ]
  have hzU : z ∉ U := fun h => by
    refine connectedComponentIn_subset _ _ h ?_
    cases j
    exacts [Or.inl hpaths, Or.inr hpaths]
  have h0U : pt 0 ∈ U := by
    have hu := hM.2.2.2.1.1
    have h0 : pt 0 ∈ disc := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
    have := hu.2.2.1.mapsTo h0
    rwa [hM.2.2.1] at this
  have hUo : IsOpen U := by
    have : LocallyConnectedSpace Sph := inferInstance
    have hc : IsClosed ((obs e δ x γ).paths.1.trace ∪ (obs e δ x γ).paths.2.trace) :=
      ((isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)).union
        (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _))).isClosed
    exact hc.isOpen_compl.connectedComponentIn
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτS.1.1 fun h => hzU ?_
    rw [← hrτ, ← h, h0]
    exact h0U
  have hcl : z ∈ closure U := by
    rw [← hrτ]
    have hm : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hτ0.ne]
      exact ⟨hτ0.le, le_rfl⟩
    exact closure_mono hU' (image_closure_subset_closure_image hcont ⟨τ, hm, rfl⟩)
  have hzf : z ∈ frontier U := by
    rw [hUo.frontier_eq]
    exact ⟨hcl, hzU⟩
  have hF : (pr x j).firstTime (frontier U) = τ := by
    refine IsLeast.csInf_eq ⟨Or.inr ⟨hτS.1, hrτ ▸ hzf⟩, ?_⟩
    rintro t (rfl | ⟨ht, hf⟩)
    · exact hτS.1.2
    · by_contra hlt
      rw [hUo.frontier_eq] at hf
      exact hf.2 (hU' ⟨t, ⟨ht.1, not_le.1 hlt⟩, rfl⟩)
  rw [hF, hrτ]

/-- The two auxiliaries end at different points: the first ends on its receiver arc, off the second line. -/
theorem aux_finish_ne {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) :
    (aux e x γ false).finish ≠ (aux e x γ true).finish := by
  obtain ⟨-, -, -, -, -, -, hj⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, harc0, -, -, hdis, -⟩ := hj.1 false
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, harc1, -, hsub, -⟩ := hj.1 true
  intro h
  refine disjoint_left.1 hdis harc0 ?_
  rw [h]
  obtain ⟨τ, hτa, hτ⟩ := harc1
  exact ⟨τ, Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hτa)), hτ⟩

/-- Either path leaves the region of the observation where it joins its observed line. -/
theorem line_exit {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ)
    (hM : (obs e δ x γ).good) (j : Bool) :
    (pr x j).run ((pr x j).firstTime (frontier (obs e δ x γ).region)) ∈ (line e x γ j).trace := by
  obtain ⟨-, -, -, -, -, -, hj⟩ := id hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, harc, -, hsub, -⟩ := hj.1 j
  rw [exit_eq_aux hB hM j]
  obtain ⟨τ, hτa, hτ⟩ := harc
  exact ⟨τ, Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hτa)), hτ⟩

/-- The second path leaves the region of the observation on its own outer line (for the first path this is a clause of
the good cut). -/
theorem held_exit_snd (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      let x := S.trial δ u D ω
      x.full.2.run (x.full.2.firstTime (frontier x.data.outer.region)) ∈ x.data.outer.paths.2.trace := by
  refine Eventually.of_forall fun ω htst => ?_
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have h := line_exit hS.1 (obs_good hS) true
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : S.trial δ u D ω = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ (S.U ω) := by
    change trialMap e δ u D x γ (S.U ω) = _
    unfold trialMap; rw [dif_pos hS]
  obtain ⟨-, ⟨-, -, hex, -⟩, -⟩ := (hS.2 : DeepCut u D (obs e δ x γ) x k)
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨hIo, -⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  change (S.trial δ u D ω).full.2.run ((S.trial δ u D ω).full.2.firstTime
    (frontier (S.trial δ u D ω).data.outer.region)) ∈ (S.trial δ u D ω).data.outer.paths.2.trace
  rw [hT]
  change x.2.run (x.2.firstTime (frontier I.outer.region)) ∈ I.outer.paths.2.trace
  rw [hIo]
  exact h

/-- The crossing of the first path of a success ends on the first outer line. -/
theorem trial_exit_fst (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ)
    (h : Succeeds e δ u D x γ)
    (hl : logCrossing (trialMap e δ u D x γ v).data false (trialMap e δ u D x γ v).full.1
      (trialMap e δ u D x γ v).crossing.1) :
    ((trialMap e δ u D x γ v).crossing.1.map ((trialMap e δ u D x γ v).data.logPoint ∘ value)).finish ∈
      (trialMap e δ u D x γ v).data.outer.paths.1.trace := by
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos h]
  have hdeep : DeepCut u D (obs e δ x γ) x k := h.2
  obtain ⟨-, ⟨-, -, hex, hon, -⟩, -⟩ := hdeep
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨hIo, -⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  rw [hT] at hl ⊢
  change _ ∈ I.outer.paths.1.trace
  change ((goodTrial e δ I x γ v).crossing.1.map (I.logPoint ∘ value)).finish ∈ _
  have h1 := hl.1
  change (goodTrial e δ I x γ v).crossing.1.map (I.logPoint ∘ value) =
    x.1.part (x.1.firstTime {I.stub.finish}) (x.1.firstTime (frontier I.outer.region)) at h1
  rw [h1, IGBlueprint.Lib.N1_1J.part_finish, hIo]
  exact hon

/-- Before the crossing the full path does not enter the region, and the crossing ends on its outer line. -/
theorem held_before (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      let x := S.trial δ u D ω
      let A := (pr x.crossing j).map (x.data.logPoint ∘ value)
      A.finish ∈ (pr x.data.outer.paths j).trace ∧
        ((pr x.full j).through {A.start}).trace ∩ x.data.region ⊆ A.trace := by
  filter_upwards [held_through p P hp hP u hu δ hm ht J hJ e S D j, held_exit_snd p P hp hP u hu δ hm ht J hJ e S D]
    with ω hth hex htst
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (obs_good hS) hS).1
  have hex := hex htst
  refine ⟨?_, hth htst⟩
  obtain ⟨-, -, -, -, -, -, -, hl1, hl2, -, -⟩ := hsucc
  cases j
  · exact trial_exit_fst e δ u D _ _ (S.U ω) hS hl1
  · change _ ∈ (S.trial δ u D ω).data.outer.paths.2.trace
    have h1 := hl2.1
    change (S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value) =
      (S.trial δ u D ω).full.2.part
        ((S.trial δ u D ω).full.2.firstTime {(S.trial δ u D ω).data.logPoint
          ((S.trial δ u D ω).data.force * Complex.I)})
        ((S.trial δ u D ω).full.2.firstTime (frontier (S.trial δ u D ω).data.outer.region)) at h1
    change ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish ∈ _
    rw [h1, IGBlueprint.Lib.N1_1J.part_finish]
    exact hex

/-- In the region the full path of a success is its crossing. -/
theorem held_trace (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      (pr (S.trial δ u D ω).full j).trace ∩ (S.trial δ u D ω).data.region =
        inRegion (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) ∩ (S.trial δ u D ω).data.region := by
  filter_upwards [held_before p P hp hP u hu δ hm ht J hJ e S D j] with ω hb htst
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (obs_good hS) hS).1
  have hpole : pole ∉ (S.trial δ u D ω).crossing.1.trace ∧ pole ∉ (S.trial δ u D ω).crossing.2.trace :=
    trial_pole e δ u D _ _ (S.U ω) hS
  have hb := hb htst
  set x := S.trial δ u D ω with hx
  obtain ⟨hobs, hmk, -, -, -, -, hcr, -, -, -, happ⟩ := hsucc
  obtain ⟨hb1, hb2⟩ := hb
  have hc : pole ∉ (pr x.crossing j).trace ∧ (pr x.crossing j).trace ⊆ closure x.data.strip := by
    cases j
    · exact ⟨hpole.1, (hcr.1.1 false).2.2.2.1⟩
    · exact ⟨hpole.2, (hcr.1.1 true).2.2.2.1⟩
  have hap : (pr x.full j).after ((pr x.full j).through
        {((pr x.crossing j).map (x.data.logPoint ∘ value)).start}) =
      ((pr x.crossing j).map (x.data.logPoint ∘ value)).join ((pr x.data.outer.paths j).between
        ((pr x.crossing j).map (x.data.logPoint ∘ value)).finish pole) := by
    rw [← hobs]
    cases j
    · exact happ.1.symm
    · exact happ.2.symm
  have hR : Disjoint x.data.region (pr x.data.outer.paths j).trace := by
    refine disjoint_left.2 fun y hy h => ?_
    have h' := connectedComponentIn_subset _ _ (show y ∈ x.data.outer.region from hy.1)
    cases j
    · exact h' (Or.inl h)
    · exact h' (Or.inr h)
  rw [trace_inter_of_after _ _ _ _ hap hb1 hR hb2, trace_map_logPoint _ hmk _ hc.1 hc.2]

/-- **`held_trace`** in the words of `N78_MhdWrd`. -/
theorem heldTrace : HeldTrace := fun p P hp hP u hu δ hm ht J hJ e S D j => held_trace p P hp hP u hu δ hm ht J hJ e S D j

end IGBlueprint.Lib.N78_MxpB
