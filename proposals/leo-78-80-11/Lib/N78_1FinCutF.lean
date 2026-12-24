import IGBlueprint.Lib.N78_1FinCutA
import IGBlueprint.Lib.N78_FlfFinCor
import IGBlueprint.Lib.N78_OlfFinTop

/-! Node 78.1, `cuts`: copy of `N78_FlfFinEnd` and `N78_OlfFinEnd`, text and names unchanged, over the common words. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_FlfFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_CrossPath

/-- The path arrives at the observed line where it leaves the region for the first time. -/
theorem exit_facts {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) (hM : (obs e δ x γ).good) :
    x.1.run (arrive e x γ false) = (aux e x γ false).finish ∧ x.1.run (arrive e x γ false) ∉ (obs e δ x γ).region ∧
      arrive e x γ false = x.1.firstTime (frontier (obs e δ x γ).region) ∧ arrive e x γ false ∈ Ioo (0:ℝ) 1 ∧
      (∀ t ∈ Ico 0 (arrive e x γ false), x.1.run t ∈ (obs e δ x γ).region) := by
  obtain ⟨hp1, -, -, -, -, -, hj, -⟩ := hB
  obtain ⟨-, -, ⟨y, -, hfin⟩, -, -, -, -, htr, -, -, -, hU, -⟩ := hj false
  set z := (aux e x γ false).finish with hz
  set τ := arrive e x γ false with hτ
  have hcont := N17_2Window.continuous_run x.1
  set U : Set Sph := (obs e δ x γ).region with hUdef
  have hU' : ∀ t ∈ Ico 0 τ, x.1.run t ∈ U := fun t ht => hU ⟨t, ht, rfl⟩
  have hS : IsClosed {t : ℝ | t ∈ unitInterval ∧ x.1.run t ∈ ({z} : Set Sph)} :=
    isClosed_Icc.inter (isClosed_singleton.preimage hcont)
  have hSne : {t : ℝ | t ∈ unitInterval ∧ x.1.run t ∈ ({z} : Set Sph)}.Nonempty := by
    obtain ⟨t, ht, h⟩ := htr
    exact ⟨t, ht, h⟩
  have hbdd : BddBelow {t : ℝ | t ∈ unitInterval ∧ x.1.run t ∈ ({z} : Set Sph)} := ⟨0, fun t ht => ht.1.1⟩
  have hτS : τ ∈ {t : ℝ | t ∈ unitInterval ∧ x.1.run t ∈ ({z} : Set Sph)} := by
    have h := hS.csInf_mem hSne hbdd
    have : τ = sInf {t : ℝ | t ∈ unitInterval ∧ x.1.run t ∈ ({z} : Set Sph)} := by
      refine (csInf_insert hbdd hSne).trans ?_
      exact inf_eq_right.2 h.1.2
    rwa [this]
  have hrτ : x.1.run τ = z := hτS.2
  have hpaths : z ∈ (obs e δ x γ).paths.1.trace := by
    show z ∈ ((aux e x γ false).join (x.1.part τ 1)).trace
    rw [N42_1JoinGeometry.trace_join]
    · exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · rw [N1_1J.part_start, hrτ]
  have hzU : z ∉ U := fun h => connectedComponentIn_subset _ _ h (Or.inl hpaths)
  have h0U : pt 0 ∈ U := by
    have h0 : pt 0 ∈ disc := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
    have := hM.2.2.2.1.1.2.2.1.mapsTo h0
    rwa [hM.2.2.1] at this
  have hUo : IsOpen U := by
    have hc : IsClosed ((obs e δ x γ).paths.1.trace ∪ (obs e δ x γ).paths.2.trace) :=
      ((isCompact_Icc.image (N17_2Window.continuous_run _)).union (isCompact_Icc.image (N17_2Window.continuous_run _))).isClosed
    exact hc.isOpen_compl.connectedComponentIn
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτS.1.1 fun h => hzU ?_
    rw [← hrτ, ← h, show x.1.run 0 = pt 0 from hp1.1]
    exact h0U
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne hτS.1.2 fun h => ?_
    have h3 : x.1.run 1 = pole := hp1.2.1
    rw [← h, hrτ, hfin] at h3
    exact OnePoint.coe_ne_infty _ h3
  have hcl : z ∈ closure U := by
    rw [← hrτ]
    have hm : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hτ0.ne]
      exact ⟨hτ0.le, le_rfl⟩
    exact closure_mono (image_subset_iff.2 hU') (image_closure_subset_closure_image hcont ⟨τ, hm, rfl⟩)
  have hzf : z ∈ frontier U := by
    rw [hUo.frontier_eq]
    exact ⟨hcl, hzU⟩
  refine ⟨hrτ, by rwa [hrτ], Eq.symm ?_, ⟨hτ0, hτ1⟩, hU'⟩
  refine IsLeast.csInf_eq ⟨Or.inr ⟨hτS.1, hrτ ▸ hzf⟩, ?_⟩
  rintro t (rfl | ⟨ht, hf⟩)
  · exact hτS.1.2
  · by_contra hlt
    rw [hUo.frontier_eq] at hf
    exact hf.2 (hU' t ⟨ht.1, not_le.1 hlt⟩)

/-- The tail of the path is the tail of the observed line. -/
theorem tail_line {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) (hM : (obs e δ x γ).good) :
    x.1.part (arrive e x γ false) 1 = (obs e δ x γ).paths.1.between (x.1.run (arrive e x γ false)) pole := by
  obtain ⟨h1, -, -, -, -⟩ := exit_facts hB hM
  obtain ⟨hp1, -, -, -, -, -, hj, -⟩ := hB
  obtain ⟨-, -, ⟨y, -, hfin⟩, ⟨σ, hσ, hinj, -⟩, -, -, -, -, -, -, hpole, -, harc, -, -, -, honce, -⟩ := hj false
  obtain ⟨θ, hθ, e1⟩ := harc
  have h2 : (line e x γ false).times (x.1.run (arrive e x γ false)) = {θ} := by
    rw [h1, ← e1]; exact honce θ hθ
  refine tail_between h1.symm ?_ hp1.2.1 ?_ h2 hpole
  · by_contra hcon
    push Not at hcon
    have h3 := hinj ⟨le_rfl, hσ.2.le⟩ ⟨hσ.2.le, le_rfl⟩ ((hcon σ ⟨hσ.1.le, hσ.2.le⟩).trans (hcon 1 ⟨zero_le_one, le_rfl⟩).symm)
    exact hσ.2.ne h3
  · rw [h1, hfin]; exact OnePoint.coe_ne_infty _

/-- **The statement for one pair of paths.** -/
theorem first_lift_det {p : PairParameters} {δ : Decor} {e : Exp} {x : DirectedPair} {γ : Ray × Ray} {s : ℝ} (hB : Base e x γ)
    (hD : DecorGood p e δ x γ) (hg : stubGeometry x.1) (hst : singleTip x.1 s) {I : AnnularCut} (h : E1Cut (obs e δ x γ) x s I) :
    ∃ n : ℤ, ∃ a₁ a₂ : ℝ, ∃ β₁ : ℝ → ℂ, Lifted (cutTurn I n) false x.1 a₁ a₂ β₁ ∧
      ∀ u ∈ Ioc (0:ℝ) 1, ∀ y ∈ Icc ((cutTurn I n).force - fullTurn) (cutTurn I n).force, β₁ u ≠ (y : ℂ) * Complex.I := by
  obtain ⟨hM, -, hr⟩ := hD
  obtain ⟨θ, hθ, ht⟩ := hr false
  obtain ⟨-, f2, f3, f4, f5⟩ := exit_facts hB hM
  have htail := tail_line hB hM
  have hc := (N77_2Fin.cuts_of_ordered hB.2.2.1).1
  have hA := hB.2.2.1.1
  have hne : x.1.start ≠ x.1.finish := by
    rw [hB.1.1, hB.1.2.1]; exact OnePoint.coe_ne_infty _
  obtain ⟨hIo, hIs, -, hmk, hsep, hsm⟩ := h
  rw [← hIo] at hθ ht f2 f3 f5 htail
  have hmem := N77_5RayMeas.capTime_mem hg s
  have h12 : (coordinateRay x.1).capTime x.1 s < arrive e x γ false := by
    by_contra hcon
    rw [not_lt] at hcon
    refine f2 (hmk.2.1 ?_)
    show x.1.run _ ∈ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
    refine fun h3 => connectedComponentIn_subset _ _ h3 ?_
    obtain ⟨σ, H⟩ := exists_setup hmk hsep hc hA hg hst hIs
    have h0 := H.mem.1
    refine ⟨arrive e x γ false / (coordinateRay x.1).capTime x.1 s, ⟨div_nonneg f4.1.le h0.le, (div_le_one h0).2 hcon⟩, ?_⟩
    rw [H.stub _ ⟨div_nonneg f4.1.le h0.le, (div_le_one h0).2 hcon⟩, mul_div_cancel₀ _ h0.ne']
  exact core hmk hsep hsm hc hA hg hst hIs hne f3 h12 f4.2 (fun t ht => f5 t ⟨hmem.1.le.trans ht.1, ht.2⟩) f2 htail hθ ht

/-- `E3.first_lift_ae` in its words, with the single tip `hs1` of the level `s`, which `E3.lifts_ae` has as a hypothesis. -/
theorem first_lift_ae_of_single (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (J : Measure DirectedPair) (hJ : ∃ A, J = P.restrict A) (e : Exp) (S : Source p J e) (s : ℝ)
    (hs1 : ∀ᵐ x ∂P, singleTip x.1 s) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω) →
      ∀ I, E1Cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) s I → ∃ n : ℤ, ∃ a₁ a₂ : ℝ, ∃ β₁ : ℝ → ℂ,
        Lifted (cutTurn I n) false (S.X ω).1 a₁ a₂ β₁ ∧
        ∀ u ∈ Ioc (0:ℝ) 1, ∀ y ∈ Icc ((cutTurn I n).force - fullTurn) (cutTurn I n).force,
          β₁ u ≠ (y : ℂ) * Complex.I := by
  have pull : ∀ Q : DirectedPair → Prop, (∀ᵐ x ∂P, Q x) → ∀ᵐ ω ∂S.μ, Q (S.X ω) := by
    intro Q hQ
    refine ae_of_ae_map S.hX ?_
    rw [S.law]
    obtain ⟨A, rfl⟩ := hJ
    exact ae_restrict_of_ae hQ
  have hgeo : ∀ᵐ x ∂P, stubGeometry x.1 :=
    (IGBlueprint.Lib.N77_5Rlv.geometry_ae p hp P hP).mono fun x h => h.2.1
  filter_upwards [pull _ hgeo, pull _ hs1] with ω hg hs hB hD I hI
  exact first_lift_det hB hD hg hs hI

end IGBlueprint.Lib.N78_FlfFin

namespace IGBlueprint.Lib.N78_OlfFin

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_CrossPath

/-- The order of the two whole lines in logarithmic coordinates of the plane passes to the two lifts in the strip of the cut. -/
theorem order_of_lifts {o : OuterObservation} (hM : o.good) {x : DirectedPair}
    (hx : x.1 ∈ properCurves ∧ x.2 ∈ properCurves) (hg : stubGeometry x.1) {s : ℝ}
    (hs : singleTip x.1 s) {I : AnnularCut} (h : E1Cut o x s I) {a b : Passage}
    (hab : orderedLifts a b x) {a₁ a₂ b₁ b₂ : ℝ} {β₁ β₂ : ℝ → ℂ}
    (l1 : Lifted I false x.1 a₁ a₂ β₁) (l2 : Lifted I true x.2 b₁ b₂ β₂) :
    Ordering I β₁ β₂ := by
  have _ := hM
  have _ := hg
  obtain ⟨-, hst, -, hI, hsep, hm⟩ := h
  exact ordering hx hs hst hI hsep hm hab l1 l2

end IGBlueprint.Lib.N78_OlfFin
