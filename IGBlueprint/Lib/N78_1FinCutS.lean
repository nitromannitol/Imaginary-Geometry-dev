import IGBlueprint.Lib.N78_1FinCutA
import IGBlueprint.Lib.N78_SexFinLand
import IGBlueprint.Lib.N78_SexDbl
import IGBlueprint.Lib.N78_SexMrk
import IGBlueprint.Lib.N78_SexSidEnd
import IGBlueprint.Lib.N78_OlfFinTop

/-! Node 78.1, `cuts`: the lift of the second path over the common words. `exit_second`, `tail_second`, `second_exists` are copies from `N78_SexFin`.
New: the only fact which is not proved is `OnceAt`, for one level at a time, and the single tip is a hypothesis for that level, so node 77.1 is not used. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_SexFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_CrossPath (startPt Lifted Ordering)

variable {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray}

theorem closed_trace (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

/-- **The second path leaves the region where it joins the observed line.** -/
theorem exit_second (hB : Base e x γ) (hM : (obs e δ x γ).good) :
    let τ := arrive e x γ true
    0 < τ ∧ τ < 1 ∧ x.2.run τ = (aux e x γ true).finish ∧ x.2.run τ ∉ (obs e δ x γ).region ∧ x.2.run τ ≠ pole ∧
      x.2.run '' Ico 0 τ ⊆ (obs e δ x γ).region ∧ x.2.firstTime (frontier (obs e δ x γ).region) = τ := by
  intro τ
  obtain ⟨-, hp2, -, -, -, -, hj, -⟩ := hB
  obtain ⟨-, -, ⟨y, -, hfin⟩, -, -, -, -, htr, -, -, -, hU, -⟩ := hj true
  set z := (aux e x γ true).finish with hz
  have hpr : pr x true = x.2 := rfl
  rw [hpr] at hU htr
  have hU' : x.2.run '' Ico 0 τ ⊆ (obs e δ x γ).region := hU
  obtain ⟨hτI, hrτ⟩ : τ ∈ unitInterval ∧ x.2.run τ = z := by
    have hS : IsClosed {t : ℝ | t ∈ unitInterval ∧ x.2.run t ∈ ({z} : Set Sph)} :=
      isClosed_Icc.inter (isClosed_singleton.preimage (N17_2Window.continuous_run x.2))
    have hSne : {t : ℝ | t ∈ unitInterval ∧ x.2.run t ∈ ({z} : Set Sph)}.Nonempty := by
      obtain ⟨t, ht, h⟩ := htr
      exact ⟨t, ht, h⟩
    have hbdd : BddBelow {t : ℝ | t ∈ unitInterval ∧ x.2.run t ∈ ({z} : Set Sph)} := ⟨0, fun t ht => ht.1.1⟩
    have h := hS.csInf_mem hSne hbdd
    have : τ = sInf {t : ℝ | t ∈ unitInterval ∧ x.2.run t ∈ ({z} : Set Sph)} :=
      (csInf_insert hbdd hSne).trans (inf_eq_right.2 h.1.2)
    rwa [this]
  have hline : (obs e δ x γ).paths.2 = (aux e x γ true).join (x.2.part τ 1) := rfl
  have hpaths : z ∈ (obs e δ x γ).paths.2.trace := by
    rw [hline, N42_1JoinGeometry.trace_join]
    · exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · rw [N1_1J.part_start, hrτ]
  have hzU : z ∉ (obs e δ x γ).region := fun h => connectedComponentIn_subset _ _ h (Or.inr hpaths)
  have h0U : pt 0 ∈ (obs e δ x γ).region := by
    have := N78_CutMap.chart_mem hM (u := 0) (Metric.mem_ball_self one_pos)
    rwa [hM.2.2.1] at this
  have hUo : IsOpen (obs e δ x γ).region := by
    have : LocallyConnectedSpace Sph := inferInstance
    exact ((closed_trace _).union (closed_trace _)).isOpen_compl.connectedComponentIn
  have hzp : z ≠ pole := by rw [hfin]; exact OnePoint.coe_ne_infty _
  have hτ0 : 0 < τ := lt_of_le_of_ne hτI.1 fun h => hzU (by rw [← hrτ, ← h, show x.2.run 0 = pt 0 from hp2.1]; exact h0U)
  have hτ1 : τ < 1 := lt_of_le_of_ne hτI.2 fun h => hzp (by rw [← hrτ, h]; exact hp2.2.1)
  have hzf : z ∈ frontier (obs e δ x γ).region := by
    rw [hUo.frontier_eq]
    refine ⟨?_, hzU⟩
    rw [← hrτ]
    have hm : τ ∈ closure (Ico 0 τ) := by rw [closure_Ico hτ0.ne]; exact ⟨hτ0.le, le_rfl⟩
    exact closure_mono hU' (image_closure_subset_closure_image (N17_2Window.continuous_run x.2) ⟨τ, hm, rfl⟩)
  refine ⟨hτ0, hτ1, hrτ, hrτ ▸ hzU, hrτ ▸ hzp, hU', ?_⟩
  refine N47_4Fin.firstTime_eq hτI (hrτ ▸ hzf) fun t ht hf => ?_
  rw [hUo.frontier_eq] at hf
  exact hf.2 (hU' ⟨t, ht, rfl⟩)

/-- **The tail.** -/
theorem tail_second (hB : Base e x γ) (hM : (obs e δ x γ).good) :
    x.2.part (arrive e x γ true) 1 = (obs e δ x γ).paths.2.between (x.2.run (arrive e x γ true)) pole := by
  obtain ⟨-, -, hrτ, -, hzp, -⟩ := exit_second hB hM
  obtain ⟨-, hp2, -, -, -, -, hj, -⟩ := hB
  obtain ⟨-, -, -, ⟨ρ, hρ, hinj, hdis⟩, -, -, -, -, -, -, htp, -, hfa, -, -, -, honce, -⟩ := hj true
  have hline : line e x γ true = (aux e x γ true).join (x.2.part (arrive e x γ true) 1) := rfl
  obtain ⟨θ, hθ, hθz⟩ := hfa
  have ht := honce θ hθ
  rw [hθz, ← hrτ, hline] at ht
  rw [hline] at htp
  refine N78_FlfFin.tail_between hrτ.symm ⟨1, ⟨zero_le_one, le_rfl⟩, fun h => ?_⟩ hp2.2.1 hzp ht htp
  exact disjoint_left.1 hdis ⟨0, ⟨le_rfl, hρ.1⟩, rfl⟩ ⟨1, ⟨hρ.2.le, le_rfl⟩, h⟩
/-- **Open.** The second path visits the point where the banks of the stub meet exactly once. -/
def OnceAt (P : Measure DirectedPair) (s : ℝ) : Prop :=
  ∀ᵐ x ∂P, ∀ I : AnnularCut, CutOf I x.1 s → ∃ t : ℝ, x.2.times (startPt I true) = {t}

/-- `OpenPointStep` gives it at each level. -/
theorem onceAt_of_open (hZ : OpenPointStep) (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (s : ℝ) : OnceAt P s := by
  obtain ⟨Z, hZm, hZd⟩ := hZ p P hp hP s
  filter_upwards [N78_SexDbl.doublePointStep p P hp hP Z hZm (hZd.mono fun x h => h.1), hZd] with x h1 h2 I hI
  rw [h2.2 I hI]; exact h1

theorem orderStep : OrderStep := fun _ _ _ _ _ hC hP _ _ _ _ _ _ l1 l2 =>
  N78_OlfFin.ordering ⟨hP.first, hP.second⟩ hP.tip hC.stub hC.marked hC.sep hC.marks hP.lifts l1 l2

/-- The deterministic part. -/
theorem second_exists (hS : SideStep) (hM : MarkStep) (hO : OrderStep) {p : PairParameters} {s : ℝ} (hP : PairOf (liftA x) (liftB x) x s)
    (htip : (orderedPrefix x.1 s).finish ∉ x.2.trace)
    (hone : ∀ I : AnnularCut, CutOf I x.1 s → ∃ t : ℝ, x.2.times (startPt I true) = {t})
    (hB : Base e x γ) (hD : DecorGood p e δ x γ) {I : AnnularCut} (hI : E1Cut (obs e δ x γ) x s I) {a₁ a₂ : ℝ} {β₁ : ℝ → ℂ}
    (l1 : Lifted I false x.1 a₁ a₂ β₁) : ∃ b₁ b₂ : ℝ, ∃ β₂ : ℝ → ℂ, Lifted I true x.2 b₁ b₂ β₂ := by
  obtain ⟨hgood, hmat, harr⟩ := hD
  obtain ⟨hIo, hIs, hIt, hmk, hsep, hst⟩ := hI
  have hC : CutOf I x.1 s := ⟨hIs, hIt, hmk, hsep, hst⟩
  obtain ⟨h0, h1, hrun, hout, hzp, hin, hfr⟩ := exit_second hB hgood
  have htail := tail_second hB hgood
  have hsub : (x.2.part (arrive e x γ true) 1).trace ⊆ (obs e δ x γ).paths.2.trace := by
    rw [show (obs e δ x γ).paths.2 = (aux e x γ true).join (x.2.part (arrive e x γ true) 1) from rfl, N42_1JoinGeometry.trace_join]
    · exact subset_union_right
    · rw [N1_1J.part_start]; exact hrun.symm
  obtain ⟨θ, hθ, harr⟩ := harr true
  obtain ⟨t₁, ht₁⟩ := hone I hC
  rw [← hIo] at hmat hθ harr hout hin hfr htail hsub
  set τ := arrive e x γ true with hτ
  have hmem : t₁ ∈ x.2.times (startPt I true) := by rw [ht₁]; rfl
  -- the point where the banks meet is in the outer region
  have hOin : startPt I true ∈ I.outer.region := by
    refine hmk.2.1 fun h => connectedComponentIn_subset _ _ h ?_
    obtain ⟨m₁, -, ⟨-, -, -, h2⟩, -, -⟩ := hst
    obtain ⟨h3, h4⟩ := h2 I.force ⟨by linarith [hsep.1], le_rfl⟩
    exact ⟨_, h3, h4.symm⟩
  have hlt : t₁ < τ := by
    by_contra hle
    refine connectedComponentIn_subset _ _ hOin (Or.inr ?_)
    refine hsub ?_
    rw [← hmem.2, N47_3Fin.trace_part x.2 h0.le h1.le le_rfl]
    exact ⟨t₁, ⟨not_lt.1 hle, hmem.1.2⟩, rfl⟩
  have hE : Exits I x t₁ τ := by
    refine ⟨ht₁, hlt, h1.le, fun u hu => hin ⟨_, ⟨add_nonneg hmem.1.1 (mul_nonneg (sub_pos.2 hlt).le hu.1), ?_⟩, rfl⟩⟩
    have := mul_lt_mul_of_pos_left hu.2 (sub_pos.2 hlt)
    linarith
  obtain ⟨β₂, l2⟩ := exists_lifted hS hM hO hC hP hE h1 hout (hIs ▸ htip) hfr.symm htail hθ harr hmat.1 l1
  exact ⟨t₁, τ, β₂, l2⟩
/-- `E3.second_exists_ae` in its words, with the single tip and `OnceAt` at the level `s`. -/
theorem second_exists_at (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (J : Measure DirectedPair) (hJ : ∃ A, J = P.restrict A) (e : Exp) (S : Source p J e) (s : ℝ)
    (hs1 : ∀ᵐ x ∂P, singleTip x.1 s) (hone : OnceAt P s) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω) →
      ∀ I, E1Cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) s I → ∀ n : ℤ, ∀ a₁ a₂ : ℝ, ∀ β₁ : ℝ → ℂ,
        Lifted (cutTurn I n) false (S.X ω).1 a₁ a₂ β₁ → ∃ b₁ b₂ : ℝ, ∃ β₂ : ℝ → ℂ,
          Lifted (cutTurn I n) true (S.X ω).2 b₁ b₂ β₂ := by
  have hX : ∀ᵐ x ∂P, PairOf (liftA x) (liftB x) x s ∧ (orderedPrefix x.1 s).finish ∉ x.2.trace ∧
      ∀ I : AnnularCut, CutOf I x.1 s → ∃ t : ℝ, x.2.times (startPt I true) = {t} := by
    filter_upwards [hP.2.1, geometry_ae p P hp hP u hu, hs1, N77_1Fin.lifts_ordered p P hP, tip_off p P hp hP u hu s hs1, hone]
      with x h1 h2 h3 h4 h5 h6 using ⟨⟨h1.1, h1.2, h2.2.1, h3, h4⟩, h5, h6⟩
  have hX' : ∀ᵐ x ∂S.μ.map S.X, PairOf (liftA x) (liftB x) x s ∧ (orderedPrefix x.1 s).finish ∉ x.2.trace ∧
      ∀ I : AnnularCut, CutOf I x.1 s → ∃ t : ℝ, x.2.times (startPt I true) = {t} := by
    rw [S.law]
    obtain ⟨A, rfl⟩ := hJ
    exact ae_restrict_of_ae hX
  have hpull := ae_of_ae_map S.hX hX'
  filter_upwards [hpull] with ω h hB hDg I hI n a₁ a₂ β₁ l1
  exact second_exists N78_SexSid.sideStep N78_SexMrk.markStep orderStep h.1 h.2.1 h.2.2 hB hDg (shift_marked hI n) l1

end IGBlueprint.Lib.N78_SexFin
