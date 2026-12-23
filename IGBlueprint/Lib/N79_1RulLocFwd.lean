import IGBlueprint.Lib.N25_3FinFwdA
import IGBlueprint.Lib.N25_3FinHloc
import IGBlueprint.Lib.N25_3FinAdm

/-!
# `LocStep`: the containment criterion of 25.3 for one field

Copy of `Lib/N25_3FinFwdB` of the other tree (node 25.3), which is not in this one. Only the namespace is new.
`fwd`: a random window is contained (25.3) if the events `wall ⊆ T` do not react to translations supported off `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Loc

open IGBlueprint.Lib LQGMetric N25_1Fin N25_3Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U} {A : Ω → Window}

theorem measurableSet_open_subset {G : Set ℂ} (hG : IsOpen G) :
    MeasurableSet {V : Window | G ⊆ points V} := by
  have h1 : MeasurableSet {V : Window | (G \ points V).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨G, hG, rfl⟩
  have e : {V : Window | G ⊆ points V} = {V : Window | (G \ points V).Nonempty}ᶜ := by
    ext V
    exact (not_nonempty_iff_eq_empty.trans sdiff_eq_empty).symm
  rw [e]; exact h1.compl

theorem measurableSet_wall_subset (U : Window) {T : Set ℂ} (hT : IsClosed T) :
    MeasurableSet {V : Window | points U \ points V ⊆ T} := by
  have e : {V : Window | points U \ points V ⊆ T} = {V : Window | points U ∩ Tᶜ ⊆ points V} := by
    ext V
    constructor
    · intro h z hz
      by_contra hzV
      exact hz.2 (h ⟨hz.1, hzV⟩)
    · intro h z hz
      by_contra hzT
      exact hz.2 (h ⟨hz.1, hzT⟩)
  rw [e]; exact measurableSet_open_subset (U.isOpen.inter hT.isOpen_compl)

/-- **Exhaustion of the containment event by closed sets.** -/
theorem exists_closed_wall (U : Window) (hA : Measurable A) (O : Window) {T₀ : Set ℂ}
    (hT₀ : IsCompact T₀) (h0O : T₀ ⊆ points O) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ T : Set ℂ, IsClosed T ∧ T₀ ⊆ T ∧ points U ∩ T ⊆ points O ∧
      P {x | points U \ points (A x) ⊆ points O ∧ ¬ points U \ points (A x) ⊆ T} ≤ ε := by
  let V : ℕ → Set ℂ := fun m => interior (exhaustK U m)
  let L : ℕ → Set ℂ := fun n => exhaustK O n
  have hL : ∀ n, IsClosed (L n) := fun n => (exhaustK O n).isCompact.isClosed
  let G : ℕ → ℕ → Set Ω := fun m n =>
    {x | points U \ points (A x) ⊆ points O ∧ ¬ V m \ L n ⊆ points (A x)}
  have hGm : ∀ m n, MeasurableSet (G m n) := fun m n =>
    (hA (N30_2ContainmentEvent.measurableSet_wall_subset_open U O.isOpen)).inter
      (hA (measurableSet_open_subset (isOpen_interior.sdiff (hL n)))).compl
  have hGa : ∀ m, Antitone (G m) := fun m n n' hn x hx =>
    ⟨hx.1, fun h' => hx.2 fun z hz => h' ⟨hz.1, fun h'' => hz.2 (exhaustK_mono O hn h'')⟩⟩
  have hG0 : ∀ m, ⋂ n, G m n = ∅ := fun m => by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h1 := mem_iInter.1 hx
    have hc : IsCompact ((exhaustK U m : Set ℂ) \ points (A x)) :=
      (exhaustK U m).isCompact.diff (A x).isOpen
    obtain ⟨n, hn⟩ := exists_exhaustK_superset O hc fun z hz =>
      (h1 0).1 ⟨exhaustK_subset U m hz.1, hz.2⟩
    refine (h1 n).2 fun z hz => ?_
    by_contra hzA
    exact hz.2 (hn ⟨interior_subset hz.1, hzA⟩)
  have hlim : ∀ m, Tendsto (fun n => P (G m n)) atTop (𝓝 0) := fun m => by
    have h1 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hGm m n).nullMeasurableSet)
      (hGa m) ⟨0, measure_ne_top _ _⟩
    rwa [hG0 m, measure_empty] at h1
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  have hn : ∀ m, ∃ n, P (G m n) ≤ δ m := fun m =>
    ((hlim m).eventually (Iic_mem_nhds (hδ m))).exists
  choose n hn using hn
  refine ⟨(⋃ m, V m \ L (n m))ᶜ ∪ T₀, ?_, subset_union_right, ?_, ?_⟩
  · exact (isOpen_iUnion fun m => isOpen_interior.sdiff (hL _)).isClosed_compl.union hT₀.isClosed
  · rintro z ⟨hzU, hz | hz⟩
    · obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hzU)
      obtain ⟨m, hm⟩ := exists_exhaustK_superset U (isCompact_closedBall z r) hrU
      have hzV : z ∈ V m := interior_mono hm (mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds z hr))
      by_contra hzO
      exact hz (mem_iUnion.2 ⟨m, hzV, fun h' => hzO (exhaustK_subset O _ h')⟩)
    · exact h0O hz
  · have hsub : {x | points U \ points (A x) ⊆ points O ∧
        ¬ points U \ points (A x) ⊆ (⋃ m, V m \ L (n m))ᶜ ∪ T₀} ⊆ ⋃ m, G m (n m) := by
      rintro x ⟨h1, h2⟩
      obtain ⟨z, hz, hzT⟩ := not_subset.1 h2
      have h3 : z ∈ ⋃ m, V m \ L (n m) := by
        by_contra h'; exact hzT (Or.inl h')
      obtain ⟨m, hm⟩ := mem_iUnion.1 h3
      exact mem_iUnion.2 ⟨m, h1, fun h' => hz.2 (h' hm)⟩
    exact (measure_mono hsub).trans ((measure_iUnion_le _).trans
      ((ENNReal.tsum_le_tsum hn).trans hδε.le))

/-- Locality passes to limits of events. -/
theorem local_of_approx {Ω : Type} {O H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hO : O ≤ H) (hH : H ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet E) (h1 : ∀ ε : ℝ, 0 < ε → ∃ E' ⊆ E, MeasurableSet E' ∧
      P.real (E \ E') ≤ ε ∧ AEStronglyMeasurable[O] (cp H P E') P) :
    AEStronglyMeasurable[O] (cp H P E) P := by
  refine (loc_iff hO hH hE).2 fun B hB => ?_
  have hBm := hH _ hB
  have hi : Integrable (cp O P B) P := cp_int B
  have key : ∀ ε : ℝ, 0 < ε → |P.real (E ∩ B) - ∫ x in E, cp O P B x ∂P| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨E', hE'E, hE', hPE, hloc⟩ := h1 ε hε
    have h2 := (loc_iff hO hH hE').1 hloc B hB
    have h3 : P.real (E ∩ B) = P.real (E' ∩ B) + P.real ((E \ E') ∩ B) := by
      rw [← measureReal_union (disjoint_sdiff_right.mono inter_subset_left inter_subset_left)
        ((hE.diff hE').inter hBm), ← union_inter_distrib_right, union_sdiff_cancel hE'E]
    have h4 : ∫ x in E, cp O P B x ∂P =
        (∫ x in E', cp O P B x ∂P) + ∫ x in E \ E', cp O P B x ∂P := by
      rw [← setIntegral_union disjoint_sdiff_right (hE.diff hE') hi.integrableOn hi.integrableOn,
        union_sdiff_cancel hE'E]
    have h5 : |∫ x in E \ E', cp O P B x ∂P| ≤ ε := by
      have h6 := norm_setIntegral_le_of_norm_le_const_ae' (μ := P) (s := E \ E') (C := 1)
        (f := cp O P B) (measure_lt_top _ _) ((cp_bd (m := O) B).mono fun x hx _ => hx)
      rw [one_mul] at h6
      exact h6.trans hPE
    have h7 : P.real ((E \ E') ∩ B) ≤ ε := (measureReal_mono inter_subset_left).trans hPE
    have h8 : 0 ≤ P.real ((E \ E') ∩ B) := measureReal_nonneg
    rw [h3, h4, h2]
    have h9 := abs_le.1 h5
    rw [abs_le]; constructor <;> linarith [h9.1, h9.2]
  have h2 : |P.real (E ∩ B) - ∫ x in E, cp O P B x ∂P| ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε => by
      have := key (ε / 2) (by positivity); linarith
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)

/-- **Local fields satisfy containment.** -/
theorem fwd (hb : b.valid) (C : Core b P h) (hA : Measurable A)
    (hall : ∀ᵐ x ∂P, b.allowed (A x))
    (hfar : ∀ (T : Set ℂ) (hT : IsClosed T) (B : Set Window), MeasurableSet B →
      (∀ V ∈ B, b.wall V ⊆ T) → FarG b P h T hT ((A ⁻¹' B).indicator fun _ => (1 : ℝ))) :
    Cont b P h A := by
  intro O hO B hB
  have hE := measurableSet_ev (b := b) hA O hB
  have hH : observed h ≤ mΩ := C.meas.comap_le
  -- the compact set inside
  by_cases hO0 : b.U = ⊤ ∧ ¬ (points O).Nonempty
  · -- the event is null
    have h0 : P (Ev b A O B) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hall)
      intro x hx hax
      refine not_adm_top ?_
      have : A x = ⊤ := by
        refine top_le_iff.1 fun z _ => ?_
        by_contra hz
        exact hO0.2 ⟨z, hx.1 ⟨by rw [hO0.1]; trivial, hz⟩⟩
      rw [← this]; exact hax.2 hO0.1
    have h1 : (Ev b A O B).indicator (fun _ => (1 : ℝ)) =ᵐ[P] fun _ => 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
      exact indicator_of_notMem hx _
    have h2 : cp (observed h) P (Ev b A O B) =ᵐ[P] fun _ => 0 :=
      (condExp_congr_ae h1).trans (by
        have : P[fun _ => (0 : ℝ) | observed h] = 0 := condExp_zero
        rw [this]; rfl)
    exact AEStronglyMeasurable.congr (m := sees b h O) aestronglyMeasurable_const h2.symm
  obtain ⟨T₀, hT₀, h0O, hadm, hint⟩ : ∃ (T₀ : Set ℂ) (hT₀ : IsCompact T₀), T₀ ⊆ points O ∧
      ZBAdmissible (off b.U T₀ hT₀.isClosed) ∧ (b.U = ⊤ → (interior T₀).Nonempty) := by
    by_cases hU : b.U = ⊤
    · obtain ⟨z, hz⟩ : (points O).Nonempty := by
        by_contra h'; exact hO0 ⟨hU, h'⟩
      obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (O.isOpen.mem_nhds hz)
      have hi : (interior (closedBall z r)).Nonempty :=
        ⟨z, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds z hr)⟩
      refine ⟨closedBall z r, isCompact_closedBall z r, hrO, ?_, fun _ => hi⟩
      rw [hU]
      exact adm_off isClosed_closedBall hi
    · refine ⟨∅, isCompact_empty, empty_subset _, ?_, fun h' => absurd h' hU⟩
      rcases hb with ⟨hG, -⟩ | ⟨hU', -⟩
      · exact InteractingSLE.GFF.zbAdmissible_mono (off_le _ _) hG.2
      · exact absurd hU' hU
  refine local_of_approx (C.le O hO) hH hE fun ε hε => ?_
  obtain ⟨T, hT, h0T, hTO, hPT⟩ := exists_closed_wall (P := P) b.U hA O hT₀ h0O
    (ε := ENNReal.ofReal ε) (by simpa using hε)
  set B' : Set Window := {V | points b.U \ points V ⊆ T} ∩
    ({V | points b.U \ points V ⊆ points O} ∩ B) with hB'
  have hB'm : MeasurableSet B' := (measurableSet_wall_subset b.U hT).inter
    ((N30_2ContainmentEvent.measurableSet_wall_subset_open b.U O.isOpen).inter hB)
  refine ⟨A ⁻¹' B', fun x hx => hx.2, hA hB'm, ?_, ?_⟩
  · have hsub : Ev b A O B \ A ⁻¹' B' ⊆
        {x | points b.U \ points (A x) ⊆ points O ∧ ¬ points b.U \ points (A x) ⊆ T} :=
      fun x hx => ⟨hx.1.1, fun h' => hx.2 ⟨h', hx.1⟩⟩
    refine ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono hsub).trans hPT)
  · refine core_local C (hT := hT) ?_ hO (fun φ hφ =>
      core_loc_closed C hT hT₀ h0T hadm hint hO hTO h0O hφ) (measurable_const.indicator (hA hB'm))
      (fun x => by by_cases hx : x ∈ A ⁻¹' B' <;> simp [hx]) (hfar T hT B' hB'm fun V hV => hV.1)
    exact InteractingSLE.GFF.zbAdmissible_mono (D := off b.U T₀ hT₀.isClosed)
      (fun x (hx : x ∈ (b.U : Set ℂ) \ T) => ⟨hx.1, fun h' => hx.2 (h0T h')⟩) hadm

end IGBlueprint.Lib.N79_1Rul.Loc
