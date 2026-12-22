import IGBlueprint.Lib.N25_6LandingMeas
import IGBlueprint.Lib.N25_6TerminalRead
import IGBlueprint.Lib.N25_5BankChartCode
import Mathlib.Topology.MetricSpace.Closeds

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N25_5BankChartCode
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- A continuous unit-time tail with only pointwise measurable reads
has a Borel injectivity event on the entire half-open live interval.
The compact continuous-map codes retain the full function almost
surely on each deterministic compact subinterval. -/
theorem exists_fresh_injective_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω→ℝ→ℂ} (hf : ∀ t,Measurable (fun ω=>f ω t))
    (hc : ∀ᵐ ω∂P,ContinuousOn (f ω) (Ico 0 1)) :
    ∃ A : Set Ω,MeasurableSet A ∧
      ∀ᵐ ω∂P,ω∈A↔InjOn (f ω) (Ico 0 1) := by
  let g (ω:Ω) (u:ℂ):=f ω u.re
  have hg : Measurable g := measurable_pi_iff.2 (fun z=>hf z.re)
  have hrec : Recorded P (inferInstance : MeasurableSpace Ω) g :=
    ⟨hg.aemeasurable,fun B hB=>⟨_,hg hB,ae_of_all _ fun _=>Iff.rfl⟩⟩
  let K (n:ℕ):=Complex.ofReal '' Icc (0:ℝ) (terminalFraction n)
  have hK (n:ℕ):IsCompact (K n):=isCompact_Icc.image Complex.continuous_ofReal
  have hKsub (n:ℕ): MapsTo Complex.re (K n) (Ico 0 1) := by
    rintro _ ⟨t,ht,rfl⟩
    change t∈Ico 0 1
    exact ⟨ht.1,ht.2.trans_lt (terminalFraction_mem n).2⟩
  choose C hC hCe using fun n=>exists_recorded_compact_code hrec (hK n)
    (hc.mono fun ω hω=>hω.comp Complex.continuous_re.continuousOn (hKsub n))
  let A := ⋂ n, {ω | Function.Injective (C n ω)}
  have hA : MeasurableSet A := by
    refine MeasurableSet.iInter fun n=>?_
    letI : CompactSpace (K n) := isCompact_iff_compactSpace.1 (hK n)
    exact (hC n) N4_6CompactInverse.measurableSet_injective
  refine ⟨A,hA,?_⟩
  filter_upwards [ae_all_iff.2 hCe] with ω hω
  constructor
  · intro h
    intro u hu v hv huv
    have htu : Tendsto terminalFraction atTop (𝓝 1) :=
      terminalFraction_tendsto.mono_right nhdsWithin_le_nhds
    obtain ⟨n,hn⟩ := ((htu.eventually (Ioi_mem_nhds (max_lt hu.2 hv.2)))).exists
    have hn' : max u v<terminalFraction n := hn
    let u' : K n:=⟨u,⟨u,⟨hu.1,(le_max_left _ _).trans hn'.le⟩,rfl⟩⟩
    let v' : K n:=⟨v,⟨v,⟨hv.1,(le_max_right _ _).trans hn'.le⟩,rfl⟩⟩
    have hi : Function.Injective (C n ω):=mem_iInter.1 h n
    have he : u'=v' := hi (show C n ω u'=C n ω v' by
      rw [hω n u',hω n v']
      simpa [g,u',v'] using huv)
    exact Complex.ofReal_injective (congrArg Subtype.val he)
  · intro h
    refine mem_iInter.2 fun n=>?_
    intro u v he
    obtain ⟨a,ha,hau⟩:=u.2
    obtain ⟨b,hb,hbv⟩:=v.2
    have h' := h (hKsub n u.2) (hKsub n v.2) (by simpa [g,hω n u,hω n v] using he)
    apply Subtype.ext
    rw [←hau,←hbv]
    exact congrArg Complex.ofReal (by simpa [←hau,←hbv] using h')

/-- Uniform positive separation of each compact interior tail interval
from the old compact front is a countable Borel condition. -/
theorem exists_fresh_avoid_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω→ℝ→ℂ} {K : Ω→NonemptyCompacts ℂ}
    (hf : ∀ t,Measurable (fun ω=>f ω t)) (hKm : Measurable K)
    (hc : ∀ᵐ ω∂P,ContinuousOn (f ω) (Ico 0 1)) :
    ∃ A : Set Ω,MeasurableSet A∧
      ∀ᵐ ω∂P,ω∈A↔∀ t∈Ioo (0:ℝ) 1,f ω t∉(K ω:Set ℂ) := by
  let S (n:ℕ):=Icc (1/(n+2:ℝ)) (terminalFraction n)
  have hSn (n:ℕ):(S n).Nonempty := by
    have hn : (2:ℝ)≤(n:ℝ)+2:=by linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
    refine nonempty_Icc.2 ?_
    dsimp [S,terminalFraction]
    have hh : 1/((n:ℝ)+2)≤1/2 := one_div_le_one_div_of_le (by norm_num) hn
    linarith
  letI : ∀ n:ℕ,Nonempty (S n) := fun n=>(hSn n).to_subtype
  let q (n j:ℕ):S n:=TopologicalSpace.denseSeq (S n) j
  let A := {ω | ∀ n:ℕ,∃ l:ℕ,∀ j:ℕ,1/(l+1:ℝ)≤ infDist (f ω (q n j)) (K ω:Set ℂ)}
  have hA : MeasurableSet A := by
    dsimp [A];simp only [setOf_forall,setOf_exists]
    exact MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun l=>MeasurableSet.iInter fun j=>
      measurableSet_le measurable_const
        (Measurable.comp (g := fun p : ℂ×NonemptyCompacts ℂ => infDist p.1 (p.2:Set ℂ))
          (f := fun ω => (f ω (q n j), K ω))
          NonemptyCompacts.lipschitz_infDist.continuous.measurable ((hf _).prodMk hKm))
  refine ⟨A,hA,?_⟩
  filter_upwards [hc] with ω hω
  have hS (n:ℕ):S n⊆Ioo (0:ℝ) 1 := fun u hu=>
    ⟨(by positivity : 0<1/(n+2:ℝ)).trans_le hu.1,hu.2.trans_lt (terminalFraction_mem n).2⟩
  have hDist (n:ℕ):ContinuousOn (fun u=>infDist (f ω u) (K ω:Set ℂ)) (S n) :=
    (continuous_infDist_pt (K ω:Set ℂ)).comp_continuousOn (hω.mono ((hS n).trans Ioo_subset_Ico_self))
  constructor
  · intro h t ht
    have hsmall : Tendsto (fun n:ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hlarge := terminalFraction_tendsto.mono_right nhdsWithin_le_nhds
    obtain ⟨n,hn₁,hn₂⟩:=((hsmall.eventually_lt_const ht.1).and (hlarge.eventually (Ioi_mem_nhds ht.2))).exists
    let u : S n:=⟨t,hn₁.le,hn₂.le⟩
    obtain ⟨l,hl⟩:=h n
    have hclosed : IsClosed {u:S n|1/(l+1:ℝ)≤ infDist (f ω u) (K ω:Set ℂ)} :=
      isClosed_le continuous_const (continuousOn_iff_continuous_restrict.1 (hDist n))
    have hh:=closure_minimal (show range (q n)⊆{u:S n|1/(l+1:ℝ)≤ infDist (f ω u) (K ω:Set ℂ)} from
      by rintro _ ⟨j,rfl⟩;exact hl j) hclosed
    have hmem : u ∈ closure (range (q n)) := by
      rw [show range (q n) = range (TopologicalSpace.denseSeq (S n)) from rfl]
      exact TopologicalSpace.denseRange_denseSeq (S n) u
    have h1 := hh hmem
    rw [Set.mem_setOf_eq] at h1
    have hl0 : (0:ℝ) < 1/(l+1:ℝ) := by positivity
    have hpos := lt_of_lt_of_le hl0 h1
    rw [show (u:ℝ) = t from rfl] at hpos
    exact fun hm=>(infDist_pos_iff_notMem_closure (K ω).nonempty).2 hpos (subset_closure hm)
  · intro h n
    obtain ⟨t,ht,hmin⟩:=isCompact_Icc.exists_isMinOn (hSn n) (hDist n)
    have hpos : 0 < Metric.infDist (f ω t) (K ω:Set ℂ) :=
      (infDist_pos_iff_notMem_closure (K ω).nonempty).1 (by rw [(K ω).isCompact.isClosed.closure_eq];exact h t (hS n ht))
    obtain ⟨l,hl⟩:=exists_nat_one_div_lt hpos
    exact ⟨l,fun j=>hl.le.trans (hmin (q n j).2)⟩

end IGBlueprint.Lib.N25_6
