import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N5_1
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N5_2Ready
import InteractingSLE.Spec.Zhan.TransienceTrace
import InteractingSLE.Spec.Dimension.TraceBridge

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint InteractingSLE

/-- A one-mark word on either genuine side of the seed is legal for every
strength above the continuation threshold, including the two seed marks. -/
theorem legal_one_of_side {s : Side} {x ρ : ℝ} (hx : x ∈ insert 0 s.ray) (hρ : -2 < ρ) :
    (Word.one s x ρ).legal := by
  cases s
  · have hx' : x ≤ 0 := by
      rcases hx with h | h
      · exact le_of_eq h
      · change 0 < -1*x at h
        linarith
    refine ⟨⟨fun i j _ => ?_,fun i => ?_,fun i => i.elim0,fun i => i.elim0⟩,?_⟩
    · fin_cases i
      fin_cases j
      exact le_rfl
    · fin_cases i
      exact hx'
    · intro s r _
      cases s
      · change (-2 : ℝ) < ∑ i : Fin 1, if |([(x,ρ)].get i).1| ≤ r then ([(x,ρ)].get i).2 else 0
        rw [Fin.sum_univ_one]
        change (-2 : ℝ) < if |x| ≤ r then ρ else 0
        split_ifs <;> linarith
      · change (-2 : ℝ) < ∑ i : Fin 0, if |(([] : List (ℝ × ℝ)).get i).1| ≤ r then (([] : List (ℝ × ℝ)).get i).2 else 0
        simp
  · have hx' : 0 ≤ x := by
      rcases hx with h | h
      · exact le_of_eq h.symm
      · change 0 < 1*x at h
        linarith
    refine ⟨⟨fun i => i.elim0,fun i => i.elim0,fun i j _ => ?_,fun i => ?_⟩,?_⟩
    · fin_cases i
      fin_cases j
      exact le_rfl
    · fin_cases i
      exact hx'
    · intro s r _
      cases s
      · change (-2 : ℝ) < ∑ i : Fin 0, if |(([] : List (ℝ × ℝ)).get i).1| ≤ r then (([] : List (ℝ × ℝ)).get i).2 else 0
        simp
      · change (-2 : ℝ) < ∑ i : Fin 1, if |([(x,ρ)].get i).1| ≤ r then ([(x,ρ)].get i).2 else 0
        rw [Fin.sum_univ_one]
        change (-2 : ℝ) < if |x| ≤ r then ρ else 0
        split_ifs <;> linarith

/-- Above the boundary avoidance weight the one-mark word has admissible
nonempty prefix sums on both sides. -/
theorem admissible_one {k ρ x : ℝ} (s : Side) (hρ : avoid k ≤ ρ) :
    Sec4.HasAdmissiblePartialSums k (Word.one s x ρ).ρL (Word.one s x ρ).ρR
      (Word.one s x ρ).xL (Word.one s x ρ).xR := by
  cases s
  · constructor
    · intro y _ hy
      obtain ⟨i,hi⟩ := hy
      fin_cases i
      change y < x at hi
      rw [Finset.sum_filter]
      change avoid k ≤ ∑ i : Fin 1, if y < ([(x,ρ)].get i).1 then ([(x,ρ)].get i).2 else 0
      rw [Fin.sum_univ_one]
      change avoid k ≤ if y < x then ρ else 0
      rwa [if_pos hi]
    · intro _ _ h
      obtain ⟨i,_⟩ := h
      exact i.elim0
  · constructor
    · intro _ _ h
      obtain ⟨i,_⟩ := h
      exact i.elim0
    · intro y _ hy
      obtain ⟨i,hi⟩ := hy
      fin_cases i
      change x ≤ y at hi
      rw [Finset.sum_filter]
      change avoid k ≤ ∑ i : Fin 1, if ([(x,ρ)].get i).1 ≤ y then ([(x,ρ)].get i).2 else 0
      rw [Fin.sum_univ_one]
      change avoid k ≤ if x ≤ y then ρ else 0
      rwa [if_pos hi]

/-- Every finite real point in the actual path of a generated infinite
stage occurs at one finite capacity time. -/
theorem exists_tip_of_realTrace {a : Stage} (hg : a.generated) (hl : a.life = ⊤)
    {x : ℝ} (hx : x ∈ a.path.realTrace) : ∃ t : ℝ≥0, a.η t = (x : ℂ) := by
  let raw := N1_1.rawOf (N4_3Start.fromTime_continuousOn hg)
  have hp : a.path = Curve.ofRaw raw := N1_1.ofFun_eq_rawOf _
  change realPt x ∈ a.path.trace at hx
  rw [hp,N4_7Dim.trace_ofRaw] at hx
  obtain ⟨v,hv⟩ := hx
  let u := (v : ℝ)
  have hu : u ∈ unitInterval := v.2
  have he : a.fromTime u = realPt x := hv
  by_cases hu1 : u < 1
  · rw [N4_5I.fromTime_lt hl hu1] at he
    exact ⟨_,OnePoint.coe_injective he⟩
  · have hu' : u = 1 := le_antisymm hu.2 (le_of_not_gt hu1)
    rw [hu',N4_5I.fromTime_one hl] at he
    exact False.elim (OnePoint.coe_ne_infty _ he.symm)

/-- A generated infinite stage whose positive capacity tips are in the
open half-plane meets the real line only at its starting point. -/
theorem realTrace_eq_of_interior {a : Stage} (hg : a.generated) (hl : a.life = ⊤)
    (hi : ∀ t : ℝ≥0, 0 < t → a.η t ∈ H) : a.path.realTrace = {0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht⟩ := exists_tip_of_realTrace hg hl hx
    by_cases h0 : 0 < t
    · have h := hi t h0
      rw [ht] at h
      simp [H,QuantumZipper.H] at h
    · have hz : t = 0 := le_antisymm (le_of_not_gt h0) zero_le
      rw [hz,hg.1.1] at ht
      exact Set.mem_singleton_iff.2 (by exact_mod_cast ht.symm)
  · intro hx
    have hx' := Set.mem_singleton_iff.1 hx
    subst x
    change realPt 0 ∈ a.path.trace
    exact ⟨0,⟨le_rfl,zero_le_one⟩,N4_3Start.path_start hg⟩

/-- The event that a curve has no other real boundary visits is Borel. -/
theorem measurableSet_realTrace_singleton :
    MeasurableSet {c : Curve | c.realTrace = {0}} := by
  have he : {c : Curve | c.realTrace = {0}} =
      {c : Curve | realPt 0 ∈ c.trace} ∩ {c : Curve | Disjoint c.realTrace ({0} : Set ℝ)ᶜ} := by
    ext c
    constructor
    · intro h
      change c.realTrace = {0} at h
      refine ⟨?_,?_⟩
      · change 0 ∈ c.realTrace
        rw [h]
        simp
      · change Disjoint c.realTrace ({0} : Set ℝ)ᶜ
        rw [h]
        exact disjoint_compl_right
    · rintro ⟨h0,hd⟩
      change c.realTrace = {0}
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 h0)
      intro x hx
      by_contra h
      exact Set.disjoint_left.1 hd hx h
  rw [he]
  exact (N17_2Ends.isClosed_mem_trace (realPt 0)).measurableSet.inter
    (N5_1.measurableSet_disjoint isOpen_compl_singleton)

/-- Transfer the actual integrated evolution's noncollision trace to the
literal chordal law. No change of curve parametrization is assumed. -/
theorem ae_chordal_only_origin_of_admissible {k : ℝ} {w : Word} (hk : ordinary k)
    (hw : w.ordered) (hadm : Sec4.HasAdmissiblePartialSums k w.ρL w.ρR w.xL w.xR) :
    ∀ᵐ c ∂chordal k w, c.realTrace = {0} := by
  obtain ⟨e,X,⟨-,⟨F,B,hE⟩,hgen⟩,hXm,hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw)
  have hsimple := Zhan.IsIntegratedSLEEvolution.ae_simple_trace hk.1 hk.2 hw hadm hE.2
  have hp : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]
    exact PathMeasurable.aemeasurable_path hk.1 hw
  have hch : chordal k w = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hlaw,AEMeasurable.map_map_of_aemeasurable hp hXm]
  rw [hch,ae_map_iff (hp.comp_aemeasurable hXm) measurableSet_realTrace_singleton]
  filter_upwards [hsimple,hgen,hE.2.2.2.2.2] with ω hsim hG hP
  obtain ⟨hζ,-,η,hη,-,hηH,-⟩ := hsim
  have hl : (X ω).life = ⊤ := hζ
  have hW : Continuous ((X ω).W) := hG.1.1
  have h0 : (X ω).W 0 = 0 := hP.1
  have hη' : IsGeneratingTrace (X ω).W ⊤ (X ω).η := hl ▸ hG.2.1
  have heq : ∀ t : ℝ≥0, (X ω).η t = η t := fun t =>
    (hη'.trace_eq hW.continuousOn h0 (by simp)).symm.trans (hη.trace_eq hW.continuousOn h0 (by simp))
  exact realTrace_eq_of_interior hG.2 hl fun t ht => heq t ▸ hηH t ht

/-- The chordal simplicity and boundary-avoidance clauses of 23.1 for the
actual one-mark law. -/
theorem ae_chordal_one_simple_and_avoid {p : Seed} (hp : p.good) (hq : p.q < 4) (s : Side)
    {x : ℝ} (hx : x ∈ insert 0 s.ray) :
    ∀ᵐ c ∂chordal p.q (.one s x p.ρ), c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0}) := by
  have hw := legal_one_of_side hx hp.2
  have hk : ordinary p.q := ⟨hp.1,hq.le⟩
  have hs := (N4_5I.C3a p.q _ hk (N5_2.ready_of_legal hw) hw).mono fun _ hc => hc.1
  by_cases hρ : avoid p.q ≤ p.ρ
  · filter_upwards [hs,ae_chordal_only_origin_of_admissible hk hw.1 (admissible_one s hρ)] with c hc havo
    exact ⟨hc,fun _ => havo⟩
  · exact hs.mono fun c hc => ⟨hc,fun hh => False.elim (hρ hh)⟩

end IGBlueprint.Lib.N23_1
