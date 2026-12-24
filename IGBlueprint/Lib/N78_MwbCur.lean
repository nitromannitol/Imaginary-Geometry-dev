import IGBlueprint.Lib.N78_MokGlu
import IGBlueprint.Lib.N78_MhdMis
import IGBlueprint.Lib.N78_MvkFin
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N9_3_CapBank
import IGBlueprint.Lib.N79_1RulWalRay
import IGBlueprint.Lib.N19_1RepEnum

/-!
# Node 78.1, `ChordStep`: good pieces from countably many closed sets

`walls I s D`: countably many closed sets, off the outer edge. A simple curve in the closed chamber which starts at the entrance and misses all of them is
`Inner` (`inner_of`), if it meets the outer edge and the exit only at its end. So the set of the good curves contains a Borel set
(`Clean`, `CleanEnd`), and what is known almost surely of a chord can be carried over to its image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mwb

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1RulHld (exists_pt pt_emb)
open IGBlueprint.Lib.N78_Mok (Inner GoodPiece GoodRest full)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {A : Curve} {s : Bool} {D : Chamber} {r : Curve}

/-- The part of the left edge which is forbidden for the first line, without a neighbourhood of its start. -/
def seg (I : AnnularCut) (n : ℕ) : Set Sph :=
  (fun y : ℝ => pt (y * Complex.I)) '' (Icc (I.force - fullTurn) I.force \ Ioo (I.driver - 1 / (n + 1)) (I.driver + 1 / (n + 1)))

/-- The closed sets which a good piece misses. -/
def walls (I : AnnularCut) (s : Bool) (D : Chamber) : Set (Set Sph) :=
  {K | ∃ x : ℚ, D.chart (realPt x) ∉ I.oneEdge ∧ D.chart (realPt x) ≠ D.enter ∧ K = {D.chart (realPt x)}} ∪
  {K | ∃ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ≠ D.enter ∧ pt (deck j (value (I.start e))) ≠ D.leave ∧
    K = {pt (deck j (value (I.start e)))}} ∪
  {K | s = false ∧ ∃ n : ℕ, K = seg I n}

theorem walls_countable : (walls I s D).Countable := by
  refine ((?_ : Set.Countable _).union ?_).union ?_
  · refine (countable_range fun x : ℚ => ({D.chart (realPt x)} : Set Sph)).mono ?_
    rintro K ⟨x, -, -, rfl⟩; exact ⟨x, rfl⟩
  · refine (countable_range fun x : ℤ × Bool => ({pt (deck x.1 (value (I.start x.2)))} : Set Sph)).mono ?_
    rintro K ⟨j, e, -, -, rfl⟩; exact ⟨(j, e), rfl⟩
  · refine (countable_range fun n : ℕ => seg I n).mono ?_
    rintro K ⟨-, n, rfl⟩; exact ⟨n, rfl⟩

theorem walls_closed {K : Set Sph} (hK : K ∈ walls I s D) : IsClosed K := by
  rcases hK with (⟨x, -, -, rfl⟩ | ⟨j, e, -, -, rfl⟩) | ⟨-, n, rfl⟩
  · exact isClosed_singleton
  · exact isClosed_singleton
  · refine ((isCompact_Icc.diff isOpen_Ioo).image ?_).isClosed
    exact OnePoint.continuous_coe.comp (by fun_prop)

theorem walls_off (hI : I.marked) {K : Set Sph} (hK : K ∈ walls I s D) : Disjoint K I.oneEdge := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have key : ∀ z : ℂ, z.re = 0 → pt z ∉ I.oneEdge := by
    rintro z hz ⟨u, hu, h⟩
    have hu : u.re = I.modulus := hu
    rw [pt_emb.injective h, hz] at hu; exact hm.ne hu
  rcases hK with (⟨x, h, -, rfl⟩ | ⟨j, e, -, -, rfl⟩) | ⟨-, n, rfl⟩
  · exact disjoint_singleton_left.2 h
  · refine disjoint_singleton_left.2 (key _ ?_)
    simp [deck, AnnularCut.start, value, pt]
  · rw [Set.disjoint_left]; rintro _ ⟨y, -, rfl⟩; exact key _ (by simp)

/-- What is asked of a curve in one chamber, apart from its end; a Borel set. -/
def Clean (I : AnnularCut) (s : Bool) (D : Chamber) (r : Curve) : Prop :=
  r.Simple ∧ r.start = D.enter ∧ r.trace ⊆ closure D.U ∧ ∀ K ∈ walls I s D, Disjoint r.trace K

section Meas
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

theorem meas_clean : MeasurableSet {r : Curve | Clean I s D r} := by
  have h1 : MeasurableSet {r : Curve | r.start = D.enter} := (N1_1.measurable_run 0) (measurableSet_singleton D.enter)
  have h2 : MeasurableSet {r : Curve | ∀ K ∈ walls I s D, Disjoint r.trace K} := by
    have : {r : Curve | ∀ K ∈ walls I s D, Disjoint r.trace K} = ⋂ K ∈ walls I s D, {r : Curve | Disjoint r.trace K} := by ext; simp
    rw [this]; exact MeasurableSet.biInter walls_countable fun K hK => N19_1Rep.meas_miss (walls_closed hK)
  exact N4_5I.measurableSet_simple.inter (h1.inter ((N79_1Rul.measurable_trace isClosed_closure).inter h2))

theorem meas_finish {K : Set Sph} (hK : IsClosed K) : MeasurableSet {r : Curve | r.finish ∈ K} := (N1_1.measurable_run 1) hK.measurableSet

end Meas

/-- **From `Clean` to `Inner`.** -/
theorem inner_of (hD : D.marked) (h : Clean I s D r) (hE : ∀ t ∈ Ico (0 : ℝ) 1, r.run t ∉ I.oneEdge) (hL : r.finish = D.leave ∨ D.leave ∈ I.oneEdge) :
    Inner I s D r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hent : ∀ t ∈ Ioo (0 : ℝ) 1, r.run t ≠ D.enter := fun t ht h => by
    have := h1 ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (h.trans h2.symm)
    exact ht.1.ne' this
  have hlv : ∀ t ∈ Ioo (0 : ℝ) 1, r.run t ≠ D.leave := fun t ht h => by
    rcases hL with h5 | h5
    · have := h1 ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans h5.symm)
      exact ht.2.ne this
    · exact hE t ⟨ht.1.le, ht.2⟩ (h ▸ h5)
  refine ⟨h1, h2, h3, fun a b ha hab hb => ?_, fun j e => ?_, fun hs => ?_⟩
  · by_contra hno
    push Not at hno
    have hsub : ∀ t ∈ Ioo a b, t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    -- the place in the chart is real
    set x : ℝ → ℝ := fun t => (value (InverseOn D.chart (closure half) (r.run t))).re with hx
    have hxe : ∀ t ∈ Ioo a b, InverseOn D.chart (closure half) (r.run t) = realPt (x t) ∧ D.chart (realPt (x t)) = r.run t := fun t ht => by
      have ht' := hsub t ht
      obtain ⟨q, hq, hq1, hq2, -, hq4⟩ := N78_Mhd.place hD (h3 ⟨t, ⟨ht'.1.le, ht'.2.le⟩, rfl⟩)
      obtain ⟨z, rfl⟩ := exists_pt (fun h => hlv t ht' (hq4 h))
      have hz : z.im = 0 := by
        refine le_antisymm (not_lt.1 fun h => hno t ht ?_) (N79_1RulWal.mem_cl.1 (N79_1RulHld.closure_pt.1 hq))
        rw [← hq1]; exact (N79_1Rul.chart_strip hD).1.1.1.2.2.1.1 ⟨z, h, rfl⟩
      have e1 : pt z = realPt (x t) := by
        show pt z = pt ((x t : ℝ) : ℂ)
        rw [hx]; simp only [hq2]
        exact congrArg pt (Complex.ext (by simp [value, pt]) (by simpa using hz))
      exact ⟨hq2.trans e1, by rw [← e1]; exact hq1⟩
    have hcont : ContinuousOn x (Ioo a b) := by
      have c1 : ContinuousOn (fun t => InverseOn D.chart (closure half) (r.run t)) (Ioo a b) := by
        refine (N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (N79_1Rul.chart_cont hD) (N79_1Rul.chart_inj hD)).comp
          (N60_4Fin.run_cont r).continuousOn fun t ht => ?_
        rw [N79_1RulWtr.chart_onto hD]
        exact h3 ⟨t, ⟨(hsub t ht).1.le, (hsub t ht).2.le⟩, rfl⟩
      exact Complex.continuous_re.comp_continuousOn (N9_3.continuousOn_value.comp c1 fun t ht => by
        show _ ≠ _
        rw [(hxe t ht).1]; exact OnePoint.coe_ne_infty _)
    obtain ⟨t₁, ha1, h1b⟩ := exists_between hab
    obtain ⟨t₂, h12, h2b⟩ := exists_between h1b
    have m1 : t₁ ∈ Ioo a b := ⟨ha1, h1b⟩
    have m2 : t₂ ∈ Ioo a b := ⟨ha1.trans h12, h2b⟩
    have hne : x t₁ ≠ x t₂ := fun h => by
      have h5 := (hxe t₁ m1).2.symm.trans ((congrArg (fun u : ℝ => D.chart (realPt u)) h).trans (hxe t₂ m2).2)
      exact h12.ne (h1 ⟨(hsub _ m1).1.le, (hsub _ m1).2.le⟩ ⟨(hsub _ m2).1.le, (hsub _ m2).2.le⟩ h5)
    obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (inf_lt_sup.2 hne)
    obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc (hcont.mono (by rw [uIcc_of_le h12.le]; exact Icc_subset_Ioo ha1 h2b)) ⟨hy1.le, hy2.le⟩
    rw [uIcc_of_le h12.le] at ht
    have m : t ∈ Ioo a b := ⟨ha1.trans_le ht.1, ht.2.trans_lt h2b⟩
    have m' := hsub t m
    have h6 := (hxe t m).2
    rw [hty] at h6
    refine Set.disjoint_left.1 (h4 {D.chart (realPt y)} (Or.inl (Or.inl ⟨y, ?_, ?_, rfl⟩))) ⟨t, ⟨m'.1.le, m'.2.le⟩, rfl⟩ h6.symm
    · rw [h6]; exact hE t ⟨m'.1.le, m'.2⟩
    · rw [h6]; exact hent t m'
  · rintro ⟨t, ht, h5⟩
    exact Set.disjoint_left.1 (h4 _ (Or.inl (Or.inr ⟨j, e, h5 ▸ hent t ht, h5 ▸ hlv t ht, rfl⟩))) ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ h5
  · rw [Set.disjoint_left]
    rintro _ ⟨h5, h6⟩ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyd : y ≠ I.driver := fun h => h6 (by rw [h]; rfl)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hyd))
    refine Set.disjoint_left.1 (h4 _ (Or.inr ⟨hs, n, rfl⟩)) h5 ⟨y, ⟨hy, fun h => ?_⟩, rfl⟩
    exact absurd hn (not_lt.2 (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩))

theorem piece_of (hD : D.marked) (hd : Disjoint (closure D.U) I.oneEdge) (h : Clean I s D r) (hf : r.finish = D.leave) : GoodPiece I s D r :=
  ⟨inner_of hD h (fun t ht => Set.disjoint_left.1 hd (h.2.2.1 ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)) (Or.inl hf), hf⟩

theorem rest_of (hD : D.marked) (hp : pole ∉ closure D.U) (hL : D.leave ∈ I.oneEdge) (h : Clean I s D r) (hf : r.finish ∈ N79_1Rul.edge' I)
    (h1 : r.firstTime (N79_1Rul.edge' I) = 1) (hb : r.finish ∉ (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) : GoodRest I A s D r := by
  have hsub : I.oneEdge ⊆ N79_1Rul.edge' I := fun x hx => Or.inr hx
  have hE : ∀ t ∈ Ico (0 : ℝ) 1, r.run t ∉ I.oneEdge := fun t ht h5 =>
    absurd (N15_3G1Cut.firstTime_le ⟨ht.1, ht.2.le⟩ (hsub h5)) (not_le.2 (by rw [h1]; exact ht.2))
  refine ⟨inner_of hD h hE (Or.inr hL), ?_, ?_, hb⟩
  · exact hf.resolve_left fun h5 => hp (h5 ▸ h.2.2.1 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  · exact IGBlueprint.Piece.ft_eq_one hE

end IGBlueprint.Lib.N78_Mwb
