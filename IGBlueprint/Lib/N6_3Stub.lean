import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N1_1Pass

/-!
# Node 6.3: the tower of stubs

The stub of a curve up to its first exit from the spherical ball of radius `r` about its start
(`Curve.stub`) is a measurable function of the curve (`measurable_stub`), and a smaller stub is
the stub of a larger one (`stub_stub`). These are the structural facts used when germ events are
represented on shrinking stub pairs (IG.tex 2366-2369).
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable
  IGBlueprint.Lib.N2_9 IGBlueprint.Lib.N61_1 IGBlueprint.Lib.PathMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-- The exit set of the ball of radius `r` about `x`. -/
def outside (x : Sph) (r : ℝ) : Set Sph := (sBall x r)ᶜ

theorem outside_eq (x : Sph) (r : ℝ) : outside x r = {y | r ≤ sdist x y} := by
  ext y; simp [outside, sBall]

theorem isClosed_outside (x : Sph) (r : ℝ) : IsClosed (outside x r) := by
  rw [outside_eq]
  exact isClosed_le continuous_const
    (CurveRepMeasurable.continuous_sdist.comp (continuous_const.prodMk continuous_id))

theorem outside_mono (x : Sph) {r R : ℝ} (h : r ≤ R) : outside x R ⊆ outside x r := by
  intro y hy
  rw [outside_eq] at hy ⊢
  exact h.trans hy

theorem start_eq_rep (c : Curve) : c.start = c.rep 0 := run_of_mem (t := 0) ⟨le_rfl, zero_le_one⟩

theorem stub_eq (c : Curve) (r : ℝ) : c.stub r = c.part 0 (c.firstTime (outside c.start r)) := rfl

/-- The first time is characterized by a first visit. -/
theorem firstTime_eq_of {e : Curve} {U : Set Sph} (u0 : I) (hu0 : e.rep u0 ∈ U)
    (hmin : ∀ u : I, e.rep u ∈ U → (u0 : ℝ) ≤ u) : e.firstTime U = u0 := by
  refine le_antisymm (csInf_le (bdd_first e U) (mem_insert_of_mem _ ⟨u0.2, by
    rw [run_of_mem u0.2]; exact hu0⟩)) (le_csInf ⟨1, mem_insert _ _⟩ fun t ht => ?_)
  rcases ht with rfl | ⟨htI, hrun⟩
  · exact u0.2.2
  · rw [run_of_mem htI] at hrun
    exact hmin ⟨t, htI⟩ hrun

/-! ### Measurability -/

theorem measurable_firstTime_outside (r : ℝ) :
    Measurable fun c : Curve => c.firstTime (outside c.start r) := by
  refine measurable_of_Iic fun s => ?_
  rcases lt_or_ge s 0 with hs | hs
  · convert MeasurableSet.empty
    ext c
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact hs.trans_le (firstTime_nonneg c _)
  rcases le_or_gt 1 s with hs1 | hs1
  · convert MeasurableSet.univ
    ext c
    simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
    exact (firstTime_le_one c _).trans hs1
  have e : (fun c : Curve => c.firstTime (outside c.start r)) ⁻¹' Iic s = Curve.rep ⁻¹'
      {p | ∃ u, (p, u) ∈ {x : RawCurve × I | (x.2 : ℝ) ≤ s ∧ r ≤ sdist (x.1 0) (x.1 x.2)}} := by
    ext c
    simp only [mem_preimage, mem_Iic, mem_setOf_eq]
    have hU : ∀ u : I, c.rep u ∈ outside c.start r ↔ r ≤ sdist (c.rep 0) (c.rep u) := by
      intro u; rw [outside_eq, start_eq_rep]; rfl
    constructor
    · intro h
      by_cases hex : ∃ u : I, c.rep u ∈ outside c.start r
      · obtain ⟨u, hu, hmem⟩ := exists_first (isClosed_outside _ _) c hex
        exact ⟨u, by rw [hu]; exact h, (hU u).1 hmem⟩
      · push_neg at hex
        rw [firstTime_eq_one hex] at h
        linarith
    · rintro ⟨u, hu, hmem⟩
      by_contra hlt
      push_neg at hlt
      exact rep_not_mem_of_lt c _ (hu.trans_lt hlt) ((hU u).2 hmem)
  rw [e]
  refine CurveRepMeasurable.measurable_rep (isClosed_proj ?_).measurableSet
  exact (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter
    (isClosed_le continuous_const (CurveRepMeasurable.continuous_sdist.comp
      (((continuous_eval_const (0 : I)).comp continuous_fst).prodMk continuous_eval')))

/-- **The stub is measurable.** -/
theorem measurable_stub (r : ℝ) : Measurable fun c : Curve => c.stub r := by
  have h : (fun c : Curve => c.stub r) = fun c =>
      Curve.ofRaw (cut.curry (c.rep, ⟨c.firstTime (outside c.start r), firstTime_nonneg c _,
        firstTime_le_one c _⟩)) :=
    funext fun c => (stub_eq c r).trans (N2_9.part_eq c ⟨_, firstTime_nonneg c _,
      firstTime_le_one c _⟩)
  rw [h]
  exact continuous_ofRaw.measurable.comp (cut.curry.continuous.measurable.comp
    (CurveRepMeasurable.measurable_rep.prodMk (measurable_firstTime_outside r).subtype_mk))

/-! ### Nesting -/

theorem firstTime_outside_pos (c : Curve) {R : ℝ} (hR : 0 < R) :
    0 < c.firstTime (outside c.start R) := by
  by_cases hex : ∃ u : I, c.rep u ∈ outside c.start R
  · obtain ⟨u, hu, hmem⟩ := exists_first (isClosed_outside _ _) c hex
    rw [← hu]
    rcases eq_or_lt_of_le u.2.1 with h0 | hpos
    · exfalso
      have hu0 : u = 0 := Subtype.ext h0.symm
      rw [hu0, outside_eq, mem_setOf_eq, ← start_eq_rep, IGBlueprint.Lib.CurveBorel.sdist_self]
        at hmem
      linarith
    · exact hpos
  · push_neg at hex
    rw [firstTime_eq_one hex]; exact one_pos

/-- **A smaller stub is the stub of a larger one.** -/
theorem stub_stub (c : Curve) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (c.stub R).stub r = c.stub r := by
  set T := c.firstTime (outside c.start R) with hT
  have hTI : T ∈ I := ⟨firstTime_nonneg c _, firstTime_le_one c _⟩
  have hTpos : 0 < T := firstTime_outside_pos c (hr.trans_le hrR)
  set d := c.stub R with hd
  have hdrep : ∀ u : I, d.rep u = c.rep ⟨T * u, unitInterval.mul_mem hTI u.2⟩ := by
    intro u
    rw [hd, stub_eq, ← hT, N1_1.rep_part c hTI]
    rfl
  have hdstart : d.start = c.start := by
    rw [start_eq_rep, start_eq_rep, hdrep]
    congr 1; exact Subtype.ext (mul_zero _)
  set t := c.firstTime (outside c.start r) with ht
  have htI : t ∈ I := ⟨firstTime_nonneg c _, firstTime_le_one c _⟩
  -- the smaller exit comes first
  have htT : t ≤ T := by
    by_cases hex : ∃ u : I, c.rep u ∈ outside c.start R
    · obtain ⟨u, hu, hmem⟩ := exists_first (isClosed_outside _ _) c hex
      rw [hT, ← hu, ht]
      exact csInf_le (bdd_first c _) (mem_insert_of_mem _ ⟨u.2, by
        rw [run_of_mem u.2]; exact outside_mono _ hrR hmem⟩)
    · push_neg at hex
      rw [hT, firstTime_eq_one hex]; exact htI.2
  have hkey : T * d.firstTime (outside d.start r) = t := by
    rw [hdstart]
    by_cases hex : ∃ u : I, c.rep u ∈ outside c.start r
    · obtain ⟨u, hu, hmem⟩ := exists_first (isClosed_outside _ _) c hex
      have hq : (u : ℝ) / T ∈ I :=
        ⟨div_nonneg u.2.1 hTpos.le, (div_le_one hTpos).2 (by rw [hu, ← ht]; exact htT)⟩
      have hfirst : d.firstTime (outside c.start r) = (u : ℝ) / T := by
        refine firstTime_eq_of (e := d) ⟨(u : ℝ) / T, hq⟩ ?_ fun v hv => ?_
        · rw [hdrep]
          convert hmem using 2
          exact Subtype.ext (mul_div_cancel₀ _ hTpos.ne')
        · rw [hdrep] at hv
          have h1 : (u : ℝ) ≤ T * v := by
            rw [hu]
            by_contra hlt
            push_neg at hlt
            exact rep_not_mem_of_lt c _ (u := ⟨T * v, unitInterval.mul_mem hTI v.2⟩) hlt hv
          show (u : ℝ) / T ≤ v
          rw [div_le_iff₀ hTpos, mul_comm]; exact h1
      rw [hfirst, mul_div_cancel₀ _ hTpos.ne', hu]
    · push_neg at hex
      have hT1 : T = 1 := by
        rw [hT]; exact firstTime_eq_one fun u hu => hex u (outside_mono _ hrR hu)
      have hd1 : d.firstTime (outside c.start r) = 1 := firstTime_eq_one fun u hu => by
        rw [hdrep] at hu; exact hex _ hu
      rw [hd1, hT1, mul_one, ht, firstTime_eq_one hex]
  have hdI : d.firstTime (outside d.start r) ∈ I :=
    ⟨firstTime_nonneg d _, firstTime_le_one d _⟩
  calc d.stub r = d.part 0 (d.firstTime (outside d.start r)) := stub_eq d r
    _ = (c.part 0 T).part 0 (d.firstTime (outside d.start r)) := by rw [hd, stub_eq, ← hT]
    _ = c.part 0 (T * d.firstTime (outside d.start r)) := N1_1.part_part c hTI hdI
    _ = c.stub r := by rw [hkey, stub_eq, ← ht]

end IGBlueprint.Lib.N6_3
