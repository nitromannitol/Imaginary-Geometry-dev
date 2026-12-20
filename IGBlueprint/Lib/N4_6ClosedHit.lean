import IGBlueprint.Lib.N4_6PrefixStop
import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N15_3G1Cut

/-! First hits of closed physical test sets are valid ordered prefix stops.
In particular the images of the countable rational closed balls in a
receiving cap can be used as tests, in each representative's own clock. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N4_6ClosedHit

open IGBlueprint IGBlueprint.Lib.N37_3
open IGBlueprint.Lib.N15_3G1Cut (firstTime_bdd firstTime_mem firstTime_le trace_eq_range)
open IGBlueprint.Lib.StrongMarkov

/-- A closed target met by the trace is met at the first hitting time. -/
theorem first_hits {E : Set Sph} (hE : IsClosed E) {c : Curve} (hc : ¬ Disjoint c.trace E) :
    c.run (c.firstTime E) ∈ E := by
  obtain ⟨z,hz,hze⟩ := not_disjoint_iff.1 hc
  obtain ⟨t,ht,rfl⟩ := hz
  let T := {s ∈ unitInterval | c.run s ∈ E}
  have hTc : IsClosed T := (N1_2.continuousOn_run c).preimage_isClosed_of_isClosed isClosed_Icc hE
  have hTk : IsCompact T := isCompact_Icc.of_isClosed_subset hTc fun s hs => hs.1
  have hn : T.Nonempty := ⟨t,ht,hze⟩
  have hs := hTk.sInf_mem hn
  have he : c.firstTime E = sInf T := by
    unfold Curve.firstTime
    apply le_antisymm
    · exact csInf_le (firstTime_bdd c E) (mem_insert_of_mem 1 hs)
    · refine le_csInf (insert_nonempty 1 T) fun s hs' => ?_
      rcases hs' with rfl | hs'
      · exact hs.1.2
      · exact csInf_le ⟨0,fun x hx => hx.1.1⟩ hs'
  rw [he]
  exact hs.2

/-- The prefix cut at a closed target is the same if a later part of the
curve is discarded. -/
theorem through_part {E : Set Sph} {c : Curve} {t : ℝ} (ht : t ∈ unitInterval)
    (hfirst : c.firstTime E ≤ t) (hmem : c.run (c.firstTime E) ∈ E) :
    (c.part 0 t).through E = c.through E := by
  let τ : unitInterval := ⟨c.firstTime E,firstTime_mem c E⟩
  let t' : unitInterval := ⟨t,ht⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · have hτ0 : c.firstTime E = 0 := le_antisymm (h0 ▸ hfirst) τ.2.1
    have he : c.part 0 t = c.through E := by simp [Curve.through,← h0,hτ0]
    rw [← he]
    rw [← h0]
    change (c.part 0 ((0 : unitInterval) : ℝ)).through E = c.part 0 ((0 : unitInterval) : ℝ)
    rw [N6_1C.part_eq c (0 : unitInterval)]
    have hh : N6_1C.cut.curry (c.rep,(0 : unitInterval)) 0 ∈ E := by
      rw [hτ0] at hmem
      change c.rep (N6_1C.tmul 0 0) ∈ E
      rw [show N6_1C.tmul 0 0 = 0 from Subtype.ext (by simp [N6_1C.tmul]),← N1_2.run_eq_rep]
      exact hmem
    rw [N6_1.through_ofRaw _ (τ := 0) (fun u hu => (not_lt_of_ge u.2.1 hu).elim) (Or.inl hh)]
    congr 1
    ext u
    change c.rep (N6_1C.tmul 0 (N6_1C.tmul 0 u)) = c.rep (N6_1C.tmul 0 u)
    congr 1
    apply Subtype.ext
    simp [N6_1C.tmul]
  · let v : unitInterval := ⟨c.firstTime E / t,div_nonneg τ.2.1 h0.le,(div_le_one h0).2 hfirst⟩
    let p := N6_1C.cut.curry (c.rep,t')
    have havoid (u : unitInterval) (hu : u < v) : p u ∉ E := by
      have huel : (t' : ℝ) * (u : ℝ) < c.firstTime E := by
        change (u : ℝ) < c.firstTime E/t at hu
        change t * (u : ℝ) < c.firstTime E
        rw [mul_comm]
        exact (lt_div_iff₀ h0).1 hu
      exact N6_1C.rep_not_mem_of_lt c E huel
    have hv : N6_1C.tmul t' v = τ := by
      apply Subtype.ext
      change t * (c.firstTime E/t) = c.firstTime E
      field_simp
    have hhit : p v ∈ E := by
      change c.rep (N6_1C.tmul t' v) ∈ E
      rw [hv,← N1_2.run_eq_rep]
      exact hmem
    rw [N6_1C.part_eq c t',N6_1.through_ofRaw p havoid (Or.inl hhit)]
    -- The composition of the two raw affine cuts is the single original cut.
    rw [Curve.through,N6_1C.part_eq c τ]
    congr 1
    ext u
    change c.rep (N6_1C.tmul t' (N6_1C.tmul v u)) = c.rep (N6_1C.tmul τ u)
    congr 1
    apply Subtype.ext
    change t * ((c.firstTime E / t) * (u : ℝ)) = c.firstTime E * (u : ℝ)
    calc
      _ = (t * (c.firstTime E/t)) * (u : ℝ) := (mul_assoc _ _ _).symm
      _ = _ := by rw [mul_comm t,div_mul_cancel₀ _ h0.ne']

/-- First-visit rule at a fixed closed subset of the sphere. -/
def closedHit (E : Set Sph) : PrefixStop :=
  ⟨{c | ¬ Disjoint c.trace E},fun c => c.through E⟩

/-- The stopped curve is an ordered prefix and every extension reports the
identical first-visit cut. -/
theorem closedHit_valid {E : Set Sph} (hE : IsClosed E) : (closedHit E).Valid := by
  refine ⟨?_,measurable_through hE,?_⟩
  · have he : (closedHit E).hits = Curve.rep ⁻¹' {p : RawCurve | ∃ t : unitInterval, (t : ℝ) ≤ 1 ∧ p t ∈ E} := by
      ext c
      rw [show c ∈ (closedHit E).hits ↔ ¬ Disjoint c.trace E from Iff.rfl,not_disjoint_iff,trace_eq_range]
      constructor
      · rintro ⟨z,⟨t,rfl⟩,hz⟩
        exact ⟨t,t.2.2,hz⟩
      · rintro ⟨t,-,ht⟩
        exact ⟨c.rep t,⟨t,rfl⟩,ht⟩
    rw [he]
    exact IGBlueprint.Lib.CurveRepMeasurable.measurable_rep (isClosed_meets hE 1).measurableSet
  · intro c hc
    change ¬ Disjoint c.trace E at hc
    have hhit := first_hits hE hc
    refine ⟨⟨_,firstTime_mem c E,rfl⟩,?_⟩
    intro d hd
    obtain ⟨t,ht,he⟩ := hd
    change d.part 0 t = c.through E at he
    have hdt : d.run t ∈ E := by
      rw [← N1_1J.part_finish d 0 t,he,Curve.through,N1_1J.part_finish]
      exact hhit
    have hd' : ¬ Disjoint d.trace E := not_disjoint_iff.2 ⟨d.run t,⟨t,ht,rfl⟩,hdt⟩
    have h1 := through_part ht (firstTime_le ht hdt) (first_hits hE hd')
    have h2 := through_part (firstTime_mem c E) le_rfl hhit
    rw [he] at h1
    exact ⟨hd',h1.symm.trans h2⟩

end IGBlueprint.Lib.N4_6ClosedHit
