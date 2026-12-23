import IGBlueprint.Lib.N63_1FinFnl
import IGBlueprint.Lib.N57_2FinStn
import IGBlueprint.Lib.N77_3FinPull
import IGBlueprint.Lib.N15_8FinFun
import IGBlueprint.Lib.DefectA06Cut

/-!
# Node 50.2, the stems of the banks (deterministic)

`stem_eq`: a curve `A` which comes to the boundary of the half-plane, and whose earlier parts are, in a chart, starts of images of starts of `R`, has
`R` as its first part. `bank_pre`: for one host, the bank up to some visit of the boundary, seen in the plane, is a start of the ray from the label `u`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_1Fin (exch_cl exch_exch compact_cl)
open IGBlueprint.Host (follows actualArm oldSide foot attachment outD finalArc common)

local notation "I" => unitInterval
local notation "fro" => (frontier half : Set Sph)

/-- Of two starts of a curve, the one inside a set is a start of the one which ends outside. -/
theorem prefix_inside {M a c : Curve} {O : Set Sph} (ha : a.Prefix M) (hc : c.Prefix M) (hO : a.trace ⊆ O) (h : c.finish ∉ O) : a.Prefix c := by
  obtain ⟨α, hα, rfl⟩ := ha
  obtain ⟨γ, hγ, rfl⟩ := hc
  refine StrongMarkov.prefix_part hα hγ (not_lt.1 fun hlt => h (hO ?_))
  rw [N60_4Fin.part_finish, N15_1.trace_part _ le_rfl hα.1 hα.2]
  exact ⟨γ, ⟨hγ.1, hlt.le⟩, rfl⟩

/-- **The first part of `A` is `R`.** -/
theorem stem_eq {A R : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half))
    (hRo : R.openTrace ⊆ half) (hRs : R.start ∈ half) (hp0 : 0 < A.firstTime fro) (hpf : A.run (A.firstTime fro) ∈ fro)
    (h : ∀ y ∈ Ico 0 (A.firstTime fro), (A.part 0 y).trace ⊆ half ∧
      ∃ c : Curve, c.Prefix R ∧ c.trace ⊆ half ∧ ((A.part 0 y).map f).Prefix (c.map f)) : A.through fro = R := by
  have hpI : A.firstTime fro ∈ I := N4_1.firstTime_mem _ _
  set p := A.firstTime fro with hp
  have hpre : (A.part 0 p).Prefix R := by
    refine N57_2Fin.prefix_end ⟨hp0, hpI.2⟩ fun y hy => ?_
    obtain ⟨h1, c, h2, h3, h4⟩ := h y hy
    have h3' := h3.trans subset_closure
    obtain ⟨x, hx, e⟩ := N77_3Fin.Sup.prefix_up (hf.mono h3') h4
    have h5 : (c.part 0 x).trace ⊆ closure half := (N63_7Fin.trace_begin hx).trans h3'
    have e' := N15_8Fin.map_inj hf hi h5 (h1.trans subset_closure) e
    exact StrongMarkov.prefix_trans ⟨x, hx, e'⟩ h2
  obtain ⟨r, hr, e1⟩ := hpre
  show A.part 0 p = R
  have e2 : R.run r = A.run p := by
    have := congrArg Curve.finish e1
    rwa [N1_1J.part_finish, N1_1J.part_finish] at this
  have e3 : R.run r ∉ half := by rw [e2]; exact (N57_2Fin.fr_iff.1 hpf).2
  have hr0 : 0 < r := hr.1.lt_of_ne fun h1 => e3 (by rw [← h1]; exact hRs)
  have hr1 : r = 1 := by
    by_contra h1
    exact e3 (hRo ⟨r, ⟨hr0, hr.2.lt_of_ne h1⟩, rfl⟩)
  rw [← e1, hr1]; exact StrongMarkov.part_zero_one' R

variable {d : Host} {s : Side}

/-- **The attachment point of the final arc is on the boundary of the upper disk.** -/
theorem foot_out (hc : d.clean) (S : Site d) (R : resolved d) (X : N63_1Fin.Sit d) (s : Side) : common d (foot d s) ∉ half := by
  have he := N63_1Fin.depths R
  by_cases h : foot d s = pole
  · rw [h, N63_1Fin.com_pole X hc R]
    exact fun ⟨_, _, h1⟩ => OnePoint.coe_ne_infty _ h1
  have h' : N63_1Fin.ft (depth d) s ≠ pole := h
  have e : foot d s = realPt (N63_1Fin.pos (depth d) s) := N63_1Fin.ft_eq h'
  have hI := N63_1Fin.com_inc X hc R
  have hcl : IsClosed (halfᶜ : Set Sph) := N17_2Far.isOpen_half.isClosed_compl
  have hcont : Continuous fun y : ℝ => common d (realPt y) :=
    hI.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) N7_3Fin.realPt_mem
  rw [e]
  have h1 : IsClosed {y : ℝ | common d (realPt y) ∈ (halfᶜ : Set Sph)} := hcl.preimage hcont
  have h2 : N63_1Fin.pos (depth d) s ∈ closure {x : ℝ | s.sign * N63_1Fin.pos (depth d) s < s.sign * x} := by
    cases s
    · have : {x : ℝ | Side.left.sign * N63_1Fin.pos (depth d) .left < Side.left.sign * x} = Iio (N63_1Fin.pos (depth d) .left) := by
        ext x
        show (-1 : ℝ) * _ < (-1) * x ↔ x < _
        constructor <;> intro h <;> linarith
      rw [this, closure_Iio]; exact self_mem_Iic
    · have : {x : ℝ | Side.right.sign * N63_1Fin.pos (depth d) .right < Side.right.sign * x} = Ioi (N63_1Fin.pos (depth d) .right) := by
        ext x
        show (1 : ℝ) * _ < 1 * x ↔ _ < x
        constructor <;> intro h <;> linarith
      rw [this, closure_Ioi]; exact self_mem_Ici
  exact closure_minimal (fun x hx => N63_1Fin.com_off X hc R S ((N63_1Fin.fr_iff he).2 ⟨h', hx⟩)) h1 h2

/-- **The bank of a host up to a visit of the boundary**, seen in the plane, is a start of the ray from the label `u`. -/
theorem bank_pre (hc : d.clean) (S : Site d) (R : resolved d) (X : N63_1Fin.Sit d) (hA : N63_1Fin.Arcs d.K (depth d) (field d))
    {Z : BankPair} (hZ : N56_9Fin.properShape d.K .bare d.q d.g Z) (hf : ∃ A, follows d s A) :
    (N63_1Fin.arm d s).trace ⊆ closure half ∧ (N63_1Fin.arm d s).run 0 = coverOut d.q (pt 0) ∧
    ∃ p ∈ I, (N63_1Fin.arm d s).run p ∉ half ∧ (((N63_1Fin.arm d s).part 0 p).map d.outC).Prefix (d.b.arm d.j s) := by
  have hbk := N63_1Fin.banks_of hZ
  have hocc := hZ.2.2.2.2
  have hcl : ∀ x ∈ (Z s).trace, x ∈ Z.closed := N47_2Fin.walk_closed s
  have k1 : ContinuousOn (coverOut d.q) (Z s).trace := N63_7Fin.out_cont S.q_mem hocc.2.1 s
  have eA : N63_1Fin.arm d s = (Z s).map (coverOut d.q) := by show ((geometricBanks d.K .bare d.q d.g) s).map _ = _; rw [hbk]
  have htr : (N63_1Fin.arm d s).trace ⊆ closure half := by
    rw [eA, N4_1.trace_map_compact (N9_8.isClosed_trace _).isCompact subset_rfl k1]
    rintro _ ⟨x, hx, rfl⟩; exact N63_7Fin.cover_out S.q_mem (hocc.1.2.2.1 (hcl x hx))
  have hst : (N63_1Fin.arm d s).run 0 = coverOut d.q (pt 0) := by
    have h1 := (hocc.1.1.1 s).2.1
    rw [hZ.2.1] at h1
    rw [eA]
    show ((Z s).map (coverOut d.q)).start = _
    rw [N62_6Fin.start_map' k1, h1]
  refine ⟨htr, hst, ?_⟩
  obtain ⟨A, a1, a2, a3, a4, a5, a6⟩ := hf
  set B := A.join ((oldSide d s).map (outD d)) with hB
  have hfin : B.finish = ((finalArc d s).map (outD d)).start := by
    have h2 : (finalArc d s).start = foot d s := by rw [N63_1Fin.finalArc_eq d s]; exact hA.start s
    have h3 : (finalArc d s).trace ⊆ closure half := by
      by_cases h : foot d s = pole
      · have : finalArc d s = Curve.const pole := ite_eq_right (not_not.2 h)
        rw [this, DefectA06.trace_const]; exact singleton_subset_iff.2 N17_2Chart.pole_mem
      · rw [N63_1Fin.finalArc_eq d s]; exact hA.sub s h
    rw [a4, N6_4Fin.start_map_on h3 (N63_1Fin.outD_cont R), h2]; rfl
  have hpre : B.Prefix ((N63_1Fin.arm d s).map d.outC) := by
    show B.Prefix (actualArm d s)
    rw [a6]; exact N10_9Fin.prefix_join hfin
  have hoc := (N63_1Fin.outC_cont X).mono htr
  obtain ⟨p, hp, e⟩ := N77_3Fin.Sup.prefix_up hoc hpre
  refine ⟨p, hp, ?_, by rw [e]; exact a5.1⟩
  have hpm : (N63_1Fin.arm d s).run p ∈ closure half := htr ⟨p, hp, rfl⟩
  have h1 : d.outC ((N63_1Fin.arm d s).run p) = outD d (foot d s) := by
    have h2 := congrArg Curve.finish e
    rw [N6_4Fin.finish_map_on ((N63_7Fin.trace_begin hp).trans htr) (N63_1Fin.outC_cont X), N60_4Fin.part_finish, a4] at h2
    exact h2
  have hft : foot d s ∈ closure half := exch_cl (N7_3Fin.realPt_mem _)
  obtain ⟨h3, h4⟩ := N63_1Fin.com_spec X R hft
  rw [N63_1Fin.outC_inj hc hpm h3 (h1.trans h4.symm)]
  exact foot_out hc S R X s

end IGBlueprint.Lib.N50_2Fin
