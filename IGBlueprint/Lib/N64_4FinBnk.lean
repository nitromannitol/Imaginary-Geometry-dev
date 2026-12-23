import IGBlueprint.Lib.N64_4FinDefs
import IGBlueprint.Lib.N57_2FinAer
import IGBlueprint.Lib.N49_5FinAsm

/-!
# Node 64.4: the banks at the root are arms (`arm_ae`)

The banks lie on the lift of the radial path. The radial path does not visit its root again (57.1), so the image of a bank meets the opening
only at its end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (liftC liftF Rcut cuts_ae good_ae lift_ok trace_eq liftF_cont liftF_cover liftF_ne liftF_one liftF_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole pathF)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N59_2Fin (ex coverOut_eq_iff eq_exchange wc)

theorem ex_pole : ex pole = 1 := by unfold ex; rw [N59_2Fin.wc_pole, mul_zero, Complex.exp_zero]

theorem coverDisk_ne (u : ℂ) {x : Sph} (hx : x ≠ pt 0) : coverDisk u x = pt (cis (2 * u.arg) * ex x) := by
  conv_lhs => rw [eq_exchange hx]
  exact N59_2Fin.coverDisk_exchange u _

/-- **The root is not visited again.** -/
theorem lift_once {r : Radial} {v : ℂ} (hv : v ∈ H) (h : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 2 * v.arg)
    (hc : ∀ ε > 0, ∃ t < ε, Rcut r t) {x : Sph} (hx : x ∈ (liftC r).trace) (hx0 : x ≠ pt 0) (hx1 : x ≠ pole) : coverOut v x ≠ pole := by
  intro he
  have hp : (pole : Sph) ≠ pt 0 := (OnePoint.coe_ne_infty (0:ℂ)).symm
  have h1 : ex x = 1 := by
    rw [← ex_pole]
    exact (coverOut_eq_iff hv hx0 hp).1 (he.trans (N59_2Fin.coverOut_of_eq hv hp ex_pole).symm)
  obtain ⟨φ, hφ⟩ := exists_clocked (liftF_cont h hA)
  have hx' := hx
  unfold liftC at hx'
  rw [hφ.trace] at hx'
  obtain ⟨s, hs, rfl⟩ := hx'
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e => hx0 (by rw [e, liftF_one])
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun e => hx1 (by rw [← e, liftF_zero hA])
  have e1 : pt (r.tip (s/(1-s)).toNNReal) = pt (r.tip 0) := by
    have a1 : pathF r s = pt (r.tip (s/(1-s)).toNNReal) := ite_eq_left hs1
    have a2 : pathF r 0 = pt (r.tip 0) := by
      show (if (0:ℝ) < 1 then _ else _) = _
      rw [ite_eq_left zero_lt_one, zero_div, Real.toNNReal_zero]
    rw [← a1, ← a2, ← liftF_cover hA v h0, ← liftF_cover hA v h0, coverDisk_ne v hx0, liftF_zero hA, coverDisk_ne v hp, h1, ex_pole]
  have e2 : r.tip (s/(1-s)).toNNReal = r.tip 0 := OnePoint.coe_injective e1
  have hpos : 0 < (s/(1-s)).toNNReal := Real.toNNReal_pos.2 (div_pos hs0 (sub_pos.2 hs1))
  obtain ⟨t, ht, hct⟩ := hc _ hpos
  exact hct.1.ne (hct.2 0 zero_le _ ht.le e2.symm).1

/-- What is used about one bank, seen in the outward half-plane. -/
structure Bank (v : ℂ) (Z : Curve) : Prop extends Arm Z where
  proj : ContinuousOn (fun t => coverOut v (Z.run t)) (Icc 0 1)
  once : ∀ t ∈ Ioo (0 : ℝ) 1, coverOut v (Z.run t) ≠ pole

/-- **The banks at the root are arms.** -/
theorem arm_ae (h35 : Open35_3) (h57 : RootLift) {K : ℝ} (hK : narrow K) (s : Side) :
    ∀ᵐ g ∂JR K s, ∀ e, Bank Complex.I (geometricBanks K (s.rootWord K) Complex.I g e) := by
  have h1 := (h57 K s hK).2.2
  have hv : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
  filter_upwards [h1, good_ae h35 hK s hv, cuts_ae h35 hK s hv] with g ⟨hP, _⟩ ⟨F, hA⟩ hc e
  have hw := F.whole'
  have e0 : N56_9Fin.fullLift K (s.rootWord K) Complex.I g = liftC (RR K s Complex.I g) := trace_eq hw hA _ F.start
  obtain ⟨p1, p2, -, -, p5⟩ := hP
  rw [e0] at p1 p2 p5
  obtain ⟨o1, o2, o3, -⟩ := p5.1
  have hsim := (o1.1 e).1
  have hst : (geometricBanks K (s.rootWord K) Complex.I g e).run 0 = pt 0 := (o1.1 e).2.1.trans p2
  have hfi : (geometricBanks K (s.rootWord K) Complex.I g e).run 1 = pole := (o1.1 e).2.2.trans p1.2.1
  have hsub : (geometricBanks K (s.rootWord K) Complex.I g e).trace ⊆ (liftC (RR K s Complex.I g)).trace := (o1.2.2.2.2.2.2.1 e).1
  refine ⟨⟨hsim, hst, hfi, hsub.trans p1.2.2.1⟩, ?_, fun t ht => ?_⟩
  · exact (N49_5Fin.toOut_cont hv).comp_continuousOn (p1.2.2.2.2.1.comp (N17_2Window.continuous_run _).continuousOn fun t ht => hsub ⟨t, ht, rfl⟩)
  · have hI := Ioo_subset_Icc_self ht
    refine lift_once hv hw hA F.start hc (hsub ⟨t, hI, rfl⟩) (fun h => ?_) fun h => ?_
    · exact ht.1.ne' (hsim hI ⟨le_rfl, zero_le_one⟩ (h.trans hst.symm))
    · exact ht.2.ne (hsim hI ⟨zero_le_one, le_rfl⟩ (h.trans hfi.symm))

end IGBlueprint.Lib.N64_4Fin
