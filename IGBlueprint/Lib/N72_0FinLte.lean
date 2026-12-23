import IGBlueprint.Lib.N72_0FinCry
import IGBlueprint.Lib.N72_0FinBas
import IGBlueprint.Lib.N72_0FinOcc
import IGBlueprint.Lib.N36_2FinBra

/-!
# Node 72.0: the clause `Late`

`arcs_close`: the prefixes of the path fill its trace up to closure. `fuse_top`, `tip_one`, `dns_ae`: a.s. the path has a dense set of times whose prefixes have
bands for which the cover is injective. `late_of`: `Late` from the comparisons of 72.2 and the behaviour near the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Lat

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_2Fin (Before Stm72_2)
open IGBlueprint.Lib.N72_0Fin.Ban IGBlueprint.Lib.N72_0Fin.Bas

variable {r : Radial} {Z : BankPair}

/-- **The prefixes fill the trace.** -/
theorem arcs_close (hw : Whole r) : closure (⋃ t : ℝ≥0, (r.arc t).trace) = r.path.trace := by
  have hg : N36_2Fin.Good r := ⟨hw.life, hw.valid, hw.lim, hw.cont⟩
  have e : r.path.trace = N36_2Fin.pth r '' unitInterval := N5_2.trace_ofFun hg.cont
  have hsub : ∀ t, pt (r.tip t) ∈ ⋃ t : ℝ≥0, (r.arc t).trace := fun t =>
    mem_iUnion.2 ⟨t, by rw [hw.arc_trace]; exact ⟨_, ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩, rfl⟩⟩
  apply Subset.antisymm
  · refine closure_minimal (iUnion_subset fun t => ?_) (N9_8.isClosed_trace _)
    rw [hw.arc_trace, e]
    rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩
    exact ⟨_, (N36_2Fin.usr_mem s.2).1, N36_2Fin.pth_usr s⟩
  · rw [e]
    rintro _ ⟨u, hu, rfl⟩
    unfold N36_2Fin.pth
    split_ifs with h
    · exact subset_closure (hsub _)
    · exact mem_closure_of_tendsto ((OnePoint.continuous_coe.tendsto _).comp hw.lim) (Eventually.of_forall hsub)

/-- Without a full fusion the fusion time is infinite. -/
theorem fuse_top {p : ConeProfile} (h : ∀ t, ¬r.allFused (markedWord p) t) : fusionTime p r = ⊤ := by
  unfold fusionTime
  have : {s : ℝ≥0∞ | ∃ t : ℝ≥0, s = t ∧ r.allFused (markedWord p) t} = ∅ := by
    ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨t, -, h'⟩; exact h t h'
  rw [this, sInf_empty]

theorem tip_one (hA : AllGen r.W) (h0 : r.W 0 = 0) : r.tip 0 = 1 := by
  have hu : r.W 0 = 2 * (1 : ℂ).arg := by rw [h0, Complex.arg_one, mul_zero]
  rw [← N57_2Fin.lc_exp hA 1 hu, N57_2Fin.lc_zero hA, mul_zero, Complex.exp_zero, mul_one, Complex.arg_one]; simp [cis]

/-- **A dense set of times with bands on which the cover is injective.** -/
theorem dns_of {p : ConeProfile} {T : ChordTests} {z : ℕ → ℂ} {x : DiskPair} (hx : Before p T z x) (hB : Base p x.1) : Dns x.1 := by
  intro s t hst
  obtain ⟨v, hv, B, hB'⟩ := hx.2.2.2.2.2.1 s t hst (by rw [fuse_top hB.nofuse]; exact ENNReal.coe_lt_top)
  obtain ⟨⟨⟨O, hO, hAO, h0O, hov, -⟩, hch, -, -, -, hmap, hord, -⟩, ⟨e, he, hcc, -⟩, -, hfill, hband, -⟩ := hB'
  have hs : (x.1.arc v).start = pt 1 := N72_3Fin.arc_one hB.whole.tip_cont (tip_one hB.gen hB.start) v
  have hf0 : pt 0 ∉ planarFill (x.1.arc v).trace := fun h3 => by
    have h4 := hfill ⟨h3, 0, by show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1; simp, rfl⟩
    rw [hov] at h4; exact h0O h4.1
  obtain ⟨Y, W, a1, a2, a3, a4, a5, a6, a7⟩ := N72_3Fin.lift_band hcc he hord hch hband hmap hs hf0
  exact ⟨v, hv, Y, W, ⟨a1, a2, a3, a4⟩, a5, a6, a7⟩

/-- **The clause `Late`.** -/
theorem late_of {p : ConeProfile} {T : ChordTests} {z : ℕ → ℂ} {x : DiskPair} (hx : Before p T z x) (hB : Base p x.1) (hZ : Is Z (liftC x.1))
    (hN : NearEnd x.1 Z) : Late p T z x Z := by
  have hf := fuse_top hB.nofuse
  refine ⟨arcs_close hB.whole, fun b hb => ?_⟩
  obtain ⟨t, ht⟩ := carries (p := p) hB.whole hB.gen hB.start (tip_one hB.gen hB.start) (dns_of hx hB).up hZ hN hb
  refine ⟨t, fun v hv hfr => ?_, fun v hv w hw => ?_⟩
  · obtain ⟨-, B, h1⟩ := (hx.2.2.2.2.2.2 v (by rw [hf]; exact ENNReal.coe_lt_top)).2 hfr
    exact ⟨B, h1, ht v hv B T z _ h1⟩
  · obtain ⟨u, hu, B, h1⟩ := hx.2.2.2.2.2.1 v w hw (by rw [hf]; exact ENNReal.coe_lt_top)
    exact ⟨u, hu, B, h1, ht u (hv.trans hu.1.le) B T z _ h1⟩

end IGBlueprint.Lib.N72_0Fin.Lat
