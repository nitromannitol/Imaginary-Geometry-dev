import IGBlueprint.Lib.N66_3FinUsdTrf
import IGBlueprint.Lib.N66_1FinShp
import IGBlueprint.Lib.N66_1FinInv
import IGBlueprint.Lib.N66_1FinUnq
import IGBlueprint.Lib.N57_2FinMst
import IGBlueprint.Lib.N67_1FinDefs

/-!
# Node 66.3, used part: the glued banks are the geometric banks

`shape_ae`: almost surely the glued banks of 64.5 have all clauses of `properShape`; the injectivity of the cover is `inj_ae`, the other clauses are the
deterministic lemma `N66_1Fin.joined_occ`. `banks_ae`: so they are the geometric banks. `bankMatch`: `N67_1Fin.BankMatch`.
`used66_3_of`: `N56_9Fin.Used66_3`, if the banks in the outward half-plane are measurable and have the ordinary rays as stems (two steps of 65.4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (cov_open cov_cont cov_zero cov_ne cov_disc cover_wp wp_wc wc_wp wp_half half_ne)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N64_5Fin (Weak)
open IGBlueprint.Lib.N64_6Fin (Base)
open IGBlueprint.Fusion (Y)
open IGBlueprint.Fusion (joined X)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The banks lie in the closure of the disks. -/
theorem rim_occ {Z : BankPair} (h : Weak Z) : Z.rim ⊆ closure Z.occupied := by
  intro z hz
  obtain ⟨s, t, ht, rfl⟩ := N57_2Fin.of_rim hz
  refine _root_.mem_closure_iff.2 fun O hO hzO => ?_
  obtain ⟨V, hV, hVt⟩ : ∃ l ∈ unitInterval, ∃ e ∈ unitInterval, l < e ∧ ∀ r ∈ Ioo l e, (Z s).run r ∈ O := by
    have h1 := (N59_2Fin.continuous_run (Z s)).continuousAt.eventually (hO.mem_nhds hzO)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    rcases lt_or_ge t 1 with h3 | h3
    · refine ⟨t, ht, min 1 (t + ε), ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩, lt_min h3 (by linarith), fun r hr => h2 ?_⟩
      have := hr.2.trans_le (min_le_right _ _)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1]
    · refine ⟨max 0 (t - ε), ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩, t, ht, max_lt (by linarith) (by linarith), fun r hr => h2 ?_⟩
      have := (le_max_right _ _).trans_lt hr.1
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2]
  obtain ⟨e, he, hle, hin⟩ := hVt
  obtain ⟨r, hr, hf⟩ := h.free s V hV e he hle
  obtain ⟨C, hC, h1⟩ := h.edge s r ⟨hV.1.trans hr.1.le, hr.2.le.trans he.2⟩ hf
  have h2 := frontier_subset_closure (N47_2Fin.across_open hC h1)
  obtain ⟨x, hx, hxC⟩ := _root_.mem_closure_iff.1 h2 O hO (hin r hr)
  exact ⟨x, hx, mem_iUnion₂.2 ⟨C, hC, hxC⟩⟩

/-- **The cover is injective on the disks and takes them off the banks.** -/
theorem core_det {d : Fusion} (hb : Base d) (hu : d.u ∈ H) (hi : InjOn (coverDisk d.u) (joined d).occupied) : N66_1Fin.Core d := by
  have hJ := N36_2Fin.inj_toHalf hu
  have hE := joined_encloses hb
  refine ⟨fun x hx y hy e => hi hx hy (hJ e), disjoint_left.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb', e⟩
  replace e : coverDisk d.u b = coverDisk d.u a := hJ e
  have hah : a ∈ half := occ_half hb ha
  have hb0 : b ≠ pt 0 := fun h => by
    rw [h, cov_zero] at e; exact cov_ne _ (half_ne hah) e.symm
  have hab : a ≠ b := fun h => by
    obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 ha
    exact disjoint_left.1 ((joined_once hb).weak.clean hC) h1 (h ▸ hb')
  obtain ⟨A, B, hA, hB, haA, hbB, hAB⟩ := t2_separation hab
  have hO : IsOpen (coverDisk d.u '' (A ∩ (joined d).occupied)) := cov_open _ (hA.inter (occ_open hb)) fun x hx => occ_half hb hx.2
  have h1 : ∀ᶠ y in 𝓝 b, y ∈ B ∧ coverDisk d.u y ∈ coverDisk d.u '' (A ∩ (joined d).occupied) :=
    (hB.eventually_mem hbB).and ((cov_cont _ hb0).eventually (hO.mem_nhds (by rw [e]; exact ⟨a, ⟨haA, ha⟩, rfl⟩)))
  obtain ⟨V, hV, hVo, hbV⟩ := mem_nhds_iff.1 h1
  obtain ⟨y, hyV, hy⟩ := _root_.mem_closure_iff.1 (rim_occ (joined_once hb).weak hb') V hVo hbV
  obtain ⟨hyB, x, ⟨hxA, hx⟩, hxy⟩ := hV hyV
  exact disjoint_left.1 hAB hxA (hi hx hy hxy ▸ hyB)

namespace Inp

variable (hi : Inp)
include hi

/-- The part of 64.7 which is used by 66.1. -/
theorem core_ae : N66_1Fin.Core64_7 := fun K w u hK hw hu => by
  filter_upwards [hi.fact_ae hK hw hu, hi.inj_ae hK hw hu] with g h1 h2
  exact core_det h1.1 hu h2

/-- **The glued banks have the proper shape.** -/
theorem shape_ae (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, properShape K w u g (joined (fusedAt K w g u)) := by
  filter_upwards [hi.fact_ae hK hw hu, N66_1Fin.rooted_occ hi.h35 hi.h57 hK hw hu, N51_1Fin.markStep hi.h35 K w hK hw u hu,
    N60_2Fin.pathStep (N51_1Fin.diskLaw hi.h35) K w hK hw u hu, hi.core_ae K w u hK hw hu] with g g1 g2 g3 ⟨g4, g5⟩ g6
  set d := fusedAt K w g u with hd
  have hX : X d = N57_2Fin.liftC (N33_1Rep.radialTarget K w u g) := N57_2Fin.trace_eq g4.whole g4.gen u g5
  obtain ⟨l1, l2, l3, -, -⟩ := N57_2Fin.lift_ok g4.whole g4.gen u g5
  refine ⟨?_, ?_, ?_, fun Y' hY' => ?_, N66_1Fin.joined_occ g1.1 g2 hu g3.2.1.2 g6⟩
  · show (X d).liftsFrom u (N33_1Rep.radialTarget K w u g).path; rw [hX]; exact l1
  · show (X d).finish = _; rw [hX]; exact l2
  · show (X d).times _ = _; rw [hX]; exact l3
  · show X d = _; rw [hX]; exact (N57_2Fin.lift_unique g4.whole g4.gen u g5 hY').symm

/-- **The glued banks are the geometric banks.** -/
theorem banks_ae (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    properShape K w u g (geometricBanks K w u g) ∧ geometricBanks K w u g = joined (fusedAt K w g u) := by
  filter_upwards [hi.shape_ae hK hw hu] with g hg
  have h1 : properShape K w u g (geometricBanks K w u g) := Classical.epsilon_spec ⟨_, hg⟩
  exact ⟨h1, N66_1Fin.uniqueStep K w u g _ _ hu h1 hg⟩

/-- **The images of the geometric banks are the banks of the parent.** -/
theorem bankMatch : N67_1Fin.BankMatch := fun K w u hK hw hu => by
  filter_upwards [hi.banks_ae hK hw hu] with g hg s
  rw [hg.2]; rfl

/-- The lift of the radial path is measurable. -/
theorem lift_aem (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : AEMeasurable (fullLift K w u) (w.field K) := by
  have hm := (N51_1Fin.pr_law hi.h35 hK hw hu).1.fst
  replace hm : AEMeasurable (N33_1Rep.radialTarget K w u) (w.field K) := hm
  have hp := N60_2Fin.pathStep (N51_1Fin.diskLaw hi.h35) K w hK hw u hu
  have h1 := N57_2Fin.lift_meas (P := w.field K) hm.measurable_mk (by
    filter_upwards [hp, hm.ae_eq_mk] with g ⟨g4, _⟩ e
    rw [← e]; exact ⟨g4.whole, g4.gen⟩)
  refine h1.congr ?_
  filter_upwards [hp, hm.ae_eq_mk] with g ⟨g4, g5⟩ e
  rw [← e]; exact (N57_2Fin.trace_eq g4.whole g4.gen u g5).symm

/-- **The geometric banks are measurable** if their images are. -/
theorem banks_aem (hM : N65_4Fin.MeasStep) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : AEMeasurable (geometricBanks K w u) (w.field K) := by
  refine aemeasurable_pi_iff.2 fun s => N66_1Fin.inv_ae hu (hM K w u hK hw hu s) ?_
  filter_upwards [hi.fact_ae hK hw hu, hi.banks_ae hK hw hu, hi.bankMatch K w u hK hw hu] with g g1 g2 g3
  refine ⟨?_, g3 s⟩
  obtain ⟨h1, h2, h3⟩ := (joined_encloses g1.1).1.1 s
  rw [← g2.2] at h1 h2 h3
  refine ⟨h1, h2.trans g2.1.2.1, h3.trans g2.1.1.2.1, ?_⟩
  exact (N66_1Fin.out_cont hu).comp_continuousOn (g2.1.2.2.2.2.2.1.comp (N59_2Fin.continuous_run _).continuousOn fun t ht =>
    N47_2Fin.walk_closed s ⟨t, ht, rfl⟩)

/-- **The geometric banks**, for each branching word. -/
theorem lifted (hM : N65_4Fin.MeasStep) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : liftedGeometry K w u :=
  ⟨hi.banks_aem hM hK hw hu, hi.lift_aem hK hw hu, (hi.banks_ae hK hw hu).mono fun g hg =>
    ⟨hg.1, fun _ hZ => N66_1Fin.uniqueStep K w u g _ _ hu hZ hg.1⟩⟩

end Inp

/-- **`N67_1Fin.BankMatch`** from 35.3, 47.2, 50.2 (first clause, the input of 57.2) and 63.7. -/
theorem bankMatch_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) : N67_1Fin.BankMatch :=
  Inp.bankMatch ⟨h35, h47, h50, h63⟩

/-- **`N56_9Fin.Used66_3`** from the same nodes and two steps of 65.4. -/
theorem used66_3_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) (hS : N65_4Fin.StemStep)
    (hM : N65_4Fin.MeasStep) : N56_9Fin.Used66_3 := fun K w u hK hw hu => by
  have hi : Inp := ⟨h35, h47, h50, h63⟩
  refine ⟨hi.lifted hM hK hw hu, ?_⟩
  filter_upwards [hi.bankMatch K w u hK hw hu, hS K w u hK hw hu] with g g1 g2 s
  exact (congrArg (Curve.through · (frontier half)) (g1 s)).trans (g2 s)

end IGBlueprint.Lib.N66_3Fin
