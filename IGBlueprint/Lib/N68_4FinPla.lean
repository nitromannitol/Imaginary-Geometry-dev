import IGBlueprint.Lib.N68_4FinChn
import IGBlueprint.Lib.N68_4FinRev
import IGBlueprint.Lib.N68_4FinHig
import IGBlueprint.Lib.N49_5FinPth
import IGBlueprint.Lib.N68_3FinRot
import IGBlueprint.Lib.N48_3FinAsm
import IGBlueprint.Lib.N48_3FinEnd
import IGBlueprint.Lib.N49_1Fin

/-!
# Node 68.4, step `PlainStep`: the blocks of the plain filling along one branch

`off_clo`: a point which is visited once and lies outside a domain of the branch is off the closure of this domain, with one exception for each domain.
`brn_ae`: the plain filling has the structure `Brn` along the branch to a fixed target, over the rational times; the first cut is the half-plane itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (RT Ur Fine surv given_ac ct)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_2Fin (Aft)
open IGBlueprint.Lib.N36_2Fin (Open35_3 Shape Past Sv Cell exists_cell isClosed_past)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {A : Curve} {u : ℂ} {r : Radial}

/-- **Off the closure of a domain.** -/
theorem off_clo (h : Whole r) (hu : u ∈ H) (hA : Shape A) (hp : A.projectsTo half (pt u) (r.path.map (diskToHalf u))) (T : ℝ≥0) :
    ∃ s : ℝ, ∀ t ∈ one A, t ≠ s → A.run t ∉ Ur u r T → A.run t ∉ closure (Ur u r T) := by
  obtain ⟨s, hs, hn, e⟩ := (surv h hu hA.1 hA.2.2.2.1 hp).1 T
  have hC := isClosed_past A s
  have hc : Cell (Past A s) (pt u) (Ur u r T) := e ▸ exists_cell hC (N49_1Fin.mem_chalf hu) hn
  refine ⟨s, fun t ht hts h1 h2 => ?_⟩
  obtain ⟨t1, t2, t3⟩ := one_mem ht
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · have h3 : Ur u r T ⊆ A.run '' Icc s 1 := fun p hp' => by
      obtain ⟨p1, p2⟩ := hc.sub hp'
      have p3 : p ∈ A.trace := by rw [hA.2.2.2.1]; exact subset_closure p1
      obtain ⟨x, x2, rfl⟩ := p3
      refine ⟨x, ⟨?_, x2.2⟩, rfl⟩
      by_contra hx
      exact p2 ⟨x, ⟨x2.1, (not_le.1 hx).le⟩, rfl⟩
    obtain ⟨x, hx, ex⟩ := closure_minimal h3 (isCompact_Icc.image (N36_2Fin.cont A)).isClosed h2
    have := t3 x ⟨hs.1.trans hx.1, hx.2⟩ ex
    linarith [hx.1]
  · have h3 : A.run t ∉ Past A s := by
      rintro ⟨x, hx, ex⟩
      have := t3 x ⟨hx.1, hx.2.trans hs.2⟩ ex
      linarith [hx.2]
    have h4 := hc.eq_of hC (subset_closure t2) h3 h2
    have h5 := exists_cell hC (subset_closure t2) h3
    obtain ⟨N, -, n2, n3⟩ := h5.near
    exact h1 (h4 ▸ n3 ⟨n2, t2⟩)

/-- The rest of a generated branch. -/
theorem aft_ex {i : ℕ} (hG : AllGen r.W) (T : ℝ≥0) : ∃ r', Aft i r r' T := by
  refine ⟨{ r with W := fun t => r.W (T + t) + (2 * π - r.V i T), V := fun _ t => r.V i (T + t) + (2 * π - r.V i T) }, hG.cont, hG.gen0, fun t => ?_, fun _ => rfl, fun _ => rfl⟩
  have h1 := N68_3Fin.gen_turn (RadSew.continuous_shiftW hG.cont T) (t := t) (fun s _ => hG.gen T s) (2 * π - r.V i T)
  have e : (fun s => (2 * π - r.V i T) + RadSew.shiftW r.W T s) = fun s => r.W (T + s) + (2 * π - r.V i T) := funext fun s => add_comm _ _
  rwa [e] at h1

/-- The times of the cuts. -/
def Jr : Set ℝ≥0 := range fun q : ℚ => (q : ℝ).toNNReal

theorem Jr_countable : Jr.Countable := countable_range _

theorem zero_Jr : (0 : ℝ≥0) ∈ Jr := ⟨0, by simp⟩

/-- **Separated rational times are dense.** -/
theorem fine_dense (F : Fine u r) {a b : ℝ≥0} (hab : a < b) : ∃ T ∈ Jr, a < T ∧ T < b ∧ (⟨u, r, 1, T⟩ : OneCut).separated := by
  have hc : Continuous (N49_1Fin.gp r) := (F.cV 1).sub F.cW
  have h1 : ∃ t : ℝ, t ∈ Ioo (a : ℝ) b ∧ N49_1Fin.gp r t.toNNReal ∈ Ioo 0 (2 * π) := by
    by_contra hn
    push Not at hn
    have h2 := (ae_restrict_iff' measurableSet_Icc).1 (F.free b).1
    have h3 : volume (Ioo (a : ℝ) b) = 0 := measure_mono_null (fun t ht => fun h' : t ∈ Icc (0 : ℝ) b → N49_1Fin.gp r t.toNNReal ∈ Ioo 0 (2 * π) => hn t ht (h' ⟨a.2.trans ht.1.le, ht.2.le⟩)) h2
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
    have := NNReal.coe_lt_coe.2 hab
    linarith
  obtain ⟨t, ht, ht'⟩ := h1
  have hO : IsOpen (Ioo (a : ℝ) b ∩ (fun t : ℝ => N49_1Fin.gp r t.toNNReal) ⁻¹' Ioo 0 (2 * π)) :=
    isOpen_Ioo.inter (isOpen_Ioo.preimage (hc.comp continuous_real_toNNReal))
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hO ⟨t, ht, ht'⟩
  have q0 : (0 : ℝ) ≤ q := a.2.trans hq.1.1.le
  exact ⟨_, ⟨q, rfl⟩, NNReal.coe_lt_coe.1 (by rw [Real.coe_toNNReal _ q0]; exact hq.1.1), NNReal.coe_lt_coe.1 (by rw [Real.coe_toNNReal _ q0]; exact hq.1.2), hq.2⟩

/-- The first cut is separated. -/
theorem fine_zero (hu : u ∈ H) (F : Fine u r) : (⟨u, r, 1, 0⟩ : OneCut).separated := by
  have h1 := F.start
  have h2 := F.mark 0
  have h3 : cotInt (N49_1Fin.gp r) 0 = 0 := intervalIntegral.integral_same
  have h4 := N49_1Fin.arg_mem' hu
  show r.V 1 0 - r.W 0 ∈ Ioo 0 (2 * π)
  rw [h1, h2, h3]
  constructor <;> linarith [h4.1, h4.2]

/-- **At the first cut there is no winding near the ends.** -/
theorem zat_zero (hu : u ∈ H) (hA : Shape A) (sA : N36_2Fin.Sparse A) (hb : A.singleBlock (⟨u, r, 1, 0⟩ : OneCut).U) : Zat A u r 1 0 := by
  have e : (⟨u, r, 1, 0⟩ : OneCut).U = half := by
    show diskToHalf u '' (pt '' r.dom 0) = half
    rw [show r.dom 0 = D from N24_2Fin.dom_zero _, image_image]
    exact N49_1Fin.toHalf_D hu
  have h1 : closure (A.inRegion half) = Icc 0 1 := by
    refine Subset.antisymm (closure_minimal (fun t ht => ht.1) isClosed_Icc) (sA.2.trans (closure_mono fun t ht => ?_))
    exact ⟨(one_mem ht).1, (one_mem ht).2.1⟩
  rw [e] at hb
  have h2 : Icc (A.firstIn half) (A.lastIn half) = Icc 0 1 := hb.2.1.symm.trans h1
  have h3 : A.firstIn half ≤ A.lastIn half := nonempty_Icc.1 (h2 ▸ ⟨0, by simp⟩)
  obtain ⟨h4, h5⟩ := (Icc_subset_Icc_iff h3).1 h2.subset
  obtain ⟨h6, h7⟩ := (Icc_subset_Icc_iff (zero_le_one' ℝ)).1 h2.symm.subset
  unfold Zat
  rw [e, le_antisymm h6 h4, le_antisymm h5 h7]
  exact zer_all (shape_pth hA)

/-- The stop at a constant time. -/
theorem stop_const {P : Measure HField} (R : HField → Radial) (i : ℕ) (T : ℝ≥0) : radialStop P R i fun _ => T :=
  ⟨aemeasurable_const, fun t _ _ => by
    by_cases h : T ≤ t
    · exact ⟨univ, @MeasurableSet.univ _ (_), ae_of_all _ fun _ => iff_of_true h trivial⟩
    · exact ⟨∅, @MeasurableSet.empty _ (_), ae_of_all _ fun _ => iff_of_false h fun h => h⟩⟩

/-- The plain filling along the branch to `u`, with all that is used below. -/
structure Pln (A : Curve) (u : ℂ) (r : Radial) : Prop where
  shape : Shape A
  sparse : N36_2Fin.Sparse A
  whole : Whole r
  fine : Fine u r
  prj : A.projectsTo half (pt u) (r.path.map (diskToHalf u))
  brn : Brn A u r 1 Jr
  one : N36_2Fin.Once A u

/-- **Along the branch to a fixed target.** -/
theorem pln_ae (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h35 : Open35_3) {K : ℝ} (hK : narrow K) (hu : u ∈ H) :
    ∀ᵐ g ∂Word.bare.field K, Pln (N36_2Fin.plainFill K g) u (RT K u g) := by
  have S := N49_1Fin.steps36 h2 h3 h4 h35
  have h49 := N49_1Fin.of_steps36 S
  have hs := N49_1Fin.sortStep S
  have hf := N49_1Fin.fineStep h35
  have hw := N49_1Fin.wholeStep h35
  obtain ⟨hF, hso⟩ := hs K hK
  have hz := N48_3Fin.bare_zero hK (N48_3Fin.fill_dev hK.1 S.repaired)
  have hgood : ∀ᵐ g ∂Word.bare.field K, Shape (N36_2Fin.plainFill K g) ∧ N36_2Fin.Sparse (N36_2Fin.plainFill K g) ∧ (N36_2Fin.plainFill K g).times (pt 0) = {0} := by
    filter_upwards [hF.2.2.1, hso, hz] with g a1 a2 a3 using ⟨a1, a2.2, a3⟩
  have hcut : ∀ᵐ g ∂Word.bare.field K, ∀ q : ℚ, (ct K u g (q : ℝ).toNNReal).separated →
      N49_1Fin.resolves (ct K u g (q : ℝ).toNNReal) K g (N36_2Fin.plainFill K g) ∧ (Shape (N36_2Fin.plainFill K ((ct K u g (q : ℝ).toNNReal).field K g)) ∧
        N36_2Fin.Sparse (N36_2Fin.plainFill K ((ct K u g (q : ℝ).toNNReal).field K g)) ∧ (N36_2Fin.plainFill K ((ct K u g (q : ℝ).toNNReal).field K g)).times (pt 0) = {0}) := by
    refine ae_all_iff.2 fun q => ?_
    obtain ⟨a1, a2⟩ := h49 K u (fun _ => (q : ℝ).toNNReal) hK hu (stop_const _ _ _)
    exact ae_imp_of_ae_restrict (a2.and (given_ac a1 hgood))
  obtain ⟨z, hzi, i, rfl⟩ := N49_2Fin.exists_inHalf_mem hu
  filter_upwards [hgood, hcut, hf K hK _ hu, (hw K hK _ hu).2, N49_5Fin.whole_ae h35 hK (N36_2Fin.bare_branching hK.1) hu,
    hF.2.2.2.1 _ (N49_1Fin.mem_chalf hu), hF.2.2.2.2 z hzi] with g ⟨a1, a2, _⟩ a3 a4 a5 a6 a7 a8
  rw [N49_1Fin.branch_pt hu] at a7
  refine ⟨a1, a2, a5, a4, a7, ⟨a1.2.2.2.1.le, a2.2, hu, a4.cW, a4.cV 1, a6.2.1.gen0, ?_, fun a b => fine_dense a4⟩, a8.1 i⟩
  rintro _ ⟨q, rfl⟩ hq
  obtain ⟨b1, b2, b3, b4⟩ := a3 q hq
  obtain ⟨-, -, -, -, -, -, c1, c2⟩ := b1
  exact ⟨c1, lif_of (a4.cu hu hq) a1 a2 b2 b3 b4 c1 c2, aft_ex a6.2.1 _⟩

end IGBlueprint.Lib.N68_4Fin
