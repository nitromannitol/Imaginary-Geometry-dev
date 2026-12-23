import IGBlueprint.Lib.N62_3FinDefs
import IGBlueprint.Lib.N62_1Fin
import IGBlueprint.Lib.N61_2FinAng
import IGBlueprint.Lib.N49_2FinLwS
import IGBlueprint.Lib.N49_2FinEnd
import IGBlueprint.Lib.N54_1FinHit
import IGBlueprint.Lib.N51_3FinBra
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N42_1FinWorks
import IGBlueprint.Lib.N43_3FinSym

/-!
# Node 62.3: the rooted branch meets the line in a null set, and the banks lie on the branch

`clear_of`: the image of a disk path with a null set on the circle contains no real interval. `lineStep`, `bankStep`: the two steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin (bk bk_mem)
open IGBlueprint.Lib.N51_3Fin (trace_map)

theorem I_mem : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp

/-- The trace of a rooted branch which comes from the disk path `A`. -/
def Over (v : ℂ) (A X : Curve) : Prop := X.trace = exchange '' (diskToHalf v '' A.trace)

theorem over_map {v : ℂ} (hv : v ∈ H) (A : Curve) : Over v A ((A.map (diskToHalf v)).map (rootMap 0)) := by
  have h1 : rootMap 0 = exchange := by
    show translate ((0:ℝ) : ℂ) ∘ exchange = _
    rw [N42_1Fin.translate_zero, Function.id_comp]
  unfold Over
  rw [h1, trace_map N17_2Rev.continuous_exchange, trace_map (N59_2Fin.continuous_diskToHalf v hv)]

/-- Only points of the circle go to the line. -/
theorem circle_of_real {v : ℂ} (hv : v ∈ H) {x : Sph} {y : ℝ} (h : diskToHalf v x = realPt y) : x ∈ unitCircle := by
  have hp : 0 < v.im := hv
  induction x using OnePoint.rec with
  | infty =>
    have h1 : star v = (y : ℂ) := OnePoint.coe_injective h
    have h2 := congrArg Complex.im h1
    simp at h2
    exact absurd h2 hp.ne'
  | coe z =>
    have h1 : (if z = 1 then pole else pt ((v-z*star v)/(1-z))) = realPt y := h
    by_cases hz : z = 1
    · rw [ite_eq_left hz] at h1
      exact absurd h1.symm (OnePoint.coe_ne_infty _)
    rw [ite_eq_right hz] at h1
    have h2 : (v-z*star v)/(1-z) = (y : ℂ) := OnePoint.coe_injective h1
    rw [div_eq_iff (sub_ne_zero.2 (Ne.symm hz))] at h2
    have h3 : v - y = z * star (v - y) := by
      rw [star_sub, show star (y : ℂ) = y from Complex.conj_ofReal y]
      linear_combination h2
    have h4 : v - y ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this; exact hp.ne' this
    have h5 : ‖z‖ = 1 := by
      have h6 := congrArg norm h3
      rw [norm_mul, norm_star] at h6
      exact (mul_right_cancel₀ (norm_ne_zero_iff.2 h4) (by rw [one_mul]; exact h6)).symm
    exact ⟨z, mem_sphere_zero_iff_norm.2 h5, rfl⟩

theorem circle_disc {x : Sph} (h : x ∈ unitCircle) : x ∈ closure disc := by
  obtain ⟨z, hz, h1⟩ := h
  have h2 : ‖z‖ ≤ 1 := (mem_sphere_zero_iff_norm.1 hz).le
  rw [← h1]
  exact N47_2Fin.mem_cdisc.2 h2

/-- **No interval of the line.** -/
theorem clear_of {v : ℂ} (hv : v ∈ H) {A X : Curve} (hX : Over v A X) (hN : circleNull (A.trace ∩ unitCircle)) : Clear X := by
  intro l r hlr hsub
  have h1 := N61_2Fin.null_line hv hN
  set E := {x : ℝ | roundIn v (realPt x) ∈ A.trace ∩ unitCircle} with hE
  have h2 : Ioo l r \ {0} ⊆ (fun t : ℝ => -t⁻¹) '' (E \ {0}) := by
    rintro t ⟨ht, ht0⟩
    have ht0 : t ≠ 0 := ht0
    have h0 : realPt t ∈ X.trace := hsub ⟨t, ht, rfl⟩
    rw [show X.trace = _ from hX] at h0
    obtain ⟨_, ⟨x, hx, rfl⟩, h3⟩ := h0
    have h4 : diskToHalf v x = realPt (-t⁻¹) := by
      rw [← N43_3Fin.exchange_realPt ht0, ← h3, N3_2.exchange_exchange]
    have h5 := circle_of_real hv h4
    have h6 : x ∈ closure disc := circle_disc h5
    refine ⟨-t⁻¹, ⟨?_, neg_ne_zero.2 (inv_ne_zero ht0)⟩, by simp⟩
    show roundIn v (realPt (-t⁻¹)) ∈ A.trace ∩ unitCircle
    rw [← h4, N47_2Fin.roundIn_dth hv h6]
    exact ⟨hx, h5⟩
  have h3 : volume (Ioo l r \ {0}) = 0 := by
    refine measure_mono_null h2 (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (fun t ht => ?_)
      (measure_mono_null sdiff_subset h1))
    exact (differentiableAt_inv (show t ≠ 0 from ht.2)).neg.differentiableWithinAt
  rw [measure_sdiff_null Real.volume_singleton, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
  linarith

/-! ### The root word -/

theorem narrow_K : narrow (16/3) := by constructor <;> norm_num

theorem bk_eq (u : ℂ) : bk 0 u = -u⁻¹ := by unfold bk; simp

theorem neg_inv_mem {u : ℂ} (hu : u ∈ H) : -u⁻¹ ∈ H := bk_eq u ▸ bk_mem hu 0

theorem range_root : (Side.right.rootWord (16/3)).returnRange (16/3) := by
  refine ⟨(N49_2Fin.word_ok (s := .right) narrow_K).1.1, fun s t ht => ?_⟩
  rw [show Side.right.rootWord (16/3) = Word.adjacent 0 (16/3-6) from rfl, N15_2.cum_adj _ _ s ht]
  have e1 : crit (16/3) = -4/3 := by unfold crit; norm_num
  have e2 : avoid (16/3) = 2/3 := by unfold avoid; norm_num
  rw [e1, e2]
  cases s
  · show (0:ℝ) ∈ _; constructor <;> norm_num
  · show (16/3-6:ℝ) ∈ _; constructor <;> norm_num

theorem law_line : HasLawOn cornerLaw (rootSigned (16/3) 0) ((Side.right.rootWord (16/3)).field (16/3)) :=
  N49_2Fin.law_root (s := .right) (by norm_num) 0

/-! ### The wording -/

theorem over_branch (K : ℝ) (s : Side) {u : ℂ} (hu : u ∈ H) (h : HField) :
    Over (-u⁻¹) (N56_9Fin.radialPath K (s.rootWord K) (-u⁻¹) (rootSigned K 0 h)) (rootBranch K s 0 (pt u) h) := by
  have hv : bk 0 u ∈ H := bk_mem hu 0
  show Over _ _ ((N49_2Fin.targetBranch K (s.rootWord K) (rootBack 0 (pt u)) (rootSigned K 0 h)).map (rootMap 0))
  rw [N49_2Fin.rootBack_pt 0 hu, N49_2Fin.branch_int hv, bk_eq]
  exact over_map (neg_inv_mem hu) _

/-- **The rooted branch contains no real interval.** -/
theorem lineStep : LineStep := by
  have hv := neg_inv_mem I_mem
  have h1 := N62_1Fin.circleStep _ narrow_K _ range_root _ hv
  rw [← law_line.2] at h1
  filter_upwards [ae_of_ae_map law_line.1 h1] with h hh
  exact clear_of hv (over_branch _ .right I_mem h) hh

/-- The trace of the projection of a part of the lift. -/
theorem bank_of {u : ℂ} (hu : u ∈ H) {A X Y : Curve} (hX : X.liftsFrom u A) (hY : Y.trace ⊆ X.trace) :
    (Y.map (coverOut u)).trace ⊆ exchange '' (diskToHalf u '' A.trace) := by
  obtain ⟨-, -, -, -, hc, hA⟩ := hX
  have h1 : ContinuousOn (coverOut u) X.trace :=
    (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u hu)).comp_continuousOn hc
  rw [N54_1Fin.trace_map_on (h1.mono hY), ← hA, N54_1Fin.trace_map_on hc]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨_, ⟨x, hY hx, rfl⟩, rfl⟩, rfl⟩

/-- **The banks lie on the branch.** -/
theorem bankStep : BankStep := fun K s u h hu hZ t => by
  have h1 : properShape K (s.rootWord K) (-u⁻¹) (rootSigned K 0 h) (geometricBanks K (s.rootWord K) (-u⁻¹) (rootSigned K 0 h)) :=
    Classical.epsilon_spec hZ
  rw [show (rootBranch K s 0 (pt u) h).trace = _ from over_branch K s hu h]
  exact bank_of (neg_inv_mem hu) h1.1 (h1.2.2.2.2.1.1.2.2.2.2.2.2.1 t).1

end IGBlueprint.Lib.N62_3Fin
