import IGBlueprint.Lib.N49_2FinLaw
import IGBlueprint.Lib.N49_2FinCut
import IGBlueprint.Lib.N49_1FinMrv

/-!
# Node 49.2: the word of the root as one function of the angle

`fw s K w p`: the word with the tip `w` and the five marks `p`; only the mark of the root has a weight. Each cut of the branch has this form
(`atCut_rc`). `rk_eq`: the constant of the target is the constant `cq K` of node 49.1, for each side and each target. `RRm`: the branch as one
measurable function of the target and of the field. `scaleR`: the step `ScaleR`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh dh_mem one_sub_ne)
open IGBlueprint.Lib.N49_1Fin (cq tc_const sn sn_mem sn_eq meas_sn dtf meas_dtf dtf_eq dh_diff lift1 tw harm_tw)

variable {K : ℝ} {s : Side} {v : ℂ}

theorem sel_left (a b : ℝ) : Side.left.select a b = a := rfl
theorem sel_right (a b : ℝ) : Side.right.select a b = b := rfl

/-- The word of a cut. -/
def fw (s : Side) (K w : ℝ) (p : ℕ → ℝ) : CircleWord :=
  ⟨w, [(p 0, 0, 0), (p 1, s.select 0 (K - 6), 0), (p 2, 0, 0), (p 3, s.select (K - 6) 0, 0), (p 4, 0, 0)]⟩

/-- The marks at the time zero. -/
def pts (α : ℝ) (i : ℕ) : ℝ := if i ≤ 1 then 2 * α else if i = 2 then 2 * π else 2 * α + 2 * π

theorem rc_eq (α K : ℝ) (s : Side) : rc α K s = fw s K (2 * α) (pts α) := by unfold rc fw pts; simp

theorem pts_ix (α : ℝ) (s : Side) : pts α (ix s) = 2 * α + s.select (2 * π) 0 := by cases s <;> simp [pts, ix, Side.select]

theorem atCut_fw (r : Radial) (t : ℝ≥0) (w : ℝ) (p : ℕ → ℝ) : r.atCut (fw s K w p) t = fw s K (r.W t) (fun i => r.V i t) := rfl

theorem atCut_rc (r : Radial) (t : ℝ≥0) (α : ℝ) : r.atCut (rc α K s) t = fw s K (r.W t) (fun i => r.V i t) := rfl

/-- The mark of the root in the word. -/
def fi (s : Side) (K w : ℝ) (p : ℕ → ℝ) : (fw s K w p).Idx := ⟨ix s, by cases s <;> simp [ix, fw, Side.select]⟩

theorem sum_fw (s : Side) (K w : ℝ) (p : ℕ → ℝ) (f : (fw s K w p).Idx → ℝ) :
    ∑ i, (fw s K w p).ρ i * f i = (K - 6) * f (fi s K w p) := by
  have h : ∑ i, (fw s K w p).ρ i * f i = 0 * f ⟨0, by simp [fw]⟩ + s.select 0 (K - 6) * f ⟨1, by simp [fw]⟩ + 0 * f ⟨2, by simp [fw]⟩ +
      s.select (K - 6) 0 * f ⟨3, by simp [fw]⟩ + 0 * f ⟨4, by simp [fw]⟩ := Fin.sum_univ_five (M := ℝ) _
  rw [h]
  cases s
  · show 0 * _ + 0 * _ + 0 * _ + (K - 6) * _ + 0 * _ = (K - 6) * f ⟨3, _⟩; ring
  · show 0 * _ + (K - 6) * _ + 0 * _ + 0 * _ + 0 * _ = (K - 6) * f ⟨1, _⟩; ring

theorem turns_fw (w : ℝ) (p : ℕ → ℝ) (i : (fw s K w p).Idx) : (fw s K w p).offset i = 0 := by
  have : (fw s K w p).turns i = 0 := by
    obtain ⟨i, hi⟩ := i
    simp only [fw, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  unfold CircleWord.offset; rw [this]; simp

theorem gap_fi (w : ℝ) (p : ℕ → ℝ) : (fw s K w p).gap (fi s K w p) = p (ix s) - w := by
  unfold CircleWord.gap
  rw [turns_fw, add_zero]
  cases s <;> rfl

theorem gap_path (r : Radial) (w : ℝ) (p : ℕ → ℝ) : r.gap (fw s K w p) (fi s K w p) = gq (ix s) r := by
  funext t
  show r.V (ix s) t + (fw s K w p).offset _ - r.W t = r.V (ix s) t - r.W t
  rw [turns_fw, add_zero]

theorem live_fw (hK : 4 < K) (w : ℝ) (p : ℕ → ℝ) : ¬(fw s K w p).killed := by
  have key : ∀ x, -2 < (fw s K w p).atGap x := fun x => by
    have h1 : (fw s K w p).atGap x = ∑ i, (fw s K w p).ρ i * (if (fw s K w p).gap i = x then 1 else 0) :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h1, sum_fw]
    split_ifs <;> linarith
  rintro (h | h)
  · exact absurd h (not_le.2 (key _))
  · exact absurd h (not_le.2 (key _))

/-- **The mean of the word of a cut** is the one of the word of node 49.1. -/
theorem harm_fw (C w : ℝ) (p : ℕ → ℝ) (v₀ v₂ : ℝ) (z : ℂ) :
    (fw s K w p).harmonic K C z = (tw w v₀ (p (ix s)) v₂ K).harmonic K C z := by
  rw [harm_tw]
  unfold CircleWord.harmonic
  have h1 := sum_fw s K w p (fun i => (fw s K w p).v i)
  have h2 : ∑ i, (fw s K w p).ρ i / Real.sqrt K * (1 - z * cis (-(fw s K w p).v i)).arg =
      ∑ i, (fw s K w p).ρ i * ((1 - z * cis (-(fw s K w p).v i)).arg / Real.sqrt K) := Finset.sum_congr rfl fun i _ => by ring
  have h3 : (fw s K w p).v (fi s K w p) = p (ix s) := by cases s <;> rfl
  rw [h1, h2, sum_fw, h3]
  show C - (w + _) / _ - _ * (1 - z * cis (-w)).arg - _ = _
  ring

/-- **The constant does not depend on the side and on the target.** -/
theorem rk_eq (hK : narrow K) (s : Side) (hv : v ∈ H) : rk K s v = cq K := by
  have h0 : 0 < K := by linarith [hK.1]
  rw [← tc_const hK.1 (N49_1Fin.arg_mem hv)]
  have hm : (s.rootWord K).mean K v = lam K * (1 + s.select 0 (K - 6)) + (-lam K * (1 + s.select (K - 6) 0) -
      lam K * (1 + s.select 0 (K - 6))) * (v.arg / π) := by
    have := N9_5Fin.mean_adj K (s.select (K - 6) 0) (s.select 0 (K - 6)) (x := v) hv
    cases s <;> exact this
  show (s.rootWord K).mean K v - chi K * (π / 2) - ((s.rootWord K).circular K v).harmonic K 0 0 = _
  rw [circR hK, rc_eq, harm_fw 0 _ _ 0 0, harm_tw, hm]
  unfold N36_2Fin.Rad.tc
  rw [N36_2Fin.Rad.harm_cw, pts_ix]
  simp only [zero_mul, sub_zero, Complex.arg_one, mul_zero]
  have h2 := (Real.sqrt_pos.2 h0).ne'
  have h3 := Real.pi_pos.ne'
  rw [show lam K = π / Real.sqrt K from rfl]
  cases s
  · simp only [sel_left]; field_simp; ring
  · simp only [sel_right]; field_simp; ring

/-- The branch without the constant of the target. -/
theorem RR_eq' (hK : narrow K) (s : Side) (hv : v ∈ H) (g : HField) :
    RR K s v g = IGBlueprint.jointDisk K 0 ((cq K, rc v.arg K s), diskTargetField K v g) := by rw [RR_eq hK, rk_eq hK s hv]

/-! ### Measurability -/

theorem meas_rc (K : ℝ) (s : Side) : Measurable fun α : ℝ => rc α K s := by
  have hl : Measurable fun α : ℝ => (rc α K s).data := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
    rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun i => ?_)
    have a1 : Measurable fun α : ℝ => 2 * α := by fun_prop
    have a2 : Measurable fun α : ℝ => 2 * α + 2 * π := by fun_prop
    rcases i with _ | _ | _ | _ | _ | i
    · exact RMk.measurable_some' (a1.prodMk measurable_const)
    · exact RMk.measurable_some' (a1.prodMk measurable_const)
    · exact measurable_const
    · exact RMk.measurable_some' (a2.prodMk measurable_const)
    · exact RMk.measurable_some' (a2.prodMk measurable_const)
    · exact measurable_const
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 ((by fun_prop : Measurable fun α : ℝ => 2 * α).prodMk hl)

/-- The branch as one function of the target and of the field. -/
def RRm (K : ℝ) (s : Side) (p : ℂ × HField) : Radial :=
  IGBlueprint.jointDisk K 0 ((cq K, rc (sn p.1).arg K s), diskTargetField K (sn p.1) p.2)

theorem meas_RRm (hK : 0 < K) (s : Side) : Measurable (RRm K s) := by
  have h0 : Measurable (IGBlueprint.jointDisk K 0) := (jointDisk_spec (K := K) (b := 0) hK).1
  have h1 : Measurable fun p : ℂ × HField => (sn p.1).arg := Complex.measurable_arg.comp (meas_sn.comp measurable_fst)
  have h2 : Measurable fun p : ℂ × HField => diskTargetField K (sn p.1) p.2 := by
    have h := (meas_dtf K).comp (measurable_swap (α := ℂ) (β := HField))
    exact h
  have h5 : Measurable fun p : ℂ × HField => rc (sn p.1).arg K s := (meas_rc K s).comp h1
  have h6 : Measurable fun p : ℂ × HField => ((cq K, rc (sn p.1).arg K s), diskTargetField K (sn p.1) p.2) :=
    (measurable_const.prodMk h5).prodMk h2
  exact h0.comp h6

theorem RRm_eq (hK : narrow K) (s : Side) (hv : v ∈ H) (g : HField) : RRm K s (v, g) = RR K s v g := by
  rw [RR_eq' hK s hv]; unfold RRm; simp only [sn_eq hv]

/-! ### The change of the scale -/

theorem dtf_scale (K : ℝ) (hv : v ∈ H) {t : ℝ} (ht : 0 < t) (g : HField) :
    diskTargetField K v (scaleField t g) = diskTargetField K ((t:ℂ) * v) g := by
  have ht1 : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hpts : points dWin = D := N33_1Fin.points_dWin
  rw [dtf_eq, dtf_eq]
  have hm : MapsTo (fun z : ℂ => (t:ℂ) * z) H H := fun z hz => by
    show 0 < ((t:ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos ht hz
  have e := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := dWin) (f := fun z : ℂ => (t:ℂ) * z) (a := 0)
    ((differentiable_const _).mul differentiable_id).differentiableOn (fun z _ w _ e => mul_left_cancel₀ ht1 e) hm continuousOn_const
    (g := dh v) (hpts ▸ dh_diff) (hpts ▸ N33_1Fin.injOn_dh hv) (hpts ▸ fun z hz => dh_mem hv hz) (hpts ▸ lift1 K) g
  refine e.trans (N14_1.pullAdd_congrOn (fun z _ => ?_) (fun z _ => by simp) g)
  show (t:ℂ) * dh v z = dh (t*v) z
  unfold dh
  rw [show star ((t:ℂ) * v) = t * star v by simp]; ring

/-- **The step `ScaleR`.** -/
theorem scaleR : ScaleR := fun K s hK v hv t ht g => by
  have ha : ((t:ℂ) * v).arg = v.arg := Complex.arg_real_mul v ht
  have hsv : ((t:ℂ) * v) ∈ H := by
    show 0 < ((t:ℂ) * v).im
    rw [Complex.im_ofReal_mul]; exact mul_pos ht hv
  rw [RR_eq' hK s hv, RR_eq' hK s hsv, ha, dtf_scale K hv ht]

end IGBlueprint.Lib.N49_2Fin
