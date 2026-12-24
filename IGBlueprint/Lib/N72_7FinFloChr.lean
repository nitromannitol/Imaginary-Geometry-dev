import IGBlueprint.Lib.N72_7FinFloUni
import IGBlueprint.Lib.N72_3FinRooNeb

/-!
# Node 72.7, `OnceStep`: the accesses of the free line

`char_acc`: a free point has a characteristic, whose value is the point itself at all times. `window`: while the point `e` is free all real values of the path are in `(e, e + 1)`.
`arc`: an unvisited arc with one free end is free. `acc`: the access of a free point, and the real values below it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep coverStep_im coverInv_step coverStep_deck back_integral continuousOn_backre shiftW_zero)
open IGBlueprint.Lib.N47_2Fin (IsChar cont_real)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_order)
open IGBlueprint.Lib.N72_7Fin.Flk (Free under tip_cv)

variable {r : Radial} {W : Angle}

/-- What is used of the path. -/
structure Rg (r : Radial) : Prop where
  gen : AllGen r.W
  force : ForceEq r.W r.oneGap
  zero : r.oneGap 0 = 0

theorem deck (hA : AllGen W) (t : ℝ≥0) (x : ℝ) (n : ℤ) : radialCoverInv W t ((x + 2 * π * n : ℝ) : ℂ) = radialCoverInv W t x + 2 * π * n := by
  have := (radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.2 (x : ℂ) n
  rw [← this]; push_cast; rfl

theorem line_cont (hA : AllGen W) (t : ℝ≥0) : Continuous fun x : ℝ => radialCoverInv W t x :=
  continuousOn_univ.1 ((radialCoverInv_spec hA.cont (hA.gen0 t)).1.comp Complex.continuous_ofReal.continuousOn fun x _ => by simp)

/-- **A backward flow which stays on the line, off the driver, is a characteristic.** -/
theorem char_back (hA : AllGen W) (s : ℝ≥0) (y : ℝ)
    (h : ∀ u ∈ Icc (0 : ℝ) s, (coverStep W u.toNNReal s y).im = 0 ∧ (coverStep W u.toNNReal s y).re - W u.toNNReal ∈ Ioo 0 (2 * π)) :
    IsChar W 0 s fun u => (coverStep W u.toNNReal s y).re := by
  let p : ℝ → ℝ := fun u => (coverStep W u.toNNReal s y).re
  have hpc : ContinuousOn p (Icc 0 (s : ℝ)) := continuousOn_backre hA s y le_rfl
  have hint : ∀ u ∈ Icc (0 : ℝ) s, p u = p 0 + ∫ v in (0 : ℝ)..u, Real.cot ((p v - W v.toNNReal) / 2) := fun u hu => by
    have hsub : Icc 0 u ⊆ Icc (0 : ℝ) s := Icc_subset_Icc_right hu.2
    have h := back_integral hA s y le_rfl hu.1 hu.2 (fun v hv => (h v (hsub hv)).1) fun v hv => (h v (hsub hv)).2
    show (coverStep W u.toNNReal s y).re = (coverStep W (0 : ℝ).toNNReal s y).re + ∫ v in (0 : ℝ)..u, Real.cot (((coverStep W v.toNNReal s y).re - W v.toNNReal) / 2)
    rw [h]; ring
  have hsep : ∀ x ∈ Icc (0 : ℝ) s, Real.sin ((p x - W x.toNNReal) / 2) ≠ 0 := fun x hx =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(h x hx).2.1]) (by linarith [(h x hx).2.2])).ne'
  have hcc : ContinuousOn (fun v => Real.cot ((p v - W v.toNNReal) / 2)) (Icc 0 (s : ℝ)) :=
    SW.continuousOn_zc hpc (cont_real hA.cont).continuousOn hsep
  exact fun x hx => ⟨((SW.hasDerivWithinAt_integral_Icc hcc hx).const_add (p 0)).congr_of_mem hint hx, (h x hx).2⟩

/-- **The characteristic of a free point**, with its values. (ADAPTED COPY of `N38_3Fin.alive_of_closure`.) -/
theorem char_acc (hA : AllGen W) {s : ℝ≥0} {β : ℝ} (hβ : β - W 0 ∈ Ioo 0 (2 * π)) (hno : ∀ u ≤ s, radialTip W u ≠ cis β)
    (hcl : cis β ∈ closure (radialDomain W s)) : ∃ θ : ℝ → ℝ, θ 0 = β ∧ IsChar W 0 s θ ∧ ∀ u : ℝ≥0, u ≤ s → radialCoverInv W u (θ u) = (β : ℂ) := by
  have hpi := Real.pi_pos
  obtain ⟨y, hy⟩ := N28_2P10.exists_access hA hcl
  let p : ℝ → ℝ := fun u => (coverStep W u.toNNReal s y).re
  have hle : ∀ u ∈ Icc (0 : ℝ) s, u.toNNReal ≤ s := fun u hu => Real.toNNReal_le_iff_le_coe.2 hu.2
  have hval : ∀ u ∈ Icc (0 : ℝ) s, radialCoverInv W u.toNNReal (coverStep W u.toNNReal s y) = (β : ℂ) :=
    fun u hu => by rw [← coverInv_step hA (hle u hu) (by simp), hy]
  have hreal : ∀ u ∈ Icc (0 : ℝ) s, (coverStep W u.toNNReal s y).im = 0 := fun u hu =>
    N28_2P10.real_of_value hA (coverStep_im hA (by simp)) (hval u hu)
  have hcoe : ∀ u ∈ Icc (0 : ℝ) s, coverStep W u.toNNReal s y = (p u : ℂ) :=
    fun u hu => Complex.ext (by simp [p]) (by simpa using hreal u hu)
  have hp0 : p 0 = β := by
    have h1 : coverStep W (0 : ℝ).toNNReal s y = β := by
      rw [← hy]; unfold coverStep; rw [Real.toNNReal_zero, shiftW_zero, tsub_zero]
    show (coverStep W (0 : ℝ).toNNReal s y).re = β
    rw [h1, Complex.ofReal_re]
  have hne : ∀ u ∈ Icc (0 : ℝ) s, ∀ k : ℤ, p u - W u.toNNReal ≠ 2 * π * k := by
    intro u hu k h
    have h1 := hval u hu
    rw [hcoe u hu, show p u = W u.toNNReal + 2 * π * k by linarith, deck hA] at h1
    change radialCoverTip W u.toNNReal + 2 * π * k = _ at h1
    refine hno u.toNNReal (hle u hu) ?_
    rw [← radialCoverTip_exp hA.cont (hA.gen0 _), N23_1Fin.cis_eq_exp]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
    rw [show radialCoverTip W u.toNNReal = (β : ℂ) - 2 * π * k by linear_combination h1]
    push_cast; ring
  have hpc : ContinuousOn p (Icc 0 (s : ℝ)) := continuousOn_backre hA s y le_rfl
  have hgc : ContinuousOn (fun u => p u - W u.toNNReal) (Icc 0 (s : ℝ)) := hpc.sub (cont_real hA.cont).continuousOn
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) s := ⟨le_rfl, s.2⟩
  have e0 : p 0 - W (0 : ℝ).toNNReal = β - W 0 := by rw [hp0, Real.toNNReal_zero]
  have hin : ∀ u ∈ Icc (0 : ℝ) s, p u - W u.toNNReal ∈ Ioo 0 (2 * π) := fun u hu => by
    have hsub : Icc 0 u ⊆ Icc (0 : ℝ) s := Icc_subset_Icc_right hu.2
    constructor
    · by_contra! h
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hu.1 (hgc.mono hsub) ⟨h, by rw [e0]; exact hβ.1.le⟩
      exact hne x (hsub hx) 0 (he.trans (by simp))
    · by_contra! h
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc hu.1 (hgc.mono hsub) ⟨by rw [e0]; exact hβ.2.le, h⟩
      exact hne x (hsub hx) 1 (he.trans (by simp))
  refine ⟨p, hp0, char_back hA s y fun u hu => ⟨hreal u hu, hin u hu⟩, fun u hu => ?_⟩
  have hu' : (u : ℝ) ∈ Icc (0 : ℝ) s := ⟨u.2, NNReal.coe_le_coe.2 hu⟩
  have := hval u hu'
  rw [hcoe u hu', Real.toNNReal_coe] at this
  exact this

theorem cis_turn (x : ℝ) (n : ℤ) : cis (x + 2 * π * n) = cis x := by
  rw [N23_1Fin.cis_eq_exp, N23_1Fin.cis_eq_exp]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩

/-- The characteristic of a free point `φ` of the lap. -/
theorem char_free (hA : AllGen r.W) {s : ℝ≥0} {φ : ℝ} (hφ : φ ∈ Ioo (-1 : ℝ) 0) (hf : Free r s φ) :
    ∃ θ : ℝ → ℝ, θ 0 = r.W 0 + 2 * π * φ + 2 * π ∧ IsChar r.W 0 s θ ∧ ∀ u : ℝ≥0, u ≤ s → radialCoverInv r.W u (θ u) = ((r.W 0 + 2 * π * φ + 2 * π : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  have e : cis (r.W 0 + 2 * π * φ + 2 * π) = cis (r.W 0 + 2 * π * φ) := by simpa using cis_turn (r.W 0 + 2 * π * φ) 1
  refine char_acc hA (by constructor <;> nlinarith [hφ.1, hφ.2]) (fun u hu h => hf.2 ⟨u, ⟨bot_le, hu⟩, h.trans e⟩) (by rw [e]; exact hf.1)

/-- **While `e` is free all real values of the path are in `(e, e + 1)`.** -/
theorem window (hA : AllGen r.W) {s : ℝ≥0} {e : ℝ} (he : e ∈ Ioo (-1 : ℝ) 0) (hf : Free r s e) {t : ℝ≥0} (ht : t ≤ s) {v : ℝ} (hv : cv r t = v) :
    e < v ∧ v < e + 1 := by
  have hp := Real.pi_pos
  obtain ⟨θ, -, h1, h2⟩ := char_free hA he hf
  have h3 := (h1 t ⟨t.2, NNReal.coe_le_coe.2 ht⟩).2
  rw [Real.toNNReal_coe] at h3
  have h4 : radialCoverInv r.W t (r.W t) = ((r.W 0 + 2 * π * v : ℝ) : ℂ) := by
    show radialCoverTip r.W t = _
    rw [tip_cv, hv]; push_cast; rfl
  have h5 := h2 t ht
  have h6 : radialCoverInv r.W t ((θ t - 2 * π : ℝ) : ℂ) = ((r.W 0 + 2 * π * e : ℝ) : ℂ) := by
    have := deck hA t (θ t) (-1)
    rw [show θ t - 2 * π = θ t + 2 * π * ((-1 : ℤ) : ℝ) by push_cast; ring, this, h5]; push_cast; ring
  have hne : ∀ n : ℤ, v ≠ e + n := fun n hn => hf.2 ⟨t, ⟨bot_le, ht⟩, by
    show radialTip r.W t = _
    rw [← radialCoverTip_exp hA.cont (hA.gen0 t), tip_cv, hv, ← cis_turn _ n, N23_1Fin.cis_eq_exp, hn]; push_cast; ring_nf⟩
  constructor
  · by_contra! h
    have h7 : v < e := lt_of_le_of_ne h (by simpa using hne 0)
    have := back_order hA h4 h6 (by nlinarith)
    linarith [h3.2]
  · by_contra! h
    have h7 : e + 1 < v := lt_of_le_of_ne h (by simpa using (hne 1).symm)
    have := back_order hA h5 h4 (by nlinarith)
    linarith [h3.1]

/-- An arc without points of the past, one end of which is free, is free. -/
theorem arc (hA : AllGen r.W) {s : ℝ≥0} {a b : ℝ} (hf : Free r s a) (hno : ∀ φ ∈ Icc a b, cis (r.W 0 + 2 * π * φ) ∉ r.trace s) :
    ∀ φ ∈ Icc a b, Free r s φ := by
  have hc : Continuous fun φ : ℝ => cis (r.W 0 + 2 * π * φ) := by unfold cis; fun_prop
  have hK : IsClosed (r.trace s) := (isCompact_Icc.image hA.tip0).isClosed
  set S : Set ℝ := (fun φ : ℝ => cis (r.W 0 + 2 * π * φ)) ⁻¹' closure (r.dom s)
  have hS : IsClosed S := isClosed_closure.preimage hc
  have hsub : Icc a b ⊆ S := by
    refine (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hf.1 fun x hx => ?_
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ (hno x (Ico_subset_Icc_self hx.2))
    have hD : r.dom s = connectedComponentIn (D \ r.trace s) 0 := (hA.gen0 s).2.2.2.2.2
    have h3 : ball (cis (r.W 0 + 2 * π * x)) δ ∩ D ⊆ r.dom s := by
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hx.1 _ isOpen_ball (mem_ball_self hδ)
      have hwD : w ∈ D := RadSew.radialDomain_subset_D hw'
      have h4 : IsPreconnected (ball (cis (r.W 0 + 2 * π * x)) δ ∩ D) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      have h5 := h4.subset_connectedComponentIn (F := D \ r.trace s) ⟨hw, hwD⟩ fun z hz => ⟨hz.2, hb hz.1⟩
      rw [hD] at hw' ⊢
      rwa [connectedComponentIn_eq hw']
    refine mem_nhdsWithin_of_mem_nhds (mem_of_superset (hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)) fun φ hφ => ?_)
    have h7 : cis (r.W 0 + 2 * π * φ) ∈ closure D := RadSew.mem_closure_D_cis _
    refine closure_mono h3 (mem_closure_iff.2 fun U hU hφU => ?_)
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h7 _ (hU.inter isOpen_ball) ⟨hφU, hφ⟩
    exact ⟨w, hw.1, hw.2, hw'⟩
  exact fun φ hφ => ⟨hsub hφ, hno φ hφ⟩

end IGBlueprint.Lib.N72_7Fin.Flo
