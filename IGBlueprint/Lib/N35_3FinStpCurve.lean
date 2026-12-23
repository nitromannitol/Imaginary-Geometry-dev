import IGBlueprint.Lib.N35_3FinStpPath
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N6_1Curve

/-!
# Node 35.3: initial pieces of a radial path as curves

* `through_of_part35`: a curve which has the piece of a radial path up to its exit from a cap as an initial part is, up
  to its own exit from the cap, this piece.
* `ofFun_join35`, `cut_join35`: a piece of a path is the join of two consecutive pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- The complement of an open disk on the sphere. -/
def out35 (e : ℂ) (ρ : ℝ) : Set Sph := (pt '' ball e ρ)ᶜ

theorem isClosed_out35 (e : ℂ) (ρ : ℝ) : IsClosed (out35 e ρ) :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

theorem mem_out35 {e z : ℂ} {ρ : ℝ} : pt z ∈ out35 e ρ ↔ ρ ≤ ‖z - e‖ := by
  constructor
  · intro h
    by_contra hc
    exact h ⟨z, by rw [mem_ball, dist_eq_norm]; exact not_le.1 hc, rfl⟩
  · rintro h ⟨y, hy, he⟩
    obtain rfl : y = z := OnePoint.coe_injective he
    rw [mem_ball, dist_eq_norm] at hy
    exact absurd h (not_le.2 hy)

/-- The piece of a radial path up to a radial time. -/
def cut35 (r : Radial) (t : ℝ≥0) : Curve := Curve.ofFun fun s => pt (r.tip ((t:ℝ)*s).toNNReal)

variable {r : Radial} {t : ℝ≥0} {e : ℂ} {ρ : ℝ}

theorem cont_piece35 (hc : Continuous r.tip) (t : ℝ≥0) :
    Continuous fun s : ℝ => pt (r.tip ((t:ℝ)*s).toNNReal) :=
  OnePoint.continuous_coe.comp (hc.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))

theorem trace_cut35 (hc : Continuous r.tip) (t : ℝ≥0) :
    (cut35 r t).trace = (fun s : ℝ => pt (r.tip ((t:ℝ)*s).toNNReal)) '' unitInterval :=
  N5_2.trace_ofFun (cont_piece35 hc t).continuousOn

theorem cut_through35 (hc : Continuous r.tip) (hpos : 0 < t) (hbef : ∀ s < t, ‖r.tip s - e‖ < ρ) :
    (cut35 r t).through (out35 e ρ) = cut35 r t := by
  let p : RawCurve := ⟨fun u => pt (r.tip ((t:ℝ)*u).toNNReal), (cont_piece35 hc t).comp continuous_subtype_val⟩
  have h1 : cut35 r t = Curve.ofRaw p := N17_2Chart.ofFun_eq fun u => rfl
  rw [h1, N6_1.through_ofRaw p (τ := 1) (fun u hu => ?_) (Or.inr rfl)]
  · congr 1
    ext u
    show p _ = p u
    congr 1
    exact Subtype.ext (one_mul (u:ℝ))
  · have hu1 : (u:ℝ) < 1 := hu
    have ht0 : (0:ℝ) < t := NNReal.coe_pos.2 hpos
    have h2 : ((t:ℝ)*u).toNNReal < t :=
      (Real.toNNReal_lt_iff_lt_coe (mul_nonneg t.coe_nonneg u.2.1)).2 (by nlinarith)
    show pt (r.tip ((t:ℝ)*u).toNNReal) ∉ out35 e ρ
    rw [mem_out35, not_le]
    exact hbef _ h2

/-- The exit of a curve which begins with the piece of the path up to its exit. -/
theorem through_of_part35 (hc : Continuous r.tip) (hpos : 0 < t) (hbef : ∀ s < t, ‖r.tip s - e‖ < ρ)
    (hmem : ρ ≤ ‖r.tip t - e‖) {M : Curve} {s : ℝ} (hs : s ∈ unitInterval) (h : M.part 0 s = cut35 r t) :
    M.through (out35 e ρ) = cut35 r t := by
  have hh : ∃ u ∈ unitInterval, (M.part 0 s).run u ∈ out35 e ρ := by
    have h1 : pt (r.tip t) ∈ (cut35 r t).trace := by
      rw [trace_cut35 hc]
      exact ⟨1, unitInterval.one_mem, by simp⟩
    rw [h]
    obtain ⟨u, hu, hu'⟩ := h1
    exact ⟨u, hu, by rw [hu']; exact mem_out35.2 hmem⟩
  rw [← N7_4.through_part_eq_of_hits M (isClosed_out35 e ρ) hs.1 hs.2 hh, h,
    cut_through35 hc hpos hbef]

/-- The path itself begins with each of its pieces. -/
theorem path_piece35 (hr : Fine35 r) (t : ℝ≥0) : ∃ s ∈ unitInterval, r.path.part 0 s = cut35 r t := by
  obtain ⟨s, hs, h⟩ := N35_3Zer.path_part hr.2 (g := id) continuousOn_id t
  refine ⟨s, hs, ?_⟩
  have h1 : r.path.map (sphT35 id) = r.path := by
    have h2 : sphT35 id = id := by
      funext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z => rfl
    have h3 : r.path = Curve.ofFun (diskPath35 r) := rfl
    rw [h3, N5_2.map_ofFun (continuousOn_diskPath35 r hr.2) (by rw [h2]; exact continuous_id), h2]
    rfl
  rw [h1] at h
  exact h

/-! ### Joins -/

theorem ofFun_join35 {f g : ℝ → Sph} (hf : ContinuousOn f unitInterval) (hg : ContinuousOn g unitInterval)
    (h : f 1 = g 0) : (Curve.ofFun f).join (Curve.ofFun g) =
      Curve.ofFun fun t => if t ≤ 1/2 then f (2*t) else g (2*t-1) := by
  obtain ⟨φ, hφm, hφs, hφ⟩ := N5_2Fin.exists_clock hf
  obtain ⟨ψ, hψm, hψs, hψ⟩ := N5_2Fin.exists_clock hg
  have hφc : Continuous φ := hφm.continuous_of_surjective hφs
  have hψc : Continuous ψ := hψm.continuous_of_surjective hψs
  have end0 : ∀ {χ : unitInterval → unitInterval}, Monotone χ → Function.Surjective χ → χ 0 = 0 := by
    intro χ hm hs
    obtain ⟨x, hx⟩ := hs 0
    exact le_antisymm ((hm (unitInterval.nonneg' : 0 ≤ x)).trans_eq hx) unitInterval.nonneg'
  have end1 : ∀ {χ : unitInterval → unitInterval}, Monotone χ → Function.Surjective χ → χ 1 = 1 := by
    intro χ hm hs
    obtain ⟨x, hx⟩ := hs 1
    exact le_antisymm unitInterval.le_one' (hx.symm.trans_le (hm (unitInterval.le_one' : x ≤ 1)))
  set a := Curve.ofFun f
  set b := Curve.ofFun g
  have ha1 : a.run 1 = f 1 := by
    have h1 := hφ 1
    rwa [end1 hφm hφs] at h1
  have hb0 : b.run 0 = g 0 := by
    have h1 := hψ 0
    rwa [end0 hψm hψs] at h1
  have hab : a.finish = b.start := ha1.trans (h.trans hb0.symm)
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  have hPm : Monotone P := monotone_projIcc _
  let χ : ℝ → ℝ := fun t => ((φ (P (2*t)) : ℝ) + (ψ (P (2*t-1)) : ℝ))/2
  have hχc : Continuous χ :=
    ((continuous_subtype_val.comp (hφc.comp (hP.comp (continuous_const.mul continuous_id)))).add
      (continuous_subtype_val.comp (hψc.comp (hP.comp ((continuous_const.mul continuous_id).sub
        continuous_const))))).div_const 2
  have hχm : Monotone χ := fun x y hxy => by
    have h1 : (φ (P (2*x)) : ℝ) ≤ φ (P (2*y)) := hφm (hPm (by linarith))
    have h2 : (ψ (P (2*x-1)) : ℝ) ≤ ψ (P (2*y-1)) := hψm (hPm (by linarith))
    show (_+_)/2 ≤ (_+_)/2
    linarith
  have hχI : ∀ x ∈ unitInterval, χ x ∈ unitInterval := fun x _ => by
    have h1 := (φ (P (2*x))).2
    have h2 := (ψ (P (2*x-1))).2
    exact ⟨div_nonneg (add_nonneg h1.1 h2.1) zero_le_two, by
      show (_+_)/2 ≤ (1:ℝ)
      linarith [h1.2, h2.2]⟩
  have hP0 : ∀ x : ℝ, x ≤ 0 → P x = 0 := fun x hx => projIcc_of_le_left _ hx
  have hP1 : ∀ x : ℝ, 1 ≤ x → P x = 1 := fun x hx => projIcc_of_right_le _ hx
  have h0 : χ 0 = 0 := by
    show ((φ (P (2*0)) : ℝ) + (ψ (P (2*0-1)) : ℝ))/2 = 0
    rw [hP0 _ (by norm_num), hP0 _ (by norm_num), end0 hφm hφs, end0 hψm hψs]; simp
  have h1 : χ 1 = 1 := by
    show ((φ (P (2*1)) : ℝ) + (ψ (P (2*1-1)) : ℝ))/2 = 1
    rw [hP1 _ (by norm_num), hP1 _ (by norm_num), end1 hφm hφs, end1 hψm hψs]; norm_num
  rw [N1_1J.join_eq, ← N5_2.ofFun_comp (N1_1J.continuous_joinF hab).continuousOn hχI hχc.continuousOn
    (hχm.monotoneOn _) h0 h1]
  refine N5_2.ofFun_congr fun x hx => ?_
  show (if χ x ≤ 1/2 then a.run (2*χ x) else b.run (2*χ x-1)) = _
  by_cases hx2 : x ≤ 1/2
  · have e1 : χ x = (φ (P (2*x)) : ℝ)/2 := by
      show ((φ (P (2*x)) : ℝ) + (ψ (P (2*x-1)) : ℝ))/2 = _
      rw [hP0 (2*x-1) (by linarith), end0 hψm hψs]; simp
    have h2 := (φ (P (2*x))).2.2
    have e2 : ((P (2*x) : unitInterval) : ℝ) = 2*x :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (⟨by linarith [hx.1], by linarith⟩ : 2*x ∈ Icc (0:ℝ) 1))
    rw [ite_eq_left hx2, ite_eq_left (by rw [e1]; linarith), e1,
      show 2*((φ (P (2*x)) : ℝ)/2) = φ (P (2*x)) by ring, hφ, e2]
  · rw [not_le] at hx2
    have e1 : χ x = (1+(ψ (P (2*x-1)) : ℝ))/2 := by
      show ((φ (P (2*x)) : ℝ) + (ψ (P (2*x-1)) : ℝ))/2 = _
      rw [hP1 (2*x) (by linarith), end1 hφm hφs]; simp
    have h2 := (ψ (P (2*x-1))).2.1
    have e2 : ((P (2*x-1) : unitInterval) : ℝ) = 2*x-1 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one
        (⟨by linarith, by linarith [hx.2]⟩ : 2*x-1 ∈ Icc (0:ℝ) 1))
    have e3 : b.run (ψ (P (2*x-1))) = g (2*x-1) := by rw [hψ, e2]
    rw [ite_eq_right (not_le.2 hx2)]
    split_ifs with h3
    · have h4 : (ψ (P (2*x-1)) : ℝ) = 0 := le_antisymm (by rw [e1] at h3; linarith) h2
      rw [e1, h4, show 2*((1+(0:ℝ))/2) = 1 by norm_num, ha1, h, ← hb0, ← e3, h4]
    · rw [e1, show 2*((1+(ψ (P (2*x-1)) : ℝ))/2)-1 = ψ (P (2*x-1)) by ring, e3]

/-- Two consecutive pieces of a path. -/
theorem cut_join35 {f : ℝ≥0 → Sph} (hf : Continuous f) (p q : ℝ≥0) :
    (Curve.ofFun fun s => f ((p:ℝ)*s).toNNReal).join (Curve.ofFun fun s => f (p + ((q:ℝ)*s).toNNReal)) =
      Curve.ofFun fun s => f (((p+q : ℝ≥0):ℝ)*s).toNNReal := by
  have hF : Continuous fun s : ℝ => f ((p:ℝ)*s).toNNReal :=
    hf.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))
  have hG : Continuous fun s : ℝ => f (p + ((q:ℝ)*s).toNNReal) :=
    hf.comp (continuous_const.add (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  have hH : Continuous fun s : ℝ => f (((p+q : ℝ≥0):ℝ)*s).toNNReal :=
    hf.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))
  rw [ofFun_join35 hF.continuousOn hG.continuousOn (by simp)]
  have hp := p.coe_nonneg
  have hq := q.coe_nonneg
  rcases eq_or_ne (p+q) 0 with h0 | h0
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simpa using h0
    refine N5_2.ofFun_congr fun s _ => ?_
    simp
  have hpq : (0:ℝ) < p+q := by
    have := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
    rwa [NNReal.coe_add] at this
  let χ : ℝ → ℝ := fun t => (min (2*t) 1 * p + max (2*t-1) 0 * q)/(p+q)
  have hχc : Continuous χ := by fun_prop
  have hχm : Monotone χ := fun x y hxy => by
    refine div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right (min_le_min (by linarith) le_rfl) hp)
      (mul_le_mul_of_nonneg_right (max_le_max (by linarith) le_rfl) hq)) hpq.le
  have h0' : χ 0 = 0 := by simp [χ]
  have h1' : χ 1 = 1 := by
    show (min (2*1) 1 * (p:ℝ) + max (2*1-1) 0 * q)/(p+q) = 1
    rw [min_eq_right (by norm_num), max_eq_left (by norm_num), show (2*1-1:ℝ) = 1 by norm_num, one_mul, one_mul,
      div_self hpq.ne']
  rw [← N5_2.ofFun_comp hH.continuousOn (fun x hx => ⟨h0' ▸ hχm hx.1, h1' ▸ hχm hx.2⟩) hχc.continuousOn
    (hχm.monotoneOn _) h0' h1']
  refine N5_2.ofFun_congr fun x hx => ?_
  have e : ((p+q : ℝ≥0):ℝ) * χ x = min (2*x) 1 * p + max (2*x-1) 0 * q := by
    rw [NNReal.coe_add]; exact mul_div_cancel₀ _ hpq.ne'
  show _ = f (((p+q : ℝ≥0):ℝ) * χ x).toNNReal
  rw [e]
  split_ifs with h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), zero_mul, add_zero, mul_comm]
  · rw [not_le] at h
    rw [min_eq_right (by linarith), max_eq_left (by linarith), one_mul,
      Real.toNNReal_add hp (mul_nonneg (by linarith) hq), Real.toNNReal_coe, mul_comm (2*x-1)]

end IGBlueprint.Lib.N35_3
