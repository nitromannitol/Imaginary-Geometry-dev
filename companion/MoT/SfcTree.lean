import IGBlueprint.Geometry

/-!
# Two contours, their trees, and the correlated Brownian pair

Text: Theorem 19.3 (the pair `Z = (L,R)`), the beginning of Section 20 (`s ∼ᵢ t`) and (20.1) (the tree distance).
Nothing here depends on fields or curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint (Side)

namespace MoT.Sfc

/-- The coordinate of colour `i` of a pair: `left` first, `right` second. -/
def coord (i : Side) (p : ℝ × ℝ) : ℝ := i.select p.1 p.2

/-- `s ∼ t` for one contour `z`: `z s = z t = min z` over the interval between `s` and `t` (Section 20). -/
def treeRel (z : ℝ → ℝ) : Set (ℝ × ℝ) := {p | z p.1 = z p.2 ∧ ∀ u ∈ uIcc p.1 p.2, z p.1 ≤ z u}

/-- The tree distance `z_s + z_t - 2 min_{[s,t]} z` of (20.1). -/
def treeDist (z : ℝ → ℝ) (s t : ℝ) : ℝ := z s + z t - 2 * sInf (z '' uIcc s t)

/-- The last time before `t` at which `z` is at most `z t - u`: the vertex at distance `u` below that of `t`. -/
def lastTime (z : ℝ → ℝ) (t u : ℝ) : ℝ := sSup {s | s ≤ t ∧ z s ≤ z t - u}

/-- The rootward walk from the time `t` in the tree with contour `z`, seen in the plane by `η` and parametrized by length: at
length `u` it is at the last earlier time at which `z` is at most `z t - u`. -/
def lengthWalk (η : ℝ → ℂ) (z : ℝ → ℝ) (t u : ℝ) : ℂ := η (lastTime z t u)

/-- A two-sided planar Brownian motion, zero at time zero, with covariance `σ² ((1, r), (r, 1))` at unit time, (19.2) of the
text: continuous, independent increments, and every linear form of an increment is centred Gaussian with the variance of this
matrix. -/
structure BrownianPair {Ω : Type} [MeasurableSpace Ω] (σ r : ℝ) (Z : ℝ → Ω → ℝ × ℝ) (P : Measure Ω) : Prop where
  prob : IsProbabilityMeasure P
  meas : ∀ t, AEMeasurable (Z t) P
  zero : ∀ᵐ x ∂P, Z 0 x = 0
  cont : ∀ᵐ x ∂P, Continuous fun t => Z t x
  indep : HasIndepIncrements Z P
  law : ∀ s t, s ≤ t → ∀ a b : ℝ, P.map (fun x => a * (Z t x - Z s x).1 + b * (Z t x - Z s x).2) =
    gaussianReal 0 ((t - s) * (σ ^ 2 * (a ^ 2 + 2 * r * a * b + b ^ 2))).toNNReal

/-! ### First tests -/

theorem treeRel_symm {z : ℝ → ℝ} {s t : ℝ} (h : (s, t) ∈ treeRel z) : (t, s) ∈ treeRel z :=
  ⟨h.1.symm, fun u hu => h.1 ▸ h.2 u (uIcc_comm t s ▸ hu)⟩

theorem treeRel_refl (z : ℝ → ℝ) (t : ℝ) : (t, t) ∈ treeRel z :=
  ⟨rfl, fun u hu => by rw [uIcc_self, mem_singleton_iff] at hu; rw [hu]⟩

theorem treeRel_trans {z : ℝ → ℝ} {s t u : ℝ} (h : (s, t) ∈ treeRel z) (h' : (t, u) ∈ treeRel z) :
    (s, u) ∈ treeRel z := by
  refine ⟨h.1.trans h'.1, fun v hv => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hv with h1 | h1
  · exact h.2 v h1
  · exact h.1.le.trans (h'.2 v h1)

theorem treeRel_iff_dist {z : ℝ → ℝ} (hz : Continuous z) (s t : ℝ) : (s, t) ∈ treeRel z ↔ treeDist z s t = 0 := by
  have hc : IsCompact (z '' uIcc s t) := isCompact_uIcc.image hz
  have hn : (z '' uIcc s t).Nonempty := ⟨_, mem_image_of_mem z left_mem_uIcc⟩
  have h1 : sInf (z '' uIcc s t) ≤ z s := csInf_le hc.bddBelow (mem_image_of_mem z left_mem_uIcc)
  have h2 : sInf (z '' uIcc s t) ≤ z t := csInf_le hc.bddBelow (mem_image_of_mem z right_mem_uIcc)
  constructor
  · rintro ⟨h, h'⟩
    have h3 : z s ≤ sInf (z '' uIcc s t) := le_csInf hn (by rintro _ ⟨u, hu, rfl⟩; exact h' u hu)
    have h : z s = z t := h
    unfold treeDist; linarith
  · intro h
    unfold treeDist at h
    exact ⟨show z s = z t by linarith, fun u hu => (show z s ≤ sInf (z '' uIcc s t) by linarith).trans
      (csInf_le hc.bddBelow (mem_image_of_mem z hu))⟩

theorem isClosed_treeRel {z : ℝ → ℝ} (hz : Continuous z) : IsClosed (treeRel z) := by
  have e : treeRel z = {p : ℝ × ℝ | z p.1 = z p.2} ∩ ⋂ v ∈ Icc (0 : ℝ) 1,
      {p : ℝ × ℝ | z p.1 ≤ z (p.1 + v * (p.2 - p.1))} := by
    ext p
    simp only [treeRel, mem_ofPred, mem_inter_iff, mem_iInter]
    refine and_congr_right fun _ => ⟨fun h v hv => h _ ?_, fun h u hu => ?_⟩
    · rw [← segment_eq_uIcc, segment_eq_image']; exact ⟨v, hv, by simp⟩
    · rw [← segment_eq_uIcc, segment_eq_image'] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      simpa using h v hv
  rw [e]
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_biInter fun v _ => ?_)
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem lengthWalk_zero (η : ℝ → ℂ) (z : ℝ → ℝ) (t : ℝ) : lengthWalk η z t 0 = η t := by
  have : sSup {s | s ≤ t ∧ z s ≤ z t - 0} = t :=
    IsGreatest.csSup_eq ⟨⟨le_rfl, by simp⟩, fun s hs => hs.1⟩
  rw [lengthWalk, lastTime, this]

/-- The variance of each coordinate is `σ² |t|`, as in (1.9) of the paper. -/
theorem BrownianPair.variance {Ω : Type} [MeasurableSpace Ω] {σ r : ℝ} {Z : ℝ → Ω → ℝ × ℝ} {P : Measure Ω}
    (h : BrownianPair σ r Z P) (hr : |r| ≤ 1) (a b : ℝ) {s t : ℝ} (hst : s ≤ t) :
    Var[fun x => a * (Z t x - Z s x).1 + b * (Z t x - Z s x).2; P] =
      (t - s) * (σ ^ 2 * (a ^ 2 + 2 * r * a * b + b ^ 2)) := by
  have hm : AEMeasurable (fun x => a * (Z t x - Z s x).1 + b * (Z t x - Z s x).2) P := by
    have := (h.meas t).sub (h.meas s)
    exact (this.fst.const_mul a).add (this.snd.const_mul b)
  have h0 : 0 ≤ (t - s) * (σ ^ 2 * (a ^ 2 + 2 * r * a * b + b ^ 2)) := by
    have := abs_le.1 hr
    refine mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) ?_)
    nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
  have h1 := variance_id_map (μ := P) hm
  rw [h.law s t hst a b, variance_id_gaussianReal, Real.coe_toNNReal _ h0] at h1
  exact h1.symm

/-- "Up to a non-random linear reparametrization of time" (Theorem 1.9): the unit of variance can be made one. -/
theorem BrownianPair.rescale {Ω : Type} [MeasurableSpace Ω] {σ r : ℝ} {Z : ℝ → Ω → ℝ × ℝ} {P : Measure Ω}
    (h : BrownianPair σ r Z P) {v : ℝ} (hv : 0 < v) : BrownianPair (σ * √v) r (fun t => Z (v * t)) P where
  prob := h.prob
  meas t := h.meas _
  zero := by simpa using h.zero
  cont := h.cont.mono fun x hx => hx.comp (continuous_const_mul v)
  indep := fun n t ht => h.indep n (fun i => v * t i) fun i j hij => mul_le_mul_of_nonneg_left (ht hij) hv.le
  law s t hst a b := by
    rw [h.law _ _ (mul_le_mul_of_nonneg_left hst hv.le), mul_pow, Real.sq_sqrt hv.le]
    congr 2; ring

end MoT.Sfc
