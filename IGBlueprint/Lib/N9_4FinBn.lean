import IGBlueprint.Lib.N9_4FinFac
import IGBlueprint.Lib.N9_4FinRatio
import IGBlueprint.Lib.N10_6FinDer

/-!
# Node 9.4: the correction factor tends to one uniformly

`ratio_le`: the ratio of the readings of two marks is at most a power of the ratio of the marks.
`eB_unif`: the correction of the density for the changed ends tends to one, uniformly in the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N7_2Fin (Nrm gS pk)

/-- Middle paths with regular side charts. -/
def Good (c : Curve) : Prop := Middle c ∧ ∀ s, Nrm c s

theorem Good.ge {c : Curve} (h : Good c) {s : Side} {x : ℝ} (hx : x ∈ s.ray) : 1 / 48 ≤ sideD c x :=
  N10_6Fin.sideD_ge h.1.2.1 h.1.1 (ray_not_middle h.1 s ⟨x, hx, rfl⟩)

theorem ray_mul {s : Side} {t : ℝ} (ht : 0 < t) : s.sign * t ∈ s.ray := by
  show 0 < s.sign * (s.sign * t); rw [← mul_assoc, sign_sq, one_mul]; exact ht

/-- **The ratio of two readings.** -/
theorem ratio_le {c : Curve} (h : Good c) {s : Side} {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 ≤ sideRatio c (s.sign * a) (s.sign * b) ∧
      sideRatio c (s.sign * a) (s.sign * b) ≤ (a / b) ^ (1 / 48 : ℝ) := by
  have hn := h.2 s
  have hb : 0 < b := ha.trans hab
  set φ : ℝ → ℝ := fun t => Real.log (s.sign * gS c s (s.sign * t)) - 1 / 48 * Real.log t with hφ
  have hpos : ∀ t : ℝ, 0 < t → 0 < s.sign * gS c s (s.sign * t) := fun t ht => (hn.inv _ (ray_mul ht)).1
  have hder : ∀ t : ℝ, 0 < t → HasDerivAt φ ((sideD c (s.sign * t) - 1 / 48) / t) t := by
    intro t ht
    obtain ⟨d, hd, hdd⟩ := hn.hasDeriv (ray_mul (s := s) ht)
    have h1 : HasDerivAt (fun t : ℝ => s.sign * t) s.sign t := by
      simpa using (hasDerivAt_id t).const_mul s.sign
    have h2 : HasDerivAt (fun t : ℝ => s.sign * gS c s (s.sign * t)) (s.sign * (d * s.sign)) t :=
      (HasDerivAt.comp t hdd h1).const_mul _
    have h3 := (h2.log (hpos t ht).ne').sub ((Real.hasDerivAt_log ht.ne').const_mul (1 / 48))
    refine h3.congr_deriv ?_
    have h4 : |gS c s (s.sign * t)| = s.sign * gS c s (s.sign * t) := N7_2Fin.abs_ray (hn.inv _ (ray_mul ht)).1
    have h5 : |s.sign * t| = t := by rw [N7_2Fin.abs_ray (ray_mul ht), ← mul_assoc, sign_sq, one_mul]
    rw [hn.dEq (ray_mul ht), hdd.deriv, h4, h5]
    have := (hpos t ht).ne'
    have := ht.ne'
    have e : s.sign * (d * s.sign) = d := by rw [mul_comm d, ← mul_assoc, sign_sq, one_mul]
    rw [e]
    field_simp
  have hmono : MonotoneOn φ (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro t ht
      rw [(hder t ht).deriv]
      exact div_nonneg (sub_nonneg.2 (h.ge (ray_mul ht))) (le_of_lt ht)
  have h6 := hmono ha hb hab.le
  have hA := hpos a ha
  have hB := hpos b hb
  rw [hn.rEq (ray_mul ha) (ray_mul hb), N7_2Fin.abs_ray (hn.inv _ (ray_mul ha)).1,
    N7_2Fin.abs_ray (hn.inv _ (ray_mul hb)).1]
  refine ⟨(div_pos hA hB).le, ?_⟩
  rw [← Real.log_le_log_iff (div_pos hA hB) (Real.rpow_pos_of_pos (div_pos ha hb) _),
    Real.log_div hA.ne' hB.ne', Real.log_rpow (div_pos ha hb), Real.log_div ha.ne' hb.ne']
  simp only [hφ] at h6
  linarith

/-! ### Uniform convergence to one -/

/-- Uniform convergence to one on the good paths. -/
def U1 (F : ℕ → Curve → ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in atTop, ∀ c, Good c → |F n c - 1| < ε

theorem U1.one : U1 fun _ _ => 1 := fun ε hε => .of_forall fun _ _ _ => by simpa using hε

theorem U1.mul {F G : ℕ → Curve → ℝ} (hF : U1 F) (hG : U1 G) : U1 fun n c => F n c * G n c := by
  intro ε hε
  set δ := min 1 (ε / 3) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  filter_upwards [hF δ hδ0, hG δ hδ0] with n h1 h2 c hc
  have h3 := h1 c hc
  have h4 := h2 c hc
  have h5 : F n c * G n c - 1 = (F n c - 1) * (G n c - 1) + (F n c - 1) + (G n c - 1) := by ring
  have h6 : δ ≤ 1 := min_le_left _ _
  have h7 : δ ≤ ε / 3 := min_le_right _ _
  rw [h5]
  calc |(F n c - 1) * (G n c - 1) + (F n c - 1) + (G n c - 1)|
      ≤ |(F n c - 1) * (G n c - 1)| + |F n c - 1| + |G n c - 1| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ < δ + δ + δ := by
        rw [abs_mul]
        have : |F n c - 1| * |G n c - 1| ≤ |F n c - 1| * 1 :=
          mul_le_mul_of_nonneg_left (h4.le.trans h6) (abs_nonneg _)
        linarith
    _ ≤ ε := by linarith

theorem U1.list {α : Type*} {F : α → ℕ → Curve → ℝ} (l : List α) (h : ∀ m ∈ l, U1 (F m)) :
    U1 fun n c => (l.map fun m => F m n c).prod := by
  induction l with
  | nil => simpa using U1.one
  | cons m l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h m (List.mem_cons_self)).mul (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem U1.ratio {s : Side} {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hl : Tendsto (fun n => a n / b n) atTop (𝓝 0)) (e : ℝ) :
    U1 fun n c => (1 - sideRatio c (s.sign * a n) (s.sign * b n)) ^ e := by
  intro ε hε
  have h1 : Tendsto (fun t : ℝ => (1 - t) ^ e) (𝓝 0) (𝓝 1) := by
    have : ContinuousAt (fun t : ℝ => (1 - t) ^ e) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by simp))
    simpa [ContinuousAt] using this
  obtain ⟨δ, hδ, h2⟩ := Metric.tendsto_nhds_nhds.1 h1 ε hε
  have h3 : Tendsto (fun n => (a n / b n) ^ (1 / 48 : ℝ)) atTop (𝓝 0) := by
    have := hl.rpow_const (p := (1 / 48 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  filter_upwards [h3.eventually (gt_mem_nhds hδ)] with n hn c hc
  obtain ⟨h4, h5⟩ := ratio_le hc (s := s) (ha n) (hab n)
  have := h2 (x := sideRatio c (s.sign * a n) (s.sign * b n)) (by
    rw [dist_zero_right, Real.norm_of_nonneg h4]; exact h5.trans_lt hn)
  rwa [Real.dist_eq] at this

/-- **The correction tends to one, uniformly.** -/
theorem eB_unif (k : ℝ) (fb ft : Bool) (s : Side) {u : Wall} {a b : ℕ → ℝ} (h0 : ∀ n, 0 < a n)
    (hab : ∀ n, a n < b n) (ha : ∀ n, ∀ m ∈ u.steps, a n < m.1) (hb : ∀ n, ∀ m ∈ u.steps, m.1 < b n)
    (la : Tendsto a atTop (𝓝 0)) (lb : Tendsto b atTop atTop) :
    U1 fun n c => eB k fb ft (a n) (b n) s u c := by
  have hpos : ∀ m ∈ u.steps, 0 < m.1 := fun m hm => (h0 0).trans (ha 0 m hm)
  have r1 : ∀ m ∈ dat s u, U1 fun n c => pr k c (s.sign * a n, 2 * u.bottom, 0) m := by
    intro m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    have hl : Tendsto (fun n => a n / m'.1) atTop (𝓝 0) := by simpa using la.div_const m'.1
    simp only [pr]
    exact U1.ratio (s := s) (a := a) (b := fun _ => m'.1) h0 (fun n => ha n m' hm') hl _
  have r2 : ∀ m ∈ dat s u, U1 fun n c => pr k c m (s.sign * b n, -2 * u.top, 0) := by
    intro m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    have hl : Tendsto (fun n => m'.1 / b n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop lb
    simp only [pr]
    exact U1.ratio (s := s) (a := fun _ => m'.1) (b := b) (fun _ => hpos m' hm') (fun n => hb n m' hm') hl _
  have r3 : U1 fun n c => pr k c (s.sign * a n, 2 * u.bottom, 0) (s.sign * b n, -2 * u.top, 0) := by
    simp only [pr]
    exact U1.ratio (s := s) (a := a) (b := b) h0 hab (la.div_atTop lb) _
  have q1 : U1 fun n c => ((dat s u).map (pr k c (s.sign * a n, 2 * u.bottom, 0))).prod :=
    U1.list (F := fun m n c => pr k c (s.sign * a n, 2 * u.bottom, 0) m) _ r1
  have q2 : U1 fun n c => ((dat s u).map fun m => pr k c m (s.sign * b n, -2 * u.top, 0)).prod :=
    U1.list (F := fun m n c => pr k c m (s.sign * b n, -2 * u.top, 0)) _ r2
  cases fb <;> cases ft <;>
    simp only [eB, ite_true, ite_false, Bool.false_eq_true, one_mul, mul_one, List.map_cons, List.prod_cons]
  · exact U1.one
  · exact q2
  · exact q1
  · exact q1.mul (r3.mul q2)

end IGBlueprint.Lib.N9_4Fin
