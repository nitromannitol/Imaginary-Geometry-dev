import IGBlueprint.Lib.N72_7FinFplMat

/-!
# Node 72.7, `PairStep` and `LiftStep`: from the points of the strands to the clocks

`Fn v a`: the strand `a` of the word `v` ends exactly when its word is not ready. `cum_mr`: two words with corresponding heights have the same sums at corresponding points.
`cmp_of`, `lst_of`: the conclusions of `PairStep`, from `Sub`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fpl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N72_7Fin.Fot.Tu

variable {k e κ r : ℝ} {a a' : Stage} {v v' : Word}

/-- A strand that ends exactly when its word is not ready. -/
structure Fn (v : Word) (a : Stage) : Prop where
  reg : Reg v a
  pos : 0 < a.life
  thr : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ((a.reword v t).ready ↔ (t : ℝ≥0∞) < a.life)

/-- The heights of the two words correspond. -/
def Hr (k e κ : ℝ) (v v' : Word) : Prop :=
  ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, v'.heights k x = v.heights k (mr e κ x) + if e + κ * x < 0 then 2 * π * chi k else 0

theorem M_real (x : ℝ) : M e κ x = (mr e κ x : ℝ) := by unfold M mr; push_cast; rfl

theorem mr_sub {x : ℝ} (hx : e + κ * x ≠ 0) : mr e κ x - e = -e ^ 2 / (e + κ * x) := by unfold mr; field_simp; ring

theorem mr_lt (he : 0 < e) {x : ℝ} (hx : 0 < e + κ * x) : mr e κ x < e := by
  have := mr_sub hx.ne'
  have h2 : -e ^ 2 / (e + κ * x) < 0 := div_neg_of_neg_of_pos (by nlinarith) hx
  linarith

theorem lt_mr (he : 0 < e) {x : ℝ} (hx : e + κ * x < 0) : e < mr e κ x := by
  have := mr_sub hx.ne
  have h2 : 0 < -e ^ 2 / (e + κ * x) := div_pos_of_neg_of_neg (by nlinarith) hx
  linarith

theorem mr_ray (he : 0 < e) (hκ : 0 < κ) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (h : 0 < e + κ * x) : mr e κ x ∈ s.ray := by
  show 0 < s.sign * mr e κ x
  have h1 : 0 < s.sign * x := hx
  have : s.sign * mr e κ x = e * κ * (s.sign * x) / (e + κ * x) := by unfold mr; ring
  rw [this]; positivity

theorem pt_mat {z z' : ℂ} (h : pt z = mv e κ (pt z')) : (e : ℂ) + κ * z' ≠ 0 ∧ z = M e κ z' := by
  have h1 : (e : ℂ) + κ * z' ≠ 0 := by
    intro h0
    have h2 : mv e κ (pt z') = pole := by
      show targetMap e (pt (κ * z')) = pole
      exact ite_eq_left (by linear_combination h0)
    rw [h2] at h
    exact OnePoint.coe_ne_infty z h
  rw [mv_pt h1] at h
  exact ⟨h1, OnePoint.coe_injective h⟩

theorem gd_real {x : ℝ} (h : Gd e κ x) : 0 < e + κ * x := by unfold Gd at h; simpa using h

theorem marks_fin (w : Word) : w.marks.Finite := N7_1H.finite_marks w

/-- **The sums of the two words at corresponding points.** -/
theorem cum_mr (hk : 0 < k) (he : 0 < e) (hκ : 0 < κ) (hv : v.ordered) (hv' : v'.ordered) (h : Hr k e κ v v') {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hx' : 0 < e + κ * x) : v'.cum s |x| = v.cum s |mr e κ x| := by
  obtain ⟨E, hE, hh⟩ := h
  have hss := sign_sq s
  have hxs : s.sign * |x| = x := by rw [abs_ray hx, ← mul_assoc, hss, one_mul]
  have hc : ContinuousAt (fun r : ℝ => s.sign * mr e κ (s.sign * r)) |x| := by
    unfold mr
    exact ContinuousAt.mul continuousAt_const (ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [hxs]; exact hx'.ne'))
  have hpos : ∀ᶠ r in 𝓝[>] |x|, 0 < e + κ * (s.sign * r) := by
    have h1 : ContinuousAt (fun r : ℝ => e + κ * (s.sign * r)) |x| := by fun_prop
    exact nhdsWithin_le_nhds (h1.eventually (lt_mem_nhds (by simpa only [hxs] using hx')))
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have ht : Tendsto (fun r : ℝ => s.sign * mr e κ (s.sign * r)) (𝓝[>] |x|) (𝓝[>] |mr e κ x|) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi |x|))
      simp only [hxs] at h1
      rwa [abs_ray (mr_ray he hκ hx hx')]
    · filter_upwards [hpos, self_mem_nhdsWithin] with r h1 h2
      show |mr e κ x| < _
      rw [abs_ray (mr_ray he hκ hx hx')]
      have h3 : s.sign * mr e κ (s.sign * r) = e * κ * r / (e + κ * (s.sign * r)) := by unfold mr; rw [mul_div_assoc']; congr 1; linear_combination (e * κ * r) * hss
      have h4 : s.sign * mr e κ x = e * κ * |x| / (e + κ * x) := by
        rw [abs_ray hx]; unfold mr; ring
      rw [h3, h4, div_lt_div_iff₀ hx' h1]
      have h5 : |x| < r := h2
      have h6 : e * κ * r * (e + κ * x) - e * κ * |x| * (e + κ * (s.sign * r)) = e ^ 2 * κ * (r - |x|) := by
        conv_lhs => rw [← hxs]
        rw [hxs]
        linear_combination (e * κ ^ 2 * r) * (hxs.symm)
      have h7 : 0 < e ^ 2 * κ * (r - |x|) := mul_pos (by positivity) (sub_pos.2 h5)
      linarith
  have hE' : ((fun r => s.sign * r) ⁻¹' (E ∪ v'.marks)).Finite := (hE.union (marks_fin v')).preimage fun a _ b _ h => mul_left_cancel₀ (sign_ne s) h
  have hm' : ((fun r => s.sign * r) ⁻¹' v.marks).Finite := (marks_fin v).preimage fun a _ b _ h => mul_left_cancel₀ (sign_ne s) h
  obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := ((cum_right v' s |x|).and ((avoid_finite hE' |x|).and (hpos.and ((ht.eventually (cum_right v s _)).and
    ((ht.eventually (avoid_finite hm' _)).and self_mem_nhdsWithin))))).exists
  have h7 : s.sign * r ∈ s.ray := by
    show 0 < s.sign * (s.sign * r)
    rw [← mul_assoc, hss, one_mul]; exact hx0.trans_lt h6
  have h8 : |s.sign * r| = r := by rw [abs_ray h7, ← mul_assoc, hss, one_mul]
  have h9 := mr_ray he hκ h7 h3
  have h10 : s.sign * r ∉ E ∧ s.sign * r ∉ v'.marks := not_or.1 h2
  have h11 : mr e κ (s.sign * r) ∉ v.marks := fun h => h5 (show s.sign * (s.sign * mr e κ (s.sign * r)) ∈ v.marks by
    rw [← mul_assoc, hss, one_mul]; exact h)
  have h12 := hh _ h10.1
  rw [ite_eq_right (not_lt.2 h3.le), add_zero] at h12
  rw [← h1, ← h4]
  conv_lhs => rw [← h8]
  rw [← abs_ray h9, cum_heights hk hv' h7 h10.2, cum_heights hk hv h9 h11, h12]

/-- The clocks end together at corresponding points before the line beyond the target. -/
theorem tip_iff (hk : 0 < k) (he : 0 < e) (hκ : 0 < κ) (hv : v.ordered) (hv' : v'.ordered) (hh : Hr k e κ v v') (h : Fn v a) (h' : Fn v' a') {T T' : ℝ≥0}
    (hT : (T : ℝ≥0∞) ≤ a.life) (hT' : (T' : ℝ≥0∞) ≤ a'.life) (hg : Gd e κ (a'.η T')) (hM : a.η T = M e κ (a'.η T')) :
    (T' : ℝ≥0∞) = a'.life ↔ (T : ℝ≥0∞) = a.life := by
  have h0 : ((0 : ℝ≥0) : ℝ≥0∞) ≤ a.life := by simp
  have h0' : ((0 : ℝ≥0) : ℝ≥0∞) ≤ a'.life := by simp
  have e0 : a.η 0 = 0 := h.reg.gen.1.1
  have e0' : a'.η 0 = 0 := h'.reg.gen.1.1
  have M0 : M e κ 0 = 0 := by simp [M]
  have hg0 : (e : ℂ) + κ * 0 ≠ 0 := by simp [he.ne']
  have hz : T = 0 ↔ T' = 0 := by
    constructor
    · intro h1
      refine h'.reg.inj hT' h0' (M_inj he.ne' hκ.ne' (hg.ne hκ) (by rw [e0']; exact hg0) ?_)
      rw [← hM, h1, e0, e0', M0]
    · intro h1
      refine h.reg.inj hT h0 ?_
      rw [hM, h1, e0', e0, M0]
  rcases eq_or_ne T 0 with h1 | h1
  · rw [h1, hz.1 h1]
    exact ⟨fun h2 => absurd h2 (by simpa using h'.pos.ne), fun h2 => absurd h2 (by simpa using h.pos.ne)⟩
  have hp : 0 < T := pos_iff_ne_zero.2 h1
  have hp' : 0 < T' := pos_iff_ne_zero.2 fun h2 => h1 (hz.2 h2)
  have key : (a.reword v T).ready ↔ (a'.reword v' T').ready := by
    by_cases hr : ∃ y : ℝ, a'.η T' = y
    · obtain ⟨y, hy⟩ := hr
      have hy0 : 0 < e + κ * y := by rw [hy] at hg; unfold Gd at hg; simpa using hg
      have hyn : y ≠ 0 := fun h2 => hp'.ne' (h'.reg.inj hT' h0' (by rw [hy, h2, e0']; simp))
      obtain ⟨s, hs⟩ : ∃ s : Side, y ∈ s.ray := by
        rcases lt_or_gt_of_ne hyn with h2 | h2
        · exact ⟨.left, show 0 < Side.left.sign * y by simp [Side.sign, h2]⟩
        · exact ⟨.right, show 0 < Side.right.sign * y by simp [Side.sign, h2]⟩
      rw [ready_tip h'.reg hv' hp' hT' hs hy, ready_tip h.reg hv hp hT (mr_ray he hκ hs hy0) (by rw [hM, hy, M_real]), cum_mr hk he hκ hv hv' hh hs hy0]
    · push Not at hr
      refine iff_of_true (ready_off h.reg hv hp hT fun x hx => ?_) (ready_off h'.reg hv' hp' hT' hr)
      rw [hM] at hx
      have h2 := hg.ne hκ
      have h3 : (e : ℂ) - x ≠ 0 := by
        have h4 := M_sub h2
        rw [hx] at h4
        intro h5
        have h6 : -(e : ℂ) ^ 2 / (e + κ * a'.η T') = 0 := by rw [← h4]; linear_combination -h5
        have h7 : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he.ne'
        exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 h7)) h2 h6
      refine hr (e * x / (κ * (e - x))) ?_
      have h8 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
      unfold M at hx
      rw [div_eq_iff h2] at hx
      push_cast
      rw [eq_div_iff (mul_ne_zero h8 h3)]
      linear_combination hx
  rw [← not_iff_not, ← Ne, ← Ne, ← hT.lt_iff_ne, ← hT'.lt_iff_ne, ← h.thr T hT, ← h'.thr T' hT', key]

theorem mat_end {T T' : ℝ≥0} (h : Mat e κ a a' T T') : pt (a.η T) = mv e κ (pt (a'.η T')) := by
  obtain ⟨σ, -, -, -, h4, h5⟩ := h
  rw [← h4]; exact h5 T' ⟨zero_le, le_rfl⟩

theorem hend_of (hk : 0 < k) (he : 0 < e) (hκ : 0 < κ) (hv : v.ordered) (hv' : v'.ordered) (hh : Hr k e κ v v') (h : Fn v a) (h' : Fn v' a') :
    ∀ t t' : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → (t' : ℝ≥0∞) = a'.life → Gd e κ (a'.η t') → a.η t = M e κ (a'.η t') → (t : ℝ≥0∞) = a.life :=
  fun _ _ h1 h2 h3 h4 => (tip_iff hk he hκ hv hv' hh h h' h1 h2.le h3 h4).1 h2

/-- **The comparison of the clocks.** -/
theorem cmp_of (hk : 0 < k) (he : 0 < e) (hκ : 0 < κ) (hv : v.ordered) (hv' : v'.ordered) (hh : Hr k e κ v v') (h : Fn v a) (h' : Fn v' a') (hs : Sub e κ a a') :
    Cmp e κ a a' := by
  intro T hT hav
  obtain ⟨T', hT', hm⟩ := exists_mat he hκ h.reg h'.reg hs hT (fun t ht => hav t ht.le) (hav T le_rfl e le_rfl) (hend_of hk he hκ hv hv' hh h h')
  obtain ⟨h1, h2⟩ := pt_mat (mat_end hm)
  refine ⟨T', hT', hm, tip_iff hk he hκ hv hv' hh h h' hT hT' ?_ h2⟩
  by_contra hb
  obtain ⟨y, hy, hy'⟩ := not_gd hb
  rw [hy] at h1 h2
  have h3 : e + κ * y < 0 := lt_of_le_of_ne hy' fun h0 => h1 (by exact_mod_cast h0)
  exact hav T le_rfl _ (lt_mr he h3).le (by rw [h2, M_real])

theorem lam_chi (hk : 0 < k) : lam k * (4 - k) = 2 * π * chi k := by
  have h1 : lam k = π / √k := rfl
  have h2 : chi k = 2 / √k - √k / 2 := rfl
  have h3 := Real.sq_sqrt hk.le
  have h4 := (Real.sqrt_pos.2 hk).ne'
  rw [h1, h2]
  field_simp
  rw [h3]; ring

/-- **The visit beyond the target ends the new strand.** -/
theorem lst_of (hk : flowing k) (he : 0 < e) (hκ : 0 < κ) (hv : v.ordered) (hv' : v'.ordered) (hh : Hr k e κ v v') (h : Fn v a) (h' : Fn v' a') (hs : Sub e κ a a')
    (hr : ∃ E : Set ℝ, E.Finite ∧ ∀ y ∉ E, e < y → v.heights k y = lam k * (k - 3)) : Lst e κ a a' := by
  intro T y hT hy hTy hav
  obtain ⟨T', hT', hm⟩ := exists_mat he hκ h.reg h'.reg hs hT hav (by rw [hTy]; exact fun h0 => hy.ne' (Complex.ofReal_injective h0)) (hend_of hk.1 he hκ hv hv' hh h h')
  refine ⟨T', ?_, hm⟩
  obtain ⟨h1, h2⟩ := pt_mat (mat_end hm)
  obtain ⟨y', hy', hy2⟩ : ∃ y' : ℝ, a'.η T' = y' ∧ e + κ * y' < 0 := by
    have hb : ¬ Gd e κ (a'.η T') := by
      intro hg
      have hc' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
      have h4 : (e : ℂ) - y ≠ 0 := fun h0 => hy.ne (by exact_mod_cast sub_eq_zero.1 h0)
      have h5 : a'.η T' = ((e * y / (κ * (e - y)) : ℝ) : ℂ) := by
        rw [hTy] at h2
        unfold M at h2
        rw [eq_div_iff h1] at h2
        push_cast
        rw [eq_div_iff (mul_ne_zero hc' h4)]
        linear_combination -h2
      rw [h5] at h1 h2 hg
      have h6 : 0 < e + κ * (e * y / (κ * (e - y))) := gd_real hg
      have h7 := mr_lt he h6
      rw [M_real, hTy] at h2
      exact absurd (Complex.ofReal_injective h2) (by linarith)
    obtain ⟨y', h4, h5⟩ := not_gd hb
    rw [h4] at h1
    exact ⟨y', h4, lt_of_le_of_ne h5 fun h0 => h1 (by exact_mod_cast h0)⟩
  have hyn : y' < 0 := by nlinarith
  have hs' : y' ∈ Side.left.ray := by show 0 < Side.left.sign * y'; simp [Side.sign, hyn]
  have hp : 0 < T' := pos_iff_ne_zero.2 fun h0 => hyn.ne (by
    have e0 : a'.η 0 = 0 := h'.reg.gen.1.1
    rw [h0, e0] at hy'; exact_mod_cast hy'.symm)
  obtain ⟨E, hE, hh1⟩ := hh
  obtain ⟨F, hF, hF1⟩ := hr
  have hG : {x | e + κ * x < 0 ∧ mr e κ x ∈ F}.Finite := by
    refine Set.Finite.of_finite_image (f := mr e κ) (hF.subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · intro x hx z hz hxz
      have h4 : (e : ℂ) + κ * x ≠ 0 := by exact_mod_cast hx.1.ne
      have h5 : (e : ℂ) + κ * z ≠ 0 := by exact_mod_cast hz.1.ne
      exact Complex.ofReal_injective (M_inj he.ne' hκ.ne' h4 h5 (by rw [M_real, M_real, hxz]))
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := exists_generic v' hs' ((hE.union (marks_fin v')).union hG)
  have hxl : x < y' := by simpa [Side.sign] using hx2
  have hx5 : e + κ * x < 0 := by nlinarith
  have h6 := cum_heights hk.1 hv' hx1 (fun h => hx3 (Or.inl (Or.inr h)))
  rw [hx4, hh1 x (fun h => hx3 (Or.inl (Or.inl h))), ite_eq_left hx5, hF1 _ (fun h => hx3 (Or.inr ⟨hx5, h⟩)) (lt_mr he hx5),
    show lam k * (k - 3) + 2 * π * chi k = lam k from by rw [← lam_chi hk.1]; ring, show Side.left.sign * lam k / lam k = -1 from by
      have h0 := (N7_3Fin.lam_pos hk.1).ne'
      simp only [Side.sign]; field_simp] at h6
  by_contra hne
  have h7 := (h'.thr T' hT').2 (lt_of_le_of_ne hT' hne)
  rw [ready_tip h'.reg hv' hp hT' hs' hy', h6] at h7
  norm_num at h7

end IGBlueprint.Lib.N72_7Fin.Fpl
