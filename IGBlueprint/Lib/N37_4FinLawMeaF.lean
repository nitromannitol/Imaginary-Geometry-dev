import IGBlueprint.Lib.N37_4FinLawMeaE

/-!
# Node 37.4, bank heights: the position of the opening

`exists_trans`: near the opening the transition map of a view sends the interval of the view into one period of the exterior chart, between
two copies of the tip, and it sends the opening to the force point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N29_5Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (Psi Psi_period inv_tip exp_eq_period)

variable {e : PlaneRay} {q : ℚ} {C : Window} {v : SlitView} {U : Window} {a : Ray} {s₀ t₀ : ℝ} {d : SlitFace}

/-- The points of a bank before the time `q`. -/
theorem bank_pts (r : Rays U a) {K : Set ℂ} (S : Stg U a K e q s₀ t₀) (hv : v.valid C) {o : Option ℝ} {A x : ℝ} (hA : A ∈ Alive U a)
    (ho : ∀ u, o = some u → u < A) (hAq : A < q) (hx : x ∈ v.I) (hb : v.bank x = Ray.betweenCuts U a o A) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ w ∈ e.trace q, w ≠ e.η q ∧ v.f (realPt (t * x)) = pt w := by
  intro t ht
  have h1 : v.f (realPt (t * x)) ∈ (v.bank x).trace := by rw [bank_set hv hx]; exact ⟨t, ht, rfl⟩
  rw [hb, arm_set r hA ho] at h1
  have key : ∀ u ≤ A, posAt U a u ∈ e.trace q ∧ posAt U a u ≠ e.η q := fun u hu => by
    rw [S.m.eta r.fine (hu.trans hAq.le)]
    exact ⟨mem_trace_of (hu.trans hAq.le), S.fresh u (hu.trans_lt hAq)⟩
  rcases h1 with h1 | ⟨u, hu, -, h1⟩
  · rcases o with _ | w
    · exact ⟨0, N29_7Fin.zero_mem_trace e q, by rw [← S.m.ln.fine.exp]; exact (Complex.exp_ne_zero _).symm, h1⟩
    · exact ⟨_, (key w (ho w rfl).le).1, (key w (ho w rfl).le).2, h1⟩
  · exact ⟨_, (key u hu).1, (key u hu).2, h1⟩

/-- The arm of a point of the interval. -/
theorem arm_of (hv : v.followsBanks d U a) (s : Side) {x : ℝ} (hx : x ∈ v.I) (hs : 0 < s.sign * x) :
    ∃ A ∈ Alive U a, d.between s A ∧ (∀ u, d.opens.map (SlitFace.time s) = some u → u < A) ∧
      v.bank x = Ray.betweenCuts U a (d.opens.map (SlitFace.time s)) A := by
  obtain ⟨A, hA, hb, he⟩ : v.bank x ∈ d.arm U a s := (hv.2 s).subset ⟨x, ⟨hs, hx⟩, rfl⟩
  refine ⟨A, hA, hb, fun u hu => ?_, he⟩
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hu
  exact hb.1 p hp

theorem opn_right (h : 0 < s₀) : (opn s₀ t₀).map (SlitFace.time .right) = some (lt s₀) := by unfold opn; rw [ite_eq_right h.ne']; rfl

theorem opn_left (h : 0 < s₀) : (opn s₀ t₀).map (SlitFace.time .left) = some (lt t₀) := by unfold opn; rw [ite_eq_right h.ne']; rfl

/-- A period of the line which contains a connected set off the copies of one point. -/
theorem exists_period {J : Set ℝ} (hJ : OrdConnected J) (h0 : (0 : ℝ) ∈ J) {g : ℝ → ℝ} (hg : ContinuousOn g J) (u : ℝ)
    (hne : ∀ x ∈ J, ∀ k : ℤ, g x ≠ -u + 2 * π * k) : ∃ k : ℤ, ∀ x ∈ J, g x + 2 * π * k + u ∈ Ioo (-(2 * π)) 0 := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  set k : ℤ := ⌊(g 0 + u) / (2 * π)⌋ with hk
  have h1 : 2 * π * k ≤ g 0 + u := by
    have := Int.floor_le ((g 0 + u) / (2 * π)); rw [le_div_iff₀ hp] at this; linarith
  have h2 : g 0 + u < 2 * π * k + 2 * π := by
    have := Int.lt_floor_add_one ((g 0 + u) / (2 * π)); rw [div_lt_iff₀ hp] at this; linarith
  have him : OrdConnected (g '' J) := (hJ.isPreconnected.image g hg).ordConnected
  have hin : ∀ x ∈ J, 2 * π * k < g x + u ∧ g x + u < 2 * π * k + 2 * π := by
    intro x hx
    constructor
    · by_contra! h
      obtain ⟨y, hy, he⟩ := him.out (mem_image_of_mem g hx) (mem_image_of_mem g h0) (show -u + 2 * π * k ∈ Icc (g x) (g 0) from ⟨by linarith, by linarith⟩)
      exact hne y hy k he
    · by_contra! h
      obtain ⟨y, hy, he⟩ := him.out (mem_image_of_mem g h0) (mem_image_of_mem g hx)
        (show -u + 2 * π * ((k + 1 : ℤ) : ℝ) ∈ Icc (g 0) (g x) from by push_cast; exact ⟨by linarith, by linarith⟩)
      exact hne y hy _ he
  refine ⟨-(k + 1), fun x hx => ?_⟩
  have := hin x hx
  push_cast
  constructor <;> linarith [this.1, this.2]

theorem cpt_period (y : ℝ) (k : ℤ) : cpt (y + 2 * π * k) = cpt y := by
  rw [← cexp_cpt, ← cexp_cpt]; push_cast; rw [N29_7Fin.exp_period]

theorem cpt_inj {y u : ℝ} (h : cpt y = cpt u) : ∃ k : ℤ, y = u + 2 * π * k := by
  rw [← cexp_cpt, ← cexp_cpt] at h
  obtain ⟨k, hk⟩ := exp_eq_period (OnePoint.coe_injective h)
  exact ⟨k, by have := congrArg Complex.re hk; simpa using this⟩

/-- **The transition map near the opening.** -/
theorem exists_trans (r : Rays U a) (hv : v.followsBanks d U a) (ho : d.opens = opn s₀ t₀) (S : Stg U a (points d.C) e q s₀ t₀) {x₁ x₂ A B : ℝ}
    (hx₁ : x₁ ∈ v.I) (hx₂ : x₂ ∈ v.I) (h₁ : x₁ < 0) (h₂ : 0 < x₂)
    (hA : A ∈ Alive U a) (hAo : ∀ u, d.opens.map (SlitFace.time .right) = some u → u < A) (hAq : A < q)
    (hAb : v.bank x₂ = Ray.betweenCuts U a (d.opens.map (SlitFace.time .right)) A)
    (hB : B ∈ Alive U a) (hBo : ∀ u, d.opens.map (SlitFace.time .left) = some u → u < B) (hBq : B < q)
    (hBb : v.bank x₁ = Ray.betweenCuts U a (d.opens.map (SlitFace.time .left)) B) :
    ∃ (ψ : ℂ → ℂ) (g : ℝ → ℝ), Edge ψ (Ioo x₁ x₂) ∧ (∀ z ∈ H, localCoord v.f z = cexp (Psi e q (ψ z))) ∧ StrictMonoOn g (Ioo x₁ x₂) ∧
      (∀ x ∈ Ioo x₁ x₂, Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝[H] (g x : ℂ)) ∧ ∀ ρ > 0, ∃ δ > 0, ball (g x : ℂ) δ ∩ H ⊆ ψ '' (ball (x : ℂ) ρ ∩ H)) ∧
      (∀ x ∈ Ioo x₁ x₂, g x + e.U q ∈ Ioo (-(2 * π)) 0) ∧ g 0 + e.U q = -e.X q := by
  have hF := S.m.ln.fine
  have hg := hF.gen
  have hs0 := S.lst.s0.1
  have ht0 := S.lst.t0.1
  have hz := S.lst.zero_iff S.m.ln
  set J := Ioo x₁ x₂ with hJ
  have hJI : J ⊆ v.I := Ioo_subset_Icc_self.trans (hv.1.2.2.1.out hx₁ hx₂)
  have h0J : (0 : ℝ) ∈ J := ⟨h₁, h₂⟩
  have hb : ∀ x ∈ J, ∃ w ∈ e.trace q, w ≠ e.η q ∧ v.f (realPt x) = pt w := by
    intro x hx
    rcases le_total 0 x with h | h
    · have := bank_pts r S hv.1 hA hAo hAq hx₂ hAb (x / x₂) ⟨div_nonneg h h₂.le, (div_le_one h₂).2 hx.2.le⟩
      rwa [div_mul_cancel₀ _ h₂.ne'] at this
    · have := bank_pts r S hv.1 hB hBo hBq hx₁ hBb (x / x₁) ⟨div_nonneg_of_nonpos h h₁.le, (div_le_one_of_neg h₁).2 hx.1.le⟩
      rwa [div_mul_cancel₀ _ h₁.ne] at this
  obtain ⟨ψ, E, hψ⟩ := exists_edge hg hv.1 S.sub isOpen_Ioo ordConnected_Ioo hJI fun x hx => by
    obtain ⟨w, h3, -, h4⟩ := hb x hx; exact ⟨w, h3, h4⟩
  obtain ⟨g, gm, gc, gp⟩ := E.exists_val
  have hval : ∀ x ∈ J, e.inv q (cpt (g x)) = v.f (realPt x) := fun x hx => edge_val hg hv.1 hψ E.maps (hJI hx) (gp x hx).1
  obtain ⟨k, hk⟩ := exists_period ordConnected_Ioo h0J gc (e.U q) fun x hx k he => by
    obtain ⟨w, -, hw, hw2⟩ := hb x hx
    rw [← hval x hx, he, cpt_period] at hw2
    exact hw (OnePoint.coe_injective (hw2.symm.trans (inv_tip hg q)))
  obtain ⟨Y, Ct⟩ := exists_cht S.m.ln S.fresh S.lst
  have hp : ∀ x ∈ J, ∃ p ∈ pst s₀ t₀ (q : ℝ), Y p = g x + 2 * π * k + 2 * π := fun x hx => by
    have h3 := hk x hx
    have : g x + 2 * π * k + 2 * π ∈ Y '' pst s₀ t₀ (q : ℝ) := by rw [Ct.img]; exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    exact this
  choose! p hpm hpe using hp
  have hpv : ∀ x ∈ J, e.inv q (cpt (Y (p x))) = v.f (realPt x) := fun x hx => by
    rw [hpe x hx, ← hval x hx, show g x + 2 * π * k + 2 * π = g x + 2 * π * ((k + 1 : ℤ) : ℝ) by push_cast; ring, cpt_period]
  have hple : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → p x ≤ p y := fun x hx y hy h => by
    rw [← Ct.mono.le_iff_le (hpm x hx) (hpm y hy), hpe x hx, hpe y hy]
    linarith [gm.monotoneOn hx hy h]
  -- the opening is not after the force point
  have hup : p 0 ≤ 0 := by
    by_contra! h
    have hxJ : x₂ / 2 ∈ J := ⟨by linarith, by linarith⟩
    obtain ⟨A', hA', -, hAo', hAb'⟩ := arm_of hv .right (hJI hxJ) (show 0 < (1 : ℝ) * (x₂ / 2) by linarith)
    have hik : 0 < ik s₀ A' := ik_pos hs0 fun h3 => hAo' _ (by rw [ho, opn_right h3])
    set y₀ := min (p 0) (ik s₀ A') / 2 with hy₀
    have hy0 : 0 < y₀ := half_pos (lt_min h hik)
    have hy1 : y₀ < p 0 := (half_lt_self (lt_min h hik)).trans_le (min_le_left _ _)
    have hy2 : y₀ < ik s₀ A' := (half_lt_self (lt_min h hik)).trans_le (min_le_right _ _)
    have h3 : pt (posAt U a (ck s₀ y₀)) ∈ (v.bank (x₂ / 2)).trace := by
      rw [hAb', arm_set r hA' hAo']
      refine Or.inr ⟨_, ((ck_lt_iff hy0).2 hy2).le, fun w hw => ?_, rfl⟩
      rcases hs0.eq_or_lt with h4 | h4
      · rw [ho, opn, ite_eq_left h4.symm] at hw; simp at hw
      · rw [ho, opn_right h4] at hw
        rw [← Option.some.inj hw]; exact ck_low hy0 h4
    rw [bank_set hv.1 (hJI hxJ)] at h3
    obtain ⟨t, ht, he⟩ := h3
    have hyJ : t * (x₂ / 2) ∈ J := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have h5 := hple 0 h0J _ hyJ (mul_nonneg ht.1 (by linarith))
    have h6 : p (t * (x₂ / 2)) ∈ Ioo 0 (ik s₀ q) := ⟨h.trans_le h5, (hpm _ hyJ).2⟩
    have h7 := (ck_lt_iff (T := (q : ℝ)) h6.1).2 h6.2
    have h8 : ck s₀ y₀ < ck s₀ (p (t * (x₂ / 2))) := ck_mono s₀ hy0 h6.1 (hy1.trans_le h5)
    have he : v.f (realPt (t * (x₂ / 2))) = pt (posAt U a (ck s₀ y₀)) := he
    rw [← hpv _ hyJ, Ct.val_rgt S.m.ln h6, S.m.eta r.fine (h8.trans h7).le] at he
    exact (Ct.rgt y₀ ⟨hy0, hy1.trans (hpm 0 h0J).2⟩).2.2 _ h8 h7.le (OnePoint.coe_injective he)
  -- the opening is not before the force point
  have hlo : 0 ≤ p 0 := by
    by_contra! h
    have hxJ : x₁ / 2 ∈ J := ⟨by linarith, by linarith⟩
    obtain ⟨A', hA', -, hAo', hAb'⟩ := arm_of hv .left (hJI hxJ) (show 0 < (-1 : ℝ) * (x₁ / 2) by linarith)
    have hst : 0 < t₀ → 0 < s₀ := fun h3 => hs0.lt_of_ne fun h4 => h3.ne' (hz.1 h4.symm)
    have hts : 0 < s₀ → 0 < t₀ := fun h3 => ht0.lt_of_ne fun h4 => h3.ne' (hz.2 h4.symm)
    have hik : 0 < ik t₀ A' := ik_pos ht0 fun h3 => hAo' _ (by rw [ho, opn_left (hst h3)])
    have h' : 0 < -p 0 := by linarith
    set y₀ := min (-p 0) (ik t₀ A') / 2 with hy₀
    have hy0 : 0 < y₀ := half_pos (lt_min h' hik)
    have hy1 : y₀ < -p 0 := (half_lt_self (lt_min h' hik)).trans_le (min_le_left _ _)
    have hy2 : y₀ < ik t₀ A' := (half_lt_self (lt_min h' hik)).trans_le (min_le_right _ _)
    have h3 : pt (posAt U a (ck t₀ y₀)) ∈ (v.bank (x₁ / 2)).trace := by
      rw [hAb', arm_set r hA' hAo']
      refine Or.inr ⟨_, ((ck_lt_iff hy0).2 hy2).le, fun w hw => ?_, rfl⟩
      rcases hs0.eq_or_lt with h4 | h4
      · rw [ho, opn, ite_eq_left h4.symm] at hw; simp at hw
      · rw [ho, opn_left h4] at hw
        rw [← Option.some.inj hw]; exact ck_low hy0 (hts h4)
    rw [bank_set hv.1 (hJI hxJ)] at h3
    obtain ⟨t, ht, he⟩ := h3
    have hyJ : t * (x₁ / 2) ∈ J := ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    have h5 := hple _ hyJ 0 h0J (mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith))
    have h6 : p (t * (x₁ / 2)) ∈ Ioo (-ik t₀ q) 0 := ⟨(hpm _ hyJ).1, h5.trans_lt h⟩
    have h6' : 0 < -p (t * (x₁ / 2)) := by linarith [h6.2]
    have h7 := (ck_lt_iff (T := (q : ℝ)) h6').2 (by linarith [h6.1])
    have h8 : ck t₀ y₀ < ck t₀ (-p (t * (x₁ / 2))) := ck_mono t₀ hy0 h6' (by linarith)
    have he : v.f (realPt (t * (x₁ / 2))) = pt (posAt U a (ck t₀ y₀)) := he
    rw [← hpv _ hyJ, Ct.val_lft S.m.ln h6, S.m.eta r.fine (h8.trans h7).le] at he
    have h9 := (Ct.lft (-y₀) ⟨by linarith [(hpm 0 h0J).1], by linarith⟩).2.2
    rw [neg_neg] at h9
    exact h9 _ h8 h7.le (OnePoint.coe_injective he)
  have hp0 : p 0 = 0 := le_antisymm hup hlo
  have hforce : g 0 + 2 * π * k + e.U q = -e.X q := by
    have h3 := hpe 0 h0J
    rw [hp0, Ct.force] at h3
    linarith
  have hsh : ∀ z ∈ H, z + 2 * π * k ∈ H := fun z hz => by
    show 0 < (z + 2 * π * k).im
    have : (z + 2 * π * k).im = z.im := by simp
    rw [this]; exact hz
  have him : ∀ z : ℂ, (z + 2 * π * k).im = z.im := fun z => by simp
  have hlim : ∀ y : ℝ, Tendsto (fun z : ℂ => z + 2 * π * k) (𝓝[H] (y : ℂ)) (𝓝[H] ((y + 2 * π * k : ℝ) : ℂ)) := fun y => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hsh z hz⟩
    have h3 : Tendsto (fun z : ℂ => z + 2 * π * k) (𝓝 (y : ℂ)) (𝓝 ((y : ℂ) + 2 * π * k)) := (by fun_prop : Continuous fun z : ℂ => z + 2 * π * k).tendsto _
    push_cast
    exact h3.mono_left nhdsWithin_le_nhds
  refine ⟨fun z => ψ z + 2 * π * k, fun x => g x + 2 * π * k, ⟨E.op, E.oc, E.diff.add_const _, fun z hz w hw h => E.inj hz hw (add_right_cancel h),
    fun z hz => hsh _ (E.maps hz), fun x hx => (E.lim x hx).congr fun z => (him _).symm⟩, fun z hz => ?_, fun x hx y hy h => ?_, fun x hx => ⟨(hlim _).comp (gp x hx).1,
    fun ρ hρ => ?_⟩, hk, hforce⟩
  · rw [hψ z hz, Psi_period, Complex.exp_sub, show 2 * π * k * I = k * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I, div_one]
  · have := gm hx hy h
    show g x + _ < g y + _
    linarith
  · obtain ⟨δ, hδ, h3⟩ := (gp x hx).2.2 ρ hρ
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨z, hz, he⟩ := h3 (show y - 2 * π * k ∈ ball (g x : ℂ) δ ∩ H from ⟨by
      have h4 := hy.1
      rw [mem_ball, dist_eq_norm] at h4 ⊢
      convert h4 using 2; push_cast; ring, by
      show 0 < (y - 2 * π * k).im
      have : (y - 2 * π * k).im = y.im := by simp
      rw [this]; exact hy.2⟩)
    exact ⟨z, hz, by show ψ z + _ = y; rw [he]; ring⟩

end IGBlueprint.Lib.N37_4Fin
