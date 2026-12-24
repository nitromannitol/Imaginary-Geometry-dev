import Mathlib

/-! ## Two paths with a common arc ending at a point of the line start on the same side of it

The planar step of the contact statement. Both arcs up to the point are closed by two segments below the line, and the turning
numbers of the two loops are compared. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Side

open Set Complex
open scoped Real

/-- `g` turns around `w` by the angle `d` on `[0,1]`. -/
def Turn (g : ℝ → ℂ) (w : ℂ) (d : ℝ) : Prop :=
  ∃ Λ : ℝ → ℂ, ContinuousOn Λ (Icc 0 1) ∧ (∀ r ∈ Icc (0:ℝ) 1, exp (Λ r) = g r - w) ∧ d = (Λ 1).im - (Λ 0).im

theorem zero_mem01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩

theorem one_mem01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- A continuous function on `[0,1]` with integer values has the same value at both ends. -/
theorem int_ends {k : ℝ → ℝ} (kc : ContinuousOn k (Icc 0 1)) (kint : ∀ r ∈ Icc (0:ℝ) 1, ∃ n : ℤ, k r = n) : k 0 = k 1 := by
  by_contra hk01
  obtain ⟨n, hn⟩ := kint 0 zero_mem01
  obtain ⟨m, hm⟩ := kint 1 one_mem01
  have hnm : n ≠ m := fun e => hk01 (by rw [hn, hm, e])
  have half : ∀ q : ℤ, (q : ℝ) + 1/2 ∈ uIcc (k 0) (k 1) → False := by
    intro q hq
    obtain ⟨r, hr0, hr⟩ := intermediate_value_uIcc (a := (0:ℝ)) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact kc) hq
    rw [uIcc_of_le zero_le_one] at hr0
    obtain ⟨j, hj⟩ := kint r hr0
    rw [hj] at hr
    have : (2 : ℤ) * j = 2 * q + 1 := by
      have h2 : (2 : ℝ) * j = 2 * q + 1 := by rw [hr]; ring
      exact_mod_cast h2
    omega
  rcases lt_or_gt_of_ne hnm with hl | hl
  · refine half n (mem_uIcc_of_le ?_ ?_)
    · rw [hn]; linarith
    · rw [hm]
      have : (n:ℝ) + 1 ≤ m := by exact_mod_cast hl
      linarith
  · refine half m (mem_uIcc_of_ge ?_ ?_)
    · rw [hm]; linarith
    · rw [hn]
      have : (m:ℝ) + 1 ≤ n := by exact_mod_cast hl
      linarith

/-- A continuous logarithm of a nonvanishing function on the plane `ℝ × ℝ`. -/
theorem log_lift {F : ℝ × ℝ → ℂ} (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) :
    ∃ Λ : ℝ × ℝ → ℂ, Continuous Λ ∧ ∀ x, exp (Λ x) = F x := by
  let q : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨exp z, exp_ne_zero z⟩
  have hq : IsCoveringMap q := Complex.isCoveringMap_exp
  let G : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨F x, h0 x⟩, hF.subtype_mk _⟩
  have e0 : q (log (G (0, 0)).1) = G (0, 0) := Subtype.ext (exp_log (G (0, 0)).2)
  obtain ⟨Λ, ⟨-, hΛ⟩, -⟩ := hq.existsUnique_continuousMap_lifts G (0, 0) _ e0
  exact ⟨Λ, Λ.continuous, fun x => congrArg Subtype.val (congrFun hΛ x)⟩

theorem projI_of_mem {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : (projIcc (0:ℝ) 1 zero_le_one r : ℝ) = r := by
  rw [projIcc_of_mem zero_le_one hr]

theorem cont_proj {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) :
    Continuous fun r => g (projIcc (0:ℝ) 1 zero_le_one r) :=
  hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun r => (projIcc 0 1 zero_le_one r).2

theorem turn_exists {g : ℝ → ℂ} {w : ℂ} (hg : ContinuousOn g (Icc 0 1)) (h0 : ∀ r ∈ Icc (0:ℝ) 1, g r ≠ w) :
    ∃ d, Turn g w d := by
  obtain ⟨Λ, hΛc, hΛ⟩ := log_lift (F := fun x : ℝ × ℝ => g (projIcc 0 1 zero_le_one x.1) - w)
    (((cont_proj hg).comp continuous_fst).sub continuous_const)
    fun x => sub_ne_zero.2 (h0 _ (projIcc 0 1 zero_le_one x.1).2)
  refine ⟨_, fun r => Λ (r, 0), (hΛc.comp (Continuous.prodMk_left 0)).continuousOn, fun r hr => ?_, rfl⟩
  have := hΛ (r, 0)
  rwa [projI_of_mem hr] at this

theorem turn_unique {g : ℝ → ℂ} {w : ℂ} {d d' : ℝ} (h : Turn g w d) (h' : Turn g w d') : d = d' := by
  obtain ⟨Λ, hc, he, rfl⟩ := h
  obtain ⟨Λ', hc', he', rfl⟩ := h'
  have two : (2:ℝ) * π ≠ 0 := by positivity
  have key : (fun r => ((Λ r).im - (Λ' r).im) / (2 * π)) 0 = (fun r => ((Λ r).im - (Λ' r).im) / (2 * π)) 1 := by
    refine int_ends (((continuous_im.comp_continuousOn hc).sub (continuous_im.comp_continuousOn hc')).div_const _)
      fun r hr => ?_
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((he r hr).trans (he' r hr).symm)
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    show ((Λ r).im - (Λ' r).im) / (2 * π) = n
    rw [this]
    field_simp
    ring
  have := (div_left_inj' two).1 key
  linarith

theorem turn_comp {g : ℝ → ℂ} {w : ℂ} {d : ℝ} (h : Turn g w d) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    (hm : MapsTo ψ (Icc 0 1) (Icc 0 1)) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) {g' : ℝ → ℂ} (e : ∀ r ∈ Icc (0:ℝ) 1, g' r = g (ψ r)) :
    Turn g' w d := by
  obtain ⟨Λ, hc, he, rfl⟩ := h
  exact ⟨Λ ∘ ψ, hc.comp hψ hm, fun r hr => (he _ (hm hr)).trans (by rw [e r hr]), by simp [h0, h1]⟩

theorem turn_rev {g : ℝ → ℂ} {w : ℂ} {d : ℝ} (h : Turn g w d) {g' : ℝ → ℂ} (e : ∀ r ∈ Icc (0:ℝ) 1, g' r = g (1 - r)) :
    Turn g' w (-d) := by
  obtain ⟨Λ, hc, he, rfl⟩ := h
  have hm : MapsTo (fun r : ℝ => 1 - r) (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩
  refine ⟨fun r => Λ (1 - r), hc.comp (continuousOn_const.sub continuousOn_id) hm,
    fun r hr => (he _ (hm hr)).trans (by rw [e r hr]), by simp⟩

/-- Four pieces which form a loop. -/
def Loop (g : Fin 4 → ℝ → ℂ) : Prop := g 0 1 = g 1 0 ∧ g 1 1 = g 2 0 ∧ g 2 1 = g 3 0 ∧ g 3 1 = g 0 0

/-- The turning number of a loop is the same at both ends of a path which avoids the loop. -/
theorem loop_const {g : Fin 4 → ℝ → ℂ} (hg : ∀ i, ContinuousOn (g i) (Icc 0 1)) (hl : Loop g) {w : ℝ → ℂ}
    (hw : ContinuousOn w (Icc 0 1)) (off : ∀ l ∈ Icc (0:ℝ) 1, ∀ i, ∀ r ∈ Icc (0:ℝ) 1, g i r ≠ w l)
    {d e : Fin 4 → ℝ} (hd : ∀ i, Turn (g i) (w 0) (d i)) (he : ∀ i, Turn (g i) (w 1) (e i)) : ∑ i, d i = ∑ i, e i := by
  have lift : ∀ i, ∃ Λ : ℝ × ℝ → ℂ, Continuous Λ ∧ ∀ x : ℝ × ℝ,
      exp (Λ x) = g i (projIcc 0 1 zero_le_one x.2) - w (projIcc 0 1 zero_le_one x.1) := fun i =>
    log_lift (((cont_proj (hg i)).comp continuous_snd).sub ((cont_proj hw).comp continuous_fst))
      fun x => sub_ne_zero.2 (off _ (projIcc 0 1 zero_le_one x.1).2 i _ (projIcc 0 1 zero_le_one x.2).2)
  choose Λ hΛc hΛ using lift
  have at_ : ∀ l ∈ Icc (0:ℝ) 1, ∀ i, Turn (g i) (w l) ((Λ i (l, 1)).im - (Λ i (l, 0)).im) := by
    intro l hl' i
    refine ⟨fun r => Λ i (l, r), ((hΛc i).comp (Continuous.prodMk_right l)).continuousOn, fun r hr => ?_, rfl⟩
    have := hΛ i (l, r)
    rwa [projI_of_mem hr, projI_of_mem hl'] at this
  set D : ℝ → ℝ := fun l => ∑ i, ((Λ i (l, 1)).im - (Λ i (l, 0)).im) with hD
  have two : (2:ℝ) * π ≠ 0 := by positivity
  have key : (fun l => D l / (2 * π)) 0 = (fun l => D l / (2 * π)) 1 := by
    have Dc : Continuous D := by
      refine continuous_finset_sum _ fun i _ => ?_
      exact (continuous_im.comp ((hΛc i).comp (Continuous.prodMk_left 1))).sub
        (continuous_im.comp ((hΛc i).comp (Continuous.prodMk_left 0)))
    refine int_ends (Dc.div_const _).continuousOn fun l hl' => ?_
    have val : ∀ i, ∀ r ∈ Icc (0:ℝ) 1, exp (Λ i (l, r)) = g i r - w l := fun i r hr => by
      have := hΛ i (l, r)
      rwa [projI_of_mem hr, projI_of_mem hl'] at this
    have ne : ∀ i, ∀ r ∈ Icc (0:ℝ) 1, g i r - w l ≠ 0 := fun i r hr => sub_ne_zero.2 (off l hl' i r hr)
    have one : exp (∑ i, (Λ i (l, 1) - Λ i (l, 0))) = 1 := by
      rw [exp_sum]
      simp only [Fin.prod_univ_four, exp_sub, val _ _ one_mem01, val _ _ zero_mem01]
      obtain ⟨l1, l2, l3, l4⟩ := hl
      rw [l1, l2, l3, l4]
      have n0 := ne 0 0 zero_mem01
      have n1 := ne 1 0 zero_mem01
      have n2 := ne 2 0 zero_mem01
      have n3 := ne 3 0 zero_mem01
      field_simp
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 one
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp [Complex.im_sum] at this
    show D l / (2 * π) = n
    rw [hD]
    simp only
    rw [Finset.sum_sub_distrib, this]
    field_simp
  have h01 := (div_left_inj' two).1 key
  have e0 : D 0 = ∑ i, d i := Finset.sum_congr rfl fun i _ => turn_unique (at_ 0 zero_mem01 i) (hd i)
  have e1 : D 1 = ∑ i, e i := Finset.sum_congr rfl fun i _ => turn_unique (at_ 1 one_mem01 i) (he i)
  rw [← e0, ← e1, h01]

/-- A loop in a half plane does not turn around a point outside it. -/
theorem loop_far {g : Fin 4 → ℝ → ℂ} (hg : ∀ i, ContinuousOn (g i) (Icc 0 1)) (hl : Loop g) {W a : ℂ} (ha : a ≠ 0)
    (far : ∀ i, ∀ r ∈ Icc (0:ℝ) 1, 0 < ((g i r - W) / a).re) {d : Fin 4 → ℝ} (hd : ∀ i, Turn (g i) W (d i)) :
    ∑ i, d i = 0 := by
  have at_ : ∀ i, Turn (g i) W ((log ((g i 1 - W) / a)).im - (log ((g i 0 - W) / a)).im) := by
    intro i
    refine ⟨fun r => log ((g i r - W) / a) + log a, ?_, fun r hr => ?_, by simp⟩
    · refine (ContinuousOn.clog (((hg i).sub continuousOn_const).div_const _) fun r hr => ?_).add continuousOn_const
      exact Or.inl (far i r hr)
    · have h0 : (g i r - W) / a ≠ 0 := fun e => by
        have := far i r hr
        rw [e] at this
        simp at this
      rw [exp_add, exp_log h0, exp_log ha, div_mul_cancel₀ _ ha]
  rw [Finset.sum_congr rfl fun i _ => turn_unique (hd i) (at_ i), Fin.sum_univ_four]
  obtain ⟨l1, l2, l3, l4⟩ := hl
  rw [l1, l2, l3, l4]
  ring

/-- the angle seen from below the point, for a piece in the closed upper half plane -/
def θu (z : ℂ) : ℝ := arg (-I * z) + π / 2

/-- the same for a piece in the closed lower half plane -/
def θl (z : ℂ) : ℝ := arg (I * z) - π / 2

theorem turn_upper {g : ℝ → ℂ} {w : ℂ} (hg : ContinuousOn g (Icc 0 1)) (h : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ (g r - w).im ∧ g r ≠ w) :
    Turn g w (θu (g 1 - w) - θu (g 0 - w)) := by
  have slit : ∀ r ∈ Icc (0:ℝ) 1, -I * (g r - w) ∈ slitPlane := by
    intro r hr
    have e1 : (-I * (g r - w)).re = (g r - w).im := by simp
    have e2 : (-I * (g r - w)).im = -(g r - w).re := by simp
    rcases (h r hr).1.lt_or_eq with p | p
    · exact Or.inl (e1 ▸ p)
    · refine Or.inr fun q => sub_ne_zero.2 (h r hr).2 (Complex.ext ?_ p.symm)
      rw [e2, neg_eq_zero] at q
      exact q
  refine ⟨fun r => log (-I * (g r - w)) + π / 2 * I, ?_, fun r hr => ?_, ?_⟩
  · exact (ContinuousOn.clog ((hg.sub continuousOn_const).const_smul (-I)) slit).add continuousOn_const
  · rw [exp_add, exp_log (slitPlane_ne_zero (slit r hr)), exp_pi_div_two_mul_I]
    linear_combination (-(g r - w)) * I_mul_I
  · simp [θu, log_im]

theorem turn_lower {g : ℝ → ℂ} {w : ℂ} (hg : ContinuousOn g (Icc 0 1)) (h : ∀ r ∈ Icc (0:ℝ) 1, (g r - w).im ≤ 0 ∧ g r ≠ w) :
    Turn g w (θl (g 1 - w) - θl (g 0 - w)) := by
  have slit : ∀ r ∈ Icc (0:ℝ) 1, I * (g r - w) ∈ slitPlane := by
    intro r hr
    have e1 : (I * (g r - w)).re = -(g r - w).im := by simp
    have e2 : (I * (g r - w)).im = (g r - w).re := by simp
    rcases (h r hr).1.lt_or_eq with p | p
    · exact Or.inl (by rw [e1]; exact neg_pos.2 p)
    · refine Or.inr fun q => sub_ne_zero.2 (h r hr).2 (Complex.ext ?_ p)
      rw [e2] at q
      exact q
  refine ⟨fun r => log (I * (g r - w)) + -π / 2 * I, ?_, fun r hr => ?_, ?_⟩
  · exact (ContinuousOn.clog ((hg.sub continuousOn_const).const_smul I) slit).add continuousOn_const
  · rw [exp_add, exp_log (slitPlane_ne_zero (slit r hr)), exp_neg_pi_div_two_mul_I]
    linear_combination (-(g r - w)) * I_mul_I
  · simp [θl, log_im]

theorem θ_diff {r : ℝ} (hr : r ≠ 0) : θu (r:ℂ) - θl (r:ℂ) = if r < 0 then 2 * π else 0 := by
  have u : -I * (r:ℂ) = ((-r : ℝ) : ℂ) * I := by push_cast; ring
  have l : I * (r:ℂ) = ((r : ℝ) : ℂ) * I := by ring
  have pos : ∀ a : ℝ, 0 < a → arg ((a:ℂ) * I) = π / 2 := fun a ha => by rw [arg_real_mul _ ha, arg_I]
  have neg : ∀ a : ℝ, a < 0 → arg ((a:ℂ) * I) = -(π / 2) := fun a ha => by
    rw [show (a:ℂ) * I = ((-a : ℝ) : ℂ) * -I by push_cast; ring, arg_real_mul _ (neg_pos.2 ha), arg_neg_I]
  rw [θu, θl, u, l]
  split_ifs with h
  · rw [pos _ (neg_pos.2 h), neg _ h]; ring
  · have h' : 0 < r := lt_of_le_of_ne (not_lt.1 h) hr.symm
    rw [neg _ (neg_lt_zero.2 h'), pos _ h']; ring

/-- the segment from `a` to `b` -/
def seg (a b : ℂ) (r : ℝ) : ℂ := a + r * (b - a)

theorem seg_cont (a b : ℂ) : Continuous (seg a b) := by unfold seg; fun_prop

theorem seg_zero (a b : ℂ) : seg a b 0 = a := by simp [seg]

theorem seg_one (a b : ℂ) : seg a b 1 = b := by simp [seg]

theorem seg_im (a b : ℂ) (r : ℝ) : (seg a b r).im = a.im + r * (b.im - a.im) := by simp [seg]

theorem seg_rev (a b : ℂ) (r : ℝ) : seg a b r = seg b a (1 - r) := by simp [seg]; ring

/-- A segment from a point of the line to a point below it meets the closed upper half plane at its start only. -/
theorem seg_down {a : ℝ} {p : ℂ} (hp : p.im < 0) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (seg (a:ℂ) p r).im ≤ 0 ∧ ∀ z : ℂ, 0 ≤ z.im → seg (a:ℂ) p r = z → z = a := by
  have e : (seg (a:ℂ) p r).im = r * p.im := by rw [seg_im]; simp
  refine ⟨e ▸ mul_nonpos_of_nonneg_of_nonpos hr.1 hp.le, fun z hz h => ?_⟩
  have h0 : r * p.im = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hr.1 hp.le) (e ▸ h ▸ hz)
  rcases mul_eq_zero.1 h0 with k | k
  · rw [← h, k, seg_zero]
  · exact absurd k hp.ne

/-- `E` and `L` are simple paths in the closed upper half plane from the points `y` and `v` of the line. They have a common arc
which ends at the point `x` of the line, and go on together for a while. `E` leaves a disc which holds it up to `x`, and `L`
ends higher than it has been up to `x`. Then `y` and `v` are on the same side of `x`. -/
theorem same_side {E L : ℝ → ℂ} (hE : ContinuousOn E (Icc 0 1)) (hL : ContinuousOn L (Icc 0 1)) (hEi : InjOn E (Icc 0 1))
    (hLi : InjOn L (Icc 0 1)) (hEim : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ (E s).im) (hLim : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ (L s).im)
    {y v x : ℝ} (hy : E 0 = y) (hv : L 0 = v) {q0 q t0 t : ℝ} (hq0 : 0 ≤ q0) (hq : q0 < q) (hq1 : q < 1) (ht0 : 0 ≤ t0)
    (ht : t0 < t) (ht1 : t < 1) (hEx : E q = x) (hLx : L t = x) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc t0 t))
    (hφm : MapsTo φ (Icc t0 t) (Icc q0 q)) (hφ0 : φ t0 = q0) (hφ1 : φ t = q) (hφL : ∀ s ∈ Icc t0 t, L s = E (φ s))
    (more : ∀ δ > (0:ℝ), ∃ u ∈ Ioc q 1, ∃ s ∈ Ioc t 1, E u = L s ∧ ‖E u - x‖ < δ)
    {c : ℂ} {R : ℝ} (hin : ∀ s ∈ Icc (0:ℝ) q, ‖E s - c‖ < R) (hout : R ≤ ‖E 1 - c‖)
    (deep : ∀ s ∈ Icc (0:ℝ) t, (L s).im < (L 1).im) : 0 < (y - x) * (v - x) := by
  have q01 : q0 ∈ Icc (0:ℝ) 1 := ⟨hq0, hq.le.trans hq1.le⟩
  have qI : q ∈ Icc (0:ℝ) 1 := ⟨hq0.trans hq.le, hq1.le⟩
  have t01 : t0 ∈ Icc (0:ℝ) 1 := ⟨ht0, ht.le.trans ht1.le⟩
  have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht0.trans ht.le, ht1.le⟩
  have hyx : y ≠ x := fun e => (hq0.trans_lt hq).ne (hEi zero_mem01 qI (by rw [hy, hEx, e]))
  have hvx : v ≠ x := fun e => (ht0.trans_lt ht).ne (hLi zero_mem01 tI (by rw [hv, hLx, e]))
  have hxR : ‖(x:ℂ) - c‖ < R := hEx ▸ hin q ⟨qI.1, le_rfl⟩
  have hyR : ‖(y:ℂ) - c‖ < R := hy ▸ hin 0 ⟨le_rfl, qI.1⟩
  have hR : 0 < R := (norm_nonneg _).trans_lt hxR
  set η : ℝ := (R - ‖(x:ℂ) - c‖) / 2 with hη
  have hη0 : 0 < η := half_pos (sub_pos.2 hxR)
  set p : ℂ := x - η * I with hp
  have pim : p.im < 0 := by simp [hp, hη0]
  have hpR : ‖p - c‖ < R := by
    have h1 : ‖p - c‖ ≤ ‖(x:ℂ) - c‖ + η := by
      rw [show p - c = ((x:ℂ) - c) + -(η * I) by rw [hp]; ring]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hη0.le]
    have h2 : ‖(x:ℂ) - c‖ + η < R := by rw [hη]; linarith
    exact h1.trans_lt h2
  -- the pieces
  have m0 : ∀ a ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, r * a ∈ Icc 0 a := fun a ha r hr =>
    ⟨mul_nonneg hr.1 ha.1, mul_le_of_le_one_left ha.1 hr.2⟩
  have m1 : ∀ a b : ℝ, a ≤ b → ∀ r ∈ Icc (0:ℝ) 1, a + r * (b - a) ∈ Icc a b := fun a b h r hr => by
    have h1 := mul_nonneg hr.1 (sub_nonneg.2 h)
    have h2 := mul_le_of_le_one_left (sub_nonneg.2 h) hr.2
    exact ⟨by linarith, by linarith⟩
  set A0 : ℝ → ℂ := fun r => E (r * q0) with hA0
  set A1 : ℝ → ℂ := fun r => E (q0 + r * (q - q0)) with hA1
  set B0 : ℝ → ℂ := fun r => L (r * t0) with hB0
  set B1 : ℝ → ℂ := fun r => L (t0 + r * (t - t0)) with hB1
  have A0m : ∀ r ∈ Icc (0:ℝ) 1, r * q0 ∈ Icc (0:ℝ) 1 := fun r hr =>
    ⟨(m0 q0 q01 r hr).1, (m0 q0 q01 r hr).2.trans q01.2⟩
  have B0m : ∀ r ∈ Icc (0:ℝ) 1, r * t0 ∈ Icc (0:ℝ) 1 := fun r hr =>
    ⟨(m0 t0 t01 r hr).1, (m0 t0 t01 r hr).2.trans t01.2⟩
  have A1m : ∀ r ∈ Icc (0:ℝ) 1, q0 + r * (q - q0) ∈ Icc (0:ℝ) 1 := fun r hr =>
    ⟨hq0.trans (m1 q0 q hq.le r hr).1, (m1 q0 q hq.le r hr).2.trans qI.2⟩
  have B1m : ∀ r ∈ Icc (0:ℝ) 1, t0 + r * (t - t0) ∈ Icc (0:ℝ) 1 := fun r hr =>
    ⟨ht0.trans (m1 t0 t ht.le r hr).1, (m1 t0 t ht.le r hr).2.trans tI.2⟩
  have A0c : ContinuousOn A0 (Icc 0 1) := hE.comp (Continuous.continuousOn (by fun_prop)) A0m
  have A1c : ContinuousOn A1 (Icc 0 1) := hE.comp (Continuous.continuousOn (by fun_prop)) A1m
  have B0c : ContinuousOn B0 (Icc 0 1) := hL.comp (Continuous.continuousOn (by fun_prop)) B0m
  have B1c : ContinuousOn B1 (Icc 0 1) := hL.comp (Continuous.continuousOn (by fun_prop)) B1m
  set gA : Fin 4 → ℝ → ℂ := ![A0, A1, seg x p, seg p y] with hgA
  set gB : Fin 4 → ℝ → ℂ := ![B0, B1, seg x p, seg p v] with hgB
  set gD : Fin 4 → ℝ → ℂ := ![A0, fun r => B0 (1 - r), seg v p, seg p y] with hgD
  have rm : MapsTo (fun r : ℝ => 1 - r) (Icc 0 1) (Icc 0 1) := fun r hr => ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩
  have gAc : ∀ i, ContinuousOn (gA i) (Icc 0 1) := by
    intro i; fin_cases i
    exacts [A0c, A1c, (seg_cont _ _).continuousOn, (seg_cont _ _).continuousOn]
  have gBc : ∀ i, ContinuousOn (gB i) (Icc 0 1) := by
    intro i; fin_cases i
    exacts [B0c, B1c, (seg_cont _ _).continuousOn, (seg_cont _ _).continuousOn]
  have gDc : ∀ i, ContinuousOn (gD i) (Icc 0 1) := by
    intro i; fin_cases i
    exacts [A0c, B0c.comp (continuousOn_const.sub continuousOn_id) rm, (seg_cont _ _).continuousOn,
      (seg_cont _ _).continuousOn]
  have emm : E q0 = L t0 := by rw [← hφ0]; exact (hφL t0 ⟨le_rfl, ht.le⟩).symm
  have lA : Loop gA := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show E (1 * q0) = E (q0 + 0 * (q - q0)); rw [one_mul, zero_mul, add_zero]
    · show E (q0 + 1 * (q - q0)) = seg x p 0; rw [one_mul, add_sub_cancel, hEx, seg_zero]
    · show seg x p 1 = seg p y 0; rw [seg_one, seg_zero]
    · show seg p y 1 = E (0 * q0); rw [seg_one, zero_mul, hy]
  have lB : Loop gB := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show L (1 * t0) = L (t0 + 0 * (t - t0)); rw [one_mul, zero_mul, add_zero]
    · show L (t0 + 1 * (t - t0)) = seg x p 0; rw [one_mul, add_sub_cancel, hLx, seg_zero]
    · show seg x p 1 = seg p v 0; rw [seg_one, seg_zero]
    · show seg p v 1 = L (0 * t0); rw [seg_one, zero_mul, hv]
  have lD : Loop gD := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show E (1 * q0) = L ((1 - 0) * t0); rw [one_mul, sub_zero, one_mul, emm]
    · show L ((1 - 1) * t0) = seg v p 0; rw [sub_self, zero_mul, hv, seg_zero]
    · show seg v p 1 = seg p y 0; rw [seg_one, seg_zero]
    · show seg p y 1 = E (0 * q0); rw [seg_one, zero_mul, hy]
  -- a ball around `x` which the difference loop avoids
  set K : Set ℂ := A0 '' Icc 0 1 ∪ B0 '' Icc 0 1 ∪ seg v p '' Icc 0 1 ∪ seg p y '' Icc 0 1 with hK
  have Kc : IsClosed K := by
    refine IsCompact.isClosed ?_
    exact (((isCompact_Icc.image_of_continuousOn A0c).union (isCompact_Icc.image_of_continuousOn B0c)).union
      (isCompact_Icc.image (seg_cont _ _))).union (isCompact_Icc.image (seg_cont _ _))
  have xim : (0:ℝ) ≤ (x:ℂ).im := by simp
  have xK : (x:ℂ) ∉ K := by
    rintro (((⟨r, hr, e⟩ | ⟨r, hr, e⟩) | ⟨r, hr, e⟩) | ⟨r, hr, e⟩)
    · have := hEi (A0m r hr) qI (e.trans hEx.symm)
      exact absurd this ((m0 q0 q01 r hr).2.trans_lt hq).ne
    · have := hLi (B0m r hr) tI (e.trans hLx.symm)
      exact absurd this ((m0 t0 t01 r hr).2.trans_lt ht).ne
    · exact hvx (by exact_mod_cast ((seg_down pim hr).2 x xim e).symm)
    · rw [seg_rev] at e
      have hr' : 1 - r ∈ Icc (0:ℝ) 1 := rm hr
      exact hyx (by exact_mod_cast ((seg_down pim hr').2 x xim e).symm)
  obtain ⟨ρ, hρ, ball⟩ := Metric.isOpen_iff.1 Kc.isOpen_compl x xK
  obtain ⟨u, hu, s, hs, hz, hzx⟩ := more ρ hρ
  set z : ℂ := E u with hzdef
  have uI : u ∈ Icc (0:ℝ) 1 := ⟨qI.1.trans hu.1.le, hu.2⟩
  have sI : s ∈ Icc (0:ℝ) 1 := ⟨tI.1.trans hs.1.le, hs.2⟩
  -- the rest of `E` avoids the first loop, the rest of `L` the second
  have offA : ∀ u' ∈ Icc u 1, ∀ i, ∀ r ∈ Icc (0:ℝ) 1, gA i r ≠ E u' := by
    intro u' hu' i r hr
    have u'q : q < u' := hu.1.trans_le hu'.1
    have u'I : u' ∈ Icc (0:ℝ) 1 := ⟨qI.1.trans u'q.le, hu'.2⟩
    have im := hEim u' u'I
    fin_cases i
    · intro e
      have := hEi (A0m r hr) u'I e
      exact absurd this (((m0 q0 q01 r hr).2.trans_lt hq).trans u'q).ne
    · intro e
      have := hEi (A1m r hr) u'I e
      exact absurd this ((m1 q0 q hq.le r hr).2.trans_lt u'q).ne
    · intro e
      have := (seg_down pim hr).2 _ im e
      exact u'q.ne' (hEi u'I qI (this.trans hEx.symm))
    · intro e
      change seg p y r = E u' at e
      rw [seg_rev] at e
      have := (seg_down pim (rm hr)).2 _ im e
      exact ((hq0.trans_lt hq).trans u'q).ne' (hEi u'I zero_mem01 (this.trans hy.symm))
  have offB : ∀ s' ∈ Icc s 1, ∀ i, ∀ r ∈ Icc (0:ℝ) 1, gB i r ≠ L s' := by
    intro s' hs' i r hr
    have s't : t < s' := hs.1.trans_le hs'.1
    have s'I : s' ∈ Icc (0:ℝ) 1 := ⟨tI.1.trans s't.le, hs'.2⟩
    have im := hLim s' s'I
    fin_cases i
    · intro e
      have := hLi (B0m r hr) s'I e
      exact absurd this (((m0 t0 t01 r hr).2.trans_lt ht).trans s't).ne
    · intro e
      have := hLi (B1m r hr) s'I e
      exact absurd this ((m1 t0 t ht.le r hr).2.trans_lt s't).ne
    · intro e
      have := (seg_down pim hr).2 _ im e
      exact s't.ne' (hLi s'I tI (this.trans hLx.symm))
    · intro e
      change seg p v r = L s' at e
      rw [seg_rev] at e
      have := (seg_down pim (rm hr)).2 _ im e
      exact ((ht0.trans_lt ht).trans s't).ne' (hLi s'I zero_mem01 (this.trans hv.symm))
  have zA : ∀ i, ∀ r ∈ Icc (0:ℝ) 1, gA i r ≠ z := offA u ⟨le_rfl, hu.2⟩
  have zB : ∀ i, ∀ r ∈ Icc (0:ℝ) 1, gB i r ≠ z := hz ▸ offB s ⟨le_rfl, hs.2⟩
  choose a ha using fun i => turn_exists (gAc i) (zA i)
  choose b hb using fun i => turn_exists (gBc i) (zB i)
  -- the first loop does not turn around `z`
  have sumA : ∑ i, a i = 0 := by
    set w : ℝ → ℂ := fun l => E (u + l * (1 - u)) with hw
    have wm : ∀ l ∈ Icc (0:ℝ) 1, u + l * (1 - u) ∈ Icc u 1 := fun l hl => m1 u 1 hu.2 l hl
    have wc : ContinuousOn w (Icc 0 1) := hE.comp (Continuous.continuousOn (by fun_prop))
      fun l hl => ⟨uI.1.trans (wm l hl).1, (wm l hl).2⟩
    have w0 : w 0 = z := by simp [hw, hzdef]
    have w1 : w 1 = E 1 := by simp [hw]
    have off1 : ∀ i, ∀ r ∈ Icc (0:ℝ) 1, gA i r ≠ E 1 := offA 1 ⟨hu.2, le_rfl⟩
    choose a' ha' using fun i => turn_exists (gAc i) (off1 i)
    rw [loop_const gAc lA wc (fun l hl => offA _ (wm l hl)) (fun i => w0 ▸ ha i) (fun i => w1 ▸ ha' i)]
    have hE1 : c - E 1 ≠ 0 := fun e => by
      rw [sub_eq_zero] at e
      rw [← e, sub_self, norm_zero] at hout
      exact absurd hout (not_le.2 hR)
    have hRc : R ≤ ‖c - E 1‖ := by rw [norm_sub_rev]; exact hout
    have disc : ∀ i, ∀ r ∈ Icc (0:ℝ) 1, ‖gA i r - c‖ < R := by
      have sd : ∀ a b : ℂ, ‖a - c‖ < R → ‖b - c‖ < R → ∀ r ∈ Icc (0:ℝ) 1, ‖seg a b r - c‖ < R := by
        intro a b ha hb r hr
        have := (convex_ball c R).add_smul_sub_mem (x := a) (y := b) (by simpa [dist_eq_norm] using ha)
          (by simpa [dist_eq_norm] using hb) hr
        simpa [seg, dist_eq_norm, Complex.real_smul] using this
      intro i r hr
      fin_cases i
      · exact hin _ ⟨(m0 q0 q01 r hr).1, (m0 q0 q01 r hr).2.trans hq.le⟩
      · exact hin _ ⟨hq0.trans (m1 q0 q hq.le r hr).1, (m1 q0 q hq.le r hr).2⟩
      · exact sd _ _ hxR hpR r hr
      · exact sd _ _ hpR hyR r hr
    refine loop_far gAc lA hE1 (fun i r hr => ?_) ha'
    have e : (gA i r - E 1) / (c - E 1) = 1 + (gA i r - c) / (c - E 1) := by
      field_simp
      ring
    have h1 : ‖(gA i r - c) / (c - E 1)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hE1)]
      exact (disc i r hr).trans_le hRc
    have h2 := (abs_le.1 (abs_re_le_norm ((gA i r - c) / (c - E 1)))).1
    rw [e, add_re, one_re]
    linarith
  -- nor does the second
  have sumB : ∑ i, b i = 0 := by
    set w : ℝ → ℂ := fun l => L (s + l * (1 - s)) with hw
    have wm : ∀ l ∈ Icc (0:ℝ) 1, s + l * (1 - s) ∈ Icc s 1 := fun l hl => m1 s 1 hs.2 l hl
    have wc : ContinuousOn w (Icc 0 1) := hL.comp (Continuous.continuousOn (by fun_prop))
      fun l hl => ⟨sI.1.trans (wm l hl).1, (wm l hl).2⟩
    have w0 : w 0 = z := by simp [hw, hz]
    have w1 : w 1 = L 1 := by simp [hw]
    have off1 : ∀ i, ∀ r ∈ Icc (0:ℝ) 1, gB i r ≠ L 1 := offB 1 ⟨hs.2, le_rfl⟩
    choose b' hb' using fun i => turn_exists (gBc i) (off1 i)
    rw [loop_const gBc lB wc (fun l hl => offB _ (wm l hl)) (fun i => w0 ▸ hb i) (fun i => w1 ▸ hb' i)]
    have top : 0 < (L 1).im := (hLim t tI).trans_lt (deep t ⟨tI.1, le_rfl⟩)
    have below : ∀ i, ∀ r ∈ Icc (0:ℝ) 1, (gB i r).im < (L 1).im := by
      intro i r hr
      fin_cases i
      · exact deep _ ⟨(m0 t0 t01 r hr).1, (m0 t0 t01 r hr).2.trans ht.le⟩
      · exact deep _ ⟨ht0.trans (m1 t0 t ht.le r hr).1, (m1 t0 t ht.le r hr).2⟩
      · exact (seg_down pim hr).1.trans_lt top
      · show (seg p v r).im < _
        rw [seg_rev]
        exact (seg_down pim (rm hr)).1.trans_lt top
    refine loop_far gBc lB (a := -I) (neg_ne_zero.2 I_ne_zero) (fun i r hr => ?_) hb'
    have e : ((gB i r - L 1) / -I).re = (L 1).im - (gB i r).im := by
      rw [div_neg, div_I]
      simp
    rw [e]
    exact sub_pos.2 (below i r hr)
  -- the difference loop turns by the same angle around `x` and around `z`
  have Dx : ∀ i, ∀ r ∈ Icc (0:ℝ) 1, ∀ w ∈ Metric.ball (x:ℂ) ρ, gD i r ≠ w := by
    intro i r hr w hw e
    refine ball hw (e ▸ ?_)
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl ⟨r, hr, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨1 - r, rm hr, rfl⟩))
    · exact Or.inl (Or.inr ⟨r, hr, rfl⟩)
    · exact Or.inr ⟨r, hr, rfl⟩
  have zball : z ∈ Metric.ball (x:ℂ) ρ := by rwa [Metric.mem_ball, dist_eq_norm]
  have A0x : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ (A0 r - x).im ∧ A0 r ≠ x := fun r hr =>
    ⟨by simpa using hEim _ (A0m r hr), Dx 0 r hr x (Metric.mem_ball_self hρ)⟩
  have B0x : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ (B0 r - x).im ∧ B0 r ≠ x := fun r hr => by
    refine ⟨by simpa using hLim _ (B0m r hr), ?_⟩
    have := Dx 1 (1 - r) (rm hr) x (Metric.mem_ball_self hρ)
    change B0 (1 - (1 - r)) ≠ x at this
    rwa [sub_sub_cancel] at this
  have low : ∀ g : ℝ → ℂ, (∀ r ∈ Icc (0:ℝ) 1, (g r).im ≤ 0) → (∀ r ∈ Icc (0:ℝ) 1, g r ≠ x) →
      ∀ r ∈ Icc (0:ℝ) 1, (g r - x).im ≤ 0 ∧ g r ≠ x := fun g h1 h2 r hr => ⟨by simpa using h1 r hr, h2 r hr⟩
  have T0 := turn_upper A0c A0x
  have T1 := turn_rev (turn_upper B0c B0x) (g' := fun r => B0 (1 - r)) fun _ _ => rfl
  have T2 := turn_lower (w := x) (seg_cont v p).continuousOn
    (low _ (fun r hr => (seg_down pim hr).1) fun r hr => Dx 2 r hr x (Metric.mem_ball_self hρ))
  have T3 := turn_lower (w := x) (seg_cont p y).continuousOn
    (low _ (fun r hr => by rw [seg_rev]; exact (seg_down pim (rm hr)).1) fun r hr => Dx 3 r hr x (Metric.mem_ball_self hρ))
  -- at `z`
  have zD : ∀ i, Turn (gD i) z (![a 0, -(b 0), -(b 3), a 3] i) := by
    intro i; fin_cases i
    · exact ha 0
    · exact turn_rev (hb 0) (g' := fun r => B0 (1 - r)) fun _ _ => rfl
    · exact turn_rev (hb 3) (g' := seg v p) fun r _ => seg_rev _ _ _
    · exact ha 3
  have dx : ∀ i, Turn (gD i) x (![θu (A0 1 - x) - θu (A0 0 - x), -(θu (B0 1 - x) - θu (B0 0 - x)),
      θl (seg v p 1 - x) - θl (seg v p 0 - x), θl (seg p y 1 - x) - θl (seg p y 0 - x)] i) := by
    intro i; fin_cases i
    exacts [T0, T1, T2, T3]
  have D : ∑ i, ![θu (A0 1 - x) - θu (A0 0 - x), -(θu (B0 1 - x) - θu (B0 0 - x)),
      θl (seg v p 1 - x) - θl (seg v p 0 - x), θl (seg p y 1 - x) - θl (seg p y 0 - x)] i
      = ∑ i, ![a 0, -(b 0), -(b 3), a 3] i := by
    set w : ℝ → ℂ := seg x z with hw
    have wb : ∀ l ∈ Icc (0:ℝ) 1, w l ∈ Metric.ball (x:ℂ) ρ := fun l hl => by
      have := (convex_ball (x:ℂ) ρ).add_smul_sub_mem (x := (x:ℂ)) (y := z) (Metric.mem_ball_self hρ) zball hl
      simpa [hw, seg, Complex.real_smul] using this
    refine loop_const gDc lD (seg_cont _ _).continuousOn (fun l hl i r hr => Dx i r hr _ (wb l hl))
      (fun i => ?_) (fun i => ?_)
    · rw [seg_zero]; exact dx i
    · rw [seg_one]; exact zD i
  -- the reparametrised common arc turns by the same angle
  have a1b1 : b 1 = a 1 := by
    set ψ : ℝ → ℝ := fun r => (φ (t0 + r * (t - t0)) - q0) / (q - q0) with hψ
    have qq : 0 < q - q0 := sub_pos.2 hq
    have tm := m1 t0 t ht.le
    have ψc : ContinuousOn ψ (Icc 0 1) :=
      ((hφ.comp (Continuous.continuousOn (by fun_prop)) tm).sub continuousOn_const).div_const _
    have ψm : MapsTo ψ (Icc 0 1) (Icc 0 1) := fun r hr => by
      have h := hφm (tm r hr)
      exact ⟨div_nonneg (sub_nonneg.2 h.1) qq.le, (div_le_one qq).2 (sub_le_sub_right h.2 _)⟩
    have h := turn_comp (ha 1) ψc ψm (g' := B1) (by simp [hψ, hφ0])
      (by simp only [hψ, one_mul, add_sub_cancel, hφ1]; exact div_self qq.ne') fun r hr => by
        show L (t0 + r * (t - t0)) = E (q0 + ψ r * (q - q0))
        rw [hψ]
        simp only
        rw [div_mul_cancel₀ _ qq.ne', add_sub_cancel]
        exact hφL _ (tm r hr)
    exact turn_unique (hb 1) h
  have a2b2 : b 2 = a 2 := turn_unique (hb 2) (ha 2)
  -- the values
  simp only [Fin.sum_univ_four] at sumA sumB D
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at D
  have zero : -(θu (B0 1 - x) - θu (B0 0 - x)) + (θu (A0 1 - x) - θu (A0 0 - x))
      + (θl (seg v p 1 - x) - θl (seg v p 0 - x)) + (θl (seg p y 1 - x) - θl (seg p y 0 - x)) = 0 := by
    linarith
  have v1 : A0 0 - x = ((y - x : ℝ) : ℂ) := by simp [hA0, hy]
  have v2 : B0 0 - x = ((v - x : ℝ) : ℂ) := by simp [hB0, hv]
  have v3 : A0 1 - x = B0 1 - x := by simp [hA0, hB0, emm]
  have v4 : seg v p 0 - x = ((v - x : ℝ) : ℂ) := by simp [seg_zero]
  have v5 : seg p y 1 - x = ((y - x : ℝ) : ℂ) := by simp [seg_one]
  have v6 : seg v p 1 - x = seg p y 0 - x := by rw [seg_one, seg_zero]
  rw [v1, v2, v3, v4, v5, v6] at zero
  have key : θu ((v - x : ℝ) : ℂ) - θl ((v - x : ℝ) : ℂ) = θu ((y - x : ℝ) : ℂ) - θl ((y - x : ℝ) : ℂ) := by linarith
  rw [θ_diff (sub_ne_zero.2 hvx), θ_diff (sub_ne_zero.2 hyx)] at key
  have two : (0:ℝ) < 2 * π := by positivity
  rcases lt_or_gt_of_ne (sub_ne_zero.2 hyx) with h1 | h1
  · rcases lt_or_gt_of_ne (sub_ne_zero.2 hvx) with h2 | h2
    · exact mul_pos_of_neg_of_neg h1 h2
    · rw [if_pos h1, if_neg (not_lt.2 h2.le)] at key; exact absurd key two.ne
  · rcases lt_or_gt_of_ne (sub_ne_zero.2 hvx) with h2 | h2
    · rw [if_pos h2, if_neg (not_lt.2 h1.le)] at key; exact absurd key two.ne'
    · exact mul_pos h1 h2

end IGBlueprint.Lib.N79_1Side
