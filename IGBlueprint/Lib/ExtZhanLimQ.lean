import IGBlueprint.Lib.ExtZhanTail
import IGBlueprint.Lib.ExtZhanSym
import IGBlueprint.Lib.ExtZhanCmp

/-! # The tail estimate under the tilt, and stability of the accumulated rate -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open scoped NNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ l : ℝ} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {W W' : ℝ → ℝ}
  {a b : ι}

/-- The weights only involve points different from `a` and `b`. -/
def Mid (a b : ι) (m : ι → ι → ℝ) : Prop := ∀ i j, m i j ≠ 0 → (i ≠ a ∧ i ≠ b) ∧ j ≠ a ∧ j ≠ b

omit [Fintype ι] [DecidableEq ι] in
theorem gapF_mem {s : ℝ} (hs : 0 ≤ s) {c : ι} {y : ι → ℝ} (ha : 0 < y a) (hac : y a < y c) :
    gapF s a c y ∈ Icc (0 : ℝ) 1 := by
  have hc := ha.trans hac
  have h1 : 0 ≤ (y c - y a) / y c := div_nonneg (by linarith) hc.le
  exact ⟨Real.rpow_nonneg h1 s, Real.rpow_le_one h1 ((div_le_one hc).2 (by linarith)) hs⟩

theorem TFrame.tail_Q (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) {K s : ℝ} (hp : Par κ K l)
    (hK : 0 ≤ K) (hs : 0 < s) (hs1 : s ≤ 1) (hsκ : κ * s ≤ 4 - κ) {c : ι} {x : ι → ℝ}
    (hx : x ∈ Cfg a b) (hca : c ≠ a) (hcb : c ≠ b) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j)
    (hmid : Mid a b m) (hmax : ∀ i, i ≠ a → i ≠ b → i = c ∨ x i < x c) (T : ℝ≥0) :
    ∫ ω, Real.exp (-acc (drive κ B ω) x (lamR m) T) ∂Qm κ l P B a b x -
      K ^ 2 * (2 + 8 * wt m / (s * κ)) * ∫ ω, gapF s a c (Xv (drive κ B ω) x T) ∂Qm κ l P B a b x ≤
      ∫ ω, Real.exp (-Lam (drive κ B ω) m x) ∂Qm κ l P B a b x ∧
    ∫ ω, Real.exp (-Lam (drive κ B ω) m x) ∂Qm κ l P B a b x ≤
      ∫ ω, Real.exp (-acc (drive κ B ω) x (lamR m) T) ∂Qm κ l P B a b x := by
  have hl := hp.lt
  have hx0 := Cfg.pos hx
  have hac := (hx.2.2 c hca hcb).1
  have hQ := tf.isProb hκ hκ4 hl hx
  have hP := tf.bm.isProbabilityMeasure'
  have h0 := hh_pos' hκ hκ4 hl hx (self_mem_Ord hx0)
  set h0v := hh κ l (x a / x b) with hh0
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have hT := T.coe_nonneg
  have mA : Measurable[𝓕 T] fun ω => Real.exp (-acc (drive κ B ω) x (lamR m) T) :=
    Real.measurable_exp.comp (tf.toFrame.measurable_acc hx0 (contOn_lamR m) T).neg
  have cG : ContinuousOn (gapF s a c) (Ord x) := by
    refine ContinuousOn.rpow_const (((continuous_apply c).sub (continuous_apply a)).continuousOn.div
      (continuous_apply c).continuousOn fun y hy => (hy.1 c).ne') fun y hy => Or.inr hs.le
  have mG : Measurable[𝓕 T] fun ω => gapF s a c (Xv (drive κ B ω) x T) :=
    tf.toFrame.measurable_comp' hx0 cG hT le_rfl
  have hle := 𝓕.le T
  have bA : ∀ ω, Real.exp (-acc (drive κ B ω) x (lamR m) T) ∈ Icc (0 : ℝ) 1 := fun ω =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 ((tf.alive ω).acc_nonneg hm x hT))⟩
  have bG : ∀ ω, gapF s a c (Xv (drive κ B ω) x T) ∈ Icc (0 : ℝ) 1 := fun ω =>
    gapF_mem hs.le ((tf.alive ω).X_pos (hx0 a) hT) ((tf.alive ω).X_lt (hx0 a) hac hT)
  have ibd : ∀ {f : Ω → ℝ}, Measurable f → (∀ ω, f ω ∈ Icc (0 : ℝ) 1) → Integrable f (Qm κ l P B a b x) :=
    fun {f} hf hb => Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2)
  have iA := ibd (mA.mono hle le_rfl) bA
  have iG := ibd (mG.mono hle le_rfl) bG
  have iAG := ibd ((mA.mono hle le_rfl).mul (mG.mono hle le_rfl)) fun ω =>
    ⟨mul_nonneg (bA ω).1 (bG ω).1, mul_le_one₀ (bA ω).2 (bG ω).1 (bG ω).2⟩
  have mL : Measurable fun ω => Real.exp (-Lam (drive κ B ω) m x) :=
    Real.measurable_exp.comp (measurable_Lam tf m hx).neg
  have iL := ibd mL fun ω =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (Lam_nonneg hm x))⟩
  refine ⟨?_, integral_mono iL iA fun ω => Real.exp_le_exp.2 (neg_le_neg
    (acc_le_Lam (tf.alive ω) (tf.tame ω) hm hx hT))⟩
  have hw := wt_nonneg m
  have hmw : ∀ y ∈ Ord x, lamR m y ≤ 2 * wt m * (1 / y a - 1 / y c) ^ 2 := by
    intro y hy
    have hM : ∀ i, i ≠ a → i ≠ b → 1 / y c ≤ 1 / y i ∧ 1 / y i ≤ 1 / y a := fun i h1 h2 => by
      have e1 := one_div_le_one_div_of_le (hy.1 a) (hy.2 _ _ (hx.2.2 i h1 h2).1).le
      rcases hmax i h1 h2 with rfl | h3
      · exact ⟨le_rfl, e1⟩
      · exact ⟨one_div_le_one_div_of_le (hy.1 i) (hy.2 _ _ h3).le, e1⟩
    have h1 : ∀ i j, m i j * (2 * (1 / y i - 1 / y j) ^ 2) ≤ |m i j| * (2 * (1 / y a - 1 / y c) ^ 2) := by
      intro i j
      by_cases h : m i j = 0
      · simp [h]
      obtain ⟨⟨i1, i2⟩, j1, j2⟩ := hmid i j h
      obtain ⟨p1, p2⟩ := hM i i1 i2
      obtain ⟨p3, p4⟩ := hM j j1 j2
      have : (1 / y i - 1 / y j) ^ 2 ≤ (1 / y a - 1 / y c) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have := le_abs_self (m i j)
      gcongr
    calc lamR m y ≤ ∑ i, ∑ j, |m i j| * (2 * (1 / y a - 1 / y c) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = _ := by simp only [← Finset.sum_mul]; rw [wt]; ring
  obtain ⟨-, -, -, key⟩ := tf.tail hκ hκ4 hp hK hs hs1 hsκ hw hx hac (hx.2.2 c hca hcb).2 hm hmw T
  have e1 : ∀ ω, Real.exp (-acc (drive κ B ω) x (lamR (wp κ l a b m)) T) =
      Real.exp (-acc (drive κ B ω) x (lamR (sg a b (pl κ l))) T) *
        Real.exp (-acc (drive κ B ω) x (lamR m) T) := fun ω => by
    rw [← Real.exp_add]; congr 1
    have := (tf.alive ω).acc_add m (sg a b (pl κ l)) hx0 hT
    rw [show wp κ l a b m = fun i j => m i j + sg a b (pl κ l) i j from rfl, this]; ring
  have e2 : ∀ ω, Real.exp (-Lam (drive κ B ω) (wp κ l a b m) x) =
      Real.exp (-Lam (drive κ B ω) (sg a b (pl κ l)) x) * Real.exp (-Lam (drive κ B ω) m x) := fun ω => by
    rw [← Real.exp_add]; congr 1
    have := Lam_lin (tf.alive ω) (tf.tame ω) m (sg a b (pl κ l)) 1 1 hx
    simp only [one_mul] at this
    rw [show wp κ l a b m = fun i j => m i j + sg a b (pl κ l) i j from rfl, this]; ring
  have E1 : ∫ ω, disc (drive κ B ω) x (lamR (wp κ l a b m)) (fun y => hh κ l (y a / y b)) T ∂P =
      h0v * ∫ ω, Real.exp (-acc (drive κ B ω) x (lamR m) T) ∂Qm κ l P B a b x := by
    rw [tf.integral_Q_past hκ hκ4 hl hx T mA, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [densT, disc, e1, ← hh0]; field_simp
  have E2 : ∫ ω, disc (drive κ B ω) x (lamR (wp κ l a b m))
      (fun y => hh κ l (y a / y b) * gapF s a c y) T ∂P =
      h0v * ∫ ω, Real.exp (-acc (drive κ B ω) x (lamR m) T) * gapF s a c (Xv (drive κ B ω) x T)
        ∂Qm κ l P B a b x := by
    rw [tf.integral_Q_past hκ hκ4 hl hx T (g := fun ω => Real.exp (-acc (drive κ B ω) x (lamR m) T) *
      gapF s a c (Xv (drive κ B ω) x T)) (mA.mul mG), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [densT, disc, e1, ← hh0]; field_simp
  have E3 : ∫ ω, Real.exp (-Lam (drive κ B ω) (wp κ l a b m) x) * Fl κ l 1 ∂P =
      h0v * ∫ ω, Real.exp (-Lam (drive κ B ω) m x) ∂Qm κ l P B a b x := by
    rw [tf.integral_Q hκ hκ4 hl hx, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [dens, e2, ← hh0]; field_simp
  rw [E1, E2, E3] at key
  set C := K ^ 2 * (2 + 8 * wt m / (s * κ)) with hC
  have hC0 : 0 ≤ C := by positivity
  have h5 : ∫ ω, Real.exp (-acc (drive κ B ω) x (lamR m) T) * gapF s a c (Xv (drive κ B ω) x T)
      ∂Qm κ l P B a b x ≤ ∫ ω, gapF s a c (Xv (drive κ B ω) x T) ∂Qm κ l P B a b x :=
    integral_mono iAG iG fun ω => mul_le_of_le_one_left (bG ω).1 (bA ω).2
  have h6 := mul_le_mul_of_nonneg_left h5 hC0
  have h7 : h0v * (∫ ω, Real.exp (-acc (drive κ B ω) x (lamR m) T) ∂Qm κ l P B a b x -
      C * ∫ ω, Real.exp (-acc (drive κ B ω) x (lamR m) T) * gapF s a c (Xv (drive κ B ω) x T)
        ∂Qm κ l P B a b x) ≤ h0v * ∫ ω, Real.exp (-Lam (drive κ B ω) m x) ∂Qm κ l P B a b x := by
    linarith
  have h8 := le_of_mul_le_mul_left h7 h0
  linarith

omit [DecidableEq ι] in
/-- Stability of the accumulated rate. -/
theorem acc_close (h : Alive W) (h' : Alive W') {y z : ι → ℝ} (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i)
    (hyz : ∀ i, i ≠ a → i ≠ b → y i = z i) {m : ι → ι → ℝ} (hmid : Mid a b m) {T δ S : ℝ} (hT : 0 ≤ T)
    (hW : ∀ t ∈ Icc 0 T, |W t - W' t| ≤ δ) (hS : 0 < S) (hδS : 4 * δ * S ≤ 1)
    (hX : ∀ i, i ≠ a → i ≠ b → ∀ t ∈ Icc 0 T, 1 / X W' (z i) t ≤ S) :
    |acc W y (lamR m) T - acc W' z (lamR m) T| ≤ T * (wt m * (48 * S ^ 3 * δ)) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hW 0 ⟨le_rfl, hT⟩)
  have hM : ∀ i, i ≠ a → i ≠ b → ∀ t ∈ Icc 0 T, |1 / X W (y i) t - 1 / X W' (z i) t| ≤ 4 * S ^ 2 * δ ∧
      0 < 1 / X W (y i) t ∧ 1 / X W (y i) t ≤ 2 * S ∧ 0 < 1 / X W' (z i) t ∧ 1 / X W' (z i) t ≤ S := by
    intro i h1 h2 t ht
    have p := h.X_pos (hy i) ht.1
    have p' := h'.X_pos (hz i) ht.1
    have hl := h.X_lip h' (hy i) hW t ht
    rw [hyz i h1 h2] at p hl ⊢
    have q := hX i h1 h2 t ht
    set u := X W (z i) t
    set v := X W' (z i) t
    have q1 : 1 ≤ S * v := by rwa [div_le_iff₀ p'] at q
    have hl' := abs_le.1 hl
    have q2 : 1 ≤ 2 * S * u := by nlinarith
    have q3 : 1 / u ≤ 2 * S := by rwa [div_le_iff₀ p]
    refine ⟨?_, by positivity, q3, by positivity, q⟩
    have e : 1 / u - 1 / v = -((u - v) * (1 / u) * (1 / v)) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / u),
      abs_of_pos (by positivity : 0 < 1 / v)]
    calc |u - v| * (1 / u) * (1 / v) ≤ 2 * δ * (2 * S) * S := by gcongr
      _ = _ := by ring
  have hR : ∀ t ∈ Icc 0 T, |lamR m (Xv W y t) - lamR m (Xv W' z t)| ≤ wt m * (48 * S ^ 3 * δ) := by
    intro t ht
    have e : lamR m (Xv W y t) - lamR m (Xv W' z t) = ∑ i, ∑ j, m i j *
        (2 * (1 / X W (y i) t - 1 / X W (y j) t) ^ 2 - 2 * (1 / X W' (z i) t - 1 / X W' (z j) t) ^ 2) := by
      simp only [lamR, Xv, ← Finset.sum_sub_distrib, mul_sub]
    rw [e, wt, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    by_cases hmm : m i j = 0
    · simp [hmm]
    obtain ⟨⟨i1, i2⟩, j1, j2⟩ := hmid i j hmm
    obtain ⟨a1, a2, a3, a4, a5⟩ := hM i i1 i2 t ht
    obtain ⟨b1, b2, b3, b4, b5⟩ := hM j j1 j2 t ht
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    generalize 1 / X W (y i) t = p1 at *
    generalize 1 / X W (y j) t = p2 at *
    generalize 1 / X W' (z i) t = r1 at *
    generalize 1 / X W' (z j) t = r2 at *
    have e2 : 2 * (p1 - p2) ^ 2 - 2 * (r1 - r2) ^ 2 =
        2 * (((p1 - r1) - (p2 - r2)) * ((p1 - p2) + (r1 - r2))) := by ring
    have c1 : |(p1 - r1) - (p2 - r2)| ≤ 8 * S ^ 2 * δ := (abs_sub _ _).trans (by linarith)
    have c2 : |(p1 - p2) + (r1 - r2)| ≤ 3 * S := abs_le.2 ⟨by linarith, by linarith⟩
    rw [e2, abs_mul, abs_two, abs_mul]
    calc 2 * (|(p1 - r1) - (p2 - r2)| * |(p1 - p2) + (r1 - r2)|) ≤ 2 * (8 * S ^ 2 * δ * (3 * S)) := by gcongr
      _ = _ := by ring
  rw [acc, acc, ← intervalIntegral.integral_sub
    (intervalIntegrable_of_Ici (h.contOn_comp hy (contOn_lamR m)) le_rfl hT)
    (intervalIntegrable_of_Ici (h'.contOn_comp hz (contOn_lamR m)) le_rfl hT)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun s => lamR m (Xv W y s) - lamR m (Xv W' z s)) (C := wt m * (48 * S ^ 3 * δ)) fun t ht => by
      rw [uIoc_of_le hT] at ht; exact hR t ⟨ht.1.le, ht.2⟩
  rw [sub_zero, abs_of_nonneg hT, mul_comm] at this
  exact this

theorem exp_close {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : |p - q| ≤ r) :
    |Real.exp (-p) - Real.exp (-q)| ≤ r := by
  have key : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := fun u v hu huv => by
    have h1 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by rw [← Real.exp_add]; ring_nf
    have h2 := Real.add_one_le_exp (-(v - u))
    have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 := Real.exp_pos (-u)
    rw [h1]; nlinarith
  rcases le_total p q with hpq | hpq
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 (neg_le_neg hpq)])]
    have := key p q hp hpq
    have := neg_abs_le (p - q); linarith
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.exp_le_exp.2 (neg_le_neg hpq)])]
    have := key q p hq hpq
    have := le_abs_self (p - q); linarith

end IGBlueprint.Lib.ExtZhan
