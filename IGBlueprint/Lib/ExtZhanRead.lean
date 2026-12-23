import IGBlueprint.Lib.ExtZhanCross
import IGBlueprint.Lib.ExtZhanLimit
import IGBlueprint.Lib.ExtZhanDet

/-! # Reading the chart coordinate off the two-point invariants, and the inversion symmetry -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper.RS (CPath)
open scoped unitInterval

namespace IGBlueprint.Lib.ExtZhan

/-- Positive rationals. -/
abbrev QP := {q : ℚ // 0 < q}

/-- The real value. -/
def rv (q : QP) : ℝ := ((q : ℚ) : ℝ)

theorem rv_pos (q : QP) : 0 < rv q := Rat.cast_pos.2 q.2

theorem rv_inj : Function.Injective rv := fun a b h => Subtype.ext (Rat.cast_injective h)

/-- The inverse. -/
def qi (q : QP) : QP := ⟨(q : ℚ)⁻¹, inv_pos.2 q.2⟩

theorem rv_qi (q : QP) : rv (qi q) = (rv q)⁻¹ := by simp [rv, qi]

theorem qi_qi (q : QP) : qi (qi q) = q := Subtype.ext (inv_inv _)

def q1 : QP := ⟨1, one_pos⟩
def qa (n : ℕ) : QP := ⟨((n : ℚ) + 1)⁻¹, by positivity⟩
def qd (n : ℕ) : QP := ⟨(n : ℚ) + 1, by positivity⟩

theorem qi_q1 : qi q1 = q1 := Subtype.ext (by simp [qi, q1])
theorem qi_qa (n : ℕ) : qi (qa n) = qd n := Subtype.ext (by simp [qi, qa, qd])
theorem qi_qd (n : ℕ) : qi (qd n) = qa n := by rw [← qi_qa, qi_qi]
theorem rv_q1 : rv q1 = 1 := by simp [rv, q1]
theorem rv_qa (n : ℕ) : rv (qa n) = ((n : ℝ) + 1)⁻¹ := by simp [rv, qa]
theorem rv_qd (n : ℕ) : rv (qd n) = (n : ℝ) + 1 := by simp [rv, qd]

abbrev Kp := QP × QP

/-- Inversion of an array of two-point invariants. -/
def flipG (G : Kp → I) : Kp → I := fun k => G (qi k.1, qi k.2)

/-- The right side of the cross ratio formula. -/
def rhs (G : Kp → I) (a b c d : QP) : ℝ := cr (rv a) (rv b) (rv c) (rv d) *
  √((G (a, c) : ℝ) * G (b, d) / ((G (a, b) : ℝ) * G (c, d)))

/-- The chart coordinate and the two-point invariants of the same path. -/
structure Rel (G : Kp → I) (J : QP → ℝ) : Prop where
  pos : ∀ q, 0 < J q
  inj : Function.Injective J
  one : J q1 = 1
  zero : Tendsto (fun n => J (qa n)) atTop (𝓝 0)
  top : Tendsto (fun n => J (qd n)) atTop atTop
  cross : ∀ a b c d, a ≠ b → a ≠ c → b ≠ d → c ≠ d → cr (J a) (J b) (J c) (J d) = rhs G a b c d

theorem cr_inv {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    cr a⁻¹ b⁻¹ c⁻¹ d⁻¹ = cr a b c d := by
  unfold cr
  rw [inv_sub_inv hb ha, inv_sub_inv hd hc, inv_sub_inv hc ha, inv_sub_inv hd hb, div_mul_div_comm,
    div_mul_div_comm, show b * a * (d * c) = c * a * (d * b) by ring,
    div_div_div_cancel_right₀ (by positivity)]
  rw [show (a - b) * (c - d) = (b - a) * (d - c) by ring,
    show (a - c) * (b - d) = (c - a) * (d - b) by ring]

theorem Rel.flip {G : Kp → I} {J : QP → ℝ} (h : Rel G J) :
    Rel (flipG G) (fun q => (J (qi q))⁻¹) := by
  have hq : Function.Injective qi := Function.LeftInverse.injective qi_qi
  refine ⟨fun q => inv_pos.2 (h.pos _), fun a b e => hq (h.inj (inv_injective e)),
    by simp only [qi_q1, h.one, inv_one], ?_, ?_, fun a b c d h1 h2 h3 h4 => ?_⟩
  · simp only [qi_qa]; exact h.top.inv_tendsto_atTop
  · simp only [qi_qd]
    exact Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2
      ⟨h.zero, Eventually.of_forall fun n => h.pos _⟩)
  · rw [cr_inv (h.pos _).ne' (h.pos _).ne' (h.pos _).ne' (h.pos _).ne',
      h.cross _ _ _ _ (hq.ne h1) (hq.ne h2) (hq.ne h3) (hq.ne h4), rhs, rhs, rv_qi, rv_qi, rv_qi, rv_qi,
      cr_inv (rv_pos _).ne' (rv_pos _).ne' (rv_pos _).ne' (rv_pos _).ne']
    rfl

/-- The reading map. -/
def Tr (G : Kp → I) (q : QP) : ℝ :=
  if q = q1 then 1 else limsup (fun n : ℕ => rhs G (qa n) q q1 (qd n)) atTop

theorem Rel.read {G : Kp → I} {J : QP → ℝ} (h : Rel G J) : Tr G = J := by
  funext q
  rw [Tr]
  split_ifs with hq
  · rw [hq, h.one]
  refine Tendsto.limsup_eq ?_
  have h1 : Tendsto (fun n => cr (J (qa n)) (J q) (J q1) (J (qd n))) atTop (𝓝 (J q)) := by
    have a1 : Tendsto (fun n => (J q - J (qa n)) / (1 - J (qa n))) atTop (𝓝 (J q)) := by
      have := (h.zero.const_sub (J q)).div (h.zero.const_sub 1) (by norm_num)
      rw [sub_zero, sub_zero, div_one] at this
      exact this
    have a2 : Tendsto (fun n => 1 + (J q - 1) / (J (qd n) - J q)) atTop (𝓝 1) := by
      have : Tendsto (fun n => (J q - 1) / (J (qd n) - J q)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-J q) h.top)
      simpa using this.const_add 1
    have a3 := a1.mul a2
    rw [mul_one] at a3
    refine a3.congr' ?_
    filter_upwards [h.top.eventually_gt_atTop (J q)] with n hn
    have : J (qd n) - J q ≠ 0 := (sub_pos.2 hn).ne'
    rw [cr, h.one, mul_div_mul_comm]
    congr 1
    field_simp; ring
  refine h1.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max (rv q) (rv q)⁻¹)
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hn' : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have b1 : rv q < n + 1 := by linarith [(le_max_left _ _).trans_lt hN]
  have b2 : (rv q)⁻¹ < n + 1 := by linarith [(le_max_right (rv q) _).trans_lt hN]
  have b3 : (1 : ℝ) < n + 1 := by linarith [N.cast_nonneg (α := ℝ)]
  have b4 : ((n : ℝ) + 1)⁻¹ < rv q := inv_lt_of_inv_lt₀ (rv_pos q) b2
  have b5 : ((n : ℝ) + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ b3
  refine h.cross _ _ _ _ (fun e => ?_) (fun e => ?_) (fun e => ?_) (fun e => ?_) <;>
    have e := congrArg rv e
  · rw [rv_qa] at e; exact b4.ne e
  · rw [rv_qa, rv_q1] at e; exact b5.ne e
  · rw [rv_qd] at e; exact b1.ne e
  · rw [rv_qd, rv_q1] at e; exact b3.ne e

theorem measurable_Tr : Measurable Tr := by
  refine measurable_pi_iff.2 fun q => ?_
  unfold Tr
  split_ifs
  · exact measurable_const
  · refine Measurable.limsup fun n => ?_
    have h : ∀ k : Kp, Measurable fun G : Kp → I => (G k : ℝ) := fun k =>
      measurable_subtype_coe.comp (measurable_pi_apply k)
    exact (((h _).mul (h _)).div ((h _).mul (h _))).sqrt.const_mul _

/-- The multiset as a finite family of weights. -/
theorem prod_Gp {W : ℝ → ℝ} (h : Alive W) (L : Multiset Kp) (S : Finset QP)
    {z : QP → ℝ} (hz : ∀ q, 0 < z q)
    (hS : ∀ k ∈ L, k.1 ∈ S ∧ k.2 ∈ S) :
    (L.map fun k => Gp W (z k.1) (z k.2)).prod =
      Ai W (fun i j : {x // x ∈ S} => (L.count (i.1, j.1) : ℝ)) (fun i => z i.1) := by
  set m : {x // x ∈ S} → {x // x ∈ S} → ℝ := fun i j => (L.count (i.1, j.1) : ℝ) with hm
  have h1 : Tendsto (fun n : ℕ => (L.map fun k => Real.exp (-L2 W (z k.1) (z k.2) n)).prod) atTop
      (𝓝 (L.map fun k => Gp W (z k.1) (z k.2)).prod) :=
    tendsto_multiset_prod L fun k _ => tendsto_Gp h (hz _) (hz _)
  refine tendsto_nhds_unique h1 ((tendsto_Ai h (m := m) (fun i j => Nat.cast_nonneg _)
    (fun i => hz _)).congr fun n => ?_)
  have h2 : (L.map fun k => Real.exp (-L2 W (z k.1) (z k.2) n)).prod =
      Real.exp (L.map fun k => -L2 W (z k.1) (z k.2) n).sum := by
    rw [Real.exp_multiset_sum, Multiset.map_map]; rfl
  rw [h2]
  congr 1
  have h3 : acc W (fun i : {x // x ∈ S} => z i.1) (lamR m) n =
      ∑ i, ∑ j, m i j * L2 W (z i.1) (z j.1) n := by
    have hi : ∀ i j : {x // x ∈ S}, IntervalIntegrable (fun s => m i j *
        (2 * (1 / X W (z i.1) s - 1 / X W (z j.1) s) ^ 2)) volume 0 n := fun i j =>
      (intervalIntegrable_of_Ici (h.contOn_l2 (hz _) (hz _)) le_rfl n.cast_nonneg).const_mul _
    unfold acc L2
    simp only [lamR, Xv]
    rw [intervalIntegral.integral_finset_sum fun i _ => by
      have h5 := IntervalIntegrable.sum Finset.univ fun j _ => hi i j
      refine h5.congr fun s _ => ?_
      simp only [Finset.sum_apply]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum fun j _ => hi i j]
    exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  rw [h3, Finset.sum_multiset_map_count, ← Finset.sum_neg_distrib]
  let f : Kp → ℝ := fun k => L.count k • -L2 W (z k.1) (z k.2) n
  have h4 : ∑ k ∈ L.toFinset, f k = ∑ k ∈ S ×ˢ S, f k := by
    refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_
    · exact Finset.mem_product.2 (hS k (Multiset.mem_toFinset.1 hk))
    · simp only [f]
      rw [Multiset.count_eq_zero.2 fun h => hk (Multiset.mem_toFinset.2 h), zero_smul]
  refine Eq.trans ?_ h4.symm
  rw [Finset.sum_product, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f, hm, nsmul_eq_mul]; ring

variable {κ l : ℝ} {μ : Measure CPath} {r : CPath → CPath}

/-- The array of two-point invariants at infinity. -/
def Gv (W : ℝ → ℝ) (h : Alive W) : Kp → I := fun k =>
  ⟨Gp W (rv k.1) (rv k.2), Gp_mem h (rv_pos _) (rv_pos _)⟩

theorem LimR.measurable_Gv (hκ : 0 < κ) (hl : lc κ ≤ l) (hr : LimR κ l μ r) :
    Measurable fun c => Gv (WP κ l (r c)) (hr.good c).alive := by
  refine measurable_pi_iff.2 fun k => Measurable.subtype_mk ?_
  refine measurable_of_tendsto_metrizable (fun n : ℕ => Real.measurable_exp.comp
    (hr.measurable_acc hκ hl m01 (pp_pos (rv_pos k.1) (rv_pos k.2)) n.cast_nonneg).neg)
    (tendsto_pi_nhds.2 fun c => ?_)
  exact tendsto_Ai (hr.good c).alive m01_nonneg (pp_pos (rv_pos _) (rv_pos _))

theorem measurable_flipG : Measurable flipG :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- **The array of two-point invariants is invariant in law under inversion.** -/
theorem LimR.flip_law [IsProbabilityMeasure μ] (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l)
    (hr : LimR κ l μ r) :
    (μ.map fun c => Gv (WP κ l (r c)) (hr.good c).alive).map flipG =
      μ.map fun c => Gv (WP κ l (r c)) (hr.good c).alive := by
  have hm := hr.measurable_Gv hκ hl
  refine ext_of_moments fun L => ?_
  have hL : Measurable fun y : Kp → I => (L.map fun k => (y k : ℝ)).prod := by
    have : ∀ L : Multiset Kp, Measurable fun y : Kp → I => (L.map fun k => (y k : ℝ)).prod := by
      intro L
      induction L using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact (measurable_subtype_coe.comp (measurable_pi_apply a)).mul ih
    exact this L
  have hL' : Measurable fun y : Kp → I => (L.map fun k => (flipG y k : ℝ)).prod :=
    hL.comp measurable_flipG
  rw [integral_map measurable_flipG.aemeasurable hL.aestronglyMeasurable,
    integral_map hm.aemeasurable hL.aestronglyMeasurable,
    integral_map hm.aemeasurable hL'.aestronglyMeasurable]
  classical
  let S : Finset QP := insert q1 (L.toFinset.image Prod.fst ∪ L.toFinset.image Prod.snd)
  have hS : ∀ k ∈ L, k.1 ∈ S ∧ k.2 ∈ S := fun k hk => by
    have h1 := Multiset.mem_toFinset.2 hk
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1)),
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1))⟩
  haveI : Nonempty {x // x ∈ S} := ⟨⟨q1, Finset.mem_insert_self _ _⟩⟩
  have key := hr.sym hκ hκ4 hl (m := fun i j : {x // x ∈ S} => (L.count (i.1, j.1) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (z := fun i => rv i.1) (fun i => rv_pos _)
    (fun i j h => Subtype.ext (rv_inj h))
  have e1 : ∀ c, (L.map fun k => ((Gv (WP κ l (r c)) (hr.good c).alive) k : ℝ)).prod =
      Ai (WP κ l (r c)) (fun i j : {x // x ∈ S} => (L.count (i.1, j.1) : ℝ)) (fun i => rv i.1) :=
    fun c => prod_Gp (hr.good c).alive L S rv_pos hS
  have e2 : ∀ c, (L.map fun k => ((flipG (Gv (WP κ l (r c)) (hr.good c).alive)) k : ℝ)).prod =
      Ai (WP κ l (r c)) (fun i j : {x // x ∈ S} => (L.count (i.1, j.1) : ℝ)) (fun i => rv i.1)⁻¹ :=
    fun c => by
      have h1 := prod_Gp (hr.good c).alive L S (z := fun q => (rv q)⁻¹)
        (fun q => inv_pos.2 (rv_pos q)) hS
      refine Eq.trans ?_ h1
      congr 1
      refine Multiset.map_congr rfl fun k _ => ?_
      show Gp _ (rv (qi k.1)) (rv (qi k.2)) = _
      rw [rv_qi, rv_qi]
  simp only [e1, e2]
  exact key.symm

end IGBlueprint.Lib.ExtZhan
