import IGBlueprint.Lib.N76_4GluedLog
import IGBlueprint.Lib.N17_2Rev

/-!
Node 76.4: the welded sphere of the beads with time in `(0,T)`, from the two wedges and the sewn
sphere. The seam is `Φ` of the first seam up to `u0` and `Φ'` of the second from there on; a bead
before `n` is `Φ ∘ G1`, a bead after `n` is `Φ' ∘ G2 ∘ exchange`, and the bead `n` is both.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Rigid IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric

/-! ## Small facts -/

/-- A step of one relation carried to the closure of another. -/
lemma eqvGen_carry {X Y : Type*} {R : X → X → Prop} {R' : Y → Y → Prop} {P : X → Prop} (f : X → Y)
    (h1 : ∀ a b, R a b → (P a ↔ P b))
    (h2 : ∀ a b, P a → R a b → Relation.EqvGen R' (f a) (f b)) {a b : X}
    (h : Relation.EqvGen R a b) : (P a ↔ P b) ∧ (P a → Relation.EqvGen R' (f a) (f b)) := by
  induction h with
  | rel a b h => exact ⟨h1 a b h, fun ha => h2 a b ha h⟩
  | refl a => exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm, fun ha => (ih.2 (ih.1.2 ha)).symm _ _⟩
  | trans a b c _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, fun ha => (ih1.2 ha).trans _ _ _ (ih2.2 (ih1.1.1 ha))⟩

lemma ptv {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => rfl

lemma ptne (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

lemma pti : Function.Injective pt := OnePoint.coe_injective

lemma ptemb : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

lemma value_cont {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  rw [← ptv hp]
  exact ptemb.continuousAt_iff.1 continuousAt_id

lemma value_contOn (S : Set Sph) (h : ∀ p ∈ S, p ≠ pole) : ContinuousOn value S :=
  fun p hp => (value_cont (h p hp)).continuousWithinAt

lemma ex_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  have h : invert (pt z) = pt z⁻¹ := by
    show (if z = 0 then pole else pt z⁻¹) = pt z⁻¹
    rw [if_neg hz]
  show dilation (-1) (invert (pt z)) = _
  rw [h]
  show pt (((-1 : ℝ) : ℂ) * z⁻¹) = _
  push_cast
  rw [neg_one_mul]

lemma ex_pole : exchange pole = pt 0 := by
  show dilation (-1) (invert pole) = _
  show pt (((-1 : ℝ) : ℂ) * 0) = _
  rw [mul_zero]

def exH : Sph ≃ₜ Sph where
  toFun := exchange
  invFun := exchange
  left_inv := N3_2.exchange_exchange
  right_inv := N3_2.exchange_exchange
  continuous_toFun := N17_2Rev.continuous_exchange
  continuous_invFun := N17_2Rev.continuous_exchange

lemma ex_cont : Continuous exchange := exH.continuous

lemma ex_inj : Function.Injective exchange := exH.injective

lemma ex_ex (q : Sph) : exchange (exchange q) = q := N3_2.exchange_exchange q

lemma ex_im {z : ℂ} (hz : z ≠ 0) : (-z⁻¹).im = z.im / Complex.normSq z := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]

lemma ex_half {q : Sph} (hq : q ∈ half) : exchange q ∈ half := by
  obtain ⟨z, hz, rfl⟩ := hq
  have h0 : z ≠ 0 := fun e => by
    have : 0 < z.im := hz
    rw [e] at this; simp at this
  refine ⟨-z⁻¹, ?_, (ex_pt h0).symm⟩
  show 0 < (-z⁻¹).im
  rw [ex_im h0]
  exact div_pos hz (Complex.normSq_pos.2 h0)

lemma ex_image_half : exchange '' half = half := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => ex_half hq) fun q hq => ?_
  exact ⟨exchange q, ex_half hq, ex_ex q⟩

lemma ex_closure {q : Sph} (hq : q ∈ closure half) : exchange q ∈ closure half :=
  map_mem_closure ex_cont hq fun _ h => ex_half h

lemma ex_notMem {q : Sph} (hq : q ∉ half) : exchange q ∉ half := fun h =>
  hq (ex_ex q ▸ ex_half h)

lemma Qf_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    Qf (-1/b) (-1/a) (-z⁻¹) = Qf a b z / (a * b * Complex.normSq z) := by
  have hn : Complex.normSq z ≠ 0 := (Complex.normSq_pos.2 hz).ne'
  unfold Qf
  rw [Complex.normSq_neg, Complex.normSq_inv, Complex.neg_re, Complex.inv_re]
  field_simp
  ring

lemma isClosed_insert_pole {S : Set ℂ} (hS : IsClosed S) : IsClosed (insert pole (pt '' S)) := by
  rw [← isOpen_compl_iff]
  have e : (insert pole (pt '' S))ᶜ = pt '' Sᶜ := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      refine ⟨fun h => absurd (mem_insert _ _) h, ?_⟩
      rintro ⟨z, -, hz⟩
      exact absurd hz (ptne z)
    | coe w =>
      change pt w ∈ (insert pole (pt '' S))ᶜ ↔ pt w ∈ pt '' Sᶜ
      rw [pti.mem_set_image, mem_compl_iff, mem_insert_iff, pti.mem_set_image, not_or]
      exact ⟨fun h => h.2, fun h => ⟨ptne w, h⟩⟩
  rw [e]
  exact ptemb.isOpenMap _ hS.isOpen_compl

lemma closure_half_cases {q : Sph} (hq : q ∈ closure half) :
    q = pole ∨ ∃ z : ℂ, q = pt z ∧ 0 ≤ z.im := by
  have h : closure half ⊆ insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := by
    refine closure_minimal ?_ (isClosed_insert_pole
      (isClosed_le continuous_const Complex.continuous_im))
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hp
    have hz' : 0 < z.im := hz
    exact Or.inr ⟨z, hz'.le, rfl⟩
  rcases h hq with h | ⟨z, hz, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, rfl, hz⟩

lemma exists_clock {γ : ℝ} {D : BeadSequence} {α : unitInterval → Sph} {c : ℝ → ℝ}
    {G : ℕ → Sph → Sph} (h : WedgeChart γ D α c G) {y : ℝ} (hy : 0 ≤ y) :
    ∃ v : unitInterval, v < 1 ∧ c v = y := by
  obtain ⟨t, ht, h1⟩ : ∃ t ∈ Ioo (0:ℝ) 1, y < c t := by
    have := (h.clock_top.eventually (eventually_gt_atTop y)).and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))
    obtain ⟨t, h1, h2⟩ := this.exists
    exact ⟨t, h2, h1⟩
  have hc : ContinuousOn c (Icc 0 t) := h.clock_cont.mono fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht.1.le hc
    (show y ∈ Icc (c 0) (c t) from ⟨by rw [h.clock_zero]; exact hy, h1.le⟩)
  exact ⟨⟨s, hs.1, hs.2.trans ht.2.le⟩, hs.2.trans_lt ht.2, e⟩

lemma ex_edge (s : Side) (x : ℝ) : exchange (pt (edge s x)) = pt (edge s.opp (-x)) := by
  have h0 : (edge s x : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 ?_
    cases s <;> simp [edge, sgn]
  rw [ex_pt h0, show -((edge s x : ℂ))⁻¹ = ((-(edge s x)⁻¹ : ℝ) : ℂ) by push_cast; ring]
  congr 2
  cases s <;> simp [edge, sgn, Side.opp, Real.exp_neg]

lemma value_inv_inj {p q : Sph} (hp : p ≠ pt 0) (hq : q ≠ pt 0)
    (e : (value p)⁻¹ = (value q)⁻¹) : p = q := by
  have e' := inv_inj.1 e
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z => exact absurd (congrArg pt (show z = 0 from e'.symm)) hq
  | coe w =>
    induction q using OnePoint.rec with
    | infty => exact absurd (congrArg pt (show w = 0 from e')) hp
    | coe z => exact congrArg pt e'

lemma value_inv_eq {p : Sph} (hp : p ≠ pt 0) : (value p)⁻¹ = -value (exchange p) := by
  induction p using OnePoint.rec with
  | infty =>
    change (0 : ℂ)⁻¹ = -value (exchange pole)
    rw [ex_pole]
    change (0 : ℂ)⁻¹ = -(0 : ℂ)
    rw [inv_zero, neg_zero]
  | coe w =>
    have hw : w ≠ 0 := fun h => hp (congrArg pt h)
    change w⁻¹ = -value (exchange (pt w))
    rw [ex_pt hw]
    change w⁻¹ = -(-w⁻¹)
    rw [neg_neg]

/-- A function injective and holomorphic near `0`, with `f 0 = 0`, is `z` times a function without
zeros. -/
lemma dslope_fac {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (h0 : (0:ℂ) ∈ U)
    (hd : DifferentiableOn ℂ f U) (hi : InjOn f U) (hf0 : f 0 = 0) (P : Set Sph)
    (hP : ∀ p ∈ P, p ≠ pole ∧ value p ∈ U) : ∃ k : Sph → ℂ, ContinuousOn k P ∧
      ∀ p ∈ P, k p ≠ 0 ∧ f (value p) = value p * k p := by
  have hc : ContinuousOn (dslope f 0) U :=
    (continuousOn_dslope (hU.mem_nhds h0)).2 ⟨hd.continuousOn, hd.differentiableAt (hU.mem_nhds h0)⟩
  refine ⟨fun p => dslope f 0 (value p),
    hc.comp (value_contOn P fun p hp => (hP p hp).1) fun p hp => (hP p hp).2, fun p hp => ?_⟩
  have hz := (hP p hp).2
  have e : f (value p) = value p * dslope f 0 (value p) := by
    have := sub_smul_dslope f 0 (value p)
    rw [sub_zero, hf0, sub_zero, smul_eq_mul] at this
    exact this.symm
  refine ⟨?_, e⟩
  change dslope f 0 (value p) ≠ 0
  rcases eq_or_ne (value p) 0 with h | h
  · rw [h, dslope_same]
    exact N79_1Ring.deriv_ne_zero_of_injOn hU hd hi h0
  · intro h'
    rw [h', mul_zero, ← hf0] at e
    exact h (hi hz h0 e)

/-! ## The beads inside `(0,T)` -/

section Mass

variable {γ T ℓ : ℝ} {D : BeadSequence}

lemma finT (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ) (s : Side) {A : Set ℝ}
    (hA : A ⊆ Ioo 0 T) : sideMass γ D s A ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [hside]; exact ENNReal.ofReal_ne_top) (sideMass_mono γ D s hA)

lemma massD (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ)
    (hmarks : ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ) {j : ℕ} (hj : (D j).1 ∈ Ioo 0 T)
    (s : Side) (x : ℝ) :
    (massOn γ D (Ioo 0 T) j s x).toReal = befR γ D s (D j).1 + cum (shore γ D s j) x ∧
      massOn γ D (Ioo 0 T) j s x ≠ ⊤ := by
  have h1 : (D j).2.length γ s {y | sgn s y ≤ x} ≠ ⊤ :=
    ne_top_of_le_ne_top (len_ne_top (hmarks j hj) s) (measure_mono (subset_univ _))
  have h2 : sideMass γ D s (Ioo 0 (D j).1) ≠ ⊤ := finT hside s (Ioo_subset_Ioo_right hj.2.le)
  have hJ : Ioo 0 T ∩ Iio (D j).1 = Ioo 0 (D j).1 := by
    rw [Ioo_inter_Iio, min_eq_right hj.2.le]
  rw [massOn_eq γ D _ j s x hJ hj]
  refine ⟨?_, ENNReal.add_ne_top.2 ⟨h2, h1⟩⟩
  rw [ENNReal.toReal_add h2 h1]
  unfold befR cum Measure.real
  rw [shore_apply _ _ _ _ measurableSet_Iic]
  rfl

lemma uptD (htimes : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ)
    (hmarks : ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ) {n : ℕ} (hn : (D n).1 ∈ Ioo 0 T)
    (s : Side) : uptR γ D s (D n).1 = befR γ D s (D n).1 + lenR γ D s n := by
  have e : sideMass γ D s (Ioc 0 (D n).1) =
      sideMass γ D s (Ioo 0 (D n).1) + (D n).2.length γ s univ := by
    unfold sideMass
    rw [← tsum_ite_eq n (fun _ => (D n).2.length γ s univ), ← ENNReal.tsum_add]
    refine tsum_congr fun k => ?_
    by_cases hk : k = n
    · subst hk
      simp [hn.1]
    · have hne : (D k).1 ≠ (D n).1 := fun h =>
        hk (htimes (show (D k).1 ∈ Ioo 0 T from h ▸ hn) hn h)
      have : (D k).1 ∈ Ioc 0 (D n).1 ↔ (D k).1 ∈ Ioo 0 (D n).1 :=
        ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hne⟩, fun h => Ioo_subset_Ioc_self h⟩
      simp [hk, this]
  unfold uptR befR
  rw [e, ENNReal.toReal_add (finT hside s (Ioo_subset_Ioo_right hn.2.le))
    (len_ne_top (hmarks n hn) s)]
  rfl

lemma befD_le_uptD (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ) {t : ℝ}
    (ht : t < T) (s : Side) : befR γ D s t ≤ uptR γ D s t :=
  ENNReal.toReal_mono (finT hside s fun _ hy => ⟨hy.1, hy.2.trans_lt ht⟩)
    (sideMass_mono γ D s Ioo_subset_Ioc_self)

lemma uptD_le_befD (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ) {t u : ℝ}
    (h : t < u) (hu : u ≤ T) (s : Side) : uptR γ D s t ≤ befR γ D s u :=
  ENNReal.toReal_mono (finT hside s (Ioo_subset_Ioo_right hu))
    (sideMass_mono γ D s fun _ hy => ⟨hy.1, hy.2.trans_lt h⟩)

lemma uptD_le_l (hℓ : 0 < ℓ) (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ) {t : ℝ}
    (ht : t < T) (s : Side) : uptR γ D s t ≤ ℓ := by
  have := ENNReal.toReal_mono (by rw [hside]; exact ENNReal.ofReal_ne_top)
    (sideMass_mono γ D s (show Ioc 0 t ⊆ Ioo 0 T from fun _ hy => ⟨hy.1, hy.2.trans_lt ht⟩))
  rwa [hside, ENNReal.toReal_ofReal hℓ.le] at this

end Mass

/-! ## The assembly -/

theorem glued_weld (γ T ℓ : ℝ) (hT : 0 < T) (hℓ : 0 < ℓ) (D : BeadSequence)
    (htimes : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ)
    (hmarks : ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ)
    {t1 t2 : ℝ} (ht1 : t1 ∈ Ioo 0 T) (ht2 : t2 ∈ Ioo 0 T)
    (D1 : BeadSequence) (hd1 : WedgeData γ D1) (α1 : unitInterval → Sph) (c1 : ℝ → ℝ)
    (G1 : ℕ → Sph → Sph) (h1 : WedgeChart γ D1 α1 c1 G1) (hl1 : LocRem (pt ⁻¹' range α1))
    (D2 : BeadSequence) (hd2 : WedgeData γ D2) (α2 : unitInterval → Sph) (c2 : ℝ → ℝ)
    (G2 : ℕ → Sph → Sph) (h2 : WedgeChart γ D2 α2 c2 G2) (hl2 : LocRem (pt ⁻¹' range α2))
    (n : ℕ) (hn : (D n).1 ∈ Ioo (T - t2) t1) (u0 : ℝ) (hu : u0 ∈ span γ D n)
    (e1 e2 : ℕ → ℕ)
    (he1 : ∀ k, (D k).1 ∈ Ioo 0 t1 → (D1 (e1 k)).1 = (D k).1 ∧
      ∀ s x, massOn γ D1 (Ioi 0) (e1 k) s x = massOn γ D (Ioo 0 T) k s x)
    (he1s : ∀ k1, (D1 k1).1 ∈ Ioo 0 t1 → ∃ k, (D k).1 ∈ Ioo 0 t1 ∧ (D1 k1).1 = (D k).1)
    (he2 : ∀ k, (D k).1 ∈ Ioo (T - t2) T → (D2 (e2 k)).1 = T - (D k).1 ∧
      ∀ s x, massOn γ D2 (Ioi 0) (e2 k) s.opp (-x) =
        ENNReal.ofReal ℓ - massOn γ D (Ioo 0 T) k s x)
    (he2s : ∀ k2, (D2 k2).1 ∈ Ioo 0 t2 → ∃ k, (D k).1 ∈ Ioo (T - t2) T ∧
      (D2 k2).1 = T - (D k).1)
    (x : Side → ℝ) (hx : ∀ s, massOn γ D (Ioo 0 T) n s (x s) = ENNReal.ofReal u0)
    (v0 w0 : unitInterval) (hv0 : v0 < 1) (hw0 : w0 < 1) (hc1 : c1 v0 = u0)
    (hc2 : c2 w0 = ℓ - u0)
    (J J2 : Set ℝ) (hJ : J = span γ D n) (hJ2 : J2 = (fun u => ℓ - u) ⁻¹' span γ D n)
    (Tr : Sph → Sph) (hTr : Transition ℓ J c1 α1 G1 (e1 n) J2 c2 α2 G2 (e2 n) Tr)
    (W : Set Sph) (Φ Φ' : Sph → Sph)
    (hS : Sewn (loopSet α1 G1 (e1 n) v0 (edge .left (x .left)) (edge .right (x .right)))
      (startSide D1 α1 G1 (e1 n) v0 (edge .left (x .left)) (edge .right (x .right)))
      (startSide D2 α2 G2 (e2 n) w0 (edge .left (-x .right)) (edge .right (-x .left)))
      (overlapNbhd J c1 α1 G1 (e1 n)) Tr W Φ Φ') :
    ∃ (α : unitInterval → Sph) (G : ℕ → Sph → Sph),
      LWeld γ D T ℓ α G ∧ LocRem (pt ⁻¹' range α) := by
  set a := edge .left (x .left) with ha
  set b := edge .right (x .right) with hb
  have ha0 : a < 0 := Cut.a_neg x
  have hb0 : 0 < b := Cut.b_pos x
  have hab : a < b := ha0.trans hb0
  have ea' : edge .left (-x .right) = -1/b := by
    simp only [hb, edge, sgn, if_true, reduceCtorEq, if_false, Real.exp_neg]
    rw [neg_div, one_div]
  have eb' : edge .right (-x .left) = -1/a := by
    simp only [ha, edge, sgn, if_true, reduceCtorEq, if_false, Real.exp_neg]
    rw [neg_div_neg_eq, one_div]
  have hab' : edge .left (-x .right) < edge .right (-x .left) := by
    rw [ea', eb']
    exact (div_neg_of_neg_of_pos (by norm_num) hb0).trans (div_pos_of_neg_of_neg (by norm_num) ha0)
  -- times
  set tn := (D n).1 with htn
  have hn1 : tn ∈ Ioo 0 t1 := ⟨lt_trans (sub_pos.2 ht2.2) hn.1, hn.2⟩
  have hnT : tn ∈ Ioo 0 T := ⟨hn1.1, hn1.2.trans ht1.2⟩
  have hn2 : tn ∈ Ioo (T - t2) T := ⟨hn.1, hnT.2⟩
  have htn1 : (D1 (e1 n)).1 = tn := (he1 n hn1).1
  have htn2 : (D2 (e2 n)).1 = T - tn := (he2 n hn2).1
  have hk1 : ∀ k, (D k).1 ∈ Ioo 0 T → (D k).1 < tn → (D k).1 ∈ Ioo 0 t1 := fun k hk h =>
    ⟨hk.1, h.trans hn1.2⟩
  have hk2 : ∀ k, (D k).1 ∈ Ioo 0 T → tn < (D k).1 → (D k).1 ∈ Ioo (T - t2) T := fun k hk h =>
    ⟨hn.1.trans h, hk.2⟩
  have heq_n : ∀ k, (D k).1 ∈ Ioo 0 T → (D k).1 = tn → k = n := fun k hk h => htimes hk hnT h
  -- the clock value of the point where the two sides meet
  have hu0 : ∀ s, befR γ D s tn < u0 ∧ u0 < uptR γ D s tn := by
    intro s
    refine ⟨(hu s).1, ?_⟩
    rw [uptD htimes hside hmarks hnT]
    exact (hu s).2
  have hupos : 0 < u0 := lt_of_le_of_lt ENNReal.toReal_nonneg (hu0 .left).1
  have hul : u0 < ℓ := (hu0 .left).2.trans_le (uptD_le_l hℓ hside hnT.2 _)
  have h1c : Cut γ D1 α1 c1 G1 (e1 n) x u0 v0 :=
    { data := hd1, chart := h1, lt_one := hv0, clock := hc1
      point := fun s => by
        rw [← clk_Ioi hd1, (he1 n hn1).2, hx, ENNReal.toReal_ofReal hupos.le] }
  have h2c : Cut γ D2 α2 c2 G2 (e2 n) (fun s => -x s.opp) (ℓ - u0) w0 :=
    { data := hd2, chart := h2, lt_one := hw0, clock := hc2
      point := fun s => by
        have h := (he2 n hn2).2 s.opp (x s.opp)
        have es : s.opp.opp = s := by cases s <;> rfl
        rw [es] at h
        rw [← clk_Ioi hd2]
        change (massOn γ D2 (Ioi 0) (e2 n) s (-x s.opp)).toReal = ℓ - u0
        rw [h, hx, ← ENNReal.ofReal_sub _ hupos.le,
          ENNReal.toReal_ofReal (sub_nonneg.2 hul.le)] }
  -- the totals of the two wedges
  have tr1 : ∀ j, (D j).1 ∈ Ioo 0 T → (D j).1 < t1 → ∀ s,
      befR γ D1 s (D j).1 = befR γ D s (D j).1 ∧ uptR γ D1 s (D j).1 = uptR γ D s (D j).1 := by
    intro j hj hjt s
    have hj1 : (D j).1 ∈ Ioo 0 t1 := ⟨hj.1, hjt⟩
    obtain ⟨et, em⟩ := he1 j hj1
    have key : ∀ y, befR γ D1 s (D j).1 + cum (shore γ D1 s (e1 j)) y =
        befR γ D s (D j).1 + cum (shore γ D s j) y := by
      intro y
      rw [← (massD hside hmarks hj s y).1, ← em, clk_Ioi hd1, clk, et]
    have f1 := full_shore (hd1.marks (e1 j)) s
    have f := full_shore (hmarks j hj) s
    have hb : befR γ D1 s (D j).1 = befR γ D s (D j).1 := by
      have l1 := (cum_atBot f1).const_add (befR γ D1 s (D j).1)
      have l2 := (cum_atBot f).const_add (befR γ D s (D j).1)
      rw [add_zero] at l1 l2
      exact tendsto_nhds_unique (l1.congr key) l2
    refine ⟨hb, ?_⟩
    have l1 := (cum_atTop f1).const_add (befR γ D1 s (D j).1)
    have l2 := (cum_atTop f).const_add (befR γ D s (D j).1)
    have := tendsto_nhds_unique (l1.congr key) l2
    rw [shore_univ, shore_univ, ← et, ← uptR_eq hd1, et, ← uptD htimes hside hmarks hj] at this
    exact this
  have tr2 : ∀ j, (D j).1 ∈ Ioo 0 T → T - t2 < (D j).1 → ∀ s : Side,
      befR γ D2 s.opp (T - (D j).1) = ℓ - uptR γ D s (D j).1 ∧
        uptR γ D2 s.opp (T - (D j).1) = ℓ - befR γ D s (D j).1 := by
    intro j hj hjt s
    have hj2 : (D j).1 ∈ Ioo (T - t2) T := ⟨hjt, hj.2⟩
    obtain ⟨et, em⟩ := he2 j hj2
    have f2 := full_shore (hd2.marks (e2 j)) s.opp
    have f := full_shore (hmarks j hj) s
    have key : ∀ y, befR γ D2 s.opp (T - (D j).1) + cum (shore γ D2 s.opp (e2 j)) (-y) =
        ℓ - (befR γ D s (D j).1 + cum (shore γ D s j) y) := by
      intro y
      have hm := massD hside hmarks hj s y
      have hle : massOn γ D (Ioo 0 T) j s y ≤ ENNReal.ofReal ℓ := by
        rw [← ENNReal.ofReal_toReal hm.2, hm.1]
        refine ENNReal.ofReal_le_ofReal ?_
        refine le_trans ?_ (uptD_le_l hℓ hside hj.2 s)
        rw [uptD htimes hside hmarks hj]
        refine add_le_add le_rfl ?_
        have := (cum_lt f y).le
        rwa [shore_univ] at this
      rw [← et, ← hm.1, ← clk, ← clk_Ioi hd2, em, ENNReal.toReal_sub_of_le hle ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hℓ.le]
    have hneg : Tendsto (fun y : ℝ => -y) atTop atBot := tendsto_neg_atTop_atBot
    have hneg' : Tendsto (fun y : ℝ => -y) atBot atTop := tendsto_neg_atBot_atTop
    constructor
    · have l1 := ((cum_atBot f2).comp hneg).const_add (befR γ D2 s.opp (T - (D j).1))
      have l2 := ((cum_atTop f).const_add (befR γ D s (D j).1)).const_sub ℓ
      rw [add_zero] at l1
      rw [shore_univ, ← uptD htimes hside hmarks hj] at l2
      exact tendsto_nhds_unique (l1.congr key) l2
    · have l1 := ((cum_atTop f2).comp hneg').const_add (befR γ D2 s.opp (T - (D j).1))
      have l2 := ((cum_atBot f).const_add (befR γ D s (D j).1)).const_sub ℓ
      rw [add_zero] at l2
      rw [shore_univ, ← et, ← uptR_eq hd2, et] at l1
      exact tendsto_nhds_unique (l1.congr key) l2
  -- the identifications of `D`, on the two sides of `u0`
  set gen : Set ℝ → BeadSequence → Set (ℝ × ℝ) := fun K E =>
    {z | ∃ m, (E m).1 ∈ K ∧
      (z = beadTotals γ E (Ioo 0 (E m).1) ∨ z = beadTotals γ E (Ioc 0 (E m).1))} with hgen
  set R := seamRelation γ D (Ioo 0 T) with hR
  set R1 := seamRelation γ D1 (Ioi 0) with hR1
  set R2 := seamRelation γ D2 (Ioi 0) with hR2
  set low : Set (ℝ × ℝ) := {z | (∃ j, (D j).1 ∈ Ioo 0 T ∧ (D j).1 < tn ∧
      (z = beadTotals γ D (Ioo 0 (D j).1) ∨ z = beadTotals γ D (Ioc 0 (D j).1))) ∨
      z = beadTotals γ D (Ioo 0 tn)} with hlow
  set high : Set (ℝ × ℝ) := {z | (∃ j, (D j).1 ∈ Ioo 0 T ∧ tn < (D j).1 ∧
      (z = beadTotals γ D (Ioo 0 (D j).1) ∨ z = beadTotals γ D (Ioc 0 (D j).1))) ∨
      z = beadTotals γ D (Ioc 0 tn)} with hhigh
  have hbt1 : ∀ j, (D j).1 ∈ Ioo 0 T → (D j).1 < t1 →
      beadTotals γ D1 (Ioo 0 (D j).1) = beadTotals γ D (Ioo 0 (D j).1) ∧
      beadTotals γ D1 (Ioc 0 (D j).1) = beadTotals γ D (Ioc 0 (D j).1) := by
    intro j hj hjt
    exact ⟨Prod.ext (tr1 j hj hjt .left).1 (tr1 j hj hjt .right).1,
      Prod.ext (tr1 j hj hjt .left).2 (tr1 j hj hjt .right).2⟩
  set σ : ℝ × ℝ → ℝ × ℝ := fun z => (ℓ - z.2, ℓ - z.1) with hσ
  have hbt2 : ∀ j, (D j).1 ∈ Ioo 0 T → T - t2 < (D j).1 →
      beadTotals γ D2 (Ioo 0 (T - (D j).1)) = σ (beadTotals γ D (Ioc 0 (D j).1)) ∧
      beadTotals γ D2 (Ioc 0 (T - (D j).1)) = σ (beadTotals γ D (Ioo 0 (D j).1)) := by
    intro j hj hjt
    exact ⟨Prod.ext (tr2 j hj hjt .right).1 (tr2 j hj hjt .left).1,
      Prod.ext (tr2 j hj hjt .right).2 (tr2 j hj hjt .left).2⟩
  have hsplit : ∀ a' b', R a' b' ↔ (a', b') ∈ closure low ∨ (a', b') ∈ closure high := by
    intro a' b'
    have e : gen (Ioo 0 T) D = low ∪ high := by
      ext z
      constructor
      · rintro ⟨j, hj, h⟩
        rcases lt_trichotomy (D j).1 tn with h3 | h3 | h3
        · exact Or.inl (Or.inl ⟨j, hj, h3, h⟩)
        · rw [h3] at h
          rcases h with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl ⟨j, hj, h3, h⟩)
      · rintro ((⟨j, hj, -, h⟩ | h) | (⟨j, hj, -, h⟩ | h))
        · exact ⟨j, hj, h⟩
        · exact ⟨n, hnT, Or.inl h⟩
        · exact ⟨j, hj, h⟩
        · exact ⟨n, hnT, Or.inr h⟩
    show (a', b') ∈ closure (gen (Ioo 0 T) D) ↔ _
    rw [e, closure_union, mem_union]
  -- generators of the first wedge
  have he1i : ∀ m, (D1 m).1 < tn → ∃ j, (D j).1 ∈ Ioo 0 T ∧ (D j).1 < tn ∧ (D1 m).1 = (D j).1 := by
    intro m hm
    obtain ⟨j, hj, e⟩ := he1s m ⟨hd1.pos m, hm.trans hn1.2⟩
    exact ⟨j, ⟨hj.1, hj.2.trans ht1.2⟩, e ▸ hm, e⟩
  have hsplit1 : ∀ a' b', R1 a' b' ↔
      (a', b') ∈ closure low ∨ (a', b') ∈ closure (gen (Ioi 0) D1 \ low) := by
    intro a' b'
    have hsub : low ⊆ gen (Ioi 0) D1 := by
      rintro z (⟨j, hj, hjn, h⟩ | h)
      · have hj1 := hk1 j hj hjn
        have et := (he1 j hj1).1
        refine ⟨e1 j, hd1.pos _, ?_⟩
        rw [et, (hbt1 j hj hj1.2).1, (hbt1 j hj hj1.2).2]
        exact h
      · refine ⟨e1 n, hd1.pos _, Or.inl ?_⟩
        rw [htn1, htn, (hbt1 n hnT hn1.2).1, ← htn]
        exact h
    have e : gen (Ioi 0) D1 = low ∪ (gen (Ioi 0) D1 \ low) := (union_diff_cancel hsub).symm
    show (a', b') ∈ closure (gen (Ioi 0) D1) ↔ _
    conv_lhs => rw [e]
    rw [closure_union, mem_union]
  set M1 := max (befR γ D .left tn) (befR γ D .right tn) with hM1
  set M2 := min (uptR γ D .left tn) (uptR γ D .right tn) with hM2
  have hM1u : M1 < u0 := max_lt (hu0 .left).1 (hu0 .right).1
  have hM2u : u0 < M2 := lt_min (hu0 .left).2 (hu0 .right).2
  have hbefM : ∀ s, befR γ D s tn ≤ M1 := by
    intro s; cases s; exacts [le_max_left _ _, le_max_right _ _]
  have huptM : ∀ s, M2 ≤ uptR γ D s tn := by
    intro s; cases s; exacts [min_le_left _ _, min_le_right _ _]
  have hlowM : closure low ⊆ {z | z.1 ≤ M1 ∧ z.2 ≤ M1} := by
    refine closure_minimal ?_ ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_snd continuous_const))
    have hmono : ∀ s (A : Set ℝ), A ⊆ Ioo 0 tn → (sideMass γ D s A).toReal ≤ M1 := by
      intro s A hA
      refine le_trans ?_ (hbefM s)
      exact ENNReal.toReal_mono (finT hside s (Ioo_subset_Ioo_right hnT.2.le))
        (sideMass_mono γ D s hA)
    rintro z (⟨j, hj, hjn, h | h⟩ | h) <;> rw [h]
    · exact ⟨hmono _ _ (Ioo_subset_Ioo_right hjn.le), hmono _ _ (Ioo_subset_Ioo_right hjn.le)⟩
    · have : Ioc 0 (D j).1 ⊆ Ioo 0 tn := fun y hy => ⟨hy.1, hy.2.trans_lt hjn⟩
      exact ⟨hmono _ _ this, hmono _ _ this⟩
    · exact ⟨hmono _ _ Subset.rfl, hmono _ _ Subset.rfl⟩
  have hhighM : closure high ⊆ {z | M2 ≤ z.1 ∧ M2 ≤ z.2} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))
    have hb1 : ∀ j, (D j).1 ∈ Ioo 0 T → tn < (D j).1 → ∀ s,
        M2 ≤ befR γ D s (D j).1 ∧ M2 ≤ uptR γ D s (D j).1 := by
      intro j hj hjn s
      have h3 := (huptM s).trans (uptD_le_befD hside hjn hj.2.le s)
      exact ⟨h3, h3.trans (befD_le_uptD hside hj.2 s)⟩
    rintro z (⟨j, hj, hjn, h | h⟩ | h) <;> rw [h]
    · exact ⟨(hb1 j hj hjn .left).1, (hb1 j hj hjn .right).1⟩
    · exact ⟨(hb1 j hj hjn .left).2, (hb1 j hj hjn .right).2⟩
    · exact ⟨huptM .left, huptM .right⟩
  have hhigh1 : closure (gen (Ioi 0) D1 \ low) ⊆ {z | M2 ≤ z.1 ∧ M2 ≤ z.2} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))
    rintro z ⟨⟨m, -, h⟩, hz⟩
    have hbu : ∀ s, M2 ≤ uptR γ D1 s tn := fun s => by
      rw [htn, (tr1 n hnT hn1.2 s).2]; exact huptM s
    rcases lt_trichotomy (D1 m).1 tn with h3 | h3 | h3
    · obtain ⟨j, hj, hjn, e⟩ := he1i m h3
      refine absurd (Or.inl ⟨j, hj, hjn, ?_⟩) hz
      rw [e, (hbt1 j hj (hk1 j hj hjn).2).1, (hbt1 j hj (hk1 j hj hjn).2).2] at h
      exact h
    · rcases h with h | h
      · refine absurd (Or.inr ?_) hz
        rw [h3, htn, (hbt1 n hnT hn1.2).1, ← htn] at h
        exact h
      · rw [h3] at h
        rw [h]; exact ⟨hbu .left, hbu .right⟩
    · have h4 : ∀ s, M2 ≤ befR γ D1 s (D1 m).1 ∧ M2 ≤ uptR γ D1 s (D1 m).1 := by
        intro s
        have := (hbu s).trans (uptR_le_befR hd1 s h3)
        exact ⟨this, this.trans (befR_le_uptR hd1 s _)⟩
      rcases h with h | h <;> rw [h]
      · exact ⟨(h4 .left).1, (h4 .right).1⟩
      · exact ⟨(h4 .left).2, (h4 .right).2⟩
  have hRside : ∀ a' b', R a' b' → (a' ≤ u0 ↔ b' ≤ u0) := by
    intro a' b' h
    rcases (hsplit a' b').1 h with h | h
    · have := hlowM h
      exact iff_of_true (this.1.trans hM1u.le) (this.2.trans hM1u.le)
    · have := hhighM h
      exact iff_of_false (not_le.2 (hM2u.trans_le this.1)) (not_le.2 (hM2u.trans_le this.2))
  have hR1side : ∀ a' b', R1 a' b' → (a' ≤ u0 ↔ b' ≤ u0) := fun a' b' h =>
    (rel_side h1c.data h1c.mid (Relation.EqvGen.rel _ _ h)).2
  have hRlow : ∀ a' b', a' ≤ u0 → (R a' b' ↔ R1 a' b') := by
    intro a' b' ha'
    rw [hsplit, hsplit1]
    refine or_congr_right' fun _ => iff_of_false (fun h => ?_) fun h => ?_
    · exact absurd ha' (not_le.2 (hM2u.trans_le (hhighM h).1))
    · exact absurd ha' (not_le.2 (hM2u.trans_le (hhigh1 h).1))
  have q1 : ∀ a' b', a' ≤ u0 →
      (Relation.EqvGen R a' b' ↔ Relation.EqvGen R1 a' b') := by
    intro a' b' ha'
    constructor
    · intro h
      exact (eqvGen_carry (P := fun y => y ≤ u0) id hRside
        (fun y z hy h => Relation.EqvGen.rel _ _ ((hRlow y z hy).1 h)) h).2 ha'
    · intro h
      exact (eqvGen_carry (P := fun y => y ≤ u0) id hR1side
        (fun y z hy h => Relation.EqvGen.rel _ _ ((hRlow y z hy).2 h)) h).2 ha'
  -- the second wedge, through the turn `σ`
  have he2i : ∀ m, (D2 m).1 < T - tn → ∃ j, (D j).1 ∈ Ioo 0 T ∧ tn < (D j).1 ∧
      (D2 m).1 = T - (D j).1 := by
    intro m hm
    have hmt : (D2 m).1 < t2 := hm.trans (by linarith [hn.1])
    obtain ⟨j, hj, e⟩ := he2s m ⟨hd2.pos m, hmt⟩
    exact ⟨j, ⟨lt_trans (sub_pos.2 ht2.2) hj.1, hj.2⟩, by linarith, e⟩
  have hσc : Continuous σ := (continuous_const.sub continuous_snd).prodMk
    (continuous_const.sub continuous_fst)
  have hσσ : ∀ z, σ (σ z) = z := fun z => by simp [hσ]
  have hsplit2 : ∀ a' b', R2 a' b' ↔
      (a', b') ∈ closure (σ '' high) ∨ (a', b') ∈ closure (gen (Ioi 0) D2 \ σ '' high) := by
    intro a' b'
    have hsub : σ '' high ⊆ gen (Ioi 0) D2 := by
      rintro _ ⟨z, (⟨j, hj, hjn, h⟩ | h), rfl⟩
      · have hj2 := hk2 j hj hjn
        have et := (he2 j hj2).1
        refine ⟨e2 j, hd2.pos _, ?_⟩
        rw [et, (hbt2 j hj hj2.1).1, (hbt2 j hj hj2.1).2]
        rcases h with h | h
        · exact Or.inr (congrArg σ h)
        · exact Or.inl (congrArg σ h)
      · refine ⟨e2 n, hd2.pos _, Or.inl ?_⟩
        rw [htn2, htn, (hbt2 n hnT hn2.1).1, ← htn]
        exact congrArg σ h
    have e : gen (Ioi 0) D2 = σ '' high ∪ (gen (Ioi 0) D2 \ σ '' high) :=
      (union_diff_cancel hsub).symm
    show (a', b') ∈ closure (gen (Ioi 0) D2) ↔ _
    conv_lhs => rw [e]
    rw [closure_union, mem_union]
  have hσcl : ∀ z, z ∈ closure (σ '' high) ↔ σ z ∈ closure high := by
    intro z
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := σ, invFun := σ, left_inv := hσσ, right_inv := hσσ
        continuous_toFun := hσc, continuous_invFun := hσc }
    have h1 : e '' closure high = closure (e '' high) := e.image_closure high
    change z ∈ closure (e '' high) ↔ _
    rw [← h1]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change σ (σ y) ∈ _
      rwa [hσσ]
    · intro h
      exact ⟨σ z, h, hσσ z⟩
  have hhigh2 : closure (gen (Ioi 0) D2 \ σ '' high) ⊆ {z | ℓ - M1 ≤ z.1 ∧ ℓ - M1 ≤ z.2} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))
    rintro z ⟨⟨m, -, h⟩, hz⟩
    have hbu : ∀ s : Side, ℓ - M1 ≤ uptR γ D2 s (T - tn) := fun s => by
      have es : s.opp.opp = s := by cases s <;> rfl
      have := (tr2 n hnT hn2.1 s.opp).2
      rw [es, ← htn] at this
      rw [this]
      exact sub_le_sub_left (hbefM _) ℓ
    rcases lt_trichotomy (D2 m).1 (T - tn) with h3 | h3 | h3
    · obtain ⟨j, hj, hjn, e⟩ := he2i m h3
      have hj2 := hk2 j hj hjn
      rw [e, (hbt2 j hj hj2.1).1, (hbt2 j hj hj2.1).2] at h
      rcases h with h | h
      · exact absurd ⟨_, Or.inl ⟨j, hj, hjn, Or.inr rfl⟩, h.symm⟩ hz
      · exact absurd ⟨_, Or.inl ⟨j, hj, hjn, Or.inl rfl⟩, h.symm⟩ hz
    · rcases h with h | h
      · rw [h3, htn, (hbt2 n hnT hn2.1).1, ← htn] at h
        exact absurd ⟨_, Or.inr rfl, h.symm⟩ hz
      · rw [h3] at h
        rw [h]; exact ⟨hbu .left, hbu .right⟩
    · have h4 : ∀ s, ℓ - M1 ≤ befR γ D2 s (D2 m).1 ∧ ℓ - M1 ≤ uptR γ D2 s (D2 m).1 := by
        intro s
        have := (hbu s).trans (uptR_le_befR hd2 s h3)
        exact ⟨this, this.trans (befR_le_uptR hd2 s _)⟩
      rcases h with h | h <;> rw [h]
      · exact ⟨(h4 .left).1, (h4 .right).1⟩
      · exact ⟨(h4 .left).2, (h4 .right).2⟩
  have hR2side : ∀ a' b', R2 a' b' → (a' ≤ ℓ - u0 ↔ b' ≤ ℓ - u0) ∧
      (a' < ℓ - u0 ↔ b' < ℓ - u0) := fun a' b' h =>
    have := rel_side h2c.data h2c.mid (Relation.EqvGen.rel _ _ h)
    ⟨this.2, this.1⟩
  have hRhigh : ∀ a' b', u0 < a' → (R a' b' ↔ R2 (ℓ - b') (ℓ - a')) := by
    intro a' b' ha'
    rw [hsplit, hsplit2, hσcl]
    have es : σ (ℓ - b', ℓ - a') = (a', b') := by simp [hσ]
    rw [es]
    constructor
    · rintro (h | h)
      · exact absurd (hlowM h).1 (not_le.2 (hM1u.trans ha'))
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · have := (hhigh2 h).2
        change ℓ - M1 ≤ ℓ - a' at this
        exact absurd (show a' ≤ M1 by linarith) (not_le.2 (hM1u.trans ha'))
  have q2 : ∀ a' b', u0 < a' → u0 < b' →
      (Relation.EqvGen R a' b' ↔ Relation.EqvGen R2 (ℓ - a') (ℓ - b')) := by
    intro a' b' ha' hb'
    constructor
    · intro h
      refine (eqvGen_carry (P := fun y => u0 < y) (fun y => ℓ - y)
        (fun y z h => ?_) (fun y z hy h => ?_) h).2 ha'
      · rw [← not_le, ← not_le]; exact not_congr (hRside y z h)
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ((hRhigh y z hy).1 h))
    · intro h
      have := (eqvGen_carry (P := fun y => y < ℓ - u0) (R' := R) (fun y => ℓ - y)
        (fun y z h => (hR2side y z h).2) (fun y z hy h => ?_) h).2 (by linarith)
      · simpa using this
      have hz : z < ℓ - u0 := (hR2side y z h).2.1 hy
      refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        ((hRhigh (ℓ - z) (ℓ - y) (by linarith)).2 ?_))
      simpa using h
  have qmix : ∀ a' b', Relation.EqvGen R a' b' → (a' ≤ u0 ↔ b' ≤ u0) := fun a' b' h =>
    (eqvGen_carry (P := fun y => y ≤ u0) (R' := R) id hRside
      (fun y z _ h => Relation.EqvGen.rel _ _ h) h).1
  -- the two seams by clock
  obtain ⟨w1, hw1c, hw1le, hw1y, hw1v⟩ := h1c.exists_param
  obtain ⟨w2, hw2c, hw2le, hw2y, hw2v⟩ := h2c.exists_param
  set β1 : ℝ → Sph := fun y => α1 (w1 y) with hβ1
  set β2 : ℝ → Sph := fun y => α2 (w2 y) with hβ2
  have hβ1c : Continuous β1 := h1.pearls.curve.comp hw1c
  have hβ2c : Continuous β2 := h2.pearls.curve.comp hw2c
  set B0 := startSide D1 α1 G1 (e1 n) v0 a b with hB0
  set B0' := startSide D2 α2 G2 (e2 n) w0 (edge .left (-x .right)) (edge .right (-x .left))
    with hB0'
  set X := B0 ∪ W with hX
  set X' := B0' ∪ Tr '' W with hX'
  have hα1B : ∀ v, v < v0 → α1 v ∈ B0 := fun v hv => Or.inl (Or.inr ⟨v, hv, rfl⟩)
  have hα2B : ∀ v, v < w0 → α2 v ∈ B0' := fun v hv => Or.inl (Or.inr ⟨v, hv, rfl⟩)
  have hα1W : α1 v0 ∈ W := hS.loop (mem_insert _ _)
  have hTr0 : Tr (α1 v0) = α2 w0 := hTr.seam v0 w0 hv0 hw0 (by rw [hc1, hJ]; exact hu)
    (by rw [hc1, hc2])
  have hα1X : ∀ v ≤ v0, α1 v ∈ X := by
    intro v hv
    rcases lt_or_eq_of_le hv with h | rfl
    exacts [Or.inl (hα1B v h), Or.inr hα1W]
  have hα2X : ∀ v ≤ w0, α2 v ∈ X' := by
    intro v hv
    rcases lt_or_eq_of_le hv with h | rfl
    exacts [Or.inl (hα2B v h), Or.inr ⟨_, hα1W, hTr0⟩]
  have hβ1X : ∀ y, β1 y ∈ X := fun y => hα1X _ (hw1le y)
  have hβ2X : ∀ y, β2 y ∈ X' := fun y => hα2X _ (hw2le y)
  set A : ℝ → Sph := fun y => if y ≤ u0 then Φ (β1 y) else Φ' (β2 (ℓ - y)) with hA
  have hglue : Φ (β1 u0) = Φ' (β2 (ℓ - u0)) := by
    have e1' : β1 u0 = α1 v0 := by
      change α1 (w1 u0) = _
      rw [← hc1, hw1v v0 le_rfl]
    have e2' : β2 (ℓ - u0) = α2 w0 := by
      change α2 (w2 (ℓ - u0)) = _
      rw [← hc2, hw2v w0 le_rfl]
    rw [e1', e2']
    exact (hS.agree _ (Or.inr hα1W) _ (Or.inr ⟨_, hα1W, hTr0⟩)).2 ⟨hα1W, hTr0.symm⟩
  have hAlow : ∀ y ≤ u0, A y = Φ (β1 y) := fun y hy => if_pos hy
  have hAhigh : ∀ y, u0 ≤ y → A y = Φ' (β2 (ℓ - y)) := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | h
    · rw [hAlow _ le_rfl, hglue]
    · exact if_neg (not_le.2 h)
  have hAc : Continuous A := by
    refine continuous_if_le continuous_id continuous_const
      (hS.cont.comp_continuous hβ1c hβ1X).continuousOn
      ((hS.cont'.comp_continuous (hβ2c.comp (continuous_const.sub continuous_id))
        fun y => hβ2X _).continuousOn) fun y hy => ?_
    change y = u0 at hy
    rw [hy]; exact hglue
  set α : unitInterval → Sph := fun t => A (ℓ * t) with hα
  have hαA : ∀ y ∈ Icc 0 ℓ, ∃ v : unitInterval, ℓ * v = y ∧ α v = A y := by
    intro y hy
    have e : ℓ * (y/ℓ) = y := mul_div_cancel₀ y hℓ.ne'
    refine ⟨⟨y/ℓ, div_nonneg hy.1 hℓ.le, (div_le_one hℓ).2 hy.2⟩, e, ?_⟩
    change A (ℓ * (y/ℓ)) = A y
    rw [e]
  have hℓt : ∀ t : unitInterval, ℓ * t ∈ Icc 0 ℓ := fun t =>
    ⟨mul_nonneg hℓ.le t.2.1, mul_le_of_le_one_right hℓ.le t.2.2⟩
  have hc1nn : ∀ v : unitInterval, v < 1 → 0 ≤ c1 v := by
    intro v hv
    rw [← h1.clock_zero]
    exact h1.clock_mono.monotoneOn (left_mem_Ico.2 one_pos) (Cut.mem01 hv) v.2.1
  have hc2nn : ∀ v : unitInterval, v < 1 → 0 ≤ c2 v := by
    intro v hv
    rw [← h2.clock_zero]
    exact h2.clock_mono.monotoneOn (left_mem_Ico.2 one_pos) (Cut.mem01 hv) v.2.1
  have hA1 : ∀ v ≤ v0, c1 v ∈ Icc 0 u0 ∧ A (c1 v) = Φ (α1 v) := by
    intro v hv
    have hv1 : v < 1 := hv.trans_lt hv0
    have h3 : c1 v ≤ u0 := (h1c.clock_le hv1).2 hv
    refine ⟨⟨hc1nn v hv1, h3⟩, ?_⟩
    rw [hAlow _ h3]
    change Φ (α1 (w1 (c1 v))) = _
    rw [hw1v v hv]
  have hA2 : ∀ v ≤ w0, ℓ - c2 v ∈ Icc u0 ℓ ∧ A (ℓ - c2 v) = Φ' (α2 v) := by
    intro v hv
    have hv1 : v < 1 := hv.trans_lt hw0
    have h3 : c2 v ≤ ℓ - u0 := (h2c.clock_le hv1).2 hv
    refine ⟨⟨by linarith, by linarith [hc2nn v hv1]⟩, ?_⟩
    rw [hAhigh _ (by linarith), sub_sub_cancel]
    change Φ' (α2 (w2 (c2 v))) = _
    rw [hw2v v hv]
  have hrange : range α = Φ '' (α1 '' {v | v ≤ v0}) ∪ Φ' '' (α2 '' {v | v ≤ w0}) := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      change A (ℓ * t) ∈ _
      rcases le_or_gt (ℓ * t) u0 with h | h
      · rw [hAlow _ h]
        exact Or.inl ⟨_, ⟨_, hw1le _, rfl⟩, rfl⟩
      · rw [hAhigh _ h.le]
        exact Or.inr ⟨_, ⟨_, hw2le _, rfl⟩, rfl⟩
    · rintro p (⟨_, ⟨v, hv, rfl⟩, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
      · obtain ⟨h3, h4⟩ := hA1 v hv
        obtain ⟨t, -, h5⟩ := hαA _ ⟨h3.1, h3.2.trans hul.le⟩
        exact ⟨t, h5.trans h4⟩
      · obtain ⟨h3, h4⟩ := hA2 v hv
        obtain ⟨t, -, h5⟩ := hαA _ ⟨hupos.le.trans h3.1, h3.2⟩
        exact ⟨t, h5.trans h4⟩
  have hαc : Continuous α := hAc.comp (continuous_const.mul continuous_subtype_val)
  have hα0 : α 0 = pt 0 := by
    change A (ℓ * (0:ℝ)) = _
    rw [mul_zero, hAlow 0 hupos.le]
    have : β1 0 = pt 0 := by
      change α1 (w1 0) = _
      have h := hw1v 0 (le_of_lt h1c.v0_pos)
      change w1 (c1 0) = 0 at h
      rw [h1.clock_zero] at h
      rw [h, h1.start]
    rw [this, hS.zero]
  have hα1 : α 1 = pole := by
    change A (ℓ * (1:ℝ)) = _
    rw [mul_one, hAhigh ℓ hul.le, sub_self]
    have : β2 0 = pt 0 := by
      change α2 (w2 0) = _
      have h := hw2v 0 (le_of_lt h2c.v0_pos)
      change w2 (c2 0) = 0 at h
      rw [h2.clock_zero] at h
      rw [h, h2.start]
    rw [this, hS.zero']
  -- facts on the two maps
  have hα1pos : ∀ v : unitInterval, v < 1 → 0 < c1 v → α1 v ≠ pt 0 := by
    intro v hv hcv e
    have hv0' : (0:ℝ) < v := by
      rcases lt_or_eq_of_le v.2.1 with h | h
      · exact h
      · rw [← h, h1.clock_zero] at hcv
        exact absurd hcv (lt_irrefl _)
    obtain ⟨p, -, -, hp, -⟩ := h1.lift
    have := hp v ⟨hv0', hv⟩
    rw [e] at this
    exact Complex.exp_ne_zero _ (pti this).symm
  have hα2pos : ∀ v : unitInterval, v < 1 → 0 < c2 v → α2 v ≠ pt 0 := by
    intro v hv hcv e
    have hv0' : (0:ℝ) < v := by
      rcases lt_or_eq_of_le v.2.1 with h | h
      · exact h
      · rw [← h, h2.clock_zero] at hcv
        exact absurd hcv (lt_irrefl _)
    obtain ⟨p, -, -, hp, -⟩ := h2.lift
    have := hp v ⟨hv0', hv⟩
    rw [e] at this
    exact Complex.exp_ne_zero _ (pti this).symm
  have hen1 : e1 n ∈ {m | 0 < (D1 m).1} := hd1.pos _
  have hen2 : e2 n ∈ {m | 0 < (D2 m).1} := hd2.pos _
  have hJpos : ∀ y ∈ J, 0 < y ∧ y < ℓ := by
    intro y hy
    rw [hJ] at hy
    refine ⟨lt_of_le_of_lt ENNReal.toReal_nonneg (hy .left).1, (hy .left).2.trans_le ?_⟩
    have h5 := uptD_le_l hℓ hside hnT.2 .left
    rw [uptD htimes hside hmarks hnT] at h5
    exact h5
  have hseamT : ∀ v : unitInterval, v < 1 → α1 v ∈ W → ∃ v' w' : unitInterval, v' < 1 ∧
      w' < 1 ∧ α1 v' = α1 v ∧ c1 v' ∈ J ∧ c2 w' = ℓ - c1 v' ∧ Tr (α1 v) = α2 w' := by
    intro v hv hW
    obtain ⟨v', hv', hJv, e⟩ : ∃ v' : unitInterval, v' < 1 ∧ c1 v' ∈ J ∧ α1 v' = α1 v := by
      rcases hS.sub hW with ⟨q, hq, e⟩ | ⟨v', ⟨hv', hJv⟩, e⟩
      · exact absurd ⟨v, e.symm⟩ (h1.pearls.off _ hen1 q hq)
      · exact ⟨v', hv', hJv, e⟩
    obtain ⟨w', hw', ew⟩ := exists_clock h2 (sub_nonneg.2 (hJpos _ hJv).2.le)
    exact ⟨v', w', hv', hw', e, hJv, ew, e ▸ hTr.seam v' w' hv' hw' hJv ew⟩
  have h0W : pt 0 ∉ W := by
    intro h
    rw [← h1.start] at h
    obtain ⟨v', w', hv', -, e, hJv, -⟩ := hseamT 0 (zero_lt_one' unitInterval) h
    exact hα1pos v' hv' (hJpos _ hJv).1 (e.trans h1.start)
  have h0B : pt 0 ∈ B0 := h1.start ▸ hα1B 0 h1c.v0_pos
  have h0B' : pt 0 ∈ B0' := h2.start ▸ hα2B 0 h2c.v0_pos
  have hΦnp : ∀ z ∈ X, Φ z ≠ pole := by
    intro z hz h
    have h3 := (hS.agree z hz (pt 0) (Or.inl h0B')).1 (h.trans hS.zero'.symm)
    obtain ⟨hzW, e⟩ := h3
    rcases hS.sub hzW with ⟨q, hq, eq⟩ | ⟨v, ⟨hv, hJv⟩, eq⟩
    · rw [← eq, hTr.bead q hq] at e
      exact h2.pearls.off _ hen2 _ (ex_half hq) ⟨0, h2.start.trans e⟩
    · obtain ⟨v', w', hv', hw', e', hJv', ew, et⟩ := hseamT v hv (eq ▸ hzW)
      rw [← eq, et] at e
      exact hα2pos w' hw' (by rw [ew]; linarith [(hJpos _ hJv').2]) e.symm
  have hΦ'n0 : ∀ z' ∈ X', Φ' z' ≠ pt 0 := by
    intro z' hz' h
    have h3 := (hS.agree (pt 0) (Or.inl h0B) z' hz').1 (hS.zero.trans h.symm)
    exact h0W h3.1
  -- the walls of the common bead
  set F1 : Sph → Sph := G1 (e1 n) with hF1
  set F2 : Sph → Sph := fun q => G2 (e2 n) (exchange q) with hF2
  have hbead : ∀ q ∈ half, Tr (F1 q) = F2 q := hTr.bead
  have hsame : ∀ q ∈ half, F1 q ∈ W → Φ (F1 q) = Φ' (F2 q) := fun q hq h =>
    (hS.agree _ (Or.inr h) _ (Or.inr ⟨_, h, hbead q hq⟩)).2 ⟨h, (hbead q hq).symm⟩
  have hz0 : ∀ z : ℂ, 0 < z.im → z ≠ 0 := fun z h e => by rw [e] at h; simp at h
  have hzH : ∀ z : ℂ, 0 < z.im → pt z ∈ half := fun z h => pt_half.2 h
  have hin : ∀ z : ℂ, 0 < z.im → Qf a b z < 0 → F1 (pt z) ∈ B0 := fun z hz hq =>
    Or.inr ⟨pt z, ⟨z, (mem_inner hab z).2 ⟨hz, hq⟩, rfl⟩, rfl⟩
  have hmid : ∀ z : ℂ, 0 < z.im → Qf a b z = 0 → F1 (pt z) ∈ W := fun z hz hq =>
    hS.loop (Or.inr ⟨pt z, ⟨z, (mem_semi hab z).2 ⟨hz, hq⟩, rfl⟩, rfl⟩)
  have hinner' : ∀ z : ℂ, 0 < z.im → 0 < Qf a b z →
      -z⁻¹ ∈ innerHalf (edge .left (-x .right)) (edge .right (-x .left)) := by
    intro z hz hq
    refine (mem_inner hab' _).2 ⟨?_, ?_⟩
    · rw [ex_im (hz0 z hz)]
      exact div_pos hz (Complex.normSq_pos.2 (hz0 z hz))
    · rw [ea', eb', Qf_inv ha0.ne hb0.ne' (hz0 z hz)]
      exact div_neg_of_pos_of_neg hq (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha0 hb0)
        (Complex.normSq_pos.2 (hz0 z hz)))
  have hout : ∀ z : ℂ, 0 < z.im → 0 < Qf a b z → F2 (pt z) ∈ B0' := fun z hz hq =>
    Or.inr ⟨exchange (pt z), ⟨-z⁻¹, hinner' z hz hq, (ex_pt (hz0 z hz)).symm⟩, rfl⟩
  -- a point of the second inner disc, seen from the first side
  have houter : ∀ w ∈ innerHalf (edge .left (-x .right)) (edge .right (-x .left)),
      ∃ z : ℂ, 0 < z.im ∧ 0 ≤ Qf a b z ∧ exchange (pt z) = pt w := by
    intro w hw
    have h3 := (mem_inner hab' w).1 hw
    have hzz := ex_half (hzH w h3.1)
    rw [ex_pt (hz0 w h3.1)] at hzz
    have hz1 : 0 < (-w⁻¹).im := by
      rw [ex_im (hz0 w h3.1)]
      exact div_pos h3.1 (Complex.normSq_pos.2 (hz0 w h3.1))
    refine ⟨-w⁻¹, hz1, ?_, ?_⟩
    swap
    · rw [← ex_pt (hz0 w h3.1), ex_ex]
    have h4 : Qf (-1/b) (-1/a) w < 0 := by rw [← ea', ← eb']; exact h3.2
    have h5 := Qf_inv ha0.ne hb0.ne' (hz0 _ hz1)
    rw [show -(-w⁻¹)⁻¹ = w by rw [inv_neg, neg_neg, inv_inv]] at h5
    rw [h5] at h4
    have h6 : a * b * Complex.normSq (-w⁻¹) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha0 hb0) (Complex.normSq_pos.2 (hz0 _ hz1))
    rw [div_lt_iff_of_neg h6, zero_mul] at h4
    exact h4.le
  set Kin : Set Sph := pt '' {z : ℂ | 0 ≤ z.im ∧ Qf a b z ≤ 0} with hKin
  set Kout : Set Sph := insert pole (pt '' {z : ℂ | 0 ≤ z.im ∧ 0 ≤ Qf a b z}) with hKout
  have hKinc : IsClosed Kin := by
    refine (IsCompact.image ?_ pt_continuous).isClosed
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const
      Complex.continuous_im).inter (isClosed_le (Qf_cont a b) continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (((a+b)/2 : ℝ) : ℂ)) (r := (b-a)/2)).subset ?_
    intro z hz
    have h := hz.2
    rw [Qf_eq, sub_nonpos, sq_le_sq₀ (norm_nonneg _) (by linarith)] at h
    rwa [Metric.mem_closedBall, dist_eq_norm]
  have hKoutc : IsClosed Kout := isClosed_insert_pole
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_const (Qf_cont a b)))
  have hKcov : closure half ⊆ Kin ∪ Kout := by
    intro q hq
    rcases closure_half_cases hq with h | ⟨z, rfl, hz⟩
    · exact Or.inr (Or.inl h)
    rcases le_total (Qf a b z) 0 with h | h
    exacts [Or.inl ⟨z, ⟨hz, h⟩, rfl⟩, Or.inr (Or.inr ⟨z, ⟨hz, h⟩, rfl⟩)]
  have hhalfK : ∀ z : ℂ, pt z ∈ half → 0 < z.im := fun z h => pt_half.1 h
  have hreal : ∀ z : ℂ, 0 ≤ z.im → pt z ∉ half → z = (z.re : ℂ) := by
    intro z hz h
    have hz' : z.im = 0 := le_antisymm (not_lt.1 fun h' => h (hzH z h')) hz
    exact Complex.ext (by simp) (by simp [hz'])
  -- the real points of the two walls
  have hKin_wall : ∀ q ∈ Kin, q ∉ half → F1 q ∈ α1 '' {v | v ≤ v0} := by
    rintro _ ⟨z, ⟨hz, hq⟩, rfl⟩ hh
    have er := hreal z hz hh
    rw [er, Qf_real] at hq
    have hy : z.re ∈ Icc a b := by
      constructor
      · by_contra h
        have h' := not_le.1 h
        exact absurd hq (not_le.2 (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
      · by_contra h
        have h' := not_le.1 h
        exact absurd hq (not_le.2 (mul_pos (by linarith) (by linarith)))
    rw [er]
    exact h1c.inner_wall hy
  have hKout_wall : ∀ q ∈ Kout, q ∉ half → F2 q ∈ α2 '' {v | v ≤ w0} := by
    intro q hq hh
    have key : ∀ y' : ℝ, y' ∈ Icc (-1/b) (-1/a) → G2 (e2 n) (pt y') ∈ α2 '' {v | v ≤ w0} := by
      intro y' hy'
      refine h2c.inner_wall ?_
      change y' ∈ Icc (edge .left (-x .right)) (edge .right (-x .left))
      rwa [ea', eb']
    rcases hq with rfl | ⟨z, ⟨hz, hq⟩, rfl⟩
    · change G2 (e2 n) (exchange pole) ∈ _
      rw [ex_pole]
      exact key 0 ⟨(div_neg_of_neg_of_pos (by norm_num) hb0).le,
        (div_pos_of_neg_of_neg (by norm_num) ha0).le⟩
    have er := hreal z hz hh
    rw [er, Qf_real] at hq
    have hy : z.re ≤ a ∨ b ≤ z.re := by
      by_contra h
      rw [not_or, not_le, not_le] at h
      exact absurd hq (not_le.2 (mul_neg_of_pos_of_neg (by linarith [h.1]) (by linarith [h.2])))
    have h0 : (z.re:ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 fun h => ?_
      rcases hy with h' | h' <;> linarith
    change G2 (e2 n) (exchange (pt z)) ∈ _
    rw [er, ex_pt h0, show -((z.re:ℂ))⁻¹ = ((-1/z.re : ℝ) : ℂ) by push_cast; ring]
    refine key _ ?_
    rcases hy with h' | h'
    · have hzn : z.re < 0 := h'.trans_lt ha0
      constructor
      · exact (div_neg_of_neg_of_pos (by norm_num) hb0).le.trans
          (div_pos_of_neg_of_neg (by norm_num) hzn).le
      · rw [neg_div, neg_div, neg_le_neg_iff]
        exact one_div_le_one_div_of_neg_of_le ha0 h'
    · have hzp : 0 < z.re := hb0.trans_le h'
      constructor
      · rw [neg_div, neg_div, neg_le_neg_iff]
        exact one_div_le_one_div_of_le hb0 h'
      · exact (div_neg_of_neg_of_pos (by norm_num) hzp).le.trans
          (div_pos_of_neg_of_neg (by norm_num) ha0).le
  have hKin_X : MapsTo F1 Kin X := by
    intro q hq
    by_cases hh : q ∈ half
    · obtain ⟨z, ⟨-, hQ⟩, rfl⟩ := hq
      have hz := hhalfK z hh
      rcases lt_or_eq_of_le hQ with h | h
      exacts [Or.inl (hin z hz h), Or.inr (hmid z hz h)]
    · obtain ⟨v, hv, e⟩ := hKin_wall q hq hh
      exact e ▸ hα1X v hv
  have hKout_X : MapsTo F2 Kout X' := by
    intro q hq
    by_cases hh : q ∈ half
    · rcases hq with rfl | ⟨z, ⟨-, hQ⟩, rfl⟩
      · obtain ⟨z, -, e⟩ := hh
        exact absurd e (ptne z)
      have hz := hhalfK z hh
      rcases lt_or_eq_of_le hQ with h | h
      · exact Or.inl (hout z hz h)
      · exact Or.inr ⟨_, hmid z hz h.symm, hbead _ hh⟩
    · obtain ⟨v, hv, e⟩ := hKout_wall q hq hh
      exact e ▸ hα2X v hv
  -- the maps of the beads
  set G : ℕ → Sph → Sph := fun k q =>
    if (D k).1 < tn then Φ (G1 (e1 k) q)
    else if tn < (D k).1 then Φ' (G2 (e2 k) (exchange q))
    else if q ∈ Kin then Φ (F1 q) else Φ' (F2 q) with hG
  have hGlt : ∀ k, (D k).1 < tn → ∀ q, G k q = Φ (G1 (e1 k) q) := fun k h q => if_pos h
  have hGgt : ∀ k, tn < (D k).1 → ∀ q, G k q = Φ' (G2 (e2 k) (exchange q)) := fun k h q => by
    simp only [hG, if_neg (not_lt.2 h.le), if_pos h]
  have hGn : ∀ q, G n q = if q ∈ Kin then Φ (F1 q) else Φ' (F2 q) := fun q => by
    simp only [hG, ← htn, lt_irrefl, if_false]
  have hGin : ∀ z : ℂ, 0 < z.im → Qf a b z ≤ 0 → G n (pt z) = Φ (F1 (pt z)) := by
    intro z hz hq
    rw [hGn, if_pos ⟨z, ⟨hz.le, hq⟩, rfl⟩]
  have hGout : ∀ z : ℂ, 0 < z.im → 0 ≤ Qf a b z → G n (pt z) = Φ' (F2 (pt z)) := by
    intro z hz hq
    rcases lt_or_eq_of_le hq with h | h
    · rw [hGn, if_neg]
      rintro ⟨z', ⟨-, hq'⟩, e⟩
      rw [pti e] at hq'
      exact absurd hq' (not_le.2 h)
    · rw [hGin z hz h.symm.le]
      exact hsame _ (hzH z hz) (hmid z hz h.symm)
  have hGW : ∀ q ∈ half, F1 q ∈ W → G n q = Φ (F1 q) := by
    intro q hq hW
    obtain ⟨z, hz, rfl⟩ := hq
    rcases le_total (Qf a b z) 0 with h | h
    · exact hGin z hz h
    · rw [hGout z hz h]
      exact (hsame _ (hzH z hz) hW).symm
  -- beads before and after the common one
  have hb1 : ∀ k, (D k).1 ∈ Ioo 0 T → (D k).1 < tn →
      e1 k ∈ {m | 0 < (D1 m).1} ∧ (D1 (e1 k)).1 < (D1 (e1 n)).1 ∧
        MapsTo (G1 (e1 k)) half B0 := by
    intro k hk h
    have et := (he1 k (hk1 k hk h)).1
    have hlt : (D1 (e1 k)).1 < (D1 (e1 n)).1 := by rw [et, htn1]; exact h
    refine ⟨hd1.pos _, hlt, fun q hq => ?_⟩
    exact Or.inl (Or.inl (mem_biUnion (show e1 k ∈ {m | 0 < (D1 m).1 ∧ (D1 m).1 < (D1 (e1 n)).1}
      from ⟨hd1.pos _, hlt⟩) (show G1 (e1 k) q ∈ G1 (e1 k) '' half from ⟨q, hq, rfl⟩)))
  have hb2 : ∀ k, (D k).1 ∈ Ioo 0 T → tn < (D k).1 →
      e2 k ∈ {m | 0 < (D2 m).1} ∧ (D2 (e2 k)).1 < (D2 (e2 n)).1 ∧
        MapsTo (G2 (e2 k)) half B0' := by
    intro k hk h
    have et := (he2 k (hk2 k hk h)).1
    have hlt : (D2 (e2 k)).1 < (D2 (e2 n)).1 := by rw [et, htn2]; linarith
    refine ⟨hd2.pos _, hlt, fun q hq => ?_⟩
    exact Or.inl (Or.inl (mem_biUnion (show e2 k ∈ {m | 0 < (D2 m).1 ∧ (D2 m).1 < (D2 (e2 n)).1}
      from ⟨hd2.pos _, hlt⟩) (show G2 (e2 k) q ∈ G2 (e2 k) '' half from ⟨q, hq, rfl⟩)))
  have hw1' : ∀ k, (D k).1 ∈ Ioo 0 T → (D k).1 < tn → ∀ q ∈ closure half, q ∉ half →
      G1 (e1 k) q ∈ α1 '' {v | v ≤ v0} := by
    intro k hk h q hq hh
    exact h1c.early_wall (hb1 k hk h).2.1 hq hh
  have hw2' : ∀ k, (D k).1 ∈ Ioo 0 T → tn < (D k).1 → ∀ q ∈ closure half, q ∉ half →
      G2 (e2 k) (exchange q) ∈ α2 '' {v | v ≤ w0} := by
    intro k hk h q hq hh
    exact h2c.early_wall (hb2 k hk h).2.1 (ex_closure hq) (ex_notMem hh)
  have hX1 : ∀ k, (D k).1 ∈ Ioo 0 T → (D k).1 < tn → MapsTo (G1 (e1 k)) (closure half) X := by
    intro k hk h q hq
    by_cases hh : q ∈ half
    · exact Or.inl ((hb1 k hk h).2.2 hh)
    · obtain ⟨v, hv, e⟩ := hw1' k hk h q hq hh
      exact e ▸ hα1X v hv
  have hX2 : ∀ k, (D k).1 ∈ Ioo 0 T → tn < (D k).1 →
      MapsTo (fun q => G2 (e2 k) (exchange q)) (closure half) X' := by
    intro k hk h q hq
    by_cases hh : q ∈ half
    · exact Or.inl ((hb2 k hk h).2.2 (ex_half hh))
    · obtain ⟨v, hv, e⟩ := hw2' k hk h q hq hh
      change G2 (e2 k) (exchange q) ∈ X'
      rw [← e]
      exact hα2X v hv
  -- off the seam
  have hoff1 : ∀ z ∈ X, z ∉ range α1 → Φ z ∉ range α := by
    intro z hz hr h
    rw [hrange] at h
    rcases h with ⟨_, ⟨v, hv, rfl⟩, e⟩ | ⟨_, ⟨v, hv, rfl⟩, e⟩
    · exact hr ⟨v, hS.inj (hα1X v hv) hz e⟩
    · obtain ⟨hzW, e'⟩ := (hS.agree z hz _ (hα2X v hv)).1 e.symm
      rcases hS.sub hzW with ⟨q, hq, eq⟩ | ⟨v', -, eq⟩
      · rw [← eq, hTr.bead q hq] at e'
        exact h2.pearls.off _ hen2 _ (ex_half hq) ⟨v, e'⟩
      · exact hr ⟨v', eq⟩
  have hoff2 : ∀ z' ∈ X', z' ∉ range α2 → Φ' z' ∉ range α := by
    intro z' hz' hr h
    rw [hrange] at h
    rcases h with ⟨_, ⟨v, hv, rfl⟩, e⟩ | ⟨_, ⟨v, hv, rfl⟩, e⟩
    · obtain ⟨hW, e'⟩ := (hS.agree _ (hα1X v hv) z' hz').1 e
      obtain ⟨v', w', -, -, -, -, -, et⟩ := hseamT v (hv.trans_lt hv0) hW
      exact hr ⟨w', (e'.trans et).symm⟩
    · exact hr ⟨v, hS.inj' (hα2X v hv) hz' e⟩
  have hoff : ∀ k, (D k).1 ∈ Ioo 0 T → ∀ q ∈ half, G k q ∉ range α := by
    intro k hk q hq
    rcases lt_trichotomy (D k).1 tn with h | h | h
    · rw [hGlt k h]
      exact hoff1 _ (Or.inl ((hb1 k hk h).2.2 hq)) (h1.pearls.off _ (hb1 k hk h).1 q hq)
    · obtain rfl := heq_n k hk h
      obtain ⟨z, hz, rfl⟩ := hq
      have hz' : 0 < z.im := hz
      rcases le_or_gt (Qf a b z) 0 with hQ | hQ
      · rw [hGin z hz' hQ]
        exact hoff1 _ (hKin_X ⟨z, ⟨hz'.le, hQ⟩, rfl⟩) (h1.pearls.off _ hen1 _ (hzH z hz'))
      · rw [hGout z hz' hQ.le]
        exact hoff2 _ (Or.inl (hout z hz' hQ))
          (h2.pearls.off _ hen2 _ (ex_half (hzH z hz')))
    · rw [hGgt k h]
      exact hoff2 _ (Or.inl ((hb2 k hk h).2.2 (ex_half hq)))
        (h2.pearls.off _ (hb2 k hk h).1 _ (ex_half hq))
  -- continuity on the closed half plane
  have hcontG : ∀ k, (D k).1 ∈ Ioo 0 T → ContinuousOn (G k) (closure half) := by
    intro k hk
    rcases lt_trichotomy (D k).1 tn with h | h | h
    · refine (hS.cont.comp (h1.pearls.cont _ (hb1 k hk h).1) (hX1 k hk h)).congr fun q _ => ?_
      exact hGlt k h q
    · obtain rfl := heq_n k hk h
      have c1' : ContinuousOn (G k) (closure half ∩ Kin) := by
        refine (hS.cont.comp ((h1.pearls.cont _ hen1).mono inter_subset_left)
          (hKin_X.mono_left inter_subset_right)).congr fun q hq => ?_
        rw [hGn, if_pos hq.2]; rfl
      have c2' : ContinuousOn (G k) (closure half ∩ Kout) := by
        have hF2c : ContinuousOn F2 (closure half) :=
          (h2.pearls.cont _ hen2).comp ex_cont.continuousOn fun q hq => ex_closure hq
        refine (hS.cont'.comp (hF2c.mono inter_subset_left)
          (hKout_X.mono_left inter_subset_right)).congr fun q hq => ?_
        obtain ⟨hq1, hq2⟩ := hq
        change G k q = Φ' (F2 q)
        rcases hq2 with rfl | ⟨z, ⟨hz, hQ⟩, rfl⟩
        · rw [hGn, if_neg]
          rintro ⟨z, -, e⟩
          exact ptne z e
        by_cases hin' : pt z ∈ Kin
        swap
        · rw [hGn, if_neg hin']
        rw [hGn, if_pos hin']
        obtain ⟨z', ⟨-, hQ'⟩, e⟩ := hin'
        rw [pti e] at hQ'
        have hQ0 : Qf a b z = 0 := le_antisymm hQ' hQ
        by_cases hh : pt z ∈ half
        · exact hsame _ hh (hmid z (hhalfK z hh) hQ0)
        have er := hreal z hz hh
        have hends : z.re = a ∨ z.re = b := by
          rw [er, Qf_real, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hQ0
          exact hQ0
        have hW : ∀ s : Side, F1 (pt (edge s (x s))) = α1 v0 := h1c.at_end
        have hW2 : ∀ s : Side, G2 (e2 k) (pt (edge s (-x s.opp))) = α2 w0 := h2c.at_end
        have hfin : F1 (pt z) = α1 v0 ∧ F2 (pt z) = α2 w0 := by
          rcases hends with h | h
          · rw [er, h]
            refine ⟨hW .left, ?_⟩
            change G2 (e2 k) (exchange (pt a)) = _
            rw [ex_pt (Complex.ofReal_ne_zero.2 ha0.ne),
              show -((a:ℂ))⁻¹ = ((edge .right (-x .left) : ℝ) : ℂ) by rw [eb']; push_cast; ring]
            exact hW2 .right
          · rw [er, h]
            refine ⟨hW .right, ?_⟩
            change G2 (e2 k) (exchange (pt b)) = _
            rw [ex_pt (Complex.ofReal_ne_zero.2 hb0.ne'),
              show -((b:ℂ))⁻¹ = ((edge .left (-x .right) : ℝ) : ℂ) by rw [ea']; push_cast; ring]
            exact hW2 .left
        rw [hfin.1, hfin.2]
        exact (hS.agree _ (Or.inr hα1W) _ (Or.inr ⟨_, hα1W, hTr0⟩)).2 ⟨hα1W, hTr0.symm⟩
      have := c1'.union_of_isClosed c2' (isClosed_closure.inter hKinc)
        (isClosed_closure.inter hKoutc)
      rwa [← inter_union_distrib_left, inter_eq_left.2 hKcov] at this
    · have hF2c : ContinuousOn (fun q => G2 (e2 k) (exchange q)) (closure half) :=
        (h2.pearls.cont _ (hb2 k hk h).1).comp ex_cont.continuousOn fun q hq => ex_closure hq
      refine (hS.cont'.comp hF2c (hX2 k hk h)).congr fun q _ => ?_
      exact hGgt k h q
  -- injectivity of a bead
  have hinjG : ∀ k, (D k).1 ∈ Ioo 0 T → InjOn (G k) half := by
    intro k hk q hq q' hq' e
    rcases lt_trichotomy (D k).1 tn with h | h | h
    · rw [hGlt k h, hGlt k h] at e
      have m := (hb1 k hk h).2.2
      exact h1.pearls.inj _ (hb1 k hk h).1 hq hq' (hS.inj (Or.inl (m hq)) (Or.inl (m hq')) e)
    swap
    · rw [hGgt k h, hGgt k h] at e
      have m := (hb2 k hk h).2.2
      exact ex_inj (h2.pearls.inj _ (hb2 k hk h).1 (ex_half hq) (ex_half hq')
        (hS.inj' (Or.inl (m (ex_half hq))) (Or.inl (m (ex_half hq'))) e))
    obtain rfl := heq_n k hk h
    obtain ⟨z, hz, rfl⟩ := hq
    obtain ⟨z', hz', rfl⟩ := hq'
    have hz1 : 0 < z.im := hz
    have hz2 : 0 < z'.im := hz'
    have i1 : ∀ z z' : ℂ, 0 < z.im → 0 < z'.im → Qf a b z ≤ 0 → Qf a b z' ≤ 0 →
        Φ (F1 (pt z)) = Φ (F1 (pt z')) → pt z = pt z' := by
      intro z z' hz hz' hq hq' e
      exact h1.pearls.inj _ hen1 (hzH z hz) (hzH z' hz')
        (hS.inj (hKin_X ⟨z, ⟨hz.le, hq⟩, rfl⟩) (hKin_X ⟨z', ⟨hz'.le, hq'⟩, rfl⟩) e)
    have i2 : ∀ z z' : ℂ, 0 < z.im → 0 < z'.im → 0 ≤ Qf a b z → 0 ≤ Qf a b z' →
        Φ' (F2 (pt z)) = Φ' (F2 (pt z')) → pt z = pt z' := by
      intro z z' hz hz' hq hq' e
      exact ex_inj (h2.pearls.inj _ hen2 (ex_half (hzH z hz)) (ex_half (hzH z' hz'))
        (hS.inj' (hKout_X (Or.inr ⟨z, ⟨hz.le, hq⟩, rfl⟩))
          (hKout_X (Or.inr ⟨z', ⟨hz'.le, hq'⟩, rfl⟩)) e))
    have mix : ∀ z z' : ℂ, 0 < z.im → 0 < z'.im → Qf a b z < 0 → 0 < Qf a b z' →
        Φ (F1 (pt z)) ≠ Φ' (F2 (pt z')) := by
      intro z z' hz hz' hq hq' e
      obtain ⟨hW, e'⟩ := (hS.agree _ (Or.inl (hin z hz hq)) _ (Or.inl (hout z' hz' hq'))).1 e
      have h5 : Tr (F1 (pt z')) = Tr (F1 (pt z)) := (hbead _ (hzH z' hz')).trans e'
      have h6 : F1 (pt z') ∈ overlapNbhd J c1 α1 G1 (e1 k) := Or.inl ⟨_, hzH z' hz', rfl⟩
      have h7 := h1.pearls.inj _ hen1 (hzH z' hz') (hzH z hz) (hTr.bij.injOn h6 (hS.sub hW) h5)
      rw [pti h7] at hq'
      exact absurd hq (not_lt.2 hq'.le)
    rcases lt_trichotomy (Qf a b z) 0 with h1' | h1' | h1' <;>
      rcases lt_trichotomy (Qf a b z') 0 with h2' | h2' | h2'
    · rw [hGin z hz1 h1'.le, hGin z' hz2 h2'.le] at e; exact i1 z z' hz1 hz2 h1'.le h2'.le e
    · rw [hGin z hz1 h1'.le, hGin z' hz2 h2'.le] at e; exact i1 z z' hz1 hz2 h1'.le h2'.le e
    · rw [hGin z hz1 h1'.le, hGout z' hz2 h2'.le] at e; exact absurd e (mix z z' hz1 hz2 h1' h2')
    · rw [hGin z hz1 h1'.le, hGin z' hz2 h2'.le] at e; exact i1 z z' hz1 hz2 h1'.le h2'.le e
    · rw [hGin z hz1 h1'.le, hGin z' hz2 h2'.le] at e; exact i1 z z' hz1 hz2 h1'.le h2'.le e
    · rw [hGout z hz1 h1'.ge, hGout z' hz2 h2'.le] at e; exact i2 z z' hz1 hz2 h1'.ge h2'.le e
    · rw [hGout z hz1 h1'.le, hGin z' hz2 h2'.le] at e
      exact absurd e.symm (mix z' z hz2 hz1 h2' h1')
    · rw [hGout z hz1 h1'.le, hGout z' hz2 h2'.ge] at e; exact i2 z z' hz1 hz2 h1'.le h2'.ge e
    · rw [hGout z hz1 h1'.le, hGout z' hz2 h2'.le] at e; exact i2 z z' hz1 hz2 h1'.le h2'.le e
  -- the beads are open
  have himg1 : ∀ k, (D k).1 < tn → G k '' half = Φ '' (G1 (e1 k) '' half) := by
    intro k h
    rw [image_image]
    exact image_congr fun q _ => hGlt k h q
  have himg2 : ∀ k, tn < (D k).1 → G k '' half = Φ' '' (G2 (e2 k) '' half) := by
    intro k h
    conv_rhs => rw [← ex_image_half]
    rw [image_image, image_image]
    exact image_congr fun q _ => hGgt k h q
  have hIo : IsOpen (F1 '' (pt '' innerHalf a b)) :=
    open_inner_image h1.pearls hen1 (h1.holo _) (isOpen_inner a b) fun w hw => hw.1
  have hIo' : IsOpen (G2 (e2 n) '' (pt '' innerHalf (edge .left (-x .right))
      (edge .right (-x .left)))) :=
    open_inner_image h2.pearls hen2 (h2.holo _) (isOpen_inner _ _) fun w hw => hw.1
  have hopnG : ∀ k, (D k).1 ∈ Ioo 0 T → IsOpen (G k '' half) := by
    intro k hk
    rcases lt_trichotomy (D k).1 tn with h | h | h
    · rw [himg1 k h]
      exact hS.opn _ (((hb1 k hk h).2.2.image_subset).trans subset_union_left)
        (h1.pearls.opn _ (hb1 k hk h).1)
    swap
    · rw [himg2 k h]
      exact hS.opn' _ (((hb2 k hk h).2.2.image_subset).trans subset_union_left)
        (h2.pearls.opn _ (hb2 k hk h).1)
    obtain rfl := heq_n k hk h
    have e : G k '' half = Φ '' (F1 '' (pt '' innerHalf a b)) ∪ Φ '' (F1 '' half ∩ W) ∪
        Φ' '' (G2 (e2 k) '' (pt '' innerHalf (edge .left (-x .right))
          (edge .right (-x .left)))) := by
      apply Subset.antisymm
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨z, hz, hzq⟩ := id hq
        subst hzq
        have hz1 : 0 < z.im := hz
        rcases lt_trichotomy (Qf a b z) 0 with h' | h' | h'
        · rw [hGin z hz1 h'.le]
          exact Or.inl (Or.inl ⟨_, ⟨_, ⟨z, (mem_inner hab z).2 ⟨hz1, h'⟩, rfl⟩, rfl⟩, rfl⟩)
        · rw [hGin z hz1 h'.le]
          exact Or.inl (Or.inr ⟨_, ⟨⟨_, hq, rfl⟩, hmid z hz1 h'⟩, rfl⟩)
        · rw [hGout z hz1 h'.le]
          exact Or.inr ⟨F2 (pt z), ⟨exchange (pt z), ⟨-z⁻¹, hinner' z hz1 h',
            (ex_pt (hz0 z hz1)).symm⟩, rfl⟩, rfl⟩
      · rintro p ((⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨q, hq, rfl⟩, hW⟩, rfl⟩) |
          ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩)
        · have h3 := (mem_inner hab z).1 hz
          exact ⟨pt z, hzH z h3.1, hGin z h3.1 h3.2.le⟩
        · exact ⟨q, hq, hGW q hq hW⟩
        · obtain ⟨z, hz1, hQ, eex⟩ := houter w hw
          refine ⟨pt z, hzH z hz1, ?_⟩
          rw [hGout z hz1 hQ]
          change Φ' (G2 (e2 k) (exchange (pt z))) = _
          rw [eex]
    rw [e]
    refine IsOpen.union (IsOpen.union (hS.opn _ ?_ hIo)
      (hS.opn _ (fun y hy => Or.inr hy.2) ((h1.pearls.opn _ hen1).inter hS.openW)))
      (hS.opn' _ ?_ hIo')
    · rintro _ ⟨_, hq, rfl⟩
      exact Or.inl (Or.inr ⟨_, hq, rfl⟩)
    · rintro _ ⟨_, hq, rfl⟩
      exact Or.inl (Or.inr ⟨_, hq, rfl⟩)
  -- disjointness
  have hnotW : ∀ k, (D k).1 ∈ Ioo 0 T → (D k).1 < tn → ∀ q ∈ half, G1 (e1 k) q ∉ W := by
    intro k hk h q hq hW
    rcases hS.sub hW with ⟨q', hq', e⟩ | ⟨v, -, e⟩
    · have := h1.pearls.dis _ (hb1 k hk h).1 _ hen1 ⟨_, ⟨q, hq, rfl⟩, ⟨q', hq', e⟩⟩
      exact (hb1 k hk h).2.1.ne (by rw [this])
    · exact h1.pearls.off _ (hb1 k hk h).1 q hq ⟨v, e⟩
  have hdis : ∀ k, (D k).1 ∈ Ioo 0 T → ∀ j, (D j).1 ∈ Ioo 0 T → (D k).1 < (D j).1 →
      ∀ q ∈ half, ∀ q' ∈ half, G k q ≠ G j q' := by
    intro k hk j hj hkj q hq q' hq' e
    rcases lt_trichotomy (D j).1 tn with hjn | hjn | hjn
    · have hkn := hkj.trans hjn
      rw [hGlt k hkn, hGlt j hjn] at e
      have h3 := hS.inj (Or.inl ((hb1 k hk hkn).2.2 hq)) (Or.inl ((hb1 j hj hjn).2.2 hq')) e
      have h4 := h1.pearls.dis _ (hb1 k hk hkn).1 _ (hb1 j hj hjn).1
        ⟨_, ⟨q, hq, rfl⟩, ⟨q', hq', h3.symm⟩⟩
      have h5 := (he1 k (hk1 k hk hkn)).1
      have h6 := (he1 j (hk1 j hj hjn)).1
      rw [h4] at h5
      exact hkj.ne (h5.symm.trans h6)
    · have hkn : (D k).1 < tn := hjn ▸ hkj
      obtain rfl := heq_n j hj hjn
      have m := (hb1 k hk hkn).2.2 hq
      rw [hGlt k hkn] at e
      obtain ⟨z, hz, rfl⟩ := hq'
      have hz1 : 0 < z.im := hz
      rcases le_or_gt (Qf a b z) 0 with h' | h'
      · rw [hGin z hz1 h'] at e
        have h3 := hS.inj (Or.inl m) (hKin_X ⟨z, ⟨hz1.le, h'⟩, rfl⟩) e
        have h4 := h1.pearls.dis _ (hb1 k hk hkn).1 _ hen1
          ⟨_, ⟨q, hq, rfl⟩, ⟨_, hzH z hz1, h3.symm⟩⟩
        exact (hb1 k hk hkn).2.1.ne (by rw [h4])
      · rw [hGout z hz1 h'.le] at e
        exact hnotW k hk hkn q hq ((hS.agree _ (Or.inl m) _ (Or.inl (hout z hz1 h'))).1 e).1
    · rcases lt_trichotomy (D k).1 tn with hkn | hkn | hkn
      · have m := (hb1 k hk hkn).2.2 hq
        have m' := (hb2 j hj hjn).2.2 (ex_half hq')
        rw [hGlt k hkn, hGgt j hjn] at e
        exact hnotW k hk hkn q hq ((hS.agree _ (Or.inl m) _ (Or.inl m')).1 e).1
      swap
      · rw [hGgt k hkn, hGgt j hjn] at e
        have h3 := hS.inj' (Or.inl ((hb2 k hk hkn).2.2 (ex_half hq)))
          (Or.inl ((hb2 j hj hjn).2.2 (ex_half hq'))) e
        have h4 := h2.pearls.dis _ (hb2 k hk hkn).1 _ (hb2 j hj hjn).1
          ⟨_, ⟨_, ex_half hq, rfl⟩, ⟨_, ex_half hq', h3.symm⟩⟩
        have h5 := (he2 k (hk2 k hk hkn)).1
        have h6 := (he2 j (hk2 j hj hjn)).1
        rw [h4] at h5
        exact hkj.ne (by linarith)
      obtain rfl := heq_n k hk hkn
      have m' := (hb2 j hj hjn).2.2 (ex_half hq')
      rw [hGgt j hjn] at e
      have hne : e2 k ≠ e2 j := fun h => (hb2 j hj hjn).2.1.ne (by rw [h])
      obtain ⟨z, hz, rfl⟩ := hq
      have hz1 : 0 < z.im := hz
      have fin : F2 (pt z) ≠ G2 (e2 j) (exchange q') := fun h3 =>
        hne (h2.pearls.dis _ hen2 _ (hb2 j hj hjn).1
          ⟨_, ⟨_, ex_half (hzH z hz1), rfl⟩, ⟨_, ex_half hq', h3.symm⟩⟩)
      rcases le_or_gt 0 (Qf a b z) with h' | h'
      · rw [hGout z hz1 h'] at e
        exact fin (hS.inj' (hKout_X (Or.inr ⟨z, ⟨hz1.le, h'⟩, rfl⟩)) (Or.inl m') e)
      · rw [hGin z hz1 h'.le] at e
        have h3 := ((hS.agree _ (Or.inl (hin z hz1 h')) _ (Or.inl m')).1 e).2
        exact fin ((hbead _ (hzH z hz1)).symm.trans h3.symm)
  have hpearls : Pearls α {k | (D k).1 ∈ Ioo 0 T} G := by
    refine
      { curve := hαc
        cont := hcontG
        inj := hinjG
        bdry := ?_
        off := hoff
        opn := hopnG
        dis := ?_
        cov := ?_
        small := ?_ }
    · intro k hk q hq hh
      rw [hrange]
      rcases lt_trichotomy (D k).1 tn with h | h | h
      · rw [hGlt k h]
        exact Or.inl (mem_image_of_mem _ (hw1' k hk h q hq hh))
      swap
      · rw [hGgt k h]
        exact Or.inr (mem_image_of_mem _ (hw2' k hk h q hq hh))
      obtain rfl := heq_n k hk h
      rw [hGn]
      split_ifs with hin'
      · exact Or.inl (mem_image_of_mem _ (hKin_wall q hin' hh))
      · exact Or.inr (mem_image_of_mem _ (hKout_wall q ((hKcov hq).resolve_left hin') hh))
    · rintro k hk j hj ⟨p, ⟨q, hq, rfl⟩, ⟨q', hq', e⟩⟩
      rcases lt_trichotomy (D k).1 (D j).1 with h | h | h
      · exact absurd e.symm (hdis k hk j hj h q hq q' hq')
      · exact htimes hk hj h
      · exact absurd e (hdis j hj k hk h q' hq' q hq)
    · intro p hp
      have hXcase : ∀ y ∈ X, Φ y = p → ∃ k ∈ {k | (D k).1 ∈ Ioo 0 T}, p ∈ G k '' half := by
        rintro y (hy | hy) rfl
        · rcases hy with (hy | ⟨v, hv, rfl⟩) | ⟨q, ⟨z, hz, rfl⟩, rfl⟩
          · obtain ⟨m, hm, q, hq, rfl⟩ := mem_iUnion₂.1 hy
            have hmn : (D1 m).1 < tn := htn1 ▸ hm.2
            obtain ⟨j, hj, hjn, e⟩ := he1i m hmn
            have em : e1 j = m := hd1.times ((he1 j (hk1 j hj hjn)).1.trans e.symm)
            refine ⟨j, hj, q, hq, ?_⟩
            rw [hGlt j hjn, em]
          · exact absurd (by rw [hrange]; exact Or.inl ⟨_, ⟨v, le_of_lt (α := unitInterval) hv, rfl⟩, rfl⟩) hp
          · have h3 := (mem_inner hab z).1 hz
            exact ⟨n, hnT, pt z, hzH z h3.1, hGin z h3.1 h3.2.le⟩
        · rcases hS.sub hy with ⟨q, hq, rfl⟩ | ⟨v, ⟨hv, -⟩, rfl⟩
          · exact ⟨n, hnT, q, hq, hGW q hq hy⟩
          refine absurd ?_ hp
          obtain ⟨v', w', hv', hw', e, hJv, ew, et⟩ := hseamT v hv hy
          rw [hrange]
          rcases le_or_gt (c1 v') u0 with h | h
          · exact Or.inl ⟨_, ⟨v', (h1c.clock_le hv').1 h, rfl⟩, by rw [e]⟩
          refine Or.inr ⟨α2 w', ⟨w', ((h2c.clock_le hw').1 (by linarith)), rfl⟩, ?_⟩
          rw [← et]
          exact ((hS.agree _ (Or.inr hy) _ (Or.inr ⟨_, hy, rfl⟩)).2 ⟨hy, rfl⟩).symm
      rcases hS.cover.ge (mem_univ p) with ⟨y, hy, e⟩ | ⟨y', hy', e⟩
      · exact hXcase y hy e
      rcases hy' with hy' | ⟨y, hyW, rfl⟩
      swap
      · exact hXcase y (Or.inr hyW)
          (((hS.agree _ (Or.inr hyW) _ (Or.inr ⟨_, hyW, rfl⟩)).2 ⟨hyW, rfl⟩).trans e)
      subst e
      rcases hy' with (hy' | ⟨v, hv, rfl⟩) | ⟨q, ⟨z, hz, rfl⟩, rfl⟩
      · obtain ⟨m, hm, q, hq, rfl⟩ := mem_iUnion₂.1 hy'
        have hmn : (D2 m).1 < T - tn := htn2 ▸ hm.2
        obtain ⟨j, hj, hjn, e⟩ := he2i m hmn
        have em : e2 j = m := hd2.times ((he2 j (hk2 j hj hjn)).1.trans e.symm)
        refine ⟨j, hj, exchange q, ex_half hq, ?_⟩
        rw [hGgt j hjn, ex_ex, em]
      · exact absurd (by rw [hrange]; exact Or.inr ⟨_, ⟨v, le_of_lt (α := unitInterval) hv, rfl⟩, rfl⟩) hp
      · obtain ⟨z', hz1, hQ, eex⟩ := houter z hz
        refine ⟨n, hnT, pt z', hzH z' hz1, ?_⟩
        rw [hGout z' hz1 hQ]
        change Φ' (G2 (e2 n) (exchange (pt z'))) = _
        rw [eex]
    · intro ε hε
      have hU1 := (h1c.compact_first).uniformContinuousOn_of_continuous
        (hS.cont.mono (show α1 '' {v | v ≤ v0} ⊆ X from by
          rintro _ ⟨v, hv, rfl⟩; exact hα1X v hv))
      have hU2 := (h2c.compact_first).uniformContinuousOn_of_continuous
        (hS.cont'.mono (show α2 '' {v | v ≤ w0} ⊆ X' from by
          rintro _ ⟨v, hv, rfl⟩; exact hα2X v hv))
      obtain ⟨δ1, hδ1, h1u⟩ := Metric.uniformContinuousOn_iff.1 hU1 ε hε
      obtain ⟨δ2, hδ2, h2u⟩ := Metric.uniformContinuousOn_iff.1 hU2 ε hε
      set S1 := {k | (D k).1 ∈ Ioo 0 T ∧ (D k).1 < tn ∧ ∃ q ∈ closure half \ half,
        ∃ q' ∈ closure half \ half, δ1 ≤ dist (G1 (e1 k) q) (G1 (e1 k) q')} with hS1
      set S2 := {k | (D k).1 ∈ Ioo 0 T ∧ tn < (D k).1 ∧ ∃ q ∈ closure half \ half,
        ∃ q' ∈ closure half \ half, δ2 ≤ dist (G2 (e2 k) q) (G2 (e2 k) q')} with hS2
      have f1 : S1.Finite := by
        refine Set.Finite.of_finite_image (f := e1) ((h1.pearls.small δ1 hδ1).subset ?_) ?_
        · rintro _ ⟨k, hk, rfl⟩
          exact ⟨(hb1 k hk.1 hk.2.1).1, hk.2.2⟩
        · intro k hk j hj e
          have h5 := (he1 k (hk1 k hk.1 hk.2.1)).1
          have h6 := (he1 j (hk1 j hj.1 hj.2.1)).1
          rw [e] at h5
          exact htimes hk.1 hj.1 (h5.symm.trans h6)
      have f2 : S2.Finite := by
        refine Set.Finite.of_finite_image (f := e2) ((h2.pearls.small δ2 hδ2).subset ?_) ?_
        · rintro _ ⟨k, hk, rfl⟩
          exact ⟨(hb2 k hk.1 hk.2.1).1, hk.2.2⟩
        · intro k hk j hj e
          have h5 := (he2 k (hk2 k hk.1 hk.2.1)).1
          have h6 := (he2 j (hk2 j hj.1 hj.2.1)).1
          rw [e] at h5
          exact htimes hk.1 hj.1 (show (D k).1 = (D j).1 by linarith)
      refine ((f1.union f2).union (finite_singleton n)).subset ?_
      rintro k ⟨hk, q, hq, q', hq', hd⟩
      rcases lt_trichotomy (D k).1 tn with h | h | h
      · refine Or.inl (Or.inl ⟨hk, h, q, hq, q', hq', ?_⟩)
        by_contra hc
        rw [hGlt k h, hGlt k h] at hd
        exact absurd hd (not_le.2 (h1u _ (hw1' k hk h q hq.1 hq.2) _
          (hw1' k hk h q' hq'.1 hq'.2) (not_le.1 hc)))
      · exact Or.inr (heq_n k hk h)
      · refine Or.inl (Or.inr ⟨hk, h, exchange q, ⟨ex_closure hq.1, ex_notMem hq.2⟩,
          exchange q', ⟨ex_closure hq'.1, ex_notMem hq'.2⟩, ?_⟩)
        by_contra hc
        rw [hGgt k h, hGgt k h] at hd
        exact absurd hd (not_le.2 (h2u _ (hw2' k hk h q hq.1 hq.2) _
          (hw2' k hk h q' hq'.1 hq'.2) (not_le.1 hc)))
  -- the maps are holomorphic
  have hholo : ∀ k ∈ {k | (D k).1 ∈ Ioo 0 T}, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g QuantumZipper.H ∧ ∀ w ∈ QuantumZipper.H, G k (pt w) = pt (g w) := by
    intro k hk
    have hnp : ∀ w ∈ QuantumZipper.H, G k (pt w) ≠ pole := by
      intro w hw h
      refine hoff k hk _ (hzH w hw) ?_
      rw [h]; exact ⟨1, hα1⟩
    refine ⟨fun w => value (G k (pt w)), fun w hw => ?_, fun w hw => (ptv (hnp w hw)).symm⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    have hw1 : 0 < w.im := hw
    have hw0' := hz0 w hw1
    have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    have hHn : ∀ᶠ z in 𝓝 w, 0 < z.im := hHo.mem_nhds hw
    have hwx : -w⁻¹ ∈ QuantumZipper.H := by
      show 0 < (-w⁻¹).im
      rw [ex_im hw0']
      exact div_pos hw1 (Complex.normSq_pos.2 hw0')
    have side1 : ∀ (m : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g QuantumZipper.H →
        (∀ z ∈ QuantumZipper.H, G1 m (pt z) = pt (g z)) → G1 m (pt w) ∈ X →
        (∀ᶠ z in 𝓝 w, G k (pt z) = Φ (G1 m (pt z))) →
        DifferentiableAt ℂ (fun z => value (G k (pt z))) w := by
      intro m g hg eg hXw hev
      have hgw := eg w hw
      rw [hgw] at hXw
      have h3 := hS.holo (g w) hXw (hΦnp _ hXw)
      refine (h3.comp w (hg.differentiableAt (hHo.mem_nhds hw))).congr_of_eventuallyEq ?_
      filter_upwards [hHn, hev] with z hz hz'
      rw [hz', eg z hz]; rfl
    have side2 : ∀ (m : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g QuantumZipper.H →
        (∀ z ∈ QuantumZipper.H, G2 m (pt z) = pt (g z)) → G2 m (exchange (pt w)) ∈ X' →
        (∀ᶠ z in 𝓝 w, G k (pt z) = Φ' (G2 m (exchange (pt z)))) →
        DifferentiableAt ℂ (fun z => value (G k (pt z))) w := by
      intro m g hg eg hXw hev
      have hgw := eg _ hwx
      have hGw := hev.self_of_nhds
      rw [ex_pt hw0', hgw] at hXw hGw
      have h3 := hS.holo' (g (-w⁻¹)) hXw (hGw ▸ hnp w hw)
      have hinv : DifferentiableAt ℂ (fun z : ℂ => -z⁻¹) w := (differentiableAt_inv hw0').neg
      refine (h3.comp w ((hg.differentiableAt (hHo.mem_nhds hwx)).comp w
        hinv)).congr_of_eventuallyEq ?_
      filter_upwards [hHn, hev] with z hz hz'
      have hzx : -z⁻¹ ∈ QuantumZipper.H := by
        show 0 < (-z⁻¹).im
        rw [ex_im (hz0 z hz)]
        exact div_pos hz (Complex.normSq_pos.2 (hz0 z hz))
      rw [hz', ex_pt (hz0 z hz), eg _ hzx]; rfl
    rcases lt_trichotomy (D k).1 tn with h | h | h
    · obtain ⟨g, hg, eg⟩ := h1.holo (e1 k)
      exact side1 _ g hg eg (Or.inl ((hb1 k hk h).2.2 (hzH w hw1)))
        (Eventually.of_forall fun z => hGlt k h _)
    swap
    · obtain ⟨g, hg, eg⟩ := h2.holo (e2 k)
      exact side2 _ g hg eg (Or.inl ((hb2 k hk h).2.2 (ex_half (hzH w hw1))))
        (Eventually.of_forall fun z => hGgt k h _)
    obtain rfl := heq_n k hk h
    obtain ⟨g, hg, eg⟩ := h1.holo (e1 k)
    obtain ⟨g', hg', eg'⟩ := h2.holo (e2 k)
    have hQc : Continuous (Qf a b) := Qf_cont a b
    rcases lt_trichotomy (Qf a b w) 0 with hQ | hQ | hQ
    · refine side1 _ g hg eg (Or.inl (hin w hw1 hQ)) ?_
      filter_upwards [hHn, (isOpen_lt hQc continuous_const).mem_nhds hQ] with z hz hz'
      exact hGin z hz (le_of_lt hz')
    · have hW := hmid w hw1 hQ
      refine side1 _ g hg eg (Or.inr hW) ?_
      have hc : ContinuousAt (fun z => F1 (pt z)) w := by
        have h4 : ContinuousAt (fun z => pt (g z)) w :=
          pt_continuous.continuousAt.comp (hg.differentiableAt (hHo.mem_nhds hw)).continuousAt
        refine h4.congr ?_
        filter_upwards [hHn] with z hz
        exact (eg z hz).symm
      filter_upwards [hHn, hc.preimage_mem_nhds (hS.openW.mem_nhds hW)] with z hz hz'
      exact hGW _ (hzH z hz) hz'
    · refine side2 _ g' hg' eg' (Or.inl (hout w hw1 hQ)) ?_
      filter_upwards [hHn, (isOpen_lt continuous_const hQc).mem_nhds hQ] with z hz hz'
      exact hGout z hz (le_of_lt hz')
  -- the identifications of the seam
  have hAq : ∀ y ∈ Icc 0 ℓ, ∀ z ∈ Icc 0 ℓ, (A y = A z ↔ Relation.EqvGen R y z) := by
    have lo : ∀ y ∈ Icc 0 ℓ, ∀ z ∈ Icc 0 ℓ, y ≤ u0 → z ≤ u0 →
        (A y = A z ↔ Relation.EqvGen R y z) := by
      intro y hy z hz hy' hz'
      rw [hAlow y hy', hAlow z hz', hS.inj.eq_iff (hβ1X y) (hβ1X z), q1 y z hy']
      have := h1.quot (w1 y) (w1 z) ((hw1le y).trans_lt hv0) ((hw1le z).trans_lt hv0)
      rwa [hw1y y ⟨hy.1, hy'⟩, hw1y z ⟨hz.1, hz'⟩] at this
    have hi : ∀ y ∈ Icc 0 ℓ, ∀ z ∈ Icc 0 ℓ, u0 < y → u0 < z →
        (A y = A z ↔ Relation.EqvGen R y z) := by
      intro y hy z hz hy' hz'
      have hy2 : ℓ - y ∈ Icc 0 (ℓ - u0) := ⟨by linarith [hy.2], by linarith⟩
      have hz2 : ℓ - z ∈ Icc 0 (ℓ - u0) := ⟨by linarith [hz.2], by linarith⟩
      rw [hAhigh y hy'.le, hAhigh z hz'.le, hS.inj'.eq_iff (hβ2X _) (hβ2X _), q2 y z hy' hz']
      have := h2.quot (w2 (ℓ - y)) (w2 (ℓ - z)) ((hw2le _).trans_lt hw0) ((hw2le _).trans_lt hw0)
      rwa [hw2y _ hy2, hw2y _ hz2] at this
    have mix : ∀ y ∈ Icc 0 ℓ, ∀ z ∈ Icc 0 ℓ, y ≤ u0 → u0 < z →
        ¬ A y = A z ∧ ¬ Relation.EqvGen R y z := by
      intro y hy z hz hy' hz'
      refine ⟨fun e => ?_, fun h => absurd ((qmix y z h).1 hy') (not_le.2 hz')⟩
      have hz2 : ℓ - z ∈ Icc 0 (ℓ - u0) := ⟨by linarith [hz.2], by linarith⟩
      rw [hAlow y hy', hAhigh z hz'.le] at e
      obtain ⟨hW, e'⟩ := (hS.agree _ (hβ1X y) _ (hβ2X _)).1 e
      obtain ⟨v', w', hv', hw', ev, hJv, ew, et⟩ := hseamT (w1 y) ((hw1le y).trans_lt hv0) hW
      have s1 := (h1c.side_of_eq hv' ((hw1le y).trans_lt hv0) ev).2
      rw [hw1y y ⟨hy.1, hy'⟩] at s1
      have s2 := (h2c.side_of_eq ((hw2le (ℓ - z)).trans_lt hw0) hw' (e'.trans et)).1
      rw [hw2y _ hz2, ew] at s2
      have h3 := s1.2 hy'
      have h4 := s2.1 (by linarith)
      linarith
    intro y hy z hz
    rcases le_or_gt y u0 with h | h <;> rcases le_or_gt z u0 with h' | h'
    · exact lo y hy z hz h h'
    · exact iff_of_false (mix y hy z hz h h').1 (mix y hy z hz h h').2
    · have m := mix z hz y hy h' h
      exact iff_of_false (fun e => m.1 e.symm) fun e => m.2 (e.symm _ _)
    · exact hi y hy z hz h h'
  have hquot : ∀ s t : unitInterval, (α s = α t ↔ Relation.EqvGen R (ℓ * s) (ℓ * t)) :=
    fun s t => hAq _ (hℓt s) _ (hℓt t)
  -- the shores of the beads
  have hbdry : ∀ k ∈ {k | (D k).1 ∈ Ioo 0 T}, ∀ s x, ∃ v : unitInterval,
      G k (pt (edge s x)) = α v ∧ ℓ * v = (massOn γ D (Ioo 0 T) k s x).toReal := by
    intro k hk s x'
    have hm := massD hside hmarks hk s x'
    set y := (massOn γ D (Ioo 0 T) k s x').toReal with hy
    have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
    have hyupt : y ≤ uptR γ D s (D k).1 := by
      rw [uptD htimes hside hmarks hk, hm.1]
      refine add_le_add le_rfl ?_
      have := (cum_lt (full_shore (hmarks k hk) s) x').le
      rwa [shore_univ] at this
    have hyl : y ≤ ℓ := hyupt.trans (uptD_le_l hℓ hside hk.2 s)
    have hle : massOn γ D (Ioo 0 T) k s x' ≤ ENNReal.ofReal ℓ := by
      rw [← ENNReal.ofReal_toReal hm.2]; exact ENNReal.ofReal_le_ofReal hyl
    have hsub : (ENNReal.ofReal ℓ - massOn γ D (Ioo 0 T) k s x').toReal = ℓ - y := by
      rw [ENNReal.toReal_sub_of_le hle ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hℓ.le]
    obtain ⟨v, hv, hαv⟩ := hαA y ⟨hy0, hyl⟩
    refine ⟨v, ?_, hv⟩
    rw [hαv]
    have first : y ≤ u0 → ∀ (q : Sph), (∃ v1 : unitInterval, v1 < 1 ∧ q = α1 v1 ∧ c1 v1 = y) →
        Φ q = A y := by
      rintro h q ⟨v1, hv1, rfl, ec⟩
      have hv1' : v1 ≤ v0 := (h1c.clock_le hv1).1 (by rw [ec]; exact h)
      rw [← (hA1 v1 hv1').2, ec]
    have second : u0 ≤ y → ∀ (q : Sph), (∃ v2 : unitInterval, v2 < 1 ∧ q = α2 v2 ∧
        c2 v2 = ℓ - y) → Φ' q = A y := by
      rintro h q ⟨v2, hv2, rfl, ec⟩
      have hv2' : v2 ≤ w0 := (h2c.clock_le hv2).1 (by rw [ec]; linarith)
      rw [← (hA2 v2 hv2').2, ec, sub_sub_cancel]
    rcases lt_trichotomy (D k).1 tn with h | h | h
    · have hlt : y < u0 :=
        (hyupt.trans (uptD_le_befD hside h hnT.2.le s)).trans_lt (hu0 s).1
      obtain ⟨v1, hv1, e, ec⟩ := h1.bdry (e1 k) s x'
      rw [(he1 k (hk1 k hk h)).2] at ec
      rw [hGlt k h]
      exact first hlt.le _ ⟨v1, hv1, e, ec⟩
    swap
    · have hlt : u0 < y := by
        refine ((hu0 s).2.trans_le (uptD_le_befD hside h hk.2.le s)).trans_le ?_
        rw [hm.1]
        exact le_add_of_nonneg_right measureReal_nonneg
      obtain ⟨v2, hv2, e, ec⟩ := h2.bdry (e2 k) s.opp (-x')
      rw [(he2 k (hk2 k hk h)).2, hsub] at ec
      rw [hGgt k h, ex_edge]
      exact second hlt.le _ ⟨v2, hv2, e, ec⟩
    obtain rfl := heq_n k hk h
    have hxu : u0 = befR γ D s (D k).1 + cum (shore γ D s k) (x s) := by
      rw [← (massD hside hmarks hk s (x s)).1, hx, ENNReal.toReal_ofReal hupos.le]
    rcases le_or_gt x' (x s) with hxx | hxx
    · have hin' : edge s x' ∈ Icc a b := by
        have he : Real.exp x' ≤ Real.exp (x s) := Real.exp_le_exp.2 hxx
        have p1 := Real.exp_pos x'
        have p2 := Real.exp_pos (x .left)
        have p3 := Real.exp_pos (x .right)
        rw [ha, hb]
        cases s <;> simp only [edge, sgn, if_true, reduceCtorEq, if_false, mem_Icc] <;>
          constructor <;> linarith
      have hK : pt (edge s x' : ℂ) ∈ Kin := by
        refine ⟨_, ⟨by simp, ?_⟩, rfl⟩
        rw [Qf_real]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hin'.1) (sub_nonpos.2 hin'.2)
      have hle' : y ≤ u0 := by
        rw [hm.1, hxu]
        exact add_le_add le_rfl (cum_mono (full_shore (hmarks k hk) s) hxx)
      obtain ⟨v1, hv1, e, ec⟩ := h1.bdry (e1 k) s x'
      rw [(he1 k hn1).2] at ec
      rw [hGn, if_pos hK]
      exact first hle' _ ⟨v1, hv1, e, ec⟩
    · have hQpos : 0 < (edge s x' - a) * (edge s x' - b) := by
        have he : Real.exp (x s) < Real.exp x' := Real.exp_lt_exp.2 hxx
        cases s
        · have h3 : edge .left x' < a := by
            rw [ha]; simp only [edge, sgn, if_true]; linarith
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · have h3 : b < edge .right x' := by
            rw [hb]; simp only [edge, sgn, reduceCtorEq, if_false]; exact he
          exact mul_pos (by linarith) (by linarith)
      have hK : pt (edge s x' : ℂ) ∉ Kin := by
        rintro ⟨z', ⟨-, hq⟩, e⟩
        rw [pti e, Qf_real] at hq
        exact absurd hq (not_le.2 hQpos)
      have hle' : u0 ≤ y := by
        rw [hm.1, hxu]
        exact add_le_add le_rfl (cum_mono (full_shore (hmarks k hk) s) hxx.le)
      obtain ⟨v2, hv2, e, ec⟩ := h2.bdry (e2 k) s.opp (-x')
      rw [(he2 k hn2).2, hsub] at ec
      rw [hGn, if_neg hK]
      change Φ' (G2 (e2 k) (exchange (pt (edge s x')))) = A y
      rw [ex_edge]
      exact second hle' _ ⟨v2, hv2, e, ec⟩
  -- the two sides are open and miss infinity
  have hXnp : ∀ p ∈ X, p ≠ pole := by
    have m1 : ∀ m, 0 < (D1 m).1 → ∀ q ∈ half, G1 m q ≠ pole := fun m hm q hq e =>
      h1.pearls.off m hm q hq ⟨1, ((h1.finish 1).2 rfl).trans e.symm⟩
    have m2 : ∀ v : unitInterval, v < 1 → α1 v ≠ pole := fun v hv e =>
      hv.ne ((h1.finish v).1 e)
    rintro p (((hp | ⟨v, hv, rfl⟩) | ⟨_, ⟨z, hz, rfl⟩, rfl⟩) | hp)
    · obtain ⟨m, hm, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      exact m1 m hm.1 q hq
    · exact m2 v (hv.trans hv0)
    · exact m1 (e1 n) hen1 _ (hzH z ((mem_inner hab z).1 hz).1)
    · rcases hS.sub hp with ⟨q, hq, rfl⟩ | ⟨v, ⟨hv, -⟩, rfl⟩
      exacts [m1 (e1 n) hen1 q hq, m2 v hv]
  have hTrnp : ∀ y ∈ W, Tr y ≠ pole := by
    intro y hy
    have hy0 := ptv (hXnp y (Or.inr hy))
    have := (hTr.holo (value y) (by rw [hy0]; exact hS.sub hy)).1
    rwa [hy0] at this
  have hX'np : ∀ p ∈ X', p ≠ pole := by
    have m1 : ∀ m, 0 < (D2 m).1 → ∀ q ∈ half, G2 m q ≠ pole := fun m hm q hq e =>
      h2.pearls.off m hm q hq ⟨1, ((h2.finish 1).2 rfl).trans e.symm⟩
    have m2 : ∀ v : unitInterval, v < 1 → α2 v ≠ pole := fun v hv e =>
      hv.ne ((h2.finish v).1 e)
    rintro p (((hp | ⟨v, hv, rfl⟩) | ⟨_, ⟨z, hz, rfl⟩, rfl⟩) | ⟨y, hy, rfl⟩)
    · obtain ⟨m, hm, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      exact m1 m hm.1 q hq
    · exact m2 v (hv.trans hw0)
    · exact m1 (e2 n) hen2 _ (hzH z ((mem_inner hab' z).1 hz).1)
    · exact hTrnp y hy
  have hTrW : IsOpen (Tr '' W) := by
    set U := pt ⁻¹' overlapNbhd J c1 α1 G1 (e1 n) with hU
    have hUo : IsOpen U := hTr.open1.preimage pt_continuous
    set f : ℂ → ℂ := fun z => value (Tr (pt z)) with hf
    have hfd : DifferentiableOn ℂ f U := fun z hz => (hTr.holo z hz).2.differentiableWithinAt
    have hfi : InjOn f U := fun z hz z' hz' e =>
      pti (hTr.bij.injOn hz hz' ((ptv (hTr.holo z hz).1).symm.trans
        ((congrArg pt e).trans (ptv (hTr.holo z' hz').1))))
    have e : Tr '' W = pt '' (f '' (pt ⁻¹' W)) := by
      apply Subset.antisymm
      · rintro _ ⟨y, hy, rfl⟩
        have hy0 := ptv (hXnp y (Or.inr hy))
        refine ⟨f (value y), ⟨value y, show pt (value y) ∈ W by rw [hy0]; exact hy, rfl⟩, ?_⟩
        change pt (value (Tr (pt (value y)))) = Tr y
        rw [hy0]
        exact ptv (hTrnp y hy)
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨pt z, hz, (ptv (hTrnp _ hz)).symm⟩
    rw [e]
    exact ptemb.isOpenMap _ (N79_1Ring.isOpen_image_of_injOn hUo hfd hfi
      (hS.openW.preimage pt_continuous) fun z hz => hS.sub hz)
  have hXo : IsOpen X := h1c.isOpen_side.union hS.openW
  have hX'o : IsOpen X' := h2c.isOpen_side.union hTrW
  -- the two charts at `0`
  set U1 : Set ℂ := pt ⁻¹' X with hU1d
  set U2 : Set ℂ := pt ⁻¹' X' with hU2d
  set f1 : ℂ → ℂ := fun z => value (Φ (pt z)) with hf1
  set f2 : ℂ → ℂ := fun z => (value (Φ' (pt z)))⁻¹ with hf2
  have hU1 : IsOpen U1 := hXo.preimage pt_continuous
  have hU2 : IsOpen U2 := hX'o.preimage pt_continuous
  have h0U1 : (0:ℂ) ∈ U1 := Or.inl h0B
  have h0U2 : (0:ℂ) ∈ U2 := Or.inl h0B'
  have hf1d : DifferentiableOn ℂ f1 U1 := fun z hz =>
    (hS.holo z hz (hΦnp _ hz)).differentiableWithinAt
  have hf1i : InjOn f1 U1 := fun z hz z' hz' e =>
    pti (hS.inj hz hz' ((ptv (hΦnp _ hz)).symm.trans
      ((congrArg pt e).trans (ptv (hΦnp _ hz')))))
  have hf10 : f1 0 = 0 := by
    change value (Φ (pt 0)) = 0
    rw [hS.zero]; rfl
  have hΦ'pole : ∀ z ∈ U2, z ≠ 0 → Φ' (pt z) ≠ pole := fun z hz hz0' h =>
    hz0' (pti (hS.inj' hz (Or.inl h0B') (h.trans hS.zero'.symm)))
  have hf20 : f2 0 = 0 := by
    change (value (Φ' (pt 0)))⁻¹ = 0
    rw [hS.zero']
    exact inv_zero
  have hf2i : InjOn f2 U2 := fun z hz z' hz' e =>
    pti (hS.inj' hz hz' (value_inv_inj (hΦ'n0 _ hz) (hΦ'n0 _ hz') e))
  have hf2c : ContinuousOn f2 U2 := by
    have h3 : ContinuousOn (fun z => exchange (Φ' (pt z))) U2 :=
      ex_cont.comp_continuousOn (hS.cont'.comp pt_continuous.continuousOn fun z hz => hz)
    have h4 : ContinuousOn (fun z => value (exchange (Φ' (pt z)))) U2 := by
      refine (value_contOn {p | p ≠ pole} fun _ h => h).comp h3 fun z hz h => ?_
      refine hΦ'n0 _ hz ?_
      rw [← ex_ex (Φ' (pt z)), show exchange (Φ' (pt z)) = pole from h, ex_pole]
    exact h4.neg.congr fun z hz => value_inv_eq (hΦ'n0 _ hz)
  have hf2d : DifferentiableOn ℂ f2 U2 := by
    have off : ∀ z ∈ U2, z ≠ 0 → DifferentiableAt ℂ f2 z := by
      intro z hz hz0'
      refine (hS.holo' z hz (hΦ'pole z hz hz0')).inv fun h => hΦ'n0 _ hz ?_
      rw [← ptv (hΦ'pole z hz hz0'), h]
    intro z hz
    rcases eq_or_ne z 0 with h | h
    swap
    · exact (off z hz h).differentiableWithinAt
    rw [h]
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (hf2c.continuousAt (hU2.mem_nhds h0U2))).differentiableAt.differentiableWithinAt
    filter_upwards [nhdsWithin_le_nhds (hU2.mem_nhds h0U2), self_mem_nhdsWithin] with w hw hw0'
    exact off w hw hw0'
  -- the logarithms along the seam
  obtain ⟨k1, hk1c, hk1e⟩ := dslope_fac hU1 h0U1 hf1d hf1i hf10 X fun p hp =>
    ⟨hXnp p hp, show pt (value p) ∈ X by rw [ptv (hXnp p hp)]; exact hp⟩
  obtain ⟨k2, hk2c, hk2e⟩ := dslope_fac hU2 h0U2 hf2d hf2i hf20 X' fun p hp =>
    ⟨hX'np p hp, show pt (value p) ∈ X' by rw [ptv (hX'np p hp)]; exact hp⟩
  have hk1β : Continuous fun y => k1 (β1 y) := hk1c.comp_continuous hβ1c hβ1X
  have hk2β : Continuous fun y => k2 (β2 y) := hk2c.comp_continuous hβ2c hβ2X
  obtain ⟨Λ1, hΛ1⟩ := exists_log ⟨_, hk1β⟩ fun y => (hk1e _ (hβ1X y)).1
  obtain ⟨Λ2, hΛ2⟩ := exists_log ⟨_, hk2β⟩ fun y => (hk2e _ (hβ2X y)).1
  have hΛ1' : ∀ y, Complex.exp (Λ1 y) = k1 (β1 y) := hΛ1
  have hΛ2' : ∀ y, Complex.exp (Λ2 y) = k2 (β2 y) := hΛ2
  have log1 : ∀ a' b', Relation.EqvGen R1 a' b' → (a' ≤ u0 ↔ b' ≤ u0) ∧
      (a' ≤ u0 → Λ1 a' = Λ1 b') := by
    have hg : ∀ a' b', R1 a' b' → a' ≤ u0 → Λ1 a' = Λ1 b' := by
      refine h1c.log_glue β1 k1 Λ1 (fun v hv => ?_) Λ1.continuous hΛ1' hβ1c
        (fun y hy z hz h => ?_) X hk1c (fun p hp => (hk1e p hp).1) fun j hj q hq => ?_
      · change α1 (w1 (c1 v)) = α1 v
        rw [hw1v v hv]
      · change α1 (w1 y) = α1 (w1 z)
        rw [h1.quot _ _ ((hw1le y).trans_lt hv0) ((hw1le z).trans_lt hv0), hw1y y hy, hw1y z hz]
        exact h
      · by_cases hq' : q ∈ half
        · exact Or.inl (Or.inl (Or.inl (mem_biUnion
            (show j ∈ {k | 0 < (D1 k).1 ∧ (D1 k).1 < (D1 (e1 n)).1} from ⟨hd1.pos j, hj⟩)
            (mem_image_of_mem _ hq'))))
        · obtain ⟨v, hv, e⟩ := h1c.early_wall hj hq hq'
          rw [← e]; exact hα1X v hv
    intro a' b' h
    induction h with
    | rel a b h => exact ⟨hR1side a b h, hg a b h⟩
    | refl a => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.2 hb)).symm⟩
    | trans a b c _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun ha => (ih1.2 ha).trans (ih2.2 (ih1.1.1 ha))⟩
  have log2 : ∀ a' b', Relation.EqvGen R2 a' b' → (a' ≤ ℓ - u0 ↔ b' ≤ ℓ - u0) ∧
      (a' ≤ ℓ - u0 → Λ2 a' = Λ2 b') := by
    have hg : ∀ a' b', R2 a' b' → a' ≤ ℓ - u0 → Λ2 a' = Λ2 b' := by
      refine h2c.log_glue β2 k2 Λ2 (fun v hv => ?_) Λ2.continuous hΛ2' hβ2c
        (fun y hy z hz h => ?_) X' hk2c (fun p hp => (hk2e p hp).1) fun j hj q hq => ?_
      · change α2 (w2 (c2 v)) = α2 v
        rw [hw2v v hv]
      · change α2 (w2 y) = α2 (w2 z)
        rw [h2.quot _ _ ((hw2le y).trans_lt hw0) ((hw2le z).trans_lt hw0), hw2y y hy, hw2y z hz]
        exact h
      · by_cases hq' : q ∈ half
        · exact Or.inl (Or.inl (Or.inl (mem_biUnion
            (show j ∈ {k | 0 < (D2 k).1 ∧ (D2 k).1 < (D2 (e2 n)).1} from ⟨hd2.pos j, hj⟩)
            (mem_image_of_mem _ hq'))))
        · obtain ⟨v, hv, e⟩ := h2c.early_wall hj hq hq'
          rw [← e]; exact hα2X v hv
    intro a' b' h
    induction h with
    | rel a b h => exact ⟨(hR2side a b h).1, hg a b h⟩
    | refl a => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.2 hb)).symm⟩
    | trans a b c _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun ha => (ih1.2 ha).trans (ih2.2 (ih1.1.1 ha))⟩
  obtain ⟨p1, hp1c, hp1i, hp1e, hp1pin⟩ := h1.lift
  obtain ⟨p2, hp2c, hp2i, hp2e, hp2pin⟩ := h2.lift
  set r1 : ℝ → ℂ := fun y => p1 (w1 y) with hr1
  set r2 : ℝ → ℂ := fun y => p2 (w2 y) with hr2
  have hw1I : ∀ y ∈ Ioc 0 u0, (w1 y : ℝ) ∈ Ioo (0:ℝ) 1 := by
    intro y hy
    refine ⟨?_, (hw1le y).trans_lt hv0⟩
    rcases lt_or_eq_of_le (w1 y).2.1 with h | h
    · exact h
    have := hw1y y ⟨hy.1.le, hy.2⟩
    rw [← h, h1.clock_zero] at this
    exact absurd this.symm hy.1.ne'
  have hw2I : ∀ y ∈ Ioc 0 (ℓ - u0), (w2 y : ℝ) ∈ Ioo (0:ℝ) 1 := by
    intro y hy
    refine ⟨?_, (hw2le y).trans_lt hw0⟩
    rcases lt_or_eq_of_le (w2 y).2.1 with h | h
    · exact h
    have := hw2y y ⟨hy.1.le, hy.2⟩
    rw [← h, h2.clock_zero] at this
    exact absurd this.symm hy.1.ne'
  have hA1e : ∀ y ∈ Ioc 0 u0, A y = pt (Complex.exp (r1 y + Λ1 y)) := by
    intro y hy
    have ev : β1 y = pt (Complex.exp (r1 y)) := hp1e (w1 y) (hw1I y hy)
    have := (hk1e _ (hβ1X y)).2
    change value (Φ (pt (value (β1 y)))) = _ at this
    rw [ptv (hXnp _ (hβ1X y))] at this
    rw [hAlow y hy.2, ← ptv (hΦnp _ (hβ1X y)), this, Complex.exp_add, hΛ1']
    refine congrArg pt (congrArg (· * _) ?_)
    rw [ev]; rfl
  have hA2e : ∀ y, u0 ≤ y → y < ℓ → A y = pt (Complex.exp (-(r2 (ℓ - y) + Λ2 (ℓ - y)))) := by
    intro y hy hyl
    have hy' : ℓ - y ∈ Ioc 0 (ℓ - u0) := ⟨by linarith, by linarith⟩
    have ep : β2 (ℓ - y) = pt (Complex.exp (r2 (ℓ - y))) := hp2e (w2 (ℓ - y)) (hw2I _ hy')
    have hp0 : β2 (ℓ - y) ≠ pt 0 := by
      rw [ep]; exact fun h => Complex.exp_ne_zero _ (pti h)
    have hpX := hβ2X (ℓ - y)
    have hpp : Φ' (β2 (ℓ - y)) ≠ pole := fun h =>
      hp0 (hS.inj' hpX (Or.inl h0B') (h.trans hS.zero'.symm))
    have ev : value (β2 (ℓ - y)) = Complex.exp (r2 (ℓ - y)) := by rw [ep]; rfl
    have := (hk2e _ hpX).2
    change (value (Φ' (pt (value (β2 (ℓ - y))))))⁻¹ = _ at this
    rw [ptv (hX'np _ hpX)] at this
    rw [hAhigh y hy, ← ptv hpp, Complex.exp_neg, Complex.exp_add, hΛ2', ← ev, ← this, inv_inv]
  obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (pti ((hA1e u0 ⟨hupos, le_rfl⟩).symm.trans (hA2e u0 le_rfl hul)))
  set Q : ℝ → ℂ := fun y => if y ≤ u0 then r1 y + Λ1 y
    else -(r2 (ℓ - y) + Λ2 (ℓ - y)) + N * (2 * π * Complex.I) with hQdef
  have hQlo : ∀ y ≤ u0, Q y = r1 y + Λ1 y := fun y hy => if_pos hy
  have hQhi : ∀ y, u0 ≤ y → Q y = -(r2 (ℓ - y) + Λ2 (ℓ - y)) + N * (2 * π * Complex.I) := by
    intro y hy
    rcases eq_or_lt_of_le hy with h | h
    · rw [← h, hQlo _ le_rfl, hN]
    · exact if_neg (not_le.2 h)
  have hQexp : ∀ y ∈ Ioo 0 ℓ, A y = pt (Complex.exp (Q y)) := by
    intro y hy
    rcases le_or_gt y u0 with h | h
    · rw [hQlo y h]; exact hA1e y ⟨hy.1, h⟩
    · rw [hQhi y h.le, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      exact hA2e y h.le hy.2
  have c1q : ∀ y ∈ Ioc 0 u0, ContinuousAt (fun y => r1 y + Λ1 y) y := by
    intro y hy
    have h3 : ContinuousAt p1 (w1 y) := hp1c.continuousAt (isOpen_Ioo.mem_nhds (hw1I y hy))
    have h4 : Continuous fun y => (w1 y : ℝ) := continuous_subtype_val.comp hw1c
    exact (h3.comp (f := fun y => (w1 y : ℝ)) h4.continuousAt).add Λ1.continuous.continuousAt
  have c2q : ∀ y, u0 ≤ y → y < ℓ → ContinuousAt
      (fun y => -(r2 (ℓ - y) + Λ2 (ℓ - y)) + N * (2 * π * Complex.I)) y := by
    intro y hy hyl
    have hy' : ℓ - y ∈ Ioc 0 (ℓ - u0) := ⟨by linarith, by linarith⟩
    have hsub : Continuous fun y : ℝ => ℓ - y := continuous_const.sub continuous_id
    have h3 : ContinuousAt p2 (w2 (ℓ - y)) := hp2c.continuousAt (isOpen_Ioo.mem_nhds (hw2I _ hy'))
    have h4 : Continuous fun y => (w2 (ℓ - y) : ℝ) :=
      continuous_subtype_val.comp (hw2c.comp hsub)
    exact (((h3.comp (f := fun y => (w2 (ℓ - y) : ℝ)) h4.continuousAt).add
      (Λ2.continuous.comp hsub).continuousAt).neg).add continuousAt_const
  have hQc : ∀ y ∈ Ioo 0 ℓ, ContinuousAt Q y := by
    intro y hy
    rcases lt_trichotomy y u0 with h | h | h
    · refine (c1q y ⟨hy.1, h.le⟩).congr ?_
      filter_upwards [eventually_lt_nhds h] with z hz
      exact (hQlo z hz.le).symm
    · rw [h]
      refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
      · exact (c1q u0 ⟨hupos, le_rfl⟩).continuousWithinAt.congr (fun z hz => hQlo z hz)
          (hQlo u0 le_rfl)
      · exact (c2q u0 le_rfl hul).continuousWithinAt.congr (fun z hz => hQhi z hz)
          (hQhi u0 le_rfl)
    · refine (c2q y h.le hy.2).congr ?_
      filter_upwards [eventually_gt_nhds h] with z hz
      exact (hQhi z hz.le).symm
  have hQinj : ∀ y ∈ Ioo 0 ℓ, ∀ z ∈ Ioo 0 ℓ, Q y = Q z → y = z := by
    intro y hy z hz e
    have eA : A y = A z := by rw [hQexp y hy, hQexp z hz, e]
    have hR' := (hAq y ⟨hy.1.le, hy.2.le⟩ z ⟨hz.1.le, hz.2.le⟩).1 eA
    have hsd := qmix y z hR'
    rcases le_or_gt y u0 with h | h
    · have h' := hsd.1 h
      have hΛ := (log1 y z ((q1 y z h).1 hR')).2 h
      rw [hQlo y h, hQlo z h', hΛ] at e
      have e4 := hp1i (hw1I y ⟨hy.1, h⟩) (hw1I z ⟨hz.1, h'⟩) (add_right_cancel e)
      rw [← hw1y y ⟨hy.1.le, h⟩, ← hw1y z ⟨hz.1.le, h'⟩]
      exact congrArg c1 e4
    · have h' : u0 < z := not_le.1 fun h'' => not_le.2 h (hsd.2 h'')
      have hy' : ℓ - y ∈ Ioc 0 (ℓ - u0) := ⟨by linarith [hy.2], by linarith⟩
      have hz' : ℓ - z ∈ Ioc 0 (ℓ - u0) := ⟨by linarith [hz.2], by linarith⟩
      have hΛ := (log2 _ _ ((q2 y z h h').1 hR')).2 hy'.2
      rw [hQhi y h.le, hQhi z h'.le, hΛ] at e
      have e3 : r2 (ℓ - y) = r2 (ℓ - z) :=
        add_right_cancel (neg_injective (add_right_cancel e))
      have e4 := hp2i (hw2I _ hy') (hw2I _ hz') e3
      have e5 := congrArg c2 e4
      rw [hw2y _ ⟨hy'.1.le, hy'.2⟩, hw2y _ ⟨hz'.1.le, hz'.2⟩] at e5
      linarith
  have hℓI : ∀ t ∈ Ioo (0:ℝ) 1, ℓ * t ∈ Ioo 0 ℓ := fun t ht =>
    ⟨mul_pos hℓ ht.1, mul_lt_of_lt_one_right hℓ ht.2⟩
  have hlift : ∃ p : ℝ → ℂ, ContinuousOn p (Ioo 0 1) ∧ InjOn p (Ioo 0 1) ∧
      (∀ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 → α t = pt (Complex.exp (p t))) ∧
      ∀ k ∈ {k | (D k).1 ∈ Ioo 0 T}, ∀ K ∈ ({Ioo 0 (D k).1, Ioc 0 (D k).1} : Set (Set ℝ)),
        ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, ℓ * u = (beadTotals γ D K).1 →
          ℓ * v = (beadTotals γ D K).2 → p v = p u + 2 * π * Complex.I := by
    refine ⟨fun t => Q (ℓ * t), fun t ht => ?_, fun s hs t ht e => ?_,
      fun t ht => hQexp _ (hℓI t ht), ?_⟩
    · exact ((hQc _ (hℓI t ht)).comp (f := fun t => ℓ * t)
        (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
    · exact mul_left_cancel₀ hℓ.ne' (hQinj _ (hℓI s hs) _ (hℓI t ht) e)
    intro k hk K hK u hu' v hv' eu ev
    change Q (ℓ * v) = Q (ℓ * u) + 2 * π * Complex.I
    have hL : (beadTotals γ D K).1 ∈ Ioo 0 ℓ := eu ▸ hℓI u hu'
    have hM : (beadTotals γ D K).2 ∈ Ioo 0 ℓ := ev ▸ hℓI v hv'
    rw [eu, ev]
    have pin1 : ∀ K' : Set ℝ, K' = Ioo 0 (D k).1 ∨ K' = Ioc 0 (D k).1 → (D k).1 ∈ Ioo 0 t1 →
        beadTotals γ D K' ∈ low → (beadTotals γ D K').1 ∈ Ioo 0 ℓ →
        (beadTotals γ D K').2 ∈ Ioo 0 ℓ →
        Q (beadTotals γ D K').2 = Q (beadTotals γ D K').1 + 2 * π * Complex.I := by
      intro K' hK' hkt hlo hL hM
      have hLu : (beadTotals γ D K').1 ≤ u0 := (hlowM (subset_closure hlo)).1.trans hM1u.le
      have hMu : (beadTotals γ D K').2 ≤ u0 := (hlowM (subset_closure hlo)).2.trans hM1u.le
      have et := (he1 k hkt).1
      have eK : beadTotals γ D1 K' = beadTotals γ D K' := by
        rcases hK' with h | h <;> rw [h]
        exacts [(hbt1 k hk hkt.2).1, (hbt1 k hk hkt.2).2]
      have hK1 : K' ∈ ({Ioo 0 (D1 (e1 k)).1, Ioc 0 (D1 (e1 k)).1} : Set (Set ℝ)) := by
        rw [et]; exact hK'
      have hg1 : R1 (beadTotals γ D K').1 (beadTotals γ D K').2 := by
        refine subset_closure ⟨e1 k, hd1.pos _, ?_⟩
        rcases hK1 with h | h
        · exact Or.inl (eK.symm.trans (by rw [h]))
        · rw [mem_singleton_iff] at h
          exact Or.inr (eK.symm.trans (by rw [h]))
      have hΛ := (log1 _ _ (Relation.EqvGen.rel _ _ hg1)).2 hLu
      have hpin := hp1pin (e1 k) K' hK1 (w1 (beadTotals γ D K').1) (hw1I _ ⟨hL.1, hLu⟩)
        (w1 (beadTotals γ D K').2) (hw1I _ ⟨hM.1, hMu⟩)
        ((hw1y _ ⟨hL.1.le, hLu⟩).trans (congrArg Prod.fst eK).symm)
        ((hw1y _ ⟨hM.1.le, hMu⟩).trans (congrArg Prod.snd eK).symm)
      rw [hQlo _ hLu, hQlo _ hMu, ← hΛ,
        show r1 (beadTotals γ D K').2 = r1 (beadTotals γ D K').1 + 2 * π * Complex.I from hpin]
      ring
    have pin2 : ∀ K' : Set ℝ, K' = Ioo 0 (D k).1 ∨ K' = Ioc 0 (D k).1 →
        (D k).1 ∈ Ioo (T - t2) T → beadTotals γ D K' ∈ high →
        (beadTotals γ D K').1 ∈ Ioo 0 ℓ → (beadTotals γ D K').2 ∈ Ioo 0 ℓ →
        Q (beadTotals γ D K').2 = Q (beadTotals γ D K').1 + 2 * π * Complex.I := by
      intro K' hK' hkt hhi hL hM
      have hLu : u0 < (beadTotals γ D K').1 := hM2u.trans_le (hhighM (subset_closure hhi)).1
      have hMu : u0 < (beadTotals γ D K').2 := hM2u.trans_le (hhighM (subset_closure hhi)).2
      have et := (he2 k hkt).1
      obtain ⟨K2, hK2, eK⟩ : ∃ K2 ∈ ({Ioo 0 (D2 (e2 k)).1, Ioc 0 (D2 (e2 k)).1} : Set (Set ℝ)),
          beadTotals γ D2 K2 = σ (beadTotals γ D K') := by
        rcases hK' with h | h
        · exact ⟨_, Or.inr rfl, by rw [et, h]; exact (hbt2 k hk hkt.1).2⟩
        · exact ⟨_, Or.inl rfl, by rw [et, h]; exact (hbt2 k hk hkt.1).1⟩
      have hg2 : R2 (ℓ - (beadTotals γ D K').2) (ℓ - (beadTotals γ D K').1) := by
        refine subset_closure ⟨e2 k, hd2.pos _, ?_⟩
        rcases hK2 with h | h
        · exact Or.inl (eK.symm.trans (by rw [h]))
        · rw [mem_singleton_iff] at h
          exact Or.inr (eK.symm.trans (by rw [h]))
      have hM' : ℓ - (beadTotals γ D K').2 ∈ Ioc 0 (ℓ - u0) :=
        ⟨by linarith [hM.2], by linarith⟩
      have hL' : ℓ - (beadTotals γ D K').1 ∈ Ioc 0 (ℓ - u0) :=
        ⟨by linarith [hL.2], by linarith⟩
      have hΛ := (log2 _ _ (Relation.EqvGen.rel _ _ hg2)).2 hM'.2
      have hpin := hp2pin (e2 k) K2 hK2 (w2 (ℓ - (beadTotals γ D K').2)) (hw2I _ hM')
        (w2 (ℓ - (beadTotals γ D K').1)) (hw2I _ hL')
        ((hw2y _ ⟨hM'.1.le, hM'.2⟩).trans (congrArg Prod.fst eK).symm)
        ((hw2y _ ⟨hL'.1.le, hL'.2⟩).trans (congrArg Prod.snd eK).symm)
      rw [hQhi _ hLu.le, hQhi _ hMu.le, hΛ,
        show r2 (ℓ - (beadTotals γ D K').1)
          = r2 (ℓ - (beadTotals γ D K').2) + 2 * π * Complex.I from hpin]
      ring
    have hK' : K = Ioo 0 (D k).1 ∨ K = Ioc 0 (D k).1 := hK
    rcases lt_trichotomy (D k).1 tn with h | h | h
    · refine pin1 K hK' (hk1 k hk h) (Or.inl ⟨k, hk, h, ?_⟩) hL hM
      rcases hK' with e | e <;> rw [e]
      exacts [Or.inl rfl, Or.inr rfl]
    swap
    · refine pin2 K hK' (hk2 k hk h) (Or.inl ⟨k, hk, h, ?_⟩) hL hM
      rcases hK' with e | e <;> rw [e]
      exacts [Or.inl rfl, Or.inr rfl]
    rcases hK' with e | e
    · exact pin1 K (Or.inl e) (by rw [h]; exact hn1) (Or.inr (by rw [e, h])) hL hM
    · exact pin2 K (Or.inr e) (by rw [h]; exact hn2) (Or.inr (by rw [e, h])) hL hM
  refine ⟨α, G, ⟨hpearls, hholo, hα0, hα1, hquot, hbdry, hlift⟩, ?_⟩
  -- the seam is removable
  set K1 : Set ℂ := pt ⁻¹' (Φ '' (α1 '' {v | v ≤ v0})) with hK1
  set K2 : Set ℂ := pt ⁻¹' (Φ' '' (α2 '' {v | v ≤ w0})) with hK2
  have e : pt ⁻¹' range α = ⋃ i : ℕ, if i = 0 then K1 else K2 := by
    rw [hrange, preimage_union]
    ext z
    rw [mem_union, mem_iUnion]
    constructor
    · rintro (h | h)
      exacts [⟨0, by rw [if_pos rfl]; exact h⟩, ⟨1, by rw [if_neg one_ne_zero]; exact h⟩]
    · rintro ⟨i, hi⟩
      split_ifs at hi
      exacts [Or.inl hi, Or.inr hi]
  rw [e]
  have hcl1 : IsClosed K1 := (h1c.compact_first.image_of_continuousOn (hS.cont.mono (by
    rintro _ ⟨v, hv, rfl⟩; exact hα1X v hv))).isClosed.preimage pt_continuous
  have hcl2 : IsClosed K2 := (h2c.compact_first.image_of_continuousOn (hS.cont'.mono (by
    rintro _ ⟨v, hv, rfl⟩; exact hα2X v hv))).isClosed.preimage pt_continuous
  have r1' : LocRem K1 := by
    refine (hl1.image hU1 hf1d hf1i).mono ?_
    rintro z ⟨_, ⟨v, hv, rfl⟩, e⟩
    have hvX := hα1X v hv
    have hv' := ptv (hXnp _ hvX)
    refine ⟨value (α1 v), ⟨?_, ?_⟩, ?_⟩
    · change pt (value (α1 v)) ∈ range α1
      rw [hv']; exact ⟨v, rfl⟩
    · change pt (value (α1 v)) ∈ X
      rw [hv']; exact hvX
    · change value (Φ (pt (value (α1 v)))) = z
      rw [hv', e]; rfl
  have r2' : LocRem K2 := by
    have hV : IsOpen (U2 \ {0}) := hU2.sdiff isClosed_singleton
    have hd : DifferentiableOn ℂ (fun z => value (Φ' (pt z))) (U2 \ {0}) := fun z hz =>
      (hS.holo' z hz.1 (hΦ'pole z hz.1 hz.2)).differentiableWithinAt
    have hi : InjOn (fun z => value (Φ' (pt z))) (U2 \ {0}) := fun z hz z' hz' e =>
      pti (hS.inj' hz.1 hz'.1 ((ptv (hΦ'pole z hz.1 hz.2)).symm.trans
        ((congrArg pt e).trans (ptv (hΦ'pole z' hz'.1 hz'.2)))))
    refine (hl2.image hV hd hi).mono ?_
    rintro z ⟨_, ⟨v, hv, rfl⟩, e⟩
    have hvX := hα2X v hv
    have hv' := ptv (hX'np _ hvX)
    refine ⟨value (α2 v), ⟨?_, ?_, fun h => ?_⟩, ?_⟩
    · change pt (value (α2 v)) ∈ range α2
      rw [hv']; exact ⟨v, rfl⟩
    · change pt (value (α2 v)) ∈ X'
      rw [hv']; exact hvX
    · rw [← hv', show value (α2 v) = 0 from h, hS.zero'] at e
      exact ptne z e.symm
    · change value (Φ' (pt (value (α2 v)))) = z
      rw [hv', e]; rfl
  refine LocRem.iUnion (fun i => ?_) (fun i => ?_) <;> split_ifs
  exacts [hcl1, hcl2, r1', r2']

end IGBlueprint.Lib.N76_4
