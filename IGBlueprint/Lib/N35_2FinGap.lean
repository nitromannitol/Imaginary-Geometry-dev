import IGBlueprint.Lib.N21_1PairMarkov
import IGBlueprint.Lib.N21_1PartsTerminal
import IGBlueprint.DiskWindow

/-!
# Node 35.2: the gaps of a finite radial word, path by path

`Run a q μ r B`: the gaps `X i = r.gap a i` of the marks solve the angular equations for all times.
* `Run.decay`: the distance of two gaps contracts at rate `1/2`;
* `Run.top_eq`: the last gap solves the one-force equation of the total weight, up to an error of
  bounded variation read from the distances to the other marks;
* `abs_sub_le_of_err`: two solutions of the one-force equation with the same noise and an error of
  oscillation at most `ε` differ by at most `ε`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib

/-! ### Comparison with a small error -/

theorem cot_half_le {x y : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hy : y ∈ Ioo 0 (2 * π)) (h : y ≤ x) :
    Real.cot (x / 2) ≤ Real.cot (y / 2) := by
  have := GapContraction.antitoneOn_cot_half hy hx h
  simp only at this
  linarith

theorem cotInt_sub {X : Angle} (hX : Continuous X) (h : ∀ t, noCollisionTime X t) {s t : ℝ≥0} :
    cotInt X t - cotInt X s = ∫ u in (s : ℝ)..t, Real.cot (X u.toNNReal / 2) := by
  unfold cotInt
  exact intervalIntegral.integral_interval_sub_left (GapContraction.intervalIntegrable_cot hX (h t))
    (GapContraction.intervalIntegrable_cot hX (h s))

/-- If `Y ≤ X` on `[s,t]` the cotangent integral of `X` grows less than that of `Y`. -/
theorem cotInt_sub_le {X Y : Angle} (hX : Continuous X) (hY : Continuous Y)
    (hnX : ∀ t, noCollisionTime X t) (hnY : ∀ t, noCollisionTime Y t) {s t : ℝ≥0} (hst : s ≤ t)
    (h : ∀ u, s < u → u ≤ t → Y u ≤ X u) :
    cotInt X t - cotInt X s ≤ cotInt Y t - cotInt Y s := by
  rw [cotInt_sub hX hnX, cotInt_sub hY hnY]
  have hst' : (s : ℝ) ≤ t := hst
  have hii : ∀ {Z : Angle}, Continuous Z → (∀ t, noCollisionTime Z t) →
      IntervalIntegrable (fun u : ℝ => Real.cot (Z u.toNNReal / 2)) volume s t := fun hZ hn =>
    (GapContraction.intervalIntegrable_cot hZ (hn s)).symm.trans
      (GapContraction.intervalIntegrable_cot hZ (hn t))
  have hsub : Ioc (s : ℝ) t ⊆ Icc 0 t := fun u hu => ⟨s.2.trans hu.1.le, hu.2⟩
  have a1 := ae_restrict_of_ae_restrict_of_subset hsub (hnX t).1
  have a2 := ae_restrict_of_ae_restrict_of_subset hsub (hnY t).1
  rw [intervalIntegral.integral_of_le hst', intervalIntegral.integral_of_le hst']
  refine integral_mono_ae ((hii hX hnX).1) ((hii hY hnY).1) ?_
  filter_upwards [a1, a2, ae_restrict_mem measurableSet_Ioc] with u h1 h2 hu
  have hu0 : 0 ≤ u := s.2.trans hu.1.le
  exact cot_half_le h1 h2 (h _ ((Real.lt_toNNReal_iff_coe_lt).2 hu.1)
    (Real.toNNReal_le_iff_le_coe.2 hu.2))

/-- One side of the comparison. -/
theorem sub_le_of_err {X Y E : Angle} {κ ε : ℝ} (hκ : 0 ≤ κ) (hX : Continuous X) (hY : Continuous Y)
    (hnX : ∀ t, noCollisionTime X t) (hnY : ∀ t, noCollisionTime Y t) (h0 : X 0 = Y 0) {T : ℝ≥0}
    (h : ∀ t ≤ T, X t - Y t = κ * (cotInt X t - cotInt Y t) + E t)
    (hE : ∀ s t, s ≤ t → t ≤ T → E t - E s ≤ ε) (hε : 0 ≤ ε) : ∀ t ≤ T, X t - Y t ≤ ε := by
  intro t ht
  by_contra hc
  push Not at hc
  have hpos : 0 < X t - Y t := hε.trans_lt hc
  let S : Set ℝ≥0 := {u | u ≤ t ∧ X u - Y u ≤ 0}
  have hS0 : (0 : ℝ≥0) ∈ S := ⟨zero_le, by rw [h0, sub_self]⟩
  have hScl : IsClosed S := isClosed_Iic.inter (isClosed_le (hX.sub hY) continuous_const)
  have hSb : BddAbove S := ⟨t, fun u hu => hu.1⟩
  have hs : sSup S ∈ S := hScl.csSup_mem ⟨0, hS0⟩ hSb
  set s := sSup S
  have hbet : ∀ u, s < u → u ≤ t → Y u ≤ X u := by
    intro u hsu hut
    by_contra hcu
    push Not at hcu
    exact absurd (le_csSup hSb ⟨hut, by linarith⟩) (not_le.2 hsu)
  have hcot := cotInt_sub_le hX hY hnX hnY hs.1 hbet
  have e1 := h t ht
  have e2 := h s (hs.1.trans ht)
  have e3 := hE s t hs.1 ht
  have e4 := hs.2
  have : κ * (cotInt X t - cotInt X s) ≤ κ * (cotInt Y t - cotInt Y s) :=
    mul_le_mul_of_nonneg_left hcot hκ
  nlinarith

/-- **Two solutions with the same noise** and an error of oscillation at most `ε`. -/
theorem abs_sub_le_of_err {X Y E : Angle} {κ ε : ℝ} (hκ : 0 ≤ κ) (hX : Continuous X)
    (hY : Continuous Y) (hnX : ∀ t, noCollisionTime X t) (hnY : ∀ t, noCollisionTime Y t)
    (h0 : X 0 = Y 0) {T : ℝ≥0} (h : ∀ t ≤ T, X t - Y t = κ * (cotInt X t - cotInt Y t) + E t)
    (hE : ∀ s t, s ≤ t → t ≤ T → |E t - E s| ≤ ε) (hε : 0 ≤ ε) : ∀ t ≤ T, |X t - Y t| ≤ ε := by
  intro t ht
  rw [abs_le]
  have h1 := sub_le_of_err hκ hX hY hnX hnY h0 h (fun s t hst ht => (le_abs_self _).trans (hE s t hst ht))
    hε t ht
  have h2 := sub_le_of_err (E := fun t => -E t) hκ hY hX hnY hnX h0.symm
    (fun t ht => by have := h t ht; linarith) (fun s t hst ht => by
      have := (abs_le.1 (hE s t hst ht)).1; linarith) hε t ht
  constructor <;> linarith

/-! ### The gaps of a word -/

/-- The gaps of the marks of `a` along `r` solve the angular equations for all times. -/
structure Run (a : CircleWord) (q μ : ℝ) (r : Radial) (B : Angle) : Prop where
  cont : ∀ i, Continuous (r.gap a i)
  mem : ∀ i t, r.gap a i t ∈ Icc 0 (2 * π)
  mono : ∀ i j t, i ≤ j → r.gap a i t ≤ r.gap a j t
  nc : ∀ i t, noCollisionTime (r.gap a i) t
  eq : ∀ i t, r.gap a i t = r.gap a i 0 - Real.sqrt q * B t - q * μ * t + cotInt (r.gap a i) t +
    ∑ j, a.ρ j / 2 * cotInt (r.gap a j) t

namespace Run

variable {a : CircleWord} {q μ : ℝ} {r : Radial} {B : Angle} (h : Run a q μ r B)
include h

theorem diff (i j : a.Idx) (t : ℝ≥0) : r.gap a i t - r.gap a j t =
    r.gap a i 0 - r.gap a j 0 + (cotInt (r.gap a i) t - cotInt (r.gap a j) t) := by
  rw [h.eq i t, h.eq j t]; ring

/-- **Contraction of the distances.** -/
theorem decay (i j : a.Idx) {s t : ℝ≥0} (hst : s ≤ t) : |r.gap a i t - r.gap a j t| ≤
    Real.exp (-((t : ℝ) - s) / 2) * |r.gap a i s - r.gap a j s| := by
  let N : Angle := fun t => r.gap a i t - r.gap a i 0 - cotInt (r.gap a i) t
  have hq : Real.sqrt 1 = 1 := Real.sqrt_one
  have e1 : GapEq 1 0 0 N (r.gap a i) := ⟨h.cont i, h.mem i 0, fun t => ⟨h.mem i t, h.nc i t, by
    simp only [N, hq]; ring⟩⟩
  have e2 : GapEq 1 0 0 N (r.gap a j) := ⟨h.cont j, h.mem j 0, fun t => ⟨h.mem j t, h.nc j t, by
    have := h.diff i j t
    simp only [N, hq]; linarith⟩⟩
  have := GapContraction.gapContraction 1 0 0 (by norm_num) N _ _ e1 e2 s t hst
  convert this using 3
  ring

theorem diff_anti {i j : a.Idx} (hij : i ≤ j) {s t : ℝ≥0} (hst : s ≤ t) :
    r.gap a j t - r.gap a i t ≤ r.gap a j s - r.gap a i s := by
  have h1 := h.decay j i hst
  have a1 := h.mono i j t hij
  have a2 := h.mono i j s hij
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
  refine h1.trans (mul_le_of_le_one_left (by linarith) (Real.exp_le_one_iff.2 ?_))
  have : (s : ℝ) ≤ t := hst
  linarith

theorem diff_nonneg {i j : a.Idx} (hij : i ≤ j) (t : ℝ≥0) : 0 ≤ r.gap a j t - r.gap a i t := by
  linarith [h.mono i j t hij]

/-- The bounded variation error of the last gap. -/
def err (a : CircleWord) (r : Radial) (m : a.Idx) (t : ℝ≥0) : ℝ :=
  ∑ j, a.ρ j / 2 * ((r.gap a m 0 - r.gap a j 0) - (r.gap a m t - r.gap a j t))

/-- **The equation of the last gap.** -/
theorem top_eq (m : a.Idx) (t : ℝ≥0) : r.gap a m t = r.gap a m 0 - Real.sqrt q * B t - q * μ * t +
    (a.total + 2) / 2 * cotInt (r.gap a m) t + err a r m t := by
  have e : ∑ j, a.ρ j / 2 * cotInt (r.gap a j) t =
      a.total / 2 * cotInt (r.gap a m) t + err a r m t := by
    unfold err CircleWord.total
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := h.diff m j t
    linear_combination (a.ρ j / 2) * this
  have := h.eq m t
  rw [e] at this
  linarith

omit h in
theorem err_zero (m : a.Idx) : err a r m 0 = 0 := by simp [err]

theorem abs_err_sub_le {m : a.Idx} (hm : ∀ i, i ≤ m) {δ : ℝ}
    (hδ : ∀ i, r.gap a m 0 - r.gap a i 0 ≤ δ) {s t : ℝ≥0} (hst : s ≤ t) :
    |err a r m t - err a r m s| ≤ (∑ j, |a.ρ j|) / 2 * δ := by
  unfold err
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have a1 := h.diff_anti (hm j) hst
  have a2 := h.diff_anti (hm j) (zero_le : 0 ≤ s)
  have a3 := h.diff_nonneg (hm j) t
  have a4 := hδ j
  rw [show a.ρ j / 2 * (r.gap a m 0 - r.gap a j 0 - (r.gap a m t - r.gap a j t)) -
      a.ρ j / 2 * (r.gap a m 0 - r.gap a j 0 - (r.gap a m s - r.gap a j s)) =
      a.ρ j / 2 * ((r.gap a m s - r.gap a j s) - (r.gap a m t - r.gap a j t)) by ring, abs_mul,
    abs_div, abs_two]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **The last gap follows the one-force gap** of the total weight with the same noise. -/
theorem abs_top_sub_le (hc : -2 < a.total) {m : a.Idx} (hm : ∀ i, i ≤ m) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ i, r.gap a m 0 - r.gap a i 0 ≤ δ) {Y : Angle}
    (hY : OneRad.GoodGap q a.total μ (r.gap a m 0) B Y) (hB : B 0 = 0) (t : ℝ≥0) :
    |r.gap a m t - Y t| ≤ (∑ j, |a.ρ j|) / 2 * δ := by
  refine abs_sub_le_of_err (κ := (a.total + 2) / 2) (E := err a r m) (T := t) (by linarith)
    (h.cont m) hY.1 (h.nc m) hY.2.2.1 (OneRad.goodGap_zero hY hB).symm (fun u _ => ?_)
    (fun s u hsu _ => h.abs_err_sub_le hm hδ hsu) (by positivity) t le_rfl
  have e1 := h.top_eq m u
  have e2 := hY.2.2.2 u
  linarith

end Run

/-! ### Words with the same labels -/

/-- The word `b` carries the weights and turns of `a`, in the same order. -/
def Sib (a b : CircleWord) : Prop := b.data.map Prod.snd = a.data.map Prod.snd

theorem Sib.length {a b : CircleWord} (h : Sib a b) : b.data.length = a.data.length := by
  simpa using congrArg List.length h

/-- The label of `b` at the place of a label of `a`. -/
def Sib.lab {a b : CircleWord} (h : Sib a b) : a.Idx ≃ b.Idx := finCongr h.length.symm

section Lab

variable {a b : CircleWord} (h : Sib a b)

@[simp] theorem Sib.lab_val (i : a.Idx) : (h.lab i).val = i.val := rfl

theorem Sib.snd_eq (i : a.Idx) : (b.data.get (h.lab i)).2 = (a.data.get i).2 := by
  have h1 : (b.data.map Prod.snd)[i.val]? = (a.data.map Prod.snd)[i.val]? := by rw [h]
  have hi : i.val < b.data.length := (h.lab i).2
  simpa [List.getElem?_map, List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem hi] using h1

@[simp] theorem Sib.lab_ρ (i : a.Idx) : b.ρ (h.lab i) = a.ρ i := congrArg Prod.fst (h.snd_eq i)

@[simp] theorem Sib.lab_turns (i : a.Idx) : b.turns (h.lab i) = a.turns i :=
  congrArg Prod.snd (h.snd_eq i)

@[simp] theorem Sib.lab_offset (i : a.Idx) : b.offset (h.lab i) = a.offset i := by
  simp [CircleWord.offset]

theorem Sib.gap_eq (r : Radial) (i : a.Idx) : r.gap b (h.lab i) = r.gap a i := by
  funext t; simp [Radial.gap]

theorem Sib.sum_eq {M : Type*} [AddCommMonoid M] (f : b.Idx → M) : ∑ i, f i = ∑ i, f (h.lab i) :=
  (Equiv.sum_comp h.lab f).symm

include h in
theorem Sib.total_eq : b.total = a.total := by
  unfold CircleWord.total; rw [h.sum_eq]; simp

end Lab

theorem sib_refl (a : CircleWord) : Sib a a := rfl

theorem sib_atCut {a b : CircleWord} (h : Sib a b) (r : Radial) (t : ℝ≥0) : Sib a (r.atCut b t) := by
  unfold Sib at h ⊢
  rw [← h]
  refine List.ext_getElem (by simp [Radial.atCut]) fun n h1 h2 => ?_
  simp [Radial.atCut, CircleWord.ρ, CircleWord.turns]

/-- The angular equations from the frozen radial equations. -/
theorem run_of_solves {a b : CircleWord} (hab : Sib a b) {q μ : ℝ} {r : Radial} {B : Angle}
    (hs : r.solves q μ b B) (hl : r.life = ⊤) (hB : B 0 = 0) : Run a q μ r B := by
  have ht : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ r.life := fun t => by rw [hl]; exact le_top
  have hg : ∀ (i : a.Idx) (t : ℝ≥0), r.gap a i t = (r.atCut b t).gap
      (N21_1Pair.cutLabel r b t (hab.lab i)) := fun i t => by
    rw [N21_1Pair.cutLabel_gap, hab.gap_eq]
  have heq : ∀ (i : a.Idx) (t : ℝ≥0), r.gap a i t = b.gap (hab.lab i) - Real.sqrt q * B t -
      q * μ * t + cotInt (r.gap a i) t + ∑ j, a.ρ j / 2 * cotInt (r.gap a j) t := fun i t => by
    have h1 := ((hs.2 t (ht t)).2.2.1 (hab.lab i)).2
    have h2 := (hs.2 t (ht t)).2.2.2
    rw [hab.sum_eq] at h2
    simp only [hab.gap_eq, hab.lab_ρ, hab.lab_val] at h1 h2
    have e : ∑ j, a.ρ j / 2 * cotInt (r.gap a j) t = (∑ j, a.ρ j * cotInt (r.gap a j) t) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have h3 : r.gap a i t = r.V i.val t + a.offset i - r.W t := rfl
    have h4 : b.gap (hab.lab i) = b.v (hab.lab i) + a.offset i - b.w := by
      rw [← hab.lab_offset i]; rfl
    rw [h3, h4, h1, h2]; ring
  have h0 : ∀ i, r.gap a i 0 = b.gap (hab.lab i) := fun i => by
    have := heq i 0
    simpa [hB, OneRad.cotInt_zero] using this
  refine ⟨fun i => ?_, fun i t => ?_, fun i j t hij => ?_, fun i t => ?_, fun i t => ?_⟩
  · exact ((hs.1.2.1 _).add continuous_const).sub hs.1.1
  · rw [hg]; exact (hs.2 t (ht t)).1.2 _
  · rw [hg, hg]; exact (hs.2 t (ht t)).1.1 hij
  · have := ((hs.2 t (ht t)).2.2.1 (hab.lab i)).1
    rwa [hab.gap_eq] at this
  · rw [h0]; exact heq i t

theorem gap_zero_of_solves {a b : CircleWord} (hab : Sib a b) {q μ : ℝ} {r : Radial} {B : Angle}
    (hs : r.solves q μ b B) (hB : B 0 = 0) (i : a.Idx) : r.gap a i 0 = b.gap (hab.lab i) := by
  rw [← hab.gap_eq]
  exact N21_1Pair.radial_gap_zero hs hB _

end IGBlueprint.Lib.N35_2Fin
