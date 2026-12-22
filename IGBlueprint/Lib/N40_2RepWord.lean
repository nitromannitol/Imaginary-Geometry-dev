import IGBlueprint.Lib.N40_2RepPath
import IGBlueprint.Lib.N40_2RepDefs
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N24_2FinInit

/-!
# Node 40.2, repaired form: the words of the switched rays

`Shp ρ j Θ S u`: the list `S` of weights and turns has its source `(ρ,1)` at the place `j`; the sums of weights from the
left are `u-t` before the source and `ρ+u-t` after it, with `t ∈ Θ`, and similarly from the right. A change of the
angle keeps this form. For the scaled admissible angles, the ordered words with such lists are strict.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor

variable {S : List (ℝ × ℤ)} {q μ ρ : ℝ} {j : ℕ} {a : CircleWord} {Θ : Set ℝ}

/-- The list of weights and turns after a change of the angle. -/
def turnS (S : List (ℝ × ℤ)) (δ : ℝ) : List (ℝ × ℤ) := (δ, 0) :: S ++ [(-δ, 0)]

theorem shape_turn (a : CircleWord) (δ : ℝ) : shape (a.turn δ) = turnS (shape a) δ := by
  simp [shape, turnS, CircleWord.turn]

/-- Sum of the first weights of a list. -/
def lpre (S : List (ℝ × ℤ)) (n : ℕ) : ℝ := ((S.map Prod.fst).take n).sum
def lsuf (S : List (ℝ × ℤ)) (n : ℕ) : ℝ := ((S.map Prod.fst).drop n).sum

theorem sum_take_fin (L : List ℝ) (n : ℕ) :
    ∑ i : Fin L.length, (if i.val < n then L.get i else 0) = (L.take n).sum := by
  induction L generalizing n with
  | nil => simp
  | cons x L ih =>
    rw [show (∑ i : Fin (x :: L).length, if i.val < n then (x :: L).get i else 0) =
      ∑ i : Fin (L.length + 1), if i.val < n then (x :: L).get i else 0 from rfl, Fin.sum_univ_succ]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, List.get_cons_zero, Fin.val_succ,
        Nat.succ_lt_succ_iff, List.get_cons_succ', List.take_succ_cons, List.sum_cons]
      rw [ih n]

theorem sum_drop_fin (L : List ℝ) (n : ℕ) :
    ∑ i : Fin L.length, (if n ≤ i.val then L.get i else 0) = (L.drop n).sum := by
  have h1 : ∑ i : Fin L.length, L.get i = L.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  have h2 := sum_take_fin L n
  have h3 := List.sum_take_add_sum_drop L n
  have h4 : (∑ i : Fin L.length, if n ≤ i.val then L.get i else 0) +
      ∑ i : Fin L.length, (if i.val < n then L.get i else 0) = ∑ i : Fin L.length, L.get i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val < n
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  linarith

theorem sum_shape (h : shape a = S) (f : ℕ → ℝ → ℝ) :
    ∑ i : a.Idx, f i.val (a.ρ i) =
      ∑ i : Fin (S.map Prod.fst).length, f i.val ((S.map Prod.fst).get i) := by
  subst h
  have hl : a.data.length = ((shape a).map Prod.fst).length := by simp [shape]
  refine Fintype.sum_equiv (finCongr hl) _ _ fun i => ?_
  have h2 : ((shape a).map Prod.fst).get (finCongr hl i) = a.ρ i := by
    simp [shape, CircleWord.ρ]; rfl
  rw [h2]; rfl

theorem pre_eq (h : shape a = S) (n : ℕ) : pre a n = lpre S n :=
  (sum_shape h fun i x => if i < n then x else 0).trans (sum_take_fin _ _)

theorem suf_eq (h : shape a = S) (n : ℕ) : suf a n = lsuf S n :=
  (sum_shape h fun i x => if n ≤ i then x else 0).trans (sum_drop_fin _ _)

/-- The form of the lists of weights. -/
structure Shp (ρ : ℝ) (j : ℕ) (Θ : Set ℝ) (S : List (ℝ × ℤ)) (u : ℝ) : Prop where
  src : S[j]? = some (ρ, 1)
  tot : lpre S S.length = ρ
  pre : ∀ n ≤ j, ∃ t ∈ Θ, lpre S n = u - t
  pre' : ∀ n, j < n → ∃ t ∈ Θ, lpre S n = ρ + u - t
  suf : ∀ n, j < n → ∃ t ∈ Θ, lsuf S n = t - u
  suf' : ∀ n ≤ j, ∃ t ∈ Θ, lsuf S n = ρ + t - u

theorem Shp.lt {u : ℝ} (h : Shp ρ j Θ S u) : j < S.length := (List.getElem?_eq_some_iff.1 h.src).1

theorem shp_one {u : ℝ} (hu : u ∈ Θ) : Shp ρ 0 Θ [(ρ, 1)] u := by
  refine ⟨rfl, by simp [lpre], fun n hn => ⟨u, hu, ?_⟩, fun n hn => ⟨u, hu, ?_⟩, fun n hn => ⟨u, hu, ?_⟩,
    fun n hn => ⟨u, hu, ?_⟩⟩
  · obtain rfl := Nat.le_zero.1 hn; simp [lpre]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp [lpre]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp [lsuf]
  · obtain rfl := Nat.le_zero.1 hn; simp [lsuf]

theorem lpre_turn (δ : ℝ) (n : ℕ) : lpre (turnS S δ) (n + 1) = δ + (lpre S n + if n ≤ S.length then 0 else -δ) := by
  unfold lpre turnS
  simp only [List.cons_append, List.map_cons, List.map_append, List.take_succ_cons, List.sum_cons,
    List.take_append, List.sum_append, List.length_map, List.map_nil]
  congr 2
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h]; simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (not_le.1 h))
    rw [hm]; simp

theorem lsuf_turn (δ : ℝ) (n : ℕ) : lsuf (turnS S δ) (n + 1) = lsuf S n + if n ≤ S.length then -δ else 0 := by
  unfold lsuf turnS
  simp only [List.cons_append, List.map_cons, List.map_append, List.drop_succ_cons,
    List.drop_append, List.sum_append, List.length_map, List.map_nil]
  congr 1
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h]; simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (not_le.1 h))
    rw [hm]; simp

theorem lsuf_zero : lsuf S 0 = lpre S S.length := by
  unfold lsuf lpre
  rw [List.drop_zero, List.take_of_length_le (by simp)]

theorem lpre_large {n : ℕ} (hn : S.length ≤ n) : lpre S n = lpre S S.length := by
  unfold lpre
  rw [List.take_of_length_le (by simpa using hn), List.take_of_length_le (by simp)]

theorem lsuf_large {n : ℕ} (hn : S.length ≤ n) : lsuf S n = 0 := by
  unfold lsuf
  rw [List.drop_of_length_le (by simpa using hn), List.sum_nil]

/-- **A change of the angle keeps the form of the list.** -/
theorem Shp.turn {u : ℝ} (h : Shp ρ j Θ S u) {u' : ℝ} (hu' : u' ∈ Θ) :
    Shp ρ (j + 1) Θ (turnS S (u' - u)) u' := by
  have hj := h.lt
  have htot : lpre (turnS S (u' - u)) (turnS S (u' - u)).length = ρ := by
    have hl : (turnS S (u' - u)).length = (S.length + 1) + 1 := by simp [turnS]
    rw [hl, lpre_turn, ite_eq_right (by omega), lpre_large (Nat.le_succ _), h.tot]; ring
  refine ⟨?_, htot, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · unfold turnS
    rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left hj, h.src]
  · cases n with
    | zero => exact ⟨u', hu', by simp [lpre]⟩
    | succ n =>
      obtain ⟨t, ht, h1⟩ := h.pre n (by omega)
      exact ⟨t, ht, by rw [lpre_turn, ite_eq_left (by omega), h1]; ring⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    rw [Nat.succ_eq_add_one, lpre_turn]
    split_ifs with hl
    · obtain ⟨t, ht, h1⟩ := h.pre' n (by omega)
      exact ⟨t, ht, by rw [h1]; ring⟩
    · exact ⟨u', hu', by rw [lpre_large (by omega), h.tot]; ring⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    rw [Nat.succ_eq_add_one, lsuf_turn]
    split_ifs with hl
    · obtain ⟨t, ht, h1⟩ := h.suf n (by omega)
      exact ⟨t, ht, by rw [h1]; ring⟩
    · exact ⟨u', hu', by rw [lsuf_large (by omega)]; ring⟩
  · cases n with
    | zero => exact ⟨u', hu', by rw [lsuf_zero, htot]; ring⟩
    | succ n =>
      obtain ⟨t, ht, h1⟩ := h.suf' n (by omega)
      exact ⟨t, ht, by rw [lsuf_turn, ite_eq_left (by omega), h1]; ring⟩

/-- **Ordered words with these lists are strict**, for angles which are not too far from each other. -/
theorem Shp.strict {u : ℝ} (h : Shp ρ j Θ S u) (hS : shape a = S) (ho : a.ordered)
    (h1 : ∀ t ∈ Θ, |t - u| ≤ -avoid q) (h2 : ∀ t ∈ Θ, |t - u| < ρ + 2) (hq : 0 < q) : Strict q j a := by
  have hA : -2 < avoid q := by unfold avoid; linarith
  have hlt := h.lt
  rw [shape_length hS] at hlt
  refine ⟨ho, hlt, fun n => ?_, fun n => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [pre_eq hS]
    rcases le_or_gt n j with hn | hn
    · obtain ⟨t, ht, e⟩ := h.pre n hn
      rw [e]; linarith [(abs_le.1 (h1 t ht)).2]
    · obtain ⟨t, ht, e⟩ := h.pre' n hn
      rw [e]; linarith [(abs_lt.1 (h2 t ht)).2]
  · rw [suf_eq hS]
    rcases le_or_gt n j with hn | hn
    · obtain ⟨t, ht, e⟩ := h.suf' n hn
      rw [e]; linarith [(abs_lt.1 (h2 t ht)).1]
    · obtain ⟨t, ht, e⟩ := h.suf n hn
      rw [e]; linarith [(abs_le.1 (h1 t ht)).1]
  · obtain ⟨t, ht, e⟩ := h.pre n hn
    rw [pre_eq hS, e]; linarith [(abs_le.1 (h1 t ht)).2]
  · obtain ⟨t, ht, e⟩ := h.suf n hn
    rw [suf_eq hS, e]; linarith [(abs_le.1 (h1 t ht)).1]

theorem Shp.total {u : ℝ} (h : Shp ρ j Θ S u) (hS : shape a = S) : a.total = ρ := by
  rw [total_eq_pre, pre_eq hS, ← shape_length hS, h.tot]

theorem Shp.offset {u : ℝ} (h : Shp ρ j Θ S u) (hS : shape a = S) (hj : j < a.data.length) :
    a.offset ⟨j, hj⟩ = 2 * π := by
  have h1 := h.src
  subst hS
  have h2 : ((a.data.get ⟨j, hj⟩).2) = (ρ, (1 : ℤ)) := by
    simp [shape, List.getElem?_map] at h1
    obtain ⟨x, hx⟩ := h1
    rw [List.getElem?_eq_some_iff] at hx
    obtain ⟨_, hx⟩ := hx
    rw [List.get_eq_getElem, hx]
  unfold CircleWord.offset CircleWord.turns
  rw [h2]; simp

/-! ### The scaled angles -/

/-- The scaled admissible angles. -/
def scaled (p : Seed) : Set ℝ := (fun θ => θ * p.σ / lam p.q) '' strictAngles

theorem lam_pos (hq : 0 < q) : 0 < lam q := by
  unfold lam InteractingSLE.sleLambda; positivity

theorem chi_lam (hq : 0 < q) : π * chi q / lam q = -avoid q := by
  have h : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  unfold chi QuantumZipper.chiC lam InteractingSLE.sleLambda avoid
  field_simp
  rw [Real.sq_sqrt hq.le]; ring

theorem scaled_close {p : Seed} {K : ℝ} (hp : p.sector K) {t u : ℝ} (ht : t ∈ scaled p)
    (hu : u ∈ scaled p) : |t - u| < -avoid p.q ∧ |t - u| < p.ρ + 2 := by
  obtain ⟨hK, hpq, hg, hr⟩ := hp
  have hq := hg.1
  have hl := lam_pos hq
  have hq4 : p.q < 4 := by rw [hpq]; unfold dual; rw [div_lt_iff₀ (by linarith)]; linarith
  have hA : 0 < -avoid p.q := by unfold avoid; linarith
  have hs : 0 < p.σ / lam p.q := by
    have := chi_lam hq
    have h2 : π * (p.σ / lam p.q) = -avoid p.q := by rw [← this]; unfold Seed.σ; ring
    exact pos_of_mul_pos_right (h2 ▸ hA) Real.pi_pos.le
  obtain ⟨x, hx, rfl⟩ := ht
  obtain ⟨y, hy, rfl⟩ := hu
  have hxy : |x - y| < π := by
    rw [abs_lt]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have e : |x * p.σ / lam p.q - y * p.σ / lam p.q| = |x - y| * (p.σ / lam p.q) := by
    rw [show x * p.σ / lam p.q - y * p.σ / lam p.q = (x - y) * (p.σ / lam p.q) by ring, abs_mul,
      abs_of_pos hs]
  have h1 : |x - y| * (p.σ / lam p.q) < π * (p.σ / lam p.q) := mul_lt_mul_of_pos_right hxy hs
  have h2 : π * (p.σ / lam p.q) = -avoid p.q := by
    rw [← chi_lam hq]; unfold Seed.σ; ring
  refine ⟨by rw [e]; linarith, ?_⟩
  have h3 : -avoid p.q ≤ p.ρ + 2 := by
    rw [← h2]
    have h4 : π * p.σ ≤ (p.ρ + 2) * lam p.q := by
      have : period p.q / 2 = π * p.σ := by unfold period Seed.σ; ring
      rw [← this]; exact hr
    rw [← mul_div_assoc, div_le_iff₀ hl]; exact h4
  rw [e]; linarith

/-! ### The law of the field of a turned word -/

theorem sum_turn (a : CircleWord) (δ : ℝ) (f : ℝ → ℝ → ℝ) :
    ∑ i : (a.turn δ).Idx, f ((a.turn δ).ρ i) ((a.turn δ).v i) =
      f δ a.w + ∑ i : a.Idx, f (a.ρ i) (a.v i) + f (-δ) (a.w + 2 * π) := by
  have key (b : CircleWord) : ∑ i : b.Idx, f (b.ρ i) (b.v i) = (b.data.map fun x => f x.2.1 x.1).sum := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [CircleWord.ρ, CircleWord.v]
  rw [key, key]
  simp [CircleWord.turn, fullTurn]; ring

theorem harmonic_turnW (a : CircleWord) (δ q C : ℝ) (z : ℂ) :
    (a.turn δ).harmonic q C z = a.harmonic q C z + π * δ / Real.sqrt q := by
  unfold CircleWord.harmonic
  rw [sum_turn a δ fun r v => r * v, sum_turn a δ fun r v => r / Real.sqrt q * (1 - z * cis (-v)).arg]
  have h : cis (-(a.w + 2 * π)) = cis (-a.w) := by
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  rw [h, show (a.turn δ).w = a.w from rfl]
  ring

theorem turn_angle {p : Seed} (hq : 0 < p.q) (θ : ℝ) :
    π * (θ * p.σ / lam p.q) / Real.sqrt p.q = θ * p.σ := by
  have h : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  unfold lam InteractingSLE.sleLambda
  field_simp

/-- The law of the field in the disk with the boundary values of the word `a`. -/
def fieldLaw (p : Seed) (a : CircleWord) : Measure DiskField := gffLaw dWin (a.harmonic p.q p.C)

theorem points_dWin : points dWin = D := Metric.isOpen_ball.interior_eq

theorem greenian_dWin : Greenian dWin :=
  ⟨by rw [points_dWin]; exact ⟨0, by simp [D]⟩, N21_1Pair.diskWin_admissible⟩

theorem contOn_harmonic (a : CircleWord) (q C : ℝ) : ContinuousOn (a.harmonic q C) (points dWin) := by
  rw [points_dWin]
  exact fun x hx => (N24_2Fin.harmonic_word a q C x hx).1.continuousAt.continuousWithinAt

/-- **A change of the angle shifts the field.** -/
theorem fieldLaw_turn {p : Seed} (hq : 0 < p.q) (a : CircleWord) (θ : ℝ) :
    fieldLaw p (a.turn (θ * p.σ / lam p.q)) = (fieldLaw p a).map fun g => shift g (θ * p.σ) := by
  unfold fieldLaw
  rw [N29_8Prop.gffLaw_shift greenian_dWin (contOn_harmonic _ _ _)]
  congr 1
  funext z
  rw [harmonic_turnW, turn_angle hq]

theorem ordered_turn (h : a.ordered) (δ : ℝ) : (a.turn δ).ordered := by
  have hg : ∀ i : (a.turn δ).Idx, ∃ x : ℝ × ℝ × ℤ, (a.turn δ).data[i.val]? = some x ∧
      (a.turn δ).gap i = x.1 + 2 * π * (x.2.2 : ℝ) - a.w := fun i =>
    ⟨(a.turn δ).data.get i, by simp, rfl⟩
  have h0 : ∀ x : ℝ × ℝ × ℤ, x ∈ a.data → x.1 + 2 * π * (x.2.2 : ℝ) - a.w ∈ Icc 0 (2 * π) := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    exact h.2 i
  have hpw : a.data.Pairwise fun x y => x.1 + 2 * π * (x.2.2 : ℝ) - a.w ≤ y.1 + 2 * π * (y.2.2 : ℝ) - a.w :=
    List.pairwise_iff_get.2 fun i k hik => h.1 hik.le
  have hpw' : (a.turn δ).data.Pairwise fun x y =>
      x.1 + 2 * π * (x.2.2 : ℝ) - a.w ≤ y.1 + 2 * π * (y.2.2 : ℝ) - a.w := by
    unfold CircleWord.turn
    refine List.pairwise_append.2 ⟨List.pairwise_cons.2 ⟨fun y hy => ?_, hpw⟩, List.pairwise_singleton _ _, ?_⟩
    · simpa using (h0 y hy).1
    · intro x hx y hy
      obtain rfl := List.mem_singleton.1 hy
      have : (a.w + fullTurn) + 2 * π * (((-δ, (0 : ℤ)) : ℝ × ℤ).2 : ℝ) - a.w = 2 * π := by
        simp [fullTurn]
      refine le_of_le_of_eq ?_ this.symm
      rcases List.mem_cons.1 hx with rfl | hx
      · simp; positivity
      · exact (h0 x hx).2
  constructor
  · intro i k hik
    rcases hik.lt_or_eq with hik | rfl
    · exact List.pairwise_iff_get.1 hpw' i k hik
    · exact le_rfl
  · intro i
    have hi : (a.turn δ).data.get i ∈ (a.turn δ).data := List.get_mem _ _
    have hi' : (a.turn δ).data.get i ∈ ((a.w, δ, (0 : ℤ)) :: a.data ++ [(a.w + fullTurn, -δ, 0)]) := hi
    change ((a.turn δ).data.get i).1 + 2 * π * (((a.turn δ).data.get i).2.2 : ℝ) - a.w ∈ _
    rcases List.mem_append.1 hi' with hi' | hi'
    · rcases List.mem_cons.1 hi' with e | hi'
      · rw [e]; simp; positivity
      · exact h0 _ hi'
    · rw [List.mem_singleton.1 hi']; simp [fullTurn]; positivity

end IGBlueprint.Lib.N40_2Rep
