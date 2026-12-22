import IGBlueprint.Lib.N49_2FinDefs
import IGBlueprint.Lib.N36_2FinSyn

/-!
# Node 49.2: the limit of nested intervals

`exists_ext`: an increasing path on the unit interval extends along an increasing embedding of the interval. `exists_tower`: embeddings
`ι n` of the unit interval in itself have a limit, normalized to the unit interval: `J (n+1) (ι n t) = J n t`, and the ranges exhaust `(0,1)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N49_2Fin

local notation "I" => unitInterval

/-- **The extension of an increasing path.** -/
theorem exists_ext {ι : I → I} (h1 : StrictMono ι) (h2 : Continuous ι) {J : I → ℝ} (j1 : StrictMono J) (j2 : Continuous J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J' : I → ℝ, StrictMono J' ∧ Continuous J' ∧ (∀ t, J' (ι t) = J t) ∧ J 0 - δ ≤ J' 0 ∧ J' 1 ≤ J 1 + δ := by
  have hsur : ∀ x : I, ι 0 ≤ x → x ≤ ι 1 → ∃ t, ι t = x := fun x hx hx' => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) h2.continuousOn ⟨hx, hx'⟩
    exact ⟨t, ht⟩
  have hc : ∀ x : I, ∃ t, ι t = max (ι 0) (min x (ι 1)) := fun x =>
    hsur _ (le_max_left _ _) (max_le (h1.monotone zero_le_one) (min_le_right _ _))
  choose κ hκ using hc
  have hκι : ∀ t, κ (ι t) = t := fun t => h1.injective <| by
    rw [hκ, min_eq_left (h1.monotone (show t ≤ 1 from t.2.2)), max_eq_right (h1.monotone (show 0 ≤ t from t.2.1))]
  have hκm : Monotone κ := fun x y hxy => h1.le_iff_le.1 <| by
    rw [hκ, hκ]; exact max_le_max le_rfl (min_le_min hxy le_rfl)
  have hκc : Continuous κ := hκm.continuous_of_surjective fun t => ⟨_, hκι t⟩
  refine ⟨fun x => J (κ x) + δ * min ((x : ℝ) - ι 0) 0 + δ * max ((x : ℝ) - ι 1) 0, fun x y hxy => ?_, by fun_prop, fun t => ?_, ?_, ?_⟩
  · have a1 : J (κ x) ≤ J (κ y) := j1.monotone (hκm hxy.le)
    have hxy' : (x : ℝ) < y := hxy
    have a2 : min ((x : ℝ) - ι 0) 0 ≤ min ((y : ℝ) - ι 0) 0 := min_le_min (by linarith) le_rfl
    have a3 : max ((x : ℝ) - ι 1) 0 ≤ max ((y : ℝ) - ι 1) 0 := max_le_max (by linarith) le_rfl
    show J (κ x) + δ * min ((x : ℝ) - ι 0) 0 + δ * max ((x : ℝ) - ι 1) 0 < J (κ y) + δ * min ((y : ℝ) - ι 0) 0 + δ * max ((y : ℝ) - ι 1) 0
    rcases lt_or_ge x (ι 0) with h | h
    · have h' : (x : ℝ) < ι 0 := h
      have a4 : min ((x : ℝ) - ι 0) 0 < min ((y : ℝ) - ι 0) 0 := by
        rw [min_eq_left (by linarith : (x : ℝ) - ι 0 ≤ 0)]; exact lt_min (by linarith) (by linarith)
      nlinarith
    rcases lt_or_ge (ι 1) y with h' | h'
    · have h'' : ((ι 1 : I) : ℝ) < y := h'
      have a4 : max ((x : ℝ) - ι 1) 0 < max ((y : ℝ) - ι 1) 0 := by
        rw [max_eq_left (by linarith : 0 ≤ (y : ℝ) - ι 1)]; exact max_lt (by linarith) (by linarith)
      nlinarith
    · have a4 : κ x < κ y := h1.lt_iff_lt.1 <| by
        rw [hκ, hκ, min_eq_left h', min_eq_left (hxy.le.trans h'), max_eq_right h, max_eq_right (h.trans hxy.le)]; exact hxy
      have a5 := j1 a4
      nlinarith
  · have b1 : ((ι 0 : I) : ℝ) ≤ ι t := h1.monotone (show 0 ≤ t from t.2.1)
    have b2 : ((ι t : I) : ℝ) ≤ ι 1 := h1.monotone (show t ≤ 1 from t.2.2)
    show J (κ (ι t)) + δ * min ((ι t : ℝ) - ι 0) 0 + δ * max ((ι t : ℝ) - ι 1) 0 = J t
    rw [hκι, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · show J 0 - δ ≤ J (κ 0) + δ * min (((0 : I) : ℝ) - ι 0) 0 + δ * max (((0 : I) : ℝ) - ι 1) 0
    have b1 : J 0 ≤ J (κ 0) := j1.monotone (κ 0).2.1
    have b2 : -1 ≤ min (((0 : I) : ℝ) - ι 0) 0 := le_min (by have := (ι 0).2.2; show (-1 : ℝ) ≤ 0 - ι 0; linarith) (by norm_num)
    have b3 : 0 ≤ max (((0 : I) : ℝ) - ι 1) 0 := le_max_right _ _
    nlinarith
  · show J (κ 1) + δ * min (((1 : I) : ℝ) - ι 0) 0 + δ * max (((1 : I) : ℝ) - ι 1) 0 ≤ J 1 + δ
    have b1 : J (κ 1) ≤ J 1 := j1.monotone (κ 1).2.2
    have b2 : min (((1 : I) : ℝ) - ι 0) 0 ≤ 0 := min_le_right _ _
    have b3 : max (((1 : I) : ℝ) - ι 1) 0 ≤ 1 := max_le (by have := (ι 1).2.1; show (1 : ℝ) - ι 1 ≤ 1; linarith) (by norm_num)
    nlinarith

/-- **The limit of nested intervals.** -/
theorem exists_tower {ι : ℕ → I → I} (h1 : ∀ n, StrictMono (ι n)) (h2 : ∀ n, Continuous (ι n)) :
    ∃ J : ℕ → I → I, (∀ n, StrictMono (J n)) ∧ (∀ n, Continuous (J n)) ∧ (∀ n t, J (n+1) (ι n t) = J n t) ∧
      Tendsto (fun n => J n 0) atTop (𝓝 0) ∧ Tendsto (fun n => J n 1) atTop (𝓝 1) := by
  let X := {J : I → ℝ // StrictMono J ∧ Continuous J}
  have hp : ∀ n : ℕ, (0 : ℝ) < (1/2)^n := fun n => by positivity
  have hs : ∀ (n : ℕ) (J : X), ∃ J' : X, (∀ t, J'.1 (ι n t) = J.1 t) ∧ J.1 0 - (1/2)^n ≤ J'.1 0 ∧ J'.1 1 ≤ J.1 1 + (1/2)^n := fun n J => by
    obtain ⟨J', a, b, c⟩ := exists_ext (h1 n) (h2 n) J.2.1 J.2.2 (hp n)
    exact ⟨⟨J', a, b⟩, c⟩
  choose F hF using hs
  let Y : ℕ → X := fun n => Nat.rec ⟨fun t => t, fun _ _ h => h, continuous_subtype_val⟩ (fun n J => F n J) n
  have hY : ∀ n, Y (n+1) = F n (Y n) := fun n => rfl
  have e1 : ∀ n t, (Y (n+1)).1 (ι n t) = (Y n).1 t := fun n t => by rw [hY]; exact (hF n (Y n)).1 t
  have l1 : ∀ n, (Y n).1 0 - (1/2)^n ≤ (Y (n+1)).1 0 := fun n => by rw [hY]; exact (hF n (Y n)).2.1
  have l2 : ∀ n, (Y (n+1)).1 1 ≤ (Y n).1 1 + (1/2)^n := fun n => by rw [hY]; exact (hF n (Y n)).2.2
  have anti : Antitone fun n => (Y n).1 0 := antitone_nat_of_succ_le fun n => by
    rw [← e1 n 0]; exact (Y (n+1)).2.1.monotone (ι n 0).2.1
  have mono : Monotone fun n => (Y n).1 1 := monotone_nat_of_le_succ fun n => by
    rw [← e1 n 1]; exact (Y (n+1)).2.1.monotone (ι n 1).2.2
  have b1 : ∀ n, -2 + 2 * (1/2)^n ≤ (Y n).1 0 := fun n => by
    induction n with
    | zero => show (-2 : ℝ) + 2 * (1/2)^0 ≤ 0; norm_num
    | succ n ih => have := l1 n; rw [pow_succ]; linarith
  have b2 : ∀ n, (Y n).1 1 ≤ 3 - 2 * (1/2)^n := fun n => by
    induction n with
    | zero => show (1 : ℝ) ≤ 3 - 2 * (1/2)^0; norm_num
    | succ n ih => have := l2 n; rw [pow_succ]; linarith
  have ha := tendsto_atTop_ciInf anti ⟨-2, by rintro _ ⟨n, rfl⟩; have := b1 n; have := hp n; show -2 ≤ (Y n).1 0; linarith⟩
  have hb := tendsto_atTop_ciSup mono ⟨3, by rintro _ ⟨n, rfl⟩; have := b2 n; have := hp n; show (Y n).1 1 ≤ 3; linarith⟩
  set a := ⨅ n, (Y n).1 0
  set b := ⨆ n, (Y n).1 1
  have la : ∀ n, a ≤ (Y n).1 0 := fun n => anti.le_of_tendsto ha n
  have lb : ∀ n, (Y n).1 1 ≤ b := fun n => mono.ge_of_tendsto hb n
  have hab : 0 < b - a := by
    have h3 : (Y 0).1 0 < (Y 0).1 1 := (Y 0).2.1 (show (0 : I) < 1 from zero_lt_one)
    linarith [la 0, lb 0]
  have hm : ∀ n t, ((Y n).1 t - a) / (b - a) ∈ I := fun n t =>
    ⟨div_nonneg (by linarith [la n, (Y n).2.1.monotone (show 0 ≤ t from t.2.1)]) hab.le,
      (div_le_one hab).2 (by linarith [lb n, (Y n).2.1.monotone (show t ≤ 1 from t.2.2)])⟩
  refine ⟨fun n t => ⟨_, hm n t⟩, fun n s t hst => ?_, fun n => ?_, fun n t => ?_, ?_, ?_⟩
  · exact Subtype.coe_lt_coe.1 (div_lt_div_of_pos_right (sub_lt_sub_right ((Y n).2.1 hst) _) hab)
  · exact (((Y n).2.2.sub continuous_const).div_const _).subtype_mk _
  · exact Subtype.ext (by show ((Y (n+1)).1 (ι n t) - a) / (b - a) = _; rw [e1])
  · rw [tendsto_subtype_rng]
    have := (ha.sub_const a).div_const (b - a)
    rw [sub_self, zero_div] at this; exact this
  · rw [tendsto_subtype_rng]
    have := (hb.sub_const a).div_const (b - a)
    rw [div_self hab.ne'] at this; exact this

end IGBlueprint.Lib.N49_2Fin
