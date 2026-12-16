import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.N4_3Rep

/-!
# Node 17.2: movements of a piece and of the whole curve

Step (d) of the chamber induction (answer `017-2`, §3): movements of a piece `c.part u v`
are movements of `c` inside the window `[u, v]`, and one more movement outside the window
gives `m + 1` movements of `c`.

`W c lo hi δ m`: `m` movements of size `δ` read on `c.run` at monotone times in `[lo, hi]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_2Window

open IGBlueprint IGBlueprint.Lib.N17_2Moves

attribute [local irreducible] sdist

theorem run_eq (c : Curve) (t : ℝ) : c.run t = c.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  split_ifs with h h'
  · rw [projIcc_of_mem zero_le_one h]
  · rw [projIcc_of_le_left zero_le_one h'.le]
    rfl
  · have h1 : 1 ≤ t := by
      by_contra hc
      exact h ⟨not_lt.1 h', (not_le.1 hc).le⟩
    rw [projIcc_of_right_le zero_le_one h1]
    rfl

theorem continuous_run (c : Curve) : Continuous c.run := by
  have e : c.run = fun t => c.rep (projIcc 0 1 zero_le_one t) := funext (run_eq c)
  rw [e]
  exact c.rep.continuous.comp continuous_projIcc

/-- Movements read on `c.run` inside a window. -/
def W (c : Curve) (lo hi δ : ℝ) (m : ℕ) : Prop :=
  ∃ t : Fin (2 * m) → ℝ, Monotone t ∧ (∀ j, lo ≤ t j ∧ t j ≤ hi) ∧
    ∀ i : Fin m, δ ≤ sdist (c.run (t ⟨2 * i.val, by omega⟩)) (c.run (t ⟨2 * i.val + 1, by omega⟩))

theorem W_one {c : Curve} {lo hi a b δ : ℝ} (hlo : lo ≤ a) (hab : a ≤ b) (hhi : b ≤ hi)
    (h : δ ≤ sdist (c.run a) (c.run b)) : W c lo hi δ 1 := by
  refine ⟨fun j => if j.val = 0 then a else b, fun j k hjk => ?_, fun j => ?_, fun i => ?_⟩
  · have hjk' : j.val ≤ k.val := hjk
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hab
    · exfalso; omega
    · exact le_rfl
  · dsimp only
    split_ifs
    · exact ⟨hlo, hab.trans hhi⟩
    · exact ⟨hlo.trans hab, hhi⟩
  · have hi : i.val = 0 := by have := i.isLt; omega
    show δ ≤ sdist (c.run (if 2 * i.val = 0 then a else b))
      (c.run (if 2 * i.val + 1 = 0 then a else b))
    simpa [hi] using h

theorem W_mono {c : Curve} {lo hi lo' hi' δ : ℝ} {m : ℕ} (h : W c lo hi δ m) (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') : W c lo' hi' δ m := by
  obtain ⟨t, ht, hb, hd⟩ := h
  exact ⟨t, ht, fun j => ⟨hlo.trans (hb j).1, (hb j).2.trans hhi⟩, hd⟩

/-- Concatenation of two families of times. -/
def cat {m₁ m₂ : ℕ} (t₁ : Fin (2 * m₁) → ℝ) (t₂ : Fin (2 * m₂) → ℝ) (j : Fin (2 * (m₁ + m₂))) : ℝ :=
  if h : j.val < 2 * m₁ then t₁ ⟨j.val, h⟩ else t₂ ⟨j.val - 2 * m₁, by have := j.isLt; omega⟩

theorem cat_left {m₁ m₂ : ℕ} (t₁ : Fin (2 * m₁) → ℝ) (t₂ : Fin (2 * m₂) → ℝ)
    (j : Fin (2 * (m₁ + m₂))) (k : Fin (2 * m₁)) (hjk : j.val = k.val) : cat t₁ t₂ j = t₁ k := by
  have h : j.val < 2 * m₁ := by have := k.isLt; omega
  unfold cat
  rw [dif_pos h]
  exact congrArg t₁ (Fin.ext hjk)

theorem cat_right {m₁ m₂ : ℕ} (t₁ : Fin (2 * m₁) → ℝ) (t₂ : Fin (2 * m₂) → ℝ)
    (j : Fin (2 * (m₁ + m₂))) (k : Fin (2 * m₂)) (hjk : j.val = 2 * m₁ + k.val) :
    cat t₁ t₂ j = t₂ k := by
  have h : ¬ j.val < 2 * m₁ := by omega
  unfold cat
  rw [dif_neg h]
  exact congrArg t₂ (Fin.ext (by simp only; omega))

theorem W_concat {c : Curve} {lo mid hi δ : ℝ} {m₁ m₂ : ℕ} (hlm : lo ≤ mid) (hmh : mid ≤ hi)
    (h₁ : W c lo mid δ m₁) (h₂ : W c mid hi δ m₂) : W c lo hi δ (m₁ + m₂) := by
  obtain ⟨t₁, ht₁, hb₁, hd₁⟩ := h₁
  obtain ⟨t₂, ht₂, hb₂, hd₂⟩ := h₂
  refine ⟨cat t₁ t₂, fun j k hjk => ?_, fun j => ?_, fun i => ?_⟩
  · have hjk' : j.val ≤ k.val := hjk
    by_cases hj : j.val < 2 * m₁
    · rw [cat_left t₁ t₂ j ⟨j.val, hj⟩ rfl]
      by_cases hk : k.val < 2 * m₁
      · rw [cat_left t₁ t₂ k ⟨k.val, hk⟩ rfl]
        exact ht₁ (Fin.mk_le_mk.2 hjk')
      · rw [cat_right t₁ t₂ k ⟨k.val - 2 * m₁, by have := k.isLt; omega⟩ (by simp only; omega)]
        exact (hb₁ _).2.trans (hb₂ _).1
    · have hk : ¬ k.val < 2 * m₁ := by omega
      rw [cat_right t₁ t₂ j ⟨j.val - 2 * m₁, by have := j.isLt; omega⟩ (by simp only; omega),
        cat_right t₁ t₂ k ⟨k.val - 2 * m₁, by have := k.isLt; omega⟩ (by simp only; omega)]
      exact ht₂ (Fin.mk_le_mk.2 (by omega))
  · by_cases hj : j.val < 2 * m₁
    · rw [cat_left t₁ t₂ j ⟨j.val, hj⟩ rfl]
      exact ⟨(hb₁ _).1, (hb₁ _).2.trans hmh⟩
    · rw [cat_right t₁ t₂ j ⟨j.val - 2 * m₁, by have := j.isLt; omega⟩ (by simp only; omega)]
      exact ⟨hlm.trans (hb₂ _).1, (hb₂ _).2⟩
  · by_cases hi : i.val < m₁
    · rw [cat_left t₁ t₂ _ ⟨2 * i.val, by omega⟩ rfl,
        cat_left t₁ t₂ _ ⟨2 * i.val + 1, by omega⟩ rfl]
      exact hd₁ ⟨i.val, hi⟩
    · have hi' : i.val - m₁ < m₂ := by have := i.isLt; omega
      rw [cat_right t₁ t₂ _ ⟨2 * (i.val - m₁), by omega⟩ (by simp only; omega),
        cat_right t₁ t₂ _ ⟨2 * (i.val - m₁) + 1, by omega⟩ (by simp only; omega)]
      exact hd₂ ⟨i.val - m₁, hi'⟩

/-- Window movements on `[0, 1]` are movements of the curve. -/
theorem Moves_of_W {c : Curve} {δ : ℝ} {m : ℕ} (h : W c 0 1 δ m) : Moves c δ m := by
  obtain ⟨t, ht, hb, hd⟩ := h
  have hrep : Curve.ofRaw c.rep = c := N1_2.ofRaw_rep (N4_3Rep.hasRep c)
  rw [← hrep, Moves_iff]
  refine ⟨fun j => ⟨t j, hb j⟩, fun j k hjk => ht hjk, fun i => ?_⟩
  have := hd i
  rwa [run_eq, run_eq, projIcc_of_mem zero_le_one (hb _),
    projIcc_of_mem zero_le_one (hb _)] at this

/-- Movements of a piece are movements of the curve inside the window. -/
theorem W_of_Moves_part {c : Curve} {u v δ : ℝ} {m : ℕ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (h : Moves (c.part u v) δ m) : W c u v δ m := by
  let p : RawCurve := ⟨fun s => c.run (u + (v - u) * s),
    (continuous_run c).comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩
  have hspec : ∀ s : unitInterval, (Classical.epsilon fun q : RawCurve =>
      ∀ s : unitInterval, q s = (fun x : ℝ => c.run (u + (v - u) * x)) s) s =
      c.run (u + (v - u) * s) :=
    Classical.epsilon_spec (p := fun q : RawCurve =>
      ∀ s : unitInterval, q s = (fun x : ℝ => c.run (u + (v - u) * x)) s) ⟨p, fun _ => rfl⟩
  have hpart : c.part u v = Curve.ofRaw (Classical.epsilon fun q : RawCurve =>
      ∀ s : unitInterval, q s = (fun x : ℝ => c.run (u + (v - u) * x)) s) := rfl
  rw [hpart, Moves_iff] at h
  obtain ⟨t, ht, hd⟩ := h
  have hvu : 0 ≤ v - u := sub_nonneg.2 huv
  refine ⟨fun j => u + (v - u) * t j, fun j k hjk => ?_, fun j => ⟨?_, ?_⟩, fun i => ?_⟩
  · have h1 : ((t j : unitInterval) : ℝ) ≤ t k := ht hjk
    show u + (v - u) * t j ≤ u + (v - u) * t k
    have := mul_le_mul_of_nonneg_left h1 hvu
    linarith
  · exact le_add_of_nonneg_right (mul_nonneg hvu (t j).2.1)
  · have := mul_le_of_le_one_right hvu (t j).2.2
    linarith
  · have := hd i
    rwa [hspec, hspec] at this

/-- **Step (d), piece after the extra movement.** -/
theorem Moves_succ_before {c : Curve} {a b u v δ : ℝ} {m : ℕ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hδ : δ ≤ sdist (c.run a) (c.run b))
    (h : Moves (c.part u v) δ m) : Moves c δ (m + 1) := by
  have h1 : W c 0 u δ 1 := W_one ha hab hbu hδ
  have h2 := W_of_Moves_part (ha.trans (hab.trans hbu)) huv hv h
  have h3 := W_concat (ha.trans (hab.trans hbu)) huv h1 h2
  rw [Nat.add_comm]
  exact Moves_of_W (W_mono h3 le_rfl hv)

/-- **Step (d), piece before the extra movement.** -/
theorem Moves_succ_after {c : Curve} {a b u v δ : ℝ} {m : ℕ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hva : v ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hδ : δ ≤ sdist (c.run a) (c.run b))
    (h : Moves (c.part u v) δ m) : Moves c δ (m + 1) := by
  have h1 := W_of_Moves_part hu huv (hva.trans (hab.trans hb)) h
  have h2 : W c v 1 δ 1 := W_one hva hab hb hδ
  have h3 := W_concat huv (hva.trans (hab.trans hb)) h1 h2
  exact Moves_of_W (W_mono h3 hu le_rfl)

end IGBlueprint.Lib.N17_2Window
