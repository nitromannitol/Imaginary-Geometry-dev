import IGBlueprint.Lib.N11_4SqfSid
import IGBlueprint.Lib.N11_4SqbPln

/-! # Node 11.4, the middle of a walk, `EdgeStep`: the feet of the gates

`feet`: a gate of a chord has two feet on the line; what is left of the domain when it is shut sees no point of the line between them (a gate which does not hide the
end), or only such points (a gate which hides it). `last_in`: the last domain of a chain is left by every gate of the state. `seen_line`: each boundary point of the
last domain on the old boundary is on the line, at one place which all gates leave. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sqa
open IGBlueprint.Lib.N14_1FinTrcFwd (half_cases)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

/-- The place `r` is left by the gate with feet at `a`, `b`. -/
def Leaves (far : Bool) (a b r : ℝ) : Prop :=
  if far then (a ≤ r ∧ r ≤ b) ∨ (b ≤ r ∧ r ≤ a) else ¬((a < r ∧ r < b) ∨ (b < r ∧ r < a))

theorem prm_lin {x : ℝ} (h : |x| < 1) : prm (x / (1 - |x|)) = x := by
  have e := lin_prm (x / (1 - |x|))
  by_contra ne
  have h1 : lin (prm (x / (1 - |x|))) = lin x := e.trans (lin_in h).symm
  rw [lin_in (prm_lt _), lin_in h] at h1
  have h2 : ((_ : ℝ) : ℂ) = _ := OnePoint.coe_injective h1
  rcases lt_or_gt_of_ne ne with j | j
  · exact (lin_mono (prm_lt _) h j).ne (by exact_mod_cast h2)
  · exact (lin_mono h (prm_lt _) j).ne' (by exact_mod_cast h2)

theorem leaves_sgn (σ : Side) {far : Bool} {a b r : ℝ} (h : Leaves far a b r) : Leaves far (σ.sign * a) (σ.sign * b) (σ.sign * r) := by
  cases σ
  · unfold Leaves at h ⊢
    simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff, neg_lt_neg_iff]
    split_ifs at h ⊢
    · exact h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩
    · exact fun k => h (k.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩)
  · simpa [Side.sign] using h

/-- **The feet of a gate.** -/
theorem feet {d : ChordData} (hd : d.good) {far : Bool} {δ : ℝ} {g : ℂ → Sph} (hc : Cuts far δ d g) (σ : Side) {O : Region} (hO : O ⊆ frontOf d.region g ∪ g '' rect) :
    ∃ a b : ℝ, |a| < 1 ∧ |b| < 1 ∧ d.f (lin (σ.sign * a)) = g ⟨4, 0⟩ ∧ d.f (lin (σ.sign * b)) = g ⟨4, 1⟩ ∧ (far = false → 0 < a * b) ∧ (far = true → a * b < 0) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, lin x ∈ closure (half ∩ d.f ⁻¹' O) → Leaves far a b (σ.sign * x) := by
  obtain ⟨G, L, ge, -⟩ := exists_lg hd hc
  have e : ∀ z ∈ long, d.f (G z) = g z := ge
  have fe := (front_eq hd L ge).1
  have m00 : (⟨0, 0⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  have m01 : (⟨0, 1⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  have m40 : (⟨4, 0⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  have m41 : (⟨4, 1⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  obtain ⟨a₀, a₀0, ea₀⟩ := L.line _ m00 (.inl rfl)
  obtain ⟨b₀, b₀0, eb₀⟩ := L.line _ m01 (.inr rfl)
  obtain ⟨a, a0, ea⟩ := L.line _ m40 (.inl rfl)
  obtain ⟨b, b0, eb⟩ := L.line _ m41 (.inr rfl)
  have h0 : pt 0 ∈ closure (Fr G) := fe ▸ hc.front
  have hp : pole ∈ closure (Fr G) ↔ far = false := fe ▸ hc.side
  have fs := L.far_sign a₀0 b₀0 ea₀ eb₀ h0 hp
  have sa := L.sign (.inl rfl) four_zero four_four ea₀ ea
  have sb := L.sign (.inr rfl) four_zero four_four eb₀ eb
  have s1 : far = false → 0 < a * b := fun k => by
    have := mul_pos (mul_pos sa sb) (fs.1 k)
    have e1 : a₀ * a * (b₀ * b) * (a₀ * b₀) = (a₀ * b₀) ^ 2 * (a * b) := by ring
    rw [e1] at this
    exact pos_of_mul_pos_right this (sq_nonneg _)
  have s2 : far = true → a * b < 0 := fun k => by
    have := mul_neg_of_pos_of_neg (mul_pos sa sb) (fs.2 k)
    have e1 : a₀ * a * (b₀ * b) * (a₀ * b₀) = (a₀ * b₀) ^ 2 * (a * b) := by ring
    rw [e1] at this
    exact neg_of_mul_neg_right this (sq_nonneg _)
  have hs : half ∩ d.f ⁻¹' O ⊆ sht G := by
    rintro q ⟨hq, hqO⟩
    rcases hO hqO with k | ⟨w, hw, k⟩
    · exact .inl (fe ▸ ⟨hq, k⟩)
    · refine .inr ⟨w, hw, ?_⟩
      exact hd.2.1.1.2.2.1.injOn (L.up w (rect_strip hw)) hq ((e w (rect_sub_long hw)).trans k)
  have pr : ∀ u v : ℝ, prm u * prm v = u * v / ((1 + |u|) * (1 + |v|)) := fun u v => by unfold prm; rw [div_mul_div_comm]
  have ds : ∀ u v : ℝ, 0 < (1 + |u|) * (1 + |v|) := fun u v => by positivity
  have sg : ∀ x : ℝ, |σ.sign * x| = |x| := fun x => by cases σ <;> simp [Side.sign]
  have sp : σ.sign * prm a * (σ.sign * prm b) = prm a * prm b := by cases σ <;> simp [Side.sign]
  refine ⟨σ.sign * prm a, σ.sign * prm b, by rw [sg]; exact prm_lt a, by rw [sg]; exact prm_lt b, by rw [sgq, lin_prm, ← ea, e _ m40], by rw [sgq, lin_prm, ← eb, e _ m41],
    fun k => by rw [sp, pr]; exact div_pos (s1 k) (ds _ _), fun k => by rw [sp, pr]; exact div_neg_of_neg_of_pos (s2 k) (ds _ _), fun x hx hxc => leaves_sgn σ ?_⟩
  have hx2 := closure_mono hs hxc
  cases hfar : far
  · by_cases h1 : |x| < 1
    · rw [lin_in h1] at hx2
      have h3 := near_line L ea eb (hp.2 hfar) hx2
      unfold Leaves
      rw [ite_eq_right (by simp)]
      refine fun k => h3 ?_
      rw [← prm_lin h1] at k
      exact k.imp (And.imp prm_mono.lt_iff_lt.1 prm_mono.lt_iff_lt.1) (And.imp prm_mono.lt_iff_lt.1 prm_mono.lt_iff_lt.1)
    · have h4 : x = 1 ∨ x = -1 := by
        have := le_antisymm (abs_le.2 hx) (not_lt.1 h1)
        rcases abs_cases x with ⟨k, -⟩ | ⟨k, -⟩
        · left; linarith
        · right; linarith
      have la := abs_lt.1 (prm_lt a)
      have lb := abs_lt.1 (prm_lt b)
      unfold Leaves
      rw [ite_eq_right (by simp)]
      rcases h4 with rfl | rfl <;> rintro (⟨k, k'⟩ | ⟨k, k'⟩) <;> linarith
  · have F := far_line L ea eb h0 (s2 hfar)
    have h1 : |x| < 1 := by
      by_contra h1
      rw [lin_out h1] at hx2; exact F.1 hx2
    rw [lin_in h1] at hx2
    unfold Leaves
    rw [ite_eq_left rfl, ← prm_lin h1]
    exact (F.2 _ hx2).imp (And.imp (prm_mono.le_iff_le.2) (prm_mono.le_iff_le.2)) (And.imp (prm_mono.le_iff_le.2) (prm_mono.le_iff_le.2))

variable {N : ℕ} {B δ H : ℝ} {g : Fin 3 → Key × Key → ℂ → Sph} {E : Fin 3 → Pt → Comparison 1}

/-- The last domain lies in what every gate of the state leaves of the domain. -/
theorem last_in (c : N11_4Scw.Chain Φ N₀ B₀ N B δ g E) (hz : Rdy Φ N₀ B₀ z) {j : Fin 3} (hj : Act j z) :
    (E 2 z).alt.d.region ⊆ frontOf z.d.region (g j (key Φ z)) ∪ g j (key Φ z) '' rect ∧ (E 2 z).alt.d.region ⊆ z.d.region := by
  have St : ∀ j, Act j z → Stp (g j (key Φ z)) (E j z) := fun j hj => stp (c.valid z hz j hj) (c.shut z hz j hj)
  have a1 : Act 1 z := fun h => by simp at h
  have a2 : Act 2 z := fun h => by simp at h
  have one : ∀ j, Act j z → (E j z).before.d.region ⊆ z.d.region → (E j z).alt.d.region ⊆ frontOf z.d.region (g j (key Φ z)) ∪ g j (key Φ z) '' rect := fun j hj h => by
    rw [(St j hj).region]
    exact union_subset_union_left _ (N11_4Sqb.front_mono h)
  have b1 : (E 1 z).before.d.region ⊆ z.d.region := by
    by_cases hf : z.μ = .fresh
    · have h1 := c.dom z hz
      rw [ite_eq_left hf] at h1
      rw [← c.next₀ z hz hf, ← h1]
      exact (St 0 fun _ => hf).sub
    · have h1 := c.dom z hz
      rw [ite_eq_right hf] at h1
      rw [h1]
  have s2 : (E 2 z).alt.d.region ⊆ (E 1 z).alt.d.region := by rw [c.next₁ z hz]; exact (St 2 a2).sub
  have b2 : (E 2 z).before.d.region ⊆ z.d.region := by rw [← c.next₁ z hz]; exact (St 1 a1).sub.trans b1
  refine ⟨?_, (St 2 a2).sub.trans b2⟩
  fin_cases j
  · have hf : z.μ = .fresh := hj rfl
    have h1 := c.dom z hz
    rw [ite_eq_left hf] at h1
    have h2 := one 0 hj (by rw [h1])
    refine Subset.trans ?_ h2
    rw [c.next₀ z hz hf]
    exact s2.trans (St 1 a1).sub
  · exact s2.trans (one 1 hj b1)
  · exact one 2 hj b2

/-- A boundary point of the last domain which is not in the domain of the state is seen at one place of the line. -/
theorem seen_line {d : ChordData} (hd : d.good) {O : Region} (hO : O ⊆ d.region) {q : Sph} (hq : q ∈ closure O) (hn : q ∉ d.region) :
    ∃ x ∈ Icc (-1 : ℝ) 1, q = d.f (lin x) ∧ lin x ∈ closure (half ∩ d.f ⁻¹' O) := by
  set U := half ∩ d.f ⁻¹' O with hU
  have hUc : closure U ⊆ closure half := closure_mono inter_subset_left
  have h1 : closure O ⊆ d.f '' closure U := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn (hd.2.1.2.mono hUc)).isClosed
    intro p hp
    obtain ⟨w, hw, rfl⟩ := hO hp
    exact ⟨w, subset_closure ⟨hw, hp⟩, rfl⟩
  obtain ⟨p, hp, rfl⟩ := h1 hq
  have hp' : p ∉ half := fun k => hn ⟨p, k, rfl⟩
  rcases half_cases (hUc hp) with k | rfl | ⟨v, rfl⟩
  · exact absurd k hp'
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, by rw [lin_one], by rwa [lin_one]⟩
  · have := abs_lt.1 (prm_lt v)
    exact ⟨prm v, ⟨this.1.le, this.2.le⟩, by rw [lin_prm], by rwa [lin_prm]⟩

end IGBlueprint.Lib.N11_4Sqf
