import IGBlueprint.Lib.N27_6FinPth
import IGBlueprint.Lib.N27_6FinDefs
import IGBlueprint.Lib.N27_5FinHRRead

/-!
# Node 27.6: the terminal index and the weight of the corridor

`Cut.arc`: the rest of a landing ray is an arc of the tip chart. `Cut.log_turn`: the number of turns of the logarithm is minus
the deck index. `Cut.index`: the terminal index is the number of turns at the wall plus the deck index. `gap_range`: the wall
gap is in the range of 27.6 exactly when the weight is between `crit` and `avoid`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_3K4 (Arc log_read)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

variable {W : WallCollar} {U : Window} {γ : Ray} {s x : ℝ} {o : Opening} {n₀ : ℕ} {A : Set ℂ} {G k₀ Q : ℂ → ℂ}
  {δ x₀ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

/-- The rest of the ray is an arc of the tip chart. -/
theorem Cut.arc (C : Cut W U γ s x) (h : Fine U γ) (hs : s < Ray.endTime U γ n₀) (how : o.a.w = -(γ n₀).U s)
    {v : ℝ → ℂ} (hvc : ContinuousOn v (Alive U γ ∩ Ici s)) (hv0 : v s = 0)
    (hv : ∀ t ∈ Alive U γ, s < t → v t ∈ H ∧ phys ((γ n₀).trace s) o (G (v t)) = posAt U γ t)
    (hinj : InjOn (posAt U γ) (Alive U γ ∩ Ioi s)) {t₁ : ℝ} (h1 : t₁ ∈ Alive U γ) (hst : s < t₁) :
    Arc ((γ n₀).trace s) o G (Alive U γ) (deck 0 ∘ Ray.logPath U γ) v s t₁ := by
  have hg := h.walks.geo n₀
  have hal : ∀ t ≤ t₁, t ∈ Alive U γ := fun t ht => low_alive h1 (mem_Iic.2 ht)
  have hexp : ∀ t ∈ Alive U γ, Complex.exp ((deck 0 ∘ Ray.logPath U γ) t) = posAt U γ t := fun t ht => by
    rw [Function.comp_apply, N29_1.exp_deck, h.walks.exp_logPath ht (h.ne_zero ht)]
  refine ⟨h.logArc 0, hst, h1, fun u hu => ?_, ?_, hvc.mono fun t ht => ⟨hal t ht.2, mem_Ici.2 ht.1⟩, ?_, hv0,
    fun t ht => (hv t (hal t ht.2) ht.1).1, fun t ht => ?_⟩
  · rw [hexp u (hal u (hu.trans hst.le)), (h.walks.read (hu.trans hs.le)).2]
    exact mem_insert_of_mem _ ⟨u, hu, rfl⟩
  · rw [how, capOf_trace hg hs.le, mapOf_trace hg hs.le]
    have h2 : (deck 0 ∘ Ray.logPath U γ) s = (γ n₀).tipLog s := by
      show deck 0 (Ray.logPath U γ s) = _
      rw [(h.walks.read hs.le).1]; simp [deck]
    rw [h2]
    refine N27_1Fin.tipLg_lim (hg.2.2.2 s hs.le).2.1 ?_
    rw [← (h.walks.read hs.le).2]; exact h.ne_zero C.mem
  · have key : ∀ a ∈ Icc s t₁, ∀ b ∈ Icc s t₁, v a = v b → s < a → a = b := fun a ha b hb he hsa => by
      obtain ⟨j1, j2⟩ := hv a (hal a ha.2) hsa
      rcases eq_or_lt_of_le hb.1 with h3 | h3
      · rw [he, ← h3, hv0] at j1
        exact absurd j1 (by rw [N27_1Fin.mem_H]; simp)
      · obtain ⟨-, k2⟩ := hv b (hal b hb.2) h3
        rw [he, k2] at j2
        exact hinj ⟨hal a ha.2, hsa⟩ ⟨hal b hb.2, h3⟩ j2.symm
    intro a ha b hb he
    rcases eq_or_lt_of_le ha.1 with h3 | h3
    · rcases eq_or_lt_of_le hb.1 with h4 | h4
      · rw [← h3, ← h4]
      · exact (key b hb a ha he.symm h4).symm
    · exact key a ha b hb he h3
  · rw [hexp t (hal t ht.2)]; exact (hv t (hal t ht.2) ht.1).2.symm

/-- After its cut the ray is simple. -/
theorem Cut.simple (C : Cut W U γ s x) (h : Fine U γ) (hW : bankChart (points U) W.r W.f)
    (hbc : ContinuousOn W.branch (halfDisk W.r)) (hba : ∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) :
    InjOn (posAt U γ) (Alive U γ ∩ Ioi s) := by
  have key : ∀ a ∈ Alive U γ ∩ Ioi s, ∀ b ∈ Alive U γ ∩ Ioi s, posAt U γ a = posAt U γ b → a ≤ b → a = b :=
    fun a ha b hb he hab => simple_coll h hW hbc hba hb.1 (fun t ht => C.inn t (low_alive hb.1 ht.2)
      ((le_of_lt (mem_Ioi.1 ha.2)).trans ht.1)) hab he
  intro a ha b hb he
  rcases le_total a b with h1 | h1
  · exact key a ha b hb he h1
  · exact (key b hb a ha he.symm h1).symm

/-- **The turns of the logarithm.** -/
theorem Cut.log_turn (D : CorW ((γ n₀).trace s) o W x₀ A G k₀ Q δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {j : ℤ} {v : ℝ → ℂ}
    {t₁ : ℝ} (hA : Arc ((γ n₀).trace s) o G (Alive U γ) (deck 0 ∘ Ray.logPath U γ) v s t₁)
    (hp : phys ((γ n₀).trace s) o (G (v t₁)) = posAt U γ t₁)
    (hj : (deck j (Ray.logPath U γ t₁)).im = W.branch (W.inv (posAt U γ t₁))) {n₂ : ℤ}
    (h2 : ∀ u ∈ H, phiL ((γ n₀).trace s) ℓ₁ u = ((Real.log ‖phys ((γ n₀).trace s) o (G u)‖ : ℝ) : ℂ) +
      (W.branch (rW ((γ n₀).trace s) o G W u) : ℝ) * Complex.I + n₂ * (2 * π * Complex.I)) : n₂ = -j := by
  have h3 := log_read D.tip L hA t₁ ⟨hA.lt, le_rfl⟩
  have h4 := h2 _ (hA.up t₁ ⟨hA.lt, le_rfl⟩)
  rw [← h3] at h4
  have h5 := congrArg Complex.im h4
  unfold rW at h5
  rw [hp, ← hj] at h5
  simp [deck] at h5
  rw [show fullTurn = 2 * π from rfl] at h5
  have h6 : (0 : ℝ) < 2 * π := by positivity
  have h7 : ((n₂ : ℝ) + j) * (2 * π) = 0 := by linarith
  have h8 : (n₂ : ℝ) + j = 0 := (mul_eq_zero.1 h7).resolve_right h6.ne'
  have h9 : n₂ + j = 0 := by exact_mod_cast h8
  omega

theorem period_turn {p : Seed} : period p.q = chi p.q * fullTurn := by
  unfold period fullTurn; ring

/-- **The range of the gap and of the weight.** -/
theorem gap_range {p : Seed} (hp : 0 < p.q) {w ρ d : ℝ} {j j' n₁ : ℤ} (hj' : j' = n₁ + j) (e : Side)
    (hd : d = (-(0 : ℝ) * p.σ - j * p.r) + j' * period p.q + e.select (-lam p.q) (lam p.q - period p.q) - w)
    (hρ : lam p.q * (1 + ρ) = w - fullTurn * (chi p.q * n₁ + p.A * ((-j : ℤ) : ℝ))) :
    e.sign * d ∈ Ioo (-π * p.σ) (2 * lam p.q - π * p.σ) ↔ ρ ∈ Ioo (crit p.q) (avoid p.q) := by
  have hl := lam_pos' hp
  have h1 := period_eq hp
  have h2 := period_turn (p := p)
  have hσ : p.σ = chi p.q := rfl
  have hr : p.r = (p.A + p.σ) * fullTurn := by
    have : fullTurn ≠ 0 := by unfold fullTurn; positivity
    unfold Seed.A; field_simp; ring
  have h3 : π * chi p.q = (4 - p.q) * lam p.q / 2 := by
    rw [← h1, h2]; unfold fullTurn; ring
  have h4 : d = e.select (-lam p.q) (lam p.q - period p.q) - lam p.q * (1 + ρ) := by
    rw [hd, hρ, hj', hr, h2, hσ]; push_cast; ring
  have a0 : ρ ∈ Ioo (crit p.q) (avoid p.q) ↔ 0 < lam p.q * (4 - p.q / 2 + ρ) ∧ 0 < lam p.q * (p.q / 2 - 2 - ρ) := by
    rw [mul_pos_iff_of_pos_left hl, mul_pos_iff_of_pos_left hl]
    unfold crit avoid
    constructor
    · rintro ⟨a1, a2⟩; constructor <;> linarith
    · rintro ⟨a1, a2⟩; constructor <;> linarith
  rw [a0, h4, hσ, neg_mul, h3, h1]
  cases e
  · rw [show ∀ a b : ℝ, Side.left.select a b = a from fun a b => ite_eq_left rfl]
    simp only [Side.sign, mem_Ioo]
    constructor <;> rintro ⟨a1, a2⟩ <;> constructor <;> linarith
  · rw [show ∀ a b : ℝ, Side.right.select a b = b from fun a b => ite_eq_right (by simp)]
    simp only [Side.sign, mem_Ioo]
    constructor <;> rintro ⟨a1, a2⟩ <;> constructor <;> linarith

end IGBlueprint.Lib.N27_6Fin
