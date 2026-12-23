import IGBlueprint.Lib.N79_1FogeoPsh
import IGBlueprint.Lib.N79_1FogeoCnv

/-!
# `GeoStep` of 79.1, part 4: the second line read in the cover of the disc

`cov e F b r`: the point of the closed half plane which the cover map sends to `b r`, reached from the open side. `lift`: after the last closing time it is
continuous, and it is a uniform limit of paths in the open half plane which avoid the sheets of a given earlier part of `b`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N54_2Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)

variable {e : PlaneRay} {b : ℝ → ℂ} {F : Flattening} {S : Set ℝ}

theorem exp_deck (j : ℤ) (z : ℂ) : cexp (deck j z) = cexp z := by
  rw [show deck j z = z + j * (2 * π * I) by simp only [deck, fullTurn]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A logarithm of a point of the stub is on a sheet. -/
theorem sheet_of (he : Fine e) {z : ℂ} (hz : cexp z ∈ e.trace 1) : ∃ j : ℤ, ∃ s ≤ 1, deck j (e.tipLog s) = z := by
  rcases hz with h | ⟨s, hs, h⟩
  · exact absurd h (Complex.exp_ne_zero _)
  · rw [← he.exp s] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.symm
    refine ⟨n, s, hs, ?_⟩
    rw [hn]; simp only [deck, fullTurn]; push_cast; ring

theorem low_or_high (he : Fine e) {z : ℂ} (hz : cexp z ∈ e.trace 1) : Low e.tipLog b S z ∨ High e.tipLog b S z := by
  obtain ⟨j, s, hs, h⟩ := sheet_of he hz
  rcases le_or_gt j 0 with hj | hj
  · exact Or.inl (Or.inl ⟨j, hj, s, hs, h⟩)
  · exact Or.inr (Or.inl ⟨j, hj, s, hs, h⟩)

theorem on_trace (he : Fine e) {j : ℤ} {s : ℝ} (hs : s ≤ 1) {z : ℂ} (h : deck j (e.tipLog s) = z) : cexp z ∈ e.trace 1 := by
  rw [← h, exp_deck, he.exp]; exact Or.inr ⟨s, hs, rfl⟩

theorem far_out (hg : e.generated) {z : ℂ} (hz : 3 < z.re) : cexp z ∈ e.exterior 1 := by
  refine N21_3Fin.norm_exterior hg ?_
  rw [Complex.norm_exp]
  have h1 : (4 : ℝ) < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_one_gt_d9]
  calc 4 * Real.exp 1 < Real.exp 2 * Real.exp 1 := mul_lt_mul_of_pos_right h1 (Real.exp_pos 1)
    _ = Real.exp 3 := by rw [← Real.exp_add]; norm_num
    _ < Real.exp z.re := Real.exp_lt_exp.2 hz

/-- The times after which `b` passes no closing point. -/
def After (e : PlaneRay) (b : ℝ → ℂ) : Set ℝ := {r | ∀ r' ≥ r, ¬ Closing e.tipLog b r'}

/-- **The pushed line is outside the stub.** -/
theorem push_out (he : Fine e) (h : Mid e.tipLog b) (hF : Straight F b) (hS : IsClosed S) {α β : ℝ} (hα : α ∈ After e b)
    (hSα : ∀ s ∈ S, s < α) :
    ∃ m : ℝ → ℝ, Continuous m ∧ (∀ r ∈ Icc α β, (Low e.tipLog b S (b r) → 0 < m r) ∧ (High e.tipLog b S (b r) → m r < 0)) ∧
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ r ∈ Icc α β, ∀ η ∈ Ioc 0 η₀, G F b r (η * m r) ∈ Dm e ∧
        ¬ Low e.tipLog b S (G F b r (η * m r)) ∧ ¬ High e.tipLog b S (G F b r (η * m r)) := by
  obtain ⟨β', hβ', hre⟩ : ∃ β' ≥ max α β, 3 < (b β').re :=
    ((eventually_ge_atTop (max α β)).and (h.lb.hi.eventually (eventually_gt_atTop 3))).exists
  obtain ⟨m, hm, h1, η₁, hη₁, h2⟩ := push h hF hS (α := α) (β := β') fun r hr =>
    h.one_side (fun s hs => (hSα s hs).trans_le hr.1) (hα r hr.1)
  have hc : Continuous fun η : ℝ => (G F b β' (η * m β')).re :=
    Complex.continuous_re.comp ((G_cont h.lb).comp (continuous_const.prodMk (continuous_id.mul continuous_const)))
  have h3 : ∀ᶠ η in 𝓝 (0 : ℝ), 3 < (G F b β' (η * m β')).re :=
    hc.continuousAt.eventually (lt_mem_nhds (by simpa [G_zero] using hre))
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
  have hαβ' : α ≤ β' := (le_max_left _ _).trans hβ'
  refine ⟨m, hm, fun r hr => h1 r ⟨hr.1, hr.2.trans ((le_max_right _ _).trans hβ')⟩, min η₁ (ε / 2), lt_min hη₁ (half_pos hε), fun r hr η hη => ?_⟩
  have e1 : η ∈ Ioc 0 η₁ := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have hr' : r ∈ Icc α β' := ⟨hr.1, hr.2.trans ((le_max_right _ _).trans hβ')⟩
  refine ⟨?_, h2 r hr' η e1⟩
  have hP : IsPreconnected ((fun r => cexp (G F b r (η * m r))) '' Icc α β') :=
    isPreconnected_Icc.image _ (Complex.continuous_exp.comp
      ((G_cont h.lb).comp (continuous_id.prodMk (continuous_const.mul hm)))).continuousOn
  refine outside_of hP ?_ ⟨β', ⟨hαβ', le_rfl⟩, rfl⟩ (far_out he.gen (h4 ?_)) ⟨r, hr', rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ ht
    rcases low_or_high (S := S) (b := b) he ht with h5 | h5
    · exact (h2 x hx η e1).1 h5
    · exact (h2 x hx η e1).2 h5
  · rw [Real.dist_eq, sub_zero, abs_of_pos hη.1]
    linarith [hη.2.trans (min_le_right _ _)]

open Classical in
/-- The side from which `b r` is reached. -/
def sgn (e : PlaneRay) (b : ℝ → ℂ) (r : ℝ) : ℝ := if High e.tipLog b ∅ (b r) then -1 else 1

/-- The second line in the cover of the disc. -/
def cov (e : PlaneRay) (F : Flattening) (b : ℝ → ℂ) (r : ℝ) : ℂ := limUnder (𝓝[>] (0 : ℝ)) fun x => psi e (G F b r (sgn e b r * x))

theorem Low.mono {a : ℝ → ℂ} {S' : Set ℝ} (hS : S ⊆ S') {z : ℂ} (h : Low a b S z) : Low a b S' z :=
  h.imp id fun ⟨j, hj, s, hs, e⟩ => ⟨j, hj, s, hS hs, e⟩
theorem High.mono {a : ℝ → ℂ} {S' : Set ℝ} (hS : S ⊆ S') {z : ℂ} (h : High a b S z) : High a b S' z :=
  h.imp id fun ⟨j, hj, s, hs, e⟩ => ⟨j, hj, s, hS hs, e⟩

/-- **The lift of the second line, with paths inside.** -/
theorem lift (he : Fine e) (h : Mid e.tipLog b) (hF : Straight F b) (hS : IsClosed S) {α β : ℝ} (hα : α ∈ After e b)
    (hSα : ∀ s ∈ S, s < α) :
    ∃ (Γ : ℝ × ℝ → ℂ) (η₀ : ℝ), 0 < η₀ ∧ ContinuousOn Γ (Icc α β ×ˢ Icc 0 η₀) ∧
      (∀ r ∈ Icc α β, Γ (r, 0) = cov e F b r ∧ Vis e 1 (cov e F b r) ∧ Psi e 1 (cov e F b r) = b r) ∧
      ∀ r ∈ Icc α β, ∀ η ∈ Ioc 0 η₀, Γ (r, η) ∈ H ∧ ¬ Low e.tipLog b S (Psi e 1 (Γ (r, η))) ∧ ¬ High e.tipLog b S (Psi e 1 (Γ (r, η))) ∧
        ∀ s, s ≠ r → Psi e 1 (Γ (r, η)) ≠ b s := by
  obtain ⟨m, hm, hms, η₀, hη₀, hD⟩ := push_out he h hF hS (β := β) hα hSα
  set A : Set (ℝ × ℝ) := Icc α β ×ˢ Ioc 0 η₀ with hA
  set z : ℝ × ℝ → ℂ := fun q => G F b q.1 (q.2 * m q.1) with hz
  have hzc : Continuous z := (G_cont h.lb).comp (continuous_fst.prodMk (continuous_snd.mul (hm.comp continuous_fst)))
  have hzD : ∀ q ∈ A, z q ∈ Dm e := fun q hq => (hD q.1 hq.1 q.2 hq.2).1
  have hcl : Icc α β ×ˢ Icc 0 η₀ ⊆ closure A := by
    rw [hA, closure_prod_eq, closure_Ioc hη₀.ne]
    exact prod_mono subset_closure le_rfl
  have hAc : Convex ℝ A := (convex_Icc _ _).prod (convex_Ioc _ _)
  have hlim : ∀ q ∈ Icc α β ×ˢ Icc 0 η₀, ∃ y, Tendsto (fun q => psi e (z q)) (𝓝[A] q) (𝓝 y) ∧ Vis e 1 y ∧ Psi e 1 y = z q := by
    intro q hq
    have : (𝓝[A] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hq)
    refine conv he.gen (fun U hU => ?_) (hzc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin hzc.continuousOn hzD
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hU
    exact ⟨ball q ε ∩ A, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hε)) self_mem_nhdsWithin, h1, ((convex_ball q ε).inter hAc).isPreconnected⟩
  choose! Γ hΓ hΓv hΓp using hlim
  have hext : ∀ q ∈ Icc α β ×ˢ Icc 0 η₀, extendFrom A (fun q => psi e (z q)) q = Γ q := fun q hq => extendFrom_eq (hcl hq) (hΓ q hq)
  have hsub : ∀ {r η}, r ∈ Icc α β → η ∈ Ioc 0 η₀ → ((r, η) : ℝ × ℝ) ∈ A := fun h1 h2 => ⟨h1, h2⟩
  have hin : ∀ q ∈ A, Γ q = psi e (z q) := fun q hq => by
    have : (𝓝[A] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hq)
    exact tendsto_nhds_unique (hΓ q ⟨hq.1, Ioc_subset_Icc_self hq.2⟩)
      (((psi_cont he.gen (hzD q hq)).tendsto.comp hzc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  refine ⟨Γ, η₀, hη₀, (continuousOn_extendFrom hcl fun q hq => ⟨_, hΓ q hq⟩).congr fun q hq => (hext q hq).symm, fun r hr => ?_, fun r hr η hη => ?_⟩
  · have hq : ((r, 0) : ℝ × ℝ) ∈ Icc α β ×ˢ Icc 0 η₀ := ⟨hr, le_rfl, hη₀.le⟩
    have hz0 : z (r, 0) = b r := by simp only [hz, zero_mul]; exact G_zero r
    have hp := hΓp _ hq
    rw [hz0] at hp
    have key : Tendsto (fun x => psi e (G F b r (sgn e b r * x))) (𝓝[>] (0 : ℝ)) (𝓝 (Γ (r, 0))) := by
      have hside : (m r ≠ 0 ∧ sgn e b r * |m r| = m r) ∨ b r ∈ Dm e := by
        by_cases h1 : High e.tipLog b ∅ (b r)
        · have h2 := (hms r hr).2 (h1.mono (empty_subset _))
          left; refine ⟨h2.ne, ?_⟩
          rw [sgn, ite_eq_left h1, abs_of_neg h2]; ring
        by_cases h2 : Low e.tipLog b ∅ (b r)
        · have h3 := (hms r hr).1 (h2.mono (empty_subset _))
          left; refine ⟨h3.ne', ?_⟩
          rw [sgn, ite_eq_right h1, abs_of_pos h3]; ring
        · right
          by_contra h3
          have h4 := im_zero_of he.gen (hΓv _ hq) (by rw [hp]; exact h3)
          have h5 := hΓv _ hq
          rw [← h4] at h5 hp
          have h6 := real_trace he.gen h5
          rw [hp] at h6
          exact (low_or_high (S := ∅) (b := b) he h6).elim h2 h1
      rcases hside with ⟨h1, h2⟩ | h1
      · have h3 : Tendsto (fun x : ℝ => ((r, x / |m r|) : ℝ × ℝ)) (𝓝[>] (0 : ℝ)) (𝓝[A] (r, 0)) := by
          have h4 : 0 < |m r| := abs_pos.2 h1
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Tendsto (fun x : ℝ => ((r, x / |m r|) : ℝ × ℝ)) (𝓝 0) (𝓝 (r, 0 / |m r|)) :=
              (continuous_const.prodMk (continuous_id.div_const _)).tendsto 0
            rw [zero_div] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η₀ * |m r| by positivity)] with x hx
            exact ⟨hr, div_pos hx.1 h4, (div_le_iff₀ h4).2 hx.2.le⟩
        refine ((hΓ _ hq).comp h3).congr fun x => ?_
        show psi e (G F b r (x / |m r| * m r)) = _
        congr 2
        have h4 : |m r| ≠ 0 := abs_ne_zero.2 h1
        rw [div_mul_eq_mul_div, div_eq_iff h4, mul_assoc, mul_comm x |m r|, ← mul_assoc, h2, mul_comm]
      · have h2 : psi e (b r) = Γ (r, 0) := by
          rw [← hp]; exact psi_Psi he.gen (im_pos_of he.gen (hΓv _ hq) (by rw [hp]; exact h1))
        have h3 : Tendsto (fun x : ℝ => G F b r (sgn e b r * x)) (𝓝[>] (0 : ℝ)) (𝓝 (b r)) := by
          have : Tendsto (fun x : ℝ => G F b r (sgn e b r * x)) (𝓝 0) (𝓝 (G F b r (sgn e b r * 0))) :=
            ((G_cont h.lb).comp (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto 0
          rw [mul_zero, G_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        rw [← h2]
        exact (psi_cont he.gen h1).tendsto.comp h3
    have h1 : cov e F b r = Γ (r, 0) := key.limUnder_eq
    rw [h1]
    exact ⟨rfl, hΓv _ hq, hp⟩
  · have hq := hsub hr hη
    have h1 := psi_mem he.gen (hzD _ hq)
    rw [hin _ hq, h1.2]
    exact ⟨h1.1, (hD r hr η hη).2.1, (hD r hr η hη).2.2, fun s hs h2 => hs (G_off hF h2).symm⟩

end IGBlueprint.Lib.N79_1Fogeo
