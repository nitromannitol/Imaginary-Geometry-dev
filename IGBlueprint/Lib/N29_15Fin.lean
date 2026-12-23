import IGBlueprint.S29SpacingData
import IGBlueprint.Lib.N29_15FinPair
import IGBlueprint.Lib.N29_15FinNum
import IGBlueprint.Lib.N29_1RadialInterior
import IGBlueprint.Lib.N28_1Fin

/-!
# Node 29.15: equally spaced rays in one period

`one_simple`, `one_not_simple`: a single ray is simple if and only if its weight is at least the threshold. `separated`:
if the spacing is at least the threshold, then almost surely all rays are simple and pairwise disjoint. `not_separated`:
if it is smaller, then almost surely the single ray has a loop (`n = 1`) or the first two rays meet (`n ≥ 2`).
`n29_15`: the statement of the node, without hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_15Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {h : Ω → PlaneField}

/-- The limit path of one sampled ray. -/
theorem one_ray (hp : p.good) (hk : p.q < 4) {θ : ℝ} {γ : Ω → Ray} (hs : RaySample (.plane p.r) p P 0 θ h γ)
    {Q : PlaneRay → Prop} (hQ : ∀ᵐ e ∂p.rayLaw, Q e) :
    ∀ᵐ x ∂P, ∃ e, Nice e ∧ Fine e ∧ Q e ∧ Ray.limitPath ⊤ 0 (γ x) = whole e := by
  obtain ⟨-, -, hray⟩ := hs
  rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)] at hray
  obtain ⟨e, ⟨hem, hel⟩, he⟩ := hray
  have h1 := N28_4Fin.Rk.ae_entrance_fst hp ((ae_ray_nice hp hk).and hQ)
  rw [← hel] at h1
  filter_upwards [he, ae_of_ae_map hem h1] with x ⟨i, _, h2⟩ h3
  exact ⟨e x, h3.1.1, h3.1.2, h3.2, by rw [h2]; exact limit_whole h3.1.1 i⟩

theorem one_simple (hp : p.good) (hk : p.q < 4) {θ : ℝ} {γ : Ω → Ray} (hs : RaySample (.plane p.r) p P 0 θ h γ)
    (hr : avoid p.q ≤ p.ρ) : ∀ᵐ x ∂P, (Ray.limitPath ⊤ 0 (γ x)).Simple := by
  filter_upwards [one_ray hp hk hs (N29_1.ae_injective_rayLaw_of_avoid hp hk hr)] with x ⟨e, h1, h2, h3, h4⟩
  rw [h4]; exact (simple_iff h1 h2).2 h3

theorem one_not_simple (hp : p.good) (hk : p.q < 4) {θ : ℝ} {γ : Ω → Ray} (hs : RaySample (.plane p.r) p P 0 θ h γ)
    (hr : p.ρ < avoid p.q) : ∀ᵐ x ∂P, ¬ (Ray.limitPath ⊤ 0 (γ x)).Simple := by
  obtain ⟨⟨Z, -, hZ⟩, -⟩ := N28_1Fin.n28_1_of p hp hk hr
  have hQ : ∀ᵐ e ∂p.rayLaw, ¬ Function.Injective e.η := hZ.mono fun e he hi => by
    obtain ⟨s, u, -, hc, -⟩ := he.1 0
    exact hc.1.ne (hi hc.2.1)
  filter_upwards [one_ray hp hk hs hQ] with x ⟨e, h1, h2, h3, h4⟩
  rw [h4]; exact fun h5 => h3 ((simple_iff h1 h2).1 h5)

variable {n : ℕ} {t : ℝ} {γ : Ω → Fin n → Ray}

/-- The angles. -/
def ang (p : Seed) (n : ℕ) (t : ℝ) (i : Fin n) : ℝ := t + i.val * p.r / (n * p.σ)

theorem ang_gap (hσ : 0 < p.σ) (hn : 0 < n) (i j : Fin n) :
    (ang p n t j - ang p n t i) * p.σ = ((j.val : ℝ) - i.val) * (p.r / n) := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold ang
  field_simp
  ring

/-- Two rays of the family. -/
theorem sub_pair (hg : RayFamily (.plane p.r) p P (fun _ => 0) (ang p n t) h γ) {i j : Fin n} (hij : i ≠ j) :
    ∃ (θ : Fin 2 → ℝ) (δ : Ω → Fin 2 → Ray), conicPair p P θ h δ ∧ θ 0 = ang p n t i ∧ θ 1 = ang p n t j ∧
      (∀ x, δ x 0 = γ x i) ∧ ∀ x, δ x 1 = γ x j := by
  refine ⟨ang p n t ∘ ![i, j], fun x k => γ x (![i, j] k), N29_2.rayFamily_precomp hg ![i, j] fun a b hab => ?_,
    rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hij | exact absurd hab.symm hij

theorem gap_in (hp : p.good) {i j : Fin n} (hij : i < j) :
    ((j.val : ℝ) - i.val) * (p.r / n) ∈ Icc (p.r / n) (p.r - p.r / n) := by
  have hr := N21_3Fin.r_pos hp
  have h1 : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h2 : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  have h3 : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have h4 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have h5 : 0 < p.r / n := div_pos hr h1
  have h6 : p.r = n * (p.r / n) := by field_simp
  constructor
  · nlinarith
  · rw [show p.r - p.r / n = (n - 1) * (p.r / n) by rw [sub_one_mul, ← h6]]
    exact mul_le_mul_of_nonneg_right (by linarith) h5.le

theorem gap_period (hp : p.good) (hσ : 0 < p.σ) {i j : Fin n} (hij : i < j) :
    ang p n t j - ang p n t i ∈ Ioo 0 (p.r / p.σ) := by
  have h1 : (0 : ℝ) < p.r / n := div_pos (N21_3Fin.r_pos hp) (by exact_mod_cast i.pos)
  have h2 := gap_in hp hij
  rw [← ang_gap (t := t) hσ i.pos i j] at h2
  exact ⟨pos_of_mul_pos_left (h1.trans_le h2.1) hσ.le, (lt_div_iff₀ hσ).2 (h2.2.trans_lt (by linarith))⟩

/-- **Large spacing.** -/
theorem separated (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) (ang p n t) h γ) (hs : p.q * lam p.q / 2 ≤ p.r / n) :
    ∀ᵐ x ∂P, separatedRays (γ x) := by
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have h1 : ∀ i, ∀ᵐ x ∂P, (Ray.limitPath ⊤ 0 (γ x i)).Simple := fun i => by
    refine one_simple hp hk (hg.2.2.2.1 i) ?_
    rw [rho_eq hf, avoid_iff hf]
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
    exact hs.trans (div_le_self (N21_3Fin.r_pos hp).le h2)
  have h2 : ∀ i j : Fin n, ∀ᵐ x ∂P, i < j → (Ray.limitPath ⊤ 0 (γ x i)).Simple → (Ray.limitPath ⊤ 0 (γ x j)).Simple →
      Disjoint (Ray.limitPath ⊤ 0 (γ x i)).openTrace (Ray.limitPath ⊤ 0 (γ x j)).openTrace := by
    intro i j
    by_cases hij : i < j
    swap
    · exact ae_of_all _ fun x h => absurd h hij
    have h3 := gap_in hp hij
    obtain ⟨θ, δ, hc, e0, e1, d0, d1⟩ := sub_pair hg hij.ne
    have h4 := pair_apart hp hk hσ hc (by rw [e0, e1]; exact gap_period hp hσ hij)
      (by rw [e0, e1, ang_gap hσ i.pos, avoid_iff hf]; exact hs.trans h3.1)
      (by rw [e0, e1, ang_gap hσ i.pos, avoid_iff hf]; linarith [h3.2])
    filter_upwards [h4] with x h5 _
    rw [d0, d1] at h5
    exact h5
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun i => ae_all_iff.2 (h2 i)] with x h3 h4
  refine ⟨h3, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h5 | h5
  · exact h4 i j h5 (h3 i) (h3 j)
  · exact (h4 j i h5 (h3 j) (h3 i)).symm

/-- **Small spacing.** -/
theorem not_separated (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hn : 1 ≤ n)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) (ang p n t) h γ) (hs : p.r / n < p.q * lam p.q / 2) :
    ∀ᵐ x ∂P, ¬ separatedRays (γ x) := by
  have hf : flowing p.q := ⟨hp.1, hk⟩
  rcases hn.eq_or_lt with h1 | h1
  · subst h1
    have h2 : p.ρ < avoid p.q := by
      rw [← not_le, rho_eq hf, avoid_iff hf, not_le]
      simpa using hs
    filter_upwards [one_not_simple hp hk (hg.2.2.2.1 0) h2] with x h3 h4
    exact h3 (h4.1 0)
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, h1⟩
    have hij : i < j := show (0 : ℕ) < 1 from one_pos
    have h2 : ((j.val : ℝ) - i.val) * (p.r / n) = p.r / n := by
      show (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * _ = _
      simp
    obtain ⟨θ, δ, hc, e0, e1, d0, d1⟩ := sub_pair hg hij.ne
    have h3 := pair_meet hp hk hσ hc (by rw [e0, e1]; exact gap_period hp hσ hij) (by
      rw [e0, e1, ang_gap hσ i.pos, h2, ← not_le, avoid_iff hf, not_le]
      exact hs)
    filter_upwards [h3] with x h4 h5
    rw [d0, d1] at h4
    exact h4 (h5.2 i j hij.ne)

/-- **Equally spaced rays in one period.** -/
theorem n29_15 (n : ℕ) (hn : 1 ≤ n) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k α β t : ℝ)
      (h : Ω → PlaneField) (γ : Ω → Fin n → Ray),
      flowing k → -chi k < α →
      let p := Seed.flow k α β
      let θ := fun i : Fin n => t + i.val*p.r/(n*chi k)
      RayFamily (.plane p.r) p P (fun _ => 0) θ h γ →
        (∀ᵐ x ∂P, separatedRays (γ x) ↔ k*lam k/2 ≤ p.r/n) ∧
        (p.r/n = k*lam k/2 ↔ α = spacingValue n k)) ∧
    StrictMonoOn (spacingValue n) (Ioo 0 4) ∧
    (∀ α, (∃ k, flowing k ∧ α = spacingValue n k) ↔ α < (n : ℝ)/2) ∧
    spacingValue n (8/((n : ℝ)+2)) = 0 := by
  refine ⟨?_, fun k hk l _ hkl => sv_mono n hk.1 hkl, sv_range n, sv_zero n⟩
  intro Ω _ P k α β t h γ hk hα p θ hg
  have hp : p.good := N29_8Fin.seed_good hk hα
  have hσ : 0 < p.σ := by
    show 0 < chi k
    have h0 := Real.sqrt_pos.2 hk.1
    have h1 := Real.sq_sqrt hk.1.le
    have h2 := hk.2
    rw [chi_eq, sub_pos, div_lt_div_iff₀ two_pos h0]
    nlinarith
  refine ⟨?_, critical_iff hn hk⟩
  rcases le_or_gt (k * lam k / 2) (p.r / n) with h1 | h1
  · filter_upwards [separated (t := t) hp hk.2 hσ hg h1] with x h2 using iff_of_true h2 h1
  · filter_upwards [not_separated (t := t) hp hk.2 hσ hn hg h1] with x h2 using iff_of_false h2 (not_le.2 h1)

end IGBlueprint.Lib.N29_15Fin
