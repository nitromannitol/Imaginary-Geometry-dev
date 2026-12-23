import IGBlueprint.Tubes
import IGBlueprint.Lib.N11_3FinGeo
import IGBlueprint.Lib.N43_4FinClk
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N15_1Screen
import IGBlueprint.Lib.CurveBorel

/-!
# Node 11.4: a tube of small discs along an arc

A piece of a curve is covered by a chain of small discs, so that every curve which is close on the same
clock runs through the discs in order.  A curve whose parts lie in the patches of a tube in reverse order
follows the tube.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4D
open IGBlueprint IGBlueprint.Lib
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- The open spherical disc. -/
def disc (p : Sph) (r : ℝ) : Set Sph := {q | sdist p q < r}

theorem disc_open (p : Sph) (r : ℝ) : IsOpen (disc p r) :=
  isOpen_lt (N15_1.continuous_sdist p) continuous_const

/-- A compact set inside an open set has a uniform spherical collar inside it. -/
theorem collar {M U : Set Sph} (hM : IsCompact M) (hU : IsOpen U) (h : M ⊆ U) :
    ∃ r > 0, ∀ p ∈ M, ∀ q, sdist p q < r → q ∈ U := by
  obtain ⟨r, hr, hs⟩ := hM.exists_thickening_subset_open hU h
  refine ⟨r, hr, fun p hp q hq => hs (mem_thickening_iff.2 ⟨p, hp, ?_⟩)⟩
  rw [dist_comm]
  exact (CurveBorel.dist_le_sdist p q).trans_lt hq

/-- The discs along the piece `[s, b]` of a path: points from `b` down to `s`, with all of the path between
two consecutive points well inside the disc at the first of them. -/
theorem exists_chain {γ : ℝ → Sph} (hγ : ContinuousOn γ I) {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b)
    (hb : b ≤ 1) {G : Set Sph} (hG : IsOpen G) (hsub : γ '' Icc s b ⊆ G) {r : ℝ} (hr : 0 < r) :
    ∃ (K : ℕ) (p : ℕ → ℝ) (ρ : ℝ), 0 < K ∧ 0 < ρ ∧ ρ ≤ r ∧ p 0 = b ∧ p K = s ∧
      (∀ i < K, p (i + 1) ≤ p i) ∧ (∀ i ≤ K, p i ∈ Icc s b) ∧
      (∀ i < K, disc (γ (p i)) ρ ⊆ G) ∧
      ∀ i < K, ∀ x ∈ Icc (p (i + 1)) (p i), sdist (γ (p i)) (γ x) < ρ / 3 := by
  have hI : Icc s b ⊆ I := Icc_subset_Icc hs hb
  have hM : IsCompact (γ '' Icc s b) := isCompact_Icc.image_of_continuousOn (hγ.mono hI)
  obtain ⟨r0, hr0, hc⟩ := collar hM hG hsub
  set ρ := min r r0 with hρ
  have hρ0 : 0 < ρ := lt_min hr hr0
  have huc : UniformContinuousOn γ (Icc s b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hγ.mono hI)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 huc (ρ / 3 / (Real.pi / 2))
    (div_pos (by linarith) (by positivity))
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - s) / δ)
  set K := n + 1 with hK
  have hK0 : (0 : ℝ) < K := by positivity
  set p : ℕ → ℝ := fun i => b - (b - s) * i / K with hp
  have hstep : ∀ i, p i - p (i + 1) = (b - s) / K := by
    intro i
    change b - (b - s) * i / K - (b - (b - s) * ((i + 1 : ℕ) : ℝ) / K) = (b - s) / K
    push_cast
    ring
  have hsmall : (b - s) / K < δ := by
    have h1 : (b - s) / δ < K := hn.trans (by rw [hK]; push_cast; linarith)
    rw [div_lt_iff₀ hK0]
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hmem : ∀ i ≤ K, p i ∈ Icc s b := by
    intro i hi
    have h1 : (0 : ℝ) ≤ (b - s) * i / K :=
      div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hK0.le
    have h2 : (b - s) * i / K ≤ b - s := by
      rw [div_le_iff₀ hK0]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by linarith)
    exact ⟨by change s ≤ b - (b - s) * i / K; linarith, by change b - (b - s) * i / K ≤ b; linarith⟩
  have hmono : ∀ i < K, p (i + 1) ≤ p i := by
    intro i _
    have : 0 ≤ (b - s) / K := div_nonneg (by linarith) hK0.le
    linarith [hstep i]
  refine ⟨K, p, ρ, Nat.succ_pos _, hρ0, min_le_left _ _, by simp [hp], ?_, hmono, hmem,
    fun i hi q hq => hc _ (mem_image_of_mem γ (hmem i hi.le)) q
      (lt_of_lt_of_le hq (min_le_right _ _)), fun i hi x hx => ?_⟩
  · change b - (b - s) * K / K = s
    rw [mul_div_assoc, div_self hK0.ne', mul_one, sub_sub_cancel]
  · have hxm : x ∈ Icc s b := ⟨(hmem (i + 1) hi).1.trans hx.1, hx.2.trans (hmem i hi.le).2⟩
    have hd : dist (p i) x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.2])]
      linarith [hstep i, hx.1]
    have h1 := hu (p i) (hmem i hi.le) x hxm hd
    have h2 := CurveBorel.sdist_le_dist (γ (p i)) (γ x)
    have hπ : (0 : ℝ) < Real.pi / 2 := by positivity
    refine h2.trans_lt ?_
    have := mul_lt_mul_of_pos_left h1 hπ
    rwa [mul_div_cancel₀ _ hπ.ne'] at this

/-- A path close to `γ` runs through the discs of the chain. -/
theorem chain_near {γ F : ℝ → Sph} {K : ℕ} {p : ℕ → ℝ} {ρ : ℝ} {s b : ℝ} (hs : 0 ≤ s) (hb : b ≤ 1)
    (hmem : ∀ i ≤ K, p i ∈ Icc s b)
    (hsm : ∀ i < K, ∀ x ∈ Icc (p (i + 1)) (p i), sdist (γ (p i)) (γ x) < ρ / 3)
    (hF : ∀ x ∈ I, sdist (F x) (γ x) < ρ / 3) :
    ∀ i < K, F '' Icc (p (i + 1)) (p i) ⊆ disc (γ (p i)) ρ := by
  rintro i hi _ ⟨x, hx, rfl⟩
  have hxI : x ∈ I := ⟨hs.trans ((hmem (i + 1) hi).1.trans hx.1),
    hx.2.trans ((hmem i hi.le).2.trans hb)⟩
  have h1 := CurveBorel.sdist_triangle (γ (p i)) (γ x) (F x)
  rw [CurveBorel.sdist_comm (γ x)] at h1
  have h2 := hsm i hi x hx
  have h3 := hF x hxI
  change sdist (γ (p i)) (F x) < ρ
  linarith [IGBlueprint.Lib.sdist_nonneg (γ (p i)) (γ x)]

/-- A simple curve, cut at the parameters `t 0 = σ ≥ t 1 ≥ ... ≥ t n = 0` with the pieces in the patches,
follows the tube once it is turned around. -/
theorem follows_rev_of {d : Curve} {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hinj : InjOn d.run (Icc 0 σ))
    (T : Tube) (t : ℕ → ℝ) (h0 : t 0 = σ) (hn : t T.n = 0) (hanti : ∀ i < T.n, t (i + 1) ≤ t i)
    (hsub : ∀ i < T.n, d.run '' Icc (t (i + 1)) (t i) ⊆ T.patch i) :
    T.follows (N11_3Fin.seg d.run 0 σ).rev := by
  have hrc := N11_3Fin.run_cont d
  have hσI : σ ∈ I := ⟨hσ.le, hσ1⟩
  rw [N11_3Fin.seg_rev hrc N11_3Fin.I0 hσI]
  have hle : ∀ i, i ≤ T.n → t i ≤ σ := by
    intro i
    induction i with
    | zero => exact fun _ => h0.le
    | succ i ih => exact fun h => (hanti i (by omega)).trans (ih (by omega))
  have hge : ∀ j i, i + j = T.n → 0 ≤ t i := by
    intro j
    induction j with
    | zero => intro i h; rw [Nat.add_zero] at h; rw [h, hn]
    | succ j ih => exact fun i h => (ih (i + 1) (by omega)).trans (hanti i (by omega))
  set γ : ℝ → Sph := fun x => d.run (σ + (0 - σ) * x) with hγ
  have hmaps : ∀ x ∈ I, σ + (0 - σ) * x ∈ Icc 0 σ := by
    intro x hx
    have h1 := mul_nonneg hσ.le hx.1
    have h2 := mul_le_of_le_one_right hσ.le hx.2
    constructor <;> nlinarith
  have hγi : InjOn γ I := by
    intro a ha b hb h
    have := hinj (hmaps a ha) (hmaps b hb) h
    exact mul_left_cancel₀ (by linarith : (0 - σ) ≠ 0) (by linarith)
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock_inj (γ := γ) (N11_3Fin.seg_cont hrc hσI N11_3Fin.I0) hγi
  change N43_4Fin.Clock (N11_3Fin.seg d.run σ 0) γ φ at hφ
  set x : ℕ → ℝ := fun i => 1 - t i / σ with hx
  have hxI : ∀ i, i ≤ T.n → x i ∈ I := by
    intro i hi
    have h1 : 0 ≤ t i / σ := div_nonneg (hge (T.n - i) i (by omega)) hσ.le
    have h2 : t i / σ ≤ 1 := (div_le_one hσ).2 (hle i hi)
    exact ⟨by change 0 ≤ 1 - t i / σ; linarith, by change 1 - t i / σ ≤ 1; linarith⟩
  have hxm : ∀ i < T.n, x i ≤ x (i + 1) := by
    intro i hi
    have := div_le_div_of_nonneg_right (hanti i hi) hσ.le
    change 1 - t i / σ ≤ 1 - t (i + 1) / σ
    linarith
  have hback : ∀ i, σ + (0 - σ) * x i = t i := by
    intro i
    change σ + (0 - σ) * (1 - t i / σ) = t i
    field_simp
    ring
  refine ⟨fun i => φ (x i), ⟨?_, ?_, fun i hi => hφ.mono (hxm i hi)⟩, fun i hi => ?_⟩
  · change φ (1 - t 0 / σ) = 0
    rw [h0, div_self hσ.ne', sub_self, hφ.zero]
  · change φ (1 - t T.n / σ) = 1
    rw [hn, zero_div, sub_zero, hφ.one]
  · have hi' : i + 1 ≤ T.n := hi
    rw [N15_1.trace_part _ (hφ.mem (hxI i (by omega))).1 (hφ.mono (hxm i hi))
      (hφ.mem (hxI _ hi')).2]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (hxm i hi) hφ.cont.continuousOn hu
    have hyI : y ∈ I := ⟨(hxI i (by omega)).1.trans hy.1, hy.2.trans (hxI _ hi').2⟩
    rw [hφ.run y hyI]
    refine hsub i hi ⟨σ + (0 - σ) * y, ⟨?_, ?_⟩, rfl⟩
    · rw [← hback (i + 1)]
      nlinarith [hy.2]
    · rw [← hback i]
      nlinarith [hy.1]

/-- A longer tube is narrower than a shorter one when they agree before the last patch of the shorter one
and its later patches lie in that last patch. -/
theorem follows_shorter {T1 T2 : Tube} (h1 : 0 < T1.n) (hn : T1.n ≤ T2.n)
    (heq : ∀ k, k + 1 < T1.n → T1.patch k = T2.patch k)
    (hlast : ∀ k, T1.n - 1 ≤ k → k < T2.n → T2.patch k ⊆ T1.patch (T1.n - 1)) {c : Curve}
    (h : T2.follows c) : T1.follows c := by
  obtain ⟨a, ⟨a0, a1, am⟩, hc⟩ := h
  have hmono : ∀ i j, i ≤ j → j ≤ T2.n → a i ≤ a j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (am j (by omega))
  have h0 : ∀ i ≤ T2.n, 0 ≤ a i := fun i hi => a0 ▸ hmono 0 i (Nat.zero_le _) hi
  have h1' : ∀ i ≤ T2.n, a i ≤ 1 := fun i hi => a1 ▸ hmono i T2.n hi le_rfl
  set a' : ℕ → ℝ := fun i => if i < T1.n then a i else 1 with ha'
  have hlt : ∀ i < T1.n, a' i = a i := fun i hi => ite_eq_left hi
  have hend : a' T1.n = 1 := ite_eq_right (lt_irrefl _)
  refine ⟨a', ⟨by rw [hlt 0 h1, a0], hend, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [hlt i hi]
    rcases (show i + 1 = T1.n ∨ i + 1 < T1.n by omega) with h | h
    · rw [show a' (i + 1) = 1 from h ▸ hend]
      exact h1' i (by omega)
    · rw [hlt _ h]
      exact am i (by omega)
  · rcases (show i + 1 = T1.n ∨ i + 1 < T1.n by omega) with h | h
    swap
    · rw [hlt i hi, hlt _ h, heq i h]
      exact hc i (by omega)
    · have hi1 : i = T1.n - 1 := by omega
      rw [hlt i hi, show a' (i + 1) = 1 from h ▸ hend,
        N15_1.trace_part c (h0 i (by omega)) (h1' i (by omega)) le_rfl]
      rintro _ ⟨u, hu, rfl⟩
      -- the point lies in one of the later pieces
      have : ∀ j, i ≤ j → j ≤ T2.n → u ≤ a j →
          ∃ k, i ≤ k ∧ k < T2.n ∧ u ∈ Icc (a k) (a (k + 1)) ∨ u = a i := by
        intro j hij
        induction j, hij using Nat.le_induction with
        | base => exact fun _ hu' => ⟨i, Or.inr (le_antisymm hu' hu.1)⟩
        | succ j hij ih =>
          intro hj hu'
          rcases le_total u (a j) with h' | h'
          · exact ih (by omega) h'
          · exact ⟨j, Or.inl ⟨hij, by omega, h', hu'⟩⟩
      obtain ⟨k, hk | hk⟩ := this T2.n (by omega) le_rfl (a1.symm ▸ hu.2)
      · obtain ⟨hik, hk2, huk⟩ := hk
        rw [hi1]
        refine hlast k (hi1 ▸ hik) hk2 (hc k hk2 ?_)
        rw [N15_1.trace_part c (h0 k hk2.le) (am k hk2) (h1' (k + 1) hk2)]
        exact mem_image_of_mem _ huk
      · have hiT : i < T2.n := by omega
        rw [hi1]
        refine hlast i hi1.ge hiT (hc i hiT ?_)
        rw [N15_1.trace_part c (h0 i hiT.le) (am i hiT) (h1' (i + 1) hiT), hk]
        exact mem_image_of_mem _ (left_mem_Icc.2 (am i hiT))

end IGBlueprint.Lib.N11_4D
