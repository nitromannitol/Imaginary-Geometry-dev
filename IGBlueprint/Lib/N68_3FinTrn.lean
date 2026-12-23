import IGBlueprint.Lib.N68_3FinGap
import IGBlueprint.Lib.N67_2FinSep

/-!
# Node 68.3: the end of a bank against the ray

`c` is a simple curve from `0` to infinity in the closed half-plane which is on the ray `R` at the time `τ`. From then on it visits the ray outwards, and the
arguments of `G` along `c` and along the ray differ by a number `n ≥ 0` of full turns: each gap gives such a number.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)

local notation "I" => unitInterval

variable {σ : Side} {R c : Curve}

theorem Ray'.inner (h : Ray' σ R) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : ∃ y : ℝ, 0 < σ.sign * y ∧ R.run r = realPt y := by
  have h1 : R.run r ∈ R.openTrace := ⟨r, hr, rfl⟩
  rw [h.ray] at h1
  obtain ⟨y, hy, e⟩ := h1
  exact ⟨y, hy, e.symm⟩

/-- The common points are visited in the same order. -/
theorem same_dir (hR : Ray' σ R) (hc : c.Simple) (h0 : c.start = pt 0) (h1 : c.finish = pole) (hh : c.trace ⊆ closure half) {t t' r r' : ℝ} (ht0 : 0 ≤ t)
    (htt : t < t') (ht1 : t' ≤ 1) (hr : r ∈ I) (hr' : r' ∈ I) (e : c.run t = R.run r) (e' : c.run t' = R.run r') : r < r' := by
  have htI : t ∈ I := ⟨ht0, htt.le.trans ht1⟩
  have htI' : t' ∈ I := ⟨ht0.trans htt.le, ht1⟩
  have k0 : ∀ {s x : ℝ}, 0 < s → s ∈ I → x ∈ I → c.run s = R.run x → 0 < x := fun hs hsI hx e => hx.1.lt_of_ne fun h' => by
    rw [← h'] at e
    exact hs.ne' (hc hsI mem0 (e.trans (hR.start.trans h0.symm)))
  rcases ht0.eq_or_lt with h2 | ht0
  · have h3 : r = 0 := hR.simple hr mem0 (by rw [← e, ← h2]; exact (h0.trans hR.start.symm))
    rw [h3]; exact k0 (h2 ▸ htt) htI' hr' e'
  have hr1 : r < 1 := hr.2.lt_of_ne fun h' => by
    rw [h'] at e
    have := hc htI mem1 (e.trans (hR.finish.trans h1.symm))
    linarith
  rcases hr'.2.eq_or_lt with h' | h'
  · rw [h']; exact hr1
  by_contra! hle
  obtain ⟨y, hy, ey⟩ := hR.inner ⟨k0 ht0 htI hr e, hr1⟩
  obtain ⟨y', hy', ey'⟩ := hR.inner ⟨k0 (ht0.trans htt) htI' hr' e', h'⟩
  have hRh : R.trace ⊆ closure half := hR.front.trans frontier_subset_closure
  rcases lt_trichotomy (σ.sign * y) (σ.sign * y') with h2 | h2 | h2
  · exact (N67_2Fin.dir hR.simple hR.start hR.finish hRh hy h2 hr hr' ey ey').not_ge hle
  · have h3 : y = y' := by cases σ <;> simp only [Side.sign] at h2 <;> linarith
    exact htt.ne (hc htI htI' (by rw [e, e', ey, ey', h3]))
  · exact (N67_2Fin.dir hc h0 h1 hh hy' h2 htI' htI (e'.trans ey') (e.trans ey)).not_gt htt

/-- **The turn of the end of a bank.** -/
theorem tail_turn (hR : Ray' σ R) (hc : c.Simple) (h0 : c.start = pt 0) (h1 : c.finish = pole) (hh : c.trace ⊆ closure half) {τ r₀ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1)
    (hr₀ : r₀ ∈ I) (e : c.run τ = R.run r₀) {G : SphereMap} {z : ℂ} (gc : ContinuousOn G (half ∪ (c.run '' Icc τ 1 ∪ R.run '' Icc r₀ 1)))
    (gp : ∀ x ∈ half ∪ (c.run '' Icc τ 1 ∪ R.run '' Icc r₀ 1), G x ≠ pole) (gd : ∀ v ∈ H, DifferentiableAt ℂ (localCoord G) v)
    (gz : ∀ x ∈ c.run '' Icc τ 1 ∪ R.run '' Icc r₀ 1, G x ≠ pt z) {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc τ 1))
    (ha' : ∀ t ∈ Icc τ 1, ArgOf (a t) (value (G (c.run t)) - z)) (hb : ContinuousOn b (Icc r₀ 1))
    (hb' : ∀ t ∈ Icc r₀ 1, ArgOf (b t) (value (G (R.run t)) - z)) : ∃ n : ℕ, σ.sign * ((b 1 - b r₀) - (a 1 - a τ)) = n * fullTurn := by
  have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  set S : Set ℝ := Icc τ 1 ∩ c.run ⁻¹' R.trace with hS
  have hSc : IsClosed S := isClosed_Icc.inter ((N9_8.isClosed_trace _).preimage (N17_2Window.continuous_run _))
  have hSI : ∀ t ∈ S, t ∈ I := fun t ht => ⟨hτ.1.trans ht.1.1, ht.1.2⟩
  have hS0 : τ ∈ S := ⟨⟨le_rfl, hτ.2.le⟩, show c.run τ ∈ R.trace from e ▸ run_mem _ hr₀⟩
  have hS1 : (1 : ℝ) ∈ S := ⟨⟨hτ.2.le, le_rfl⟩, show c.run 1 ∈ R.trace from ((show c.run 1 = pole from h1).trans hR.finish.symm).symm ▸ run_mem _ mem1⟩
  set ρ : ℝ → ℝ := fun t => R.firstTime {c.run t} with hρ
  have hρs : ∀ t ∈ S, ρ t ∈ I ∧ R.run (ρ t) = c.run t := fun t ht => by
    obtain ⟨r, hr, e1⟩ := ht.2
    simp only [hρ]
    rw [← e1, N15_1.firstTime_run hR.simple hr]; exact ⟨hr, rfl⟩
  have hρc : ContinuousOn ρ S := (N67_2Fin.time_cont hR.simple).comp (N17_2Window.continuous_run c).continuousOn fun t ht => ht.2
  have hρm : ∀ t ∈ S, ∀ t' ∈ S, t < t' → ρ t < ρ t' := fun t ht t' ht' h =>
    same_dir hR hc h0 h1 hh (hτ.1.trans ht.1.1) h ht'.1.2 (hρs t ht).1 (hρs t' ht').1 (hρs t ht).2.symm (hρs t' ht').2.symm
  have hρ0 : ρ τ = r₀ := hR.simple (hρs τ hS0).1 hr₀ ((hρs τ hS0).2.trans e)
  have hρ1 : ρ 1 = 1 := hR.simple (hρs 1 hS1).1 mem1 ((hρs 1 hS1).2.trans (h1.trans hR.finish.symm))
  have hρr : ∀ t ∈ S, ρ t ∈ Icc r₀ 1 := fun t ht => ⟨by
    rcases ht.1.1.eq_or_lt with h | h
    · rw [← h, hρ0]
    · rw [← hρ0]; exact (hρm τ hS0 t ht h).le, (hρs t ht).1.2⟩
  set D : ℝ → ℝ := fun t => σ.sign * (b (ρ t) - a t) with hD
  have hDc : ContinuousOn D S := continuousOn_const.mul ((hb.comp hρc hρr).sub (ha.mono inter_subset_left))
  have hDn : ∀ t ∈ S, ∃ n : ℤ, D t = n * fullTurn := fun t ht => by
    have k1 := hb' _ (hρr t ht)
    rw [(hρs t ht).2] at k1
    obtain ⟨n, hn⟩ := ArcTurn.argOf_sub k1 (ha' t ht.1)
    cases σ
    · refine ⟨-n, ?_⟩; simp only [hD, Side.sign, hn]; push_cast; ring
    · refine ⟨n, ?_⟩; simp only [hD, Side.sign, hn]; ring
  have hle : D τ ≤ D 1 := jump_mono hSc hDc hDn hS0 hS1 hτ.2.le fun p hp q hq _ hpq _ hfree => by
    have k0 := hρm p hp q hq hpq
    have k1 : Icc p q ⊆ Icc τ 1 := Icc_subset_Icc hp.1.1 hq.1.2
    have k2 : Icc (ρ p) (ρ q) ⊆ Icc r₀ 1 := Icc_subset_Icc (hρr p hp).1 (hρr q hq).2
    have k3 : c.run '' Icc p q ∪ R.run '' Icc (ρ p) (ρ q) ⊆ c.run '' Icc τ 1 ∪ R.run '' Icc r₀ 1 := union_subset_union (image_mono k1) (image_mono k2)
    obtain ⟨n, hn⟩ := gap_turn (σ := σ) (R := R) (c := c) ⟨hR, hc, hh, hSI p hp, hSI q hq, hpq, (hρs p hp).1, (hρs q hq).1, k0, (hρs p hp).2.symm, (hρs q hq).2.symm,
        fun t ht h' => hfree t ht ⟨k1 ⟨ht.1.le, ht.2.le⟩, h'⟩⟩ (gc.mono (union_subset_union_right _ k3)) (fun x hx => gp x (union_subset_union_right _ k3 hx)) gd
      (fun x hx => gz x (k3 hx)) (ha.mono k1) (fun t ht => ha' t (k1 ht)) (hb.mono k2) fun t ht => hb' t (k2 ht)
    have k4 : D q - D p = n * fullTurn := by rw [← hn]; simp only [hD]; ring
    have k5 : (0 : ℝ) ≤ n * fullTurn := by positivity
    linarith
  obtain ⟨n, hn⟩ := hDn 1 hS1
  obtain ⟨m, hm⟩ := hDn τ hS0
  have h2 : (0 : ℝ) ≤ ((n - m : ℤ) : ℝ) * fullTurn := by push_cast; rw [sub_mul, ← hn, ← hm]; linarith
  have h3 : (0 : ℤ) ≤ n - m := by exact_mod_cast nonneg_of_mul_nonneg_left h2 hpi
  refine ⟨(n - m).toNat, ?_⟩
  have h4 : (((n - m).toNat : ℕ) : ℝ) = ((n - m : ℤ) : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg h3)
  rw [h4]
  have h5 : D 1 - D τ = σ.sign * ((b 1 - b r₀) - (a 1 - a τ)) := by simp only [hD, hρ0, hρ1]; ring
  rw [← h5, hn, hm]; push_cast; ring

end IGBlueprint.Lib.N68_3Fin

