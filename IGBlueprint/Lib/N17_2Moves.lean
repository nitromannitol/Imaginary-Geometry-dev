import IGBlueprint.Lib.CurveBorel

/-!
# Node 17.2: the movement count

Answer `017-2`, §3: `N(c)` is the largest number of ordered subintervals with disjoint interiors on
each of which the two endpoint values are at least `δ` apart. Here `moves f δ m` says that a raw
curve has at least `m` such movements, and `Moves c δ m` says it for a curve. We show that this
does not depend on the representative, that `{c | Moves c δ m}` is closed for the metric `fd`,
that it decreases in `m`, and that every curve has only finitely many movements when `δ > 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Real

namespace IGBlueprint.Lib.N17_2Moves

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local irreducible] sdist

/-- At least `m` movements of size `δ`: monotone times `t 0 ≤ … ≤ t (2m-1)` with the values at
`t (2i)` and `t (2i+1)` at least `δ` apart. -/
def moves (f : RawCurve) (δ : ℝ) (m : ℕ) : Prop :=
  ∃ t : Fin (2 * m) → unitInterval, Monotone t ∧
    ∀ i : Fin m, δ ≤ sdist (f (t ⟨2 * i.val, by omega⟩)) (f (t ⟨2 * i.val + 1, by omega⟩))

/-- Movements of a curve, read on any representative (see `moves_congr`). -/
def Moves (c : Curve) (δ : ℝ) (m : ℕ) : Prop := moves (Quot.out c) δ m

attribute [local instance] sphMetric in
theorem sdist_eq_dist (x y : Sph) : sdist x y = 2 * Real.arcsin (dist x y / 2) := by
  rw [sph_dist, IGBlueprint.Lib.CurveBorel.sdist_eq]
  ring_nf

theorem continuous_sdist : Continuous fun p : Sph × Sph => sdist p.1 p.2 := by
  letI : MetricSpace Sph := sphMetric
  have e : (fun p : Sph × Sph => sdist p.1 p.2) =
      fun p : Sph × Sph => 2 * Real.arcsin (dist p.1 p.2 / 2) := by
    funext p; exact sdist_eq_dist p.1 p.2
  rw [e]
  exact continuous_const.mul (Real.continuous_arcsin.comp (continuous_dist.div_const 2))

theorem tendsto_sdist {α : Type} {l : Filter α} {x y : α → Sph} {a b : Sph}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun k => sdist (x k) (y k)) l (𝓝 (sdist a b)) := by
  have h1 : Tendsto (fun k => (x k, y k)) l (𝓝 (a, b)) := hx.prodMk_nhds hy
  have h2 : Tendsto (fun p : Sph × Sph => sdist p.1 p.2) (𝓝 (a, b)) (𝓝 (sdist a b)) :=
    continuous_sdist.tendsto (a, b)
  exact h2.comp h1

/-- Movements pass to a limit of uniformly approximating curves. -/
theorem moves_of_approx {f : ℕ → RawCurve} {g : RawCurve} {e : ℕ → unitInterval ≃o unitInterval}
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hfg : ∀ k u, sdist (f k u) (g (e k u)) ≤ r k)
    {δ : ℝ} {m : ℕ} (hm : ∀ k, moves (f k) δ m) : moves g δ m := by
  choose t ht hδ using hm
  obtain ⟨s, hs⟩ : ∃ s : ℕ → Fin (2 * m) → unitInterval, ∀ k j, s k j = e k (t k j) :=
    ⟨fun k j => e k (t k j), fun _ _ => rfl⟩
  obtain ⟨a, -, φ, hφ, ha⟩ :=
    (isCompact_univ : IsCompact (univ : Set (Fin (2 * m) → unitInterval))).tendsto_subseq
      (x := s) (fun _ => mem_univ _)
  have hcoord : ∀ j, Tendsto (fun k => s (φ k) j) atTop (𝓝 (a j)) :=
    fun j => (continuous_apply j).continuousAt.tendsto.comp ha
  refine ⟨a, fun i j hij => ?_, fun i => ?_⟩
  · refine le_of_tendsto_of_tendsto' (hcoord i) (hcoord j) fun k => ?_
    rw [hs, hs]
    exact (e (φ k)).monotone (ht (φ k) hij)
  · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (2 * m), j = ⟨2 * i.val, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨j₁, hj₁⟩ : ∃ j : Fin (2 * m), j = ⟨2 * i.val + 1, by omega⟩ := ⟨_, rfl⟩
    have hg0 : Tendsto (fun k => g (s (φ k) j₀)) atTop (𝓝 (g (a j₀))) :=
      (g.continuous.tendsto (a j₀)).comp (hcoord j₀)
    have hg1 : Tendsto (fun k => g (s (φ k) j₁)) atTop (𝓝 (g (a j₁))) :=
      (g.continuous.tendsto (a j₁)).comp (hcoord j₁)
    have hlim := tendsto_sdist hg0 hg1
    rw [← hj₀, ← hj₁]
    have hlow : Tendsto (fun k => δ - 2 * r (φ k)) atTop (𝓝 δ) := by
      have := (tendsto_const_nhds (x := δ)).sub
        ((hr.comp hφ.tendsto_atTop).const_mul 2)
      simpa using this
    refine le_of_tendsto_of_tendsto' hlow hlim fun k => ?_
    have h1 := hδ (φ k) i
    rw [← hj₀, ← hj₁] at h1
    have h2 := hfg (φ k) (t (φ k) j₀)
    have h3 := hfg (φ k) (t (φ k) j₁)
    rw [← hs] at h2 h3
    have tri := sdist_triangle (f (φ k) (t (φ k) j₀)) (g (s (φ k) j₀)) (f (φ k) (t (φ k) j₁))
    have tri2 := sdist_triangle (g (s (φ k) j₀)) (g (s (φ k) j₁)) (f (φ k) (t (φ k) j₁))
    rw [sdist_comm (g (s (φ k) j₁))] at tri2
    show δ - 2 * r (φ k) ≤ sdist (g (s (φ k) j₀)) (g (s (φ k) j₁))
    linarith

theorem moves_of_matchCost {f g : RawCurve} (h : matchCost f g = 0) {δ : ℝ} {m : ℕ}
    (hf : moves f δ m) : moves g δ m := by
  have hk : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval, mc f g e < 1 / ((k : ℝ) + 1) :=
    fun k => exists_mc_lt (by rw [h]; positivity)
  choose e he using hk
  exact moves_of_approx (f := fun _ => f) (r := fun k => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k u => (le_mc f g (e k) u).trans (he k).le)
    (fun _ => hf)

theorem moves_congr {f g : RawCurve} (h : Curve.ofRaw f = Curve.ofRaw g) (δ : ℝ) (m : ℕ) :
    moves f δ m ↔ moves g δ m := by
  have hfg : matchCost f g = 0 := by
    have := fd_ofRaw f g
    rw [h, ← dist_eq_fd, dist_self] at this
    exact this.symm
  exact ⟨moves_of_matchCost hfg, moves_of_matchCost (by rw [matchCost_comm]; exact hfg)⟩

/-- `Moves` may be read on any representative. -/
theorem Moves_iff (p : RawCurve) (δ : ℝ) (m : ℕ) : Moves (Curve.ofRaw p) δ m ↔ moves p δ m :=
  moves_congr (Quot.out_eq (Curve.ofRaw p)) δ m

theorem isClosed_moves (δ : ℝ) (m : ℕ) : IsClosed {c : Curve | Moves c δ m} := by
  refine IsSeqClosed.isClosed fun c a hc hca => ?_
  have hd : Tendsto (fun k => dist (c k) a) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hca
  have hk : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval,
      mc (Quot.out (c k)) (Quot.out a) e < dist (c k) a + 1 / ((k : ℝ) + 1) :=
    fun k => exists_mc_lt (lt_add_of_pos_right _ (by positivity))
  choose e he using hk
  have hr : Tendsto (fun k : ℕ => dist (c k) a + 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using hd.add tendsto_one_div_add_atTop_nhds_zero_nat
  exact moves_of_approx hr (fun k u => (le_mc _ _ (e k) u).trans (he k).le) hc

theorem moves_zero (f : RawCurve) (δ : ℝ) : moves f δ 0 :=
  ⟨fun j => absurd j.isLt (by simp), fun i => absurd i.isLt (by simp), fun i => absurd i.isLt (by simp)⟩

theorem moves_antitone (f : RawCurve) (δ : ℝ) : Antitone (moves f δ) := by
  intro m m' hmm ⟨t, ht, hδ⟩
  refine ⟨fun j => t (Fin.castLE (by omega) j), fun i j hij => ht hij, fun i => ?_⟩
  exact hδ (Fin.castLE hmm i)

theorem Moves_antitone (c : Curve) (δ : ℝ) : Antitone (Moves c δ) :=
  moves_antitone _ δ

/-- Finitely many movements: a uniform continuity bound. -/
theorem exists_not_moves (f : RawCurve) {δ : ℝ} (hδ : 0 < δ) : ∃ m, ¬ moves f δ m := by
  letI : MetricSpace Sph := sphMetric
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (δ / 2) (by positivity)
  have hsep : ∀ u v : unitInterval, δ ≤ sdist (f u) (f v) → η ≤ (v : ℝ) - u ∨ η ≤ (u : ℝ) - v := by
    intro u v h
    by_contra hc
    push Not at hc
    have hd : dist u v < η := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [hc.1, hc.2]
    have h1 := hη' hd
    have h2 := sdist_le_dist (f u) (f v)
    have hπ : π / 2 < 2 := by linarith [Real.pi_lt_four]
    nlinarith [dist_nonneg (x := f u) (y := f v)]
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
  refine ⟨m, fun ⟨t, ht, hδm⟩ => ?_⟩
  -- the times `t (2i+1)` are at least `(i+1) η`
  have key : ∀ i (hi : i < m), ((i : ℝ) + 1) * η ≤ (t ⟨2 * i + 1, by omega⟩ : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h := hsep _ _ (hδm ⟨0, hi⟩)
      have hm0 := ht (show (⟨2 * 0, by omega⟩ : Fin (2 * m)) ≤ ⟨2 * 0 + 1, by omega⟩ from
        Fin.mk_le_mk.2 (by omega))
      have h0 : (0 : ℝ) ≤ (t ⟨2 * 0, by omega⟩ : ℝ) := (t _).2.1
      simp only [Nat.cast_zero, zero_add, one_mul]
      rcases h with h | h
      · linarith
      · have : (t ⟨2 * 0, by omega⟩ : ℝ) ≤ t ⟨2 * 0 + 1, by omega⟩ := hm0
        linarith
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have h := hsep _ _ (hδm ⟨i + 1, hi⟩)
      have hm1 := ht (show (⟨2 * i + 1, by omega⟩ : Fin (2 * m)) ≤ ⟨2 * (i + 1), by omega⟩ from
        Fin.mk_le_mk.2 (by omega))
      have hm2 := ht (show (⟨2 * (i + 1), by omega⟩ : Fin (2 * m)) ≤ ⟨2 * (i + 1) + 1, by omega⟩ from
        Fin.mk_le_mk.2 (by omega))
      have a1 : (t ⟨2 * i + 1, by omega⟩ : ℝ) ≤ t ⟨2 * (i + 1), by omega⟩ := hm1
      have a2 : (t ⟨2 * (i + 1), by omega⟩ : ℝ) ≤ t ⟨2 * (i + 1) + 1, by omega⟩ := hm2
      push_cast
      rcases h with h | h
      · show ((i : ℝ) + 1 + 1) * η ≤ (t ⟨2 * (i + 1) + 1, _⟩ : ℝ)
        linarith
      · linarith
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have : (0 : ℝ) < 1 / η := by positivity
      simp at hm
      linarith
    · exact h
  have hlast := key (m - 1) (by omega)
  have h1 : (t ⟨2 * (m - 1) + 1, by omega⟩ : ℝ) ≤ 1 := (t _).2.2
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = m := by
    rw [Nat.cast_sub (by omega)]; ring
  rw [hcast] at hlast
  have : 1 < (m : ℝ) * η := by
    rw [div_lt_iff₀ hη] at hm; linarith
  linarith

theorem exists_not_Moves (c : Curve) {δ : ℝ} (hδ : 0 < δ) : ∃ m, ¬ Moves c δ m :=
  exists_not_moves _ hδ

end IGBlueprint.Lib.N17_2Moves
