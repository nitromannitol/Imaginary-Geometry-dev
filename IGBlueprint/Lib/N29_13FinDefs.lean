import IGBlueprint.Lib.Stm29_13
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N29_8FinAsm

/-!
# Node 29.13: the separate steps

The path is seen in a plane conic field `H`, in the logarithmic plane, with the whole line as its time (`Run`). The lines
`pl p S H t` with heights in the dense countable set `hts p` are ordered by height and the path crosses each of them at most once.

* `LineStep`: the lines, their contact rule with the path, and the start is on none of them.
* `SelfStep`: the contact rule of the path with its translates by `2 π i n`, `0 < |n| r < period`.
* `LoopStep`: a simple loop of the path is never closed with the history just before the loop outside of it.
* `UnbStep`: a path which is simple from some time on is unbounded in the logarithmic plane.
* `CountStep`: deterministic. After the path has left a thin strip between two lines through one line, it is simple and
  unbounded, hence part of a proper line, and each translate crosses it at most once.
* `CarryStep`: finitely many self crossings in a background are self crossings of a `Run` in a good plane field.

`n29_13_of_steps`: the frozen statement from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N28_2FinPer (outer)

/-- The heights of the lines. -/
def hts (p : Seed) : Set ℝ := {t | ∃ (q : ℚ) (i : ℤ), t = q + i * p.r}

theorem hts_countable (p : Seed) : (hts p).Countable := by
  refine (countable_range fun x : ℚ × ℤ => (x.1 : ℝ) + x.2 * p.r).mono ?_
  rintro t ⟨q, i, rfl⟩
  exact ⟨(q, i), rfl⟩

theorem hts_add {p : Seed} {t : ℝ} (ht : t ∈ hts p) (n : ℤ) : t + n * p.r ∈ hts p := by
  obtain ⟨q, i, rfl⟩ := ht
  exact ⟨q, i + n, by push_cast; ring⟩

theorem hts_dense (p : Seed) {x y : ℝ} (h : x < y) : ∃ t ∈ hts p, x < t ∧ t < y := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  exact ⟨q, ⟨q, 0, by simp⟩, h1, h2⟩

/-- A maximal flow path of the plane field `H` which comes from `u₀`, on the whole line. -/
structure Run {p : Seed} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
    (φ : ℝ) (w : ℂ) (H : PlaneField) (u₀ : ℂ) (z : ℝ → ℂ) : Prop where
  cont : Continuous z
  bot : Tendsto z atBot (𝓝 u₀)
  fl : ∀ s, Fl hk hG F φ w p H z s
  nolim : ∀ x : ℂ, x ≠ 0 → ¬ Tendsto (ex z) atTop (𝓝 x)

/-- The deterministic situation. -/
structure Scn (k r : ℝ) (T : Set ℝ) (l : ℝ → ℝ → ℂ) (u₀ : ℂ) (z : ℝ → ℂ) : Prop where
  grid : Grid r T l
  dense : ∀ x y : ℝ, x < y → ∃ t ∈ T, x < t ∧ t < y
  cont : Continuous z
  bot : Tendsto z atBot (𝓝 u₀)
  arc : ∀ s, LocArc (ex z) s
  line : ∀ t ∈ T, ∃ D, ∀ s u, l t s = z u → Con k D (ex (l t)) (ex z) s u
  start : ∀ t ∈ T, u₀ ∉ range (l t)
  self : ∀ i : ℤ, i ≠ 0 → |(i : ℝ)| * r < period k → ∃ D, ∀ s u, z s = deck i (z u) →
    NR k D (ex z) (ex z) s u
  allowed : ∀ s u, XP (ex z) (ex z) s u → ∃ i : ℤ, i ≠ 0 ∧ z s = deck i (z u) ∧ |(i : ℝ)| * r < period k
  loop : ∀ a b, a < b → z a = z b → InjOn z (Ico a b) → ¬ ∃ᶠ s in 𝓝[<] a, z s ∈ outer (z '' Icc a b)
  unb : ∀ τ, InjOn z (Ici τ) → ∀ K : Set ℂ, IsCompact K → ∃ t ≥ τ, z t ∉ K

section Steps

variable (p : Seed) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
  (φ : ℝ) (w : ℂ) (S : ℝ → PlaneField → Ray)

/-- **The lines.** -/
def LineStep : Prop :=
  ∀ᵐ H ∂plaw p, Grid p.r (hts p) (pl p S H) ∧
    (∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z → ∀ t ∈ hts p, ∃ D, ∀ s u,
      pl p S H t s = z u → Con p.q D (ex (pl p S H t)) (ex z) s u) ∧
    ∀ u₀, Complex.exp u₀ = w → ∀ t ∈ hts p, u₀ ∉ range (pl p S H t)

/-- **The rule of the path with itself.** -/
def SelfStep : Prop :=
  ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
    (∀ i : ℤ, i ≠ 0 → |(i : ℝ)| * p.r < period p.q → ∃ D, ∀ s u, z s = deck i (z u) →
      NR p.q D (ex z) (ex z) s u) ∧
    ∀ s u, XP (ex z) (ex z) s u → ∃ i : ℤ, i ≠ 0 ∧ z s = deck i (z u) ∧ |(i : ℝ)| * p.r < period p.q

/-- **The loops.** -/
def LoopStep : Prop :=
  ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
    ∀ a b, a < b → z a = z b → InjOn z (Ico a b) → ¬ ∃ᶠ s in 𝓝[<] a, z s ∈ outer (z '' Icc a b)

/-- **A simple path is unbounded.** -/
def UnbStep : Prop :=
  ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
    ∀ τ, InjOn z (Ici τ) → ∀ K : Set ℂ, IsCompact K → ∃ t ≥ τ, z t ∉ K

/-- **From a background to the plane.** -/
def CarryStep : Prop :=
  ∀ (b : Background) (u : ℂ), b.fits p → Complex.exp u ∈ points b.U → Complex.exp u = w → ∀ Q : PlaneField → Prop, (∀ᵐ H ∂plaw p, Q H) →
    ∀ᵐ h ∂b.law, ∀ s : Set (ℝ × ℝ), s.Finite →
      s ⊆ (offGraph b p u (φ * (sd p.q).σ) h).passage.selfCrossings →
      ∃ H, Q H ∧ ∃ (j : ℤ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u z ∧
        s.encard ≤ {q : ℝ × ℝ | q.1 < q.2 ∧ XP (ex z) (ex z) q.1 q.2}.encard

end Steps

/-- **The count.** -/
def CountStep : Prop :=
  ∀ {k r : ℝ} {T : Set ℝ} {l : ℝ → ℝ → ℂ} {u₀ : ℂ} {z : ℝ → ℂ}, 0 < period k → Scn k r T l u₀ z →
    {q : ℝ × ℝ | q.1 < q.2 ∧ XP (ex z) (ex z) q.1 q.2}.encard ≤ ((2 * (⌈period k / r⌉₊ - 1) : ℕ) : ℕ∞)

/-- The number of lifts is below the frozen bound. -/
theorem le_crossingBound {k α : ℝ} {β : ℝ} (hk : 0 < k) :
    2 * (⌈period (Seed.flow k α β).q / (Seed.flow k α β).r⌉₊ - 1) ≤ crossingBound k α := by
  have e : period (Seed.flow k α β).q / (Seed.flow k α β).r = period k / (fullTurn * (chi k + α)) := by
    have h1 : (4 - k) * lam k = fullTurn * chi k := N28_3.four_sub_mul_lam hk
    have h2 : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
    show period k / ((2 - k + fullTurn * α / lam k + 2) * lam k) = _
    congr 1
    field_simp
    linear_combination h1
  rw [e]
  unfold crossingBound
  set M := ⌈period k / (fullTurn * (chi k + α))⌉₊
  set J := ⌈(2 * lam k - π * chi k) / period k⌉₊
  rcases Nat.eq_zero_or_pos M with h | h
  · rw [h]; exact Nat.zero_le _
  · refine le_trans ?_ (Nat.le_add_right _ _)
    calc 2 * (M - 1) = 2 * 1 * (M - 1) * 1 := by ring
      _ ≤ 2 * M * (M - 1) * (J + 1 + M) := by gcongr <;> omega

/-- **The assembly.** -/
theorem n29_13_of_steps
    (h1 : ∀ (p : Seed) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
      (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray) (φ : ℝ) (w : ℂ), p.good → w ≠ 0 →
      PlaneVersion (sd p.q) F → PlaneVersion p Φ → (∀ α, Smp p Φ α (S α)) →
      LineStep p hk hG F φ w S ∧ SelfStep p hk hG F φ w ∧ LoopStep p hk hG F φ w ∧ UnbStep p hk hG F φ w ∧
        CarryStep p hk hG F φ w)
    (h2 : CountStep) : IGBlueprint.Lib.Stm.n29_13 := by
  intro k α hk ha β b u v p hb h0 hw
  have hp : p.good := N29_8Fin.seed_good hk ha
  have hf : flowing p.q := hk
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 h28 hf
  obtain ⟨Φ, hΦ⟩ := N29_2Closed.exists_planeVersion_of_good frozen27_5 h28 hp hf.2
  choose S hS using fun α => exists_smp hp hf.2 hΦ α
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hf.2
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 p hf hG F Φ S (v / (sd p.q).σ) (Complex.exp u) hp (Complex.exp_ne_zero u)
    hF hΦ hS
  have h3 := a5 b u hb hw rfl _ ((a1.and a2).and (a3.and a4))
  rw [div_mul_cancel₀ v hσ] at h3
  filter_upwards [h3] with h h4
  by_contra hcon
  obtain ⟨s, hs, hcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hcon))
  obtain ⟨H, ⟨⟨⟨b1, b2, b3⟩, b4⟩, b5, b6⟩, j, z, hz, hle⟩ := h4 s
    (finite_of_encard_eq_coe (k := crossingBound k α + 1) (by rw [hcard]; norm_cast)) hs
  have h5 := h2 (period_pos' hf) (l := pl p S H) (u₀ := u) (z := z) ⟨b1, fun _ _ => hts_dense p, hz.cont, hz.bot,
    fun s => (hz.fl s).locArc, b2 j u z hz, b3 u rfl, (b4 j u z hz).1, (b4 j u z hz).2, b5 j u z hz, b6 j u z hz⟩
  have h6 := (hcard ▸ hle).trans (h5.trans (Nat.cast_le.2 (le_crossingBound (β := β) hk.1)))
  exact absurd (by exact_mod_cast h6 : crossingBound k α + 1 ≤ crossingBound k α) (by omega)

end IGBlueprint.Lib.N29_13Fin
