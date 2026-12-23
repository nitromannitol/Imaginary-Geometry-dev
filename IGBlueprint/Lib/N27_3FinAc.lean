import IGBlueprint.Lib.N27_3FinStage
import IGBlueprint.Lib.N27_3K3

/-!
# Node 27.3: the field in the chart is comparable with the reference gate

`root_near`: near the real point at which a chart is anchored at a tip the compact sets are left, and the mean
of the field read in the chart has the boundary heights of a flow line. `map_coord`: the field in a chart is read
from its restriction. `exists_obs`: the observation windows of the reference gate, and the absolute continuity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open IGBlueprint.Lib.N27_1Fin (FlatAt)

/-- **The field in a chart near the root of the chart.** -/
theorem root_near {V : Window} {f : ℂ → ℂ} {a g : ℂ → ℝ} {k θ c' : ℝ} {z : ℂ} {r : Rcd} {x : ℝ}
    (hg : r.2.geometricTo r.1) (hA : Anchored f z r x) (hV : Disjoint (points V) (hul z r)) {δ' : ℝ} (hδ' : 0 < δ')
    (hlim : ∀ t ∈ Ioo (-δ') δ', Tendsto (fun u => g (N27_3Fin.bank z r u) - ownMean k θ z r (N27_3Fin.bank z r u))
      (𝓝[H] (t : ℂ)) (𝓝 0)) {ε : ℝ} (hε : 0 < ε)
    (hH : ∀ t : ℝ, |t - x| < ε → Tendsto (fun u => ownMean k θ z r (f u) - chi k * a u - heights k c' x u)
      (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∃ ε' > 0, ∀ t : ℝ, |t - x| < ε' → (∀ L ⊆ points V, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), f u ∉ L) ∧
      Tendsto (fun u => g (f u) - chi k * a u - heights k c' x u) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨κ, δ₀, hδ₀, hκ, hκx, heq⟩ := hA
  have hball : ∀ t : ℝ, |t - x| < δ₀ → (t : ℂ) ∈ ball (x : ℂ) δ₀ := fun t ht => by
    rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  have hκc : ∀ t : ℝ, |t - x| < δ₀ → ContinuousAt κ t := fun t ht =>
    hκ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hball t ht))
  -- the parameter of the prime end stays small
  have h0 : ContinuousAt κ x := by
    have := hκc x (by simpa using hδ₀); exact this
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h0.eventually (ball_mem_nhds _ hδ'))
  refine ⟨min ε (min δ₀ ε₁), by positivity, fun t ht => ?_⟩
  have ht0 : |t - x| < ε := ht.trans_le (min_le_left _ _)
  have ht1 : |t - x| < δ₀ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht2 : |t - x| < ε₁ := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set t' : ℝ := (κ t).re with ht'
  have hreal : κ t = (t' : ℂ) := Complex.ext rfl (by
    rw [hκ.real t (hball t ht1) (Complex.ofReal_im t)]; simp)
  have htd : t' ∈ Ioo (-δ') δ' := by
    have h2 := h1 (t : ℂ) (by rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real])
    rw [hκx, hreal, dist_zero_right, Complex.norm_real] at h2
    exact abs_lt.1 h2
  have hnb : ∀ᶠ u in 𝓝[H] (t : ℂ), u ∈ H ∩ ball (x : ℂ) δ₀ :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hball t ht1)))
  have hκt : Tendsto κ (𝓝[H] (t : ℂ)) (𝓝[H] (t' : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hnb.mono fun u hu => hκ.up u hu.2 hu.1⟩
    have := (hκc t ht1).tendsto; rw [hreal] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨fun L hL hLc => ?_, ?_⟩
  · have h3 := (N27_3K2.bank_tendsto (z := z) hg t').comp hκt
    have h4 := N27_3K2.bank_real_mem (z := z) hg t'
    have h5 := h3.eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h => hV.le_bot ⟨hL h, h4⟩)
    filter_upwards [h5, hnb] with u h6 h7
    rw [heq h7]; exact h6
  · have h3 := ((hlim t' htd).comp hκt).add (hH t ht0)
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hnb] with u hu
    have h4 : f u = N27_3Fin.bank z r (κ u) := heq hu
    show g (N27_3Fin.bank z r (κ u)) - ownMean k θ z r (N27_3Fin.bank z r (κ u)) + _ = _
    rw [h4]; ring

theorem measurable_coord {U Ob : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} (hOb : points Ob ⊆ H)
    (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H (points U)) (ha : Lift H f a) (σ : ℝ) :
    Measurable (coordField (U := U) Ob f a σ) := by
  obtain ⟨Q, -, h1, -, -⟩ := N4_6FieldCompose.pullAdd_rule (b := fun z => -σ * a z) (hd.mono hOb) (hi.mono hOb)
    (hm.mono_left hOb) (continuousOn_const.mul (ha.1.mono hOb))
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e : (fun h : Fld U => coordField Ob f a σ h φ) = fun h => pullAdd Ob f (fun z => -σ * a z) h φ := rfl
  rw [e]
  simp only [h1]
  exact (N25_2.measurable_eval (Q φ)).add_const _

/-- **The field in a chart is read from its restriction.** -/
theorem coord_restr {U V Ob : Window} (hVU : V ≤ U) {f : ℂ → ℂ} {a : ℂ → ℝ} (hOb : points Ob ⊆ H)
    (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H (points V)) (ha : Lift H f a) (σ : ℝ) (h : Fld U) :
    coordField Ob f a σ (restrictField V h) = coordField Ob f a σ h :=
  N25_6Fin.pullAdd_restr (hd.mono hOb) (hi.mono hOb) (hm.mono_left hOb) hVU
    (continuousOn_const.mul (ha.1.mono hOb)) h

theorem map_coord {U V Ob : Window} (hVU : V ≤ U) {f : ℂ → ℂ} {a : ℂ → ℝ} (hOb : points Ob ⊆ H)
    (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H (points V)) (ha : Lift H f a) (σ : ℝ)
    (μ : Measure (Fld U)) :
    μ.map (coordField Ob f a σ) = (μ.map (restrictField V)).map (coordField Ob f a σ) := by
  rw [Measure.map_map (measurable_coord hOb hd hi hm ha σ) (N2_3R.measurable_restrictField hVU)]
  congr 1
  funext h
  exact (coord_restr hVU hOb hd hi hm ha σ h).symm

/-- **The observation windows of the reference gate.** -/
theorem exists_obs {k : ℝ} (hk : flowing k) {s : ℝ} (hs : s = 1 ∨ s = -1) (j : ℕ) :
    ∃ Ob : ℕ → Window, (∀ n, points (Ob n) ⊆ H ∧ IsConnected (points (Ob n))) ∧
      (∀ L : Set ℂ, IsCompact L → (∀ w ∈ L, 0 < w.im ∨
        ∃ x : ℝ, w = x ∧ (|x| < 1 / ((j : ℝ) + 5) / 2 ∨ |x - s| < 1 / ((j : ℝ) + 5) / 2)) →
          ∃ n, L ∩ H ⊆ points (Ob n)) ∧
      ∀ (U V : Window) (f : ℂ → ℂ) (a g : ℂ → ℝ) (α β : ℝ) (μ : Measure (Fld U)), V ≤ U → Greenian V →
        Harmonic (points V) g → DifferentiableOn ℂ f H → InjOn f H → MapsTo f H (points V) → Lift H f a →
        (∀ t : ℝ, |t - 0| < 1 / ((j : ℝ) + 5) → (∀ L ⊆ points V, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), f u ∉ L) ∧
          Tendsto (fun u => g (f u) - chi k * a u - heights k (-α * chi k) 0 u) (𝓝[H] (t : ℂ)) (𝓝 0)) →
        (∀ t : ℝ, |t - s| < 1 / ((j : ℝ) + 5) → (∀ L ⊆ points V, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), f u ∉ L) ∧
          Tendsto (fun u => g (f u) - chi k * a u - heights k (-β * chi k) s u) (𝓝[H] (t : ℂ)) (𝓝 0)) →
        μ.map (restrictField V) = gffLaw V g →
        ∀ n, μ.map (coordField (Ob n) f a (chi k)) ≪
          (gateOf k 0 s α β).steps.law.map (restrictField (Ob n)) := by
  have hj : (0 : ℝ) < (j : ℝ) + 5 := by positivity
  obtain ⟨Ob, h1, h2, h3⟩ := N27_3K3.gate_comparison hk hs (δ := 1 / ((j : ℝ) + 5)) (by positivity) (by
    rw [div_lt_div_iff₀ hj (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) j])
  refine ⟨Ob, fun n => ⟨(h1 n).1, (h1 n).2.1⟩, h2, ?_⟩
  intro U V f a g α β μ hVU hG hgV hd hi hm ha h4 h5 hμ n
  rw [map_coord hVU (h1 n).1 hd hi hm ha (chi k) μ, hμ]
  refine (h3 V f a g α β hG hgV hd hi hm ha (fun t ht L hL hLc => ?_) (fun t ht => ?_) (fun t ht => (h5 t ht).2) n).1
  · rcases ht with ht | ht
    · exact (h4 t (by rwa [sub_zero])).1 L hL hLc
    · exact (h5 t ht).1 L hL hLc
  · exact (h4 t (by rwa [sub_zero])).2

end IGBlueprint.Lib.N27_3Fin
