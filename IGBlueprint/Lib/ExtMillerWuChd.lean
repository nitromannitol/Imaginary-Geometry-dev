import IGBlueprint.Lib.ExtMillerWuNegP
import IGBlueprint.Lib.N6_1C9T
import IGBlueprint.Lib.N14_1Cum

/-!
# Miller–Wu, intersection dimension: rich and small families for the chordal law
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory TopologicalSpace
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib

/-- A positive real point of the trace is hit in the sense of the flow. -/
theorem Hs_of_hit {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {c : ℝ} (hc : c ∈ a.path.realTrace) (hc0 : 0 < c) :
    c ∈ Hs (fun s : ℝ => a.W s.toNNReal) := by
  refine ⟨hc0, fun y hcy => ?_⟩
  have hx0 : a.W 0 < c := by rw [hW0]; exact hc0
  have hy0 : a.W 0 < y := by linarith
  have hηc : Continuous a.η := by
    have := hg.1.2.1
    rw [hl] at this
    exact continuousOn_univ.1 (by simpa using this)
  obtain ⟨t', -, ht'⟩ := N5_1.hit_time hg hc
  set S : Set ℝ≥0 := {t | a.η t = (c : ℂ)}
  have hSc : IsClosed S := isClosed_eq hηc continuous_const
  have hSm : sInf S ∈ S := hSc.csInf_mem ⟨t', ht'⟩ (OrderBot.bddBelow S)
  set t := sInf S
  have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  refine ⟨t, ?_, fun h => ?_⟩
  · by_contra hy
    obtain ⟨s, hs, b, hb, hη⟩ := N6_1.exists_visit_of_not_exposed hg hW hW0 htl
      (hc0.trans hcy) (fun h => hy ((N2_6.exposed_iff_alive a.toDrive hW hy0 t).1 h))
    have hgt := hg.1
    rw [hl] at hgt
    refine Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hW0 hgt hη
      (Or.inr ⟨hc0, hcy.trans_le hb⟩) (fun u hu he => ?_) t hSm
    have h1 : t ≤ u := csInf_le (OrderBot.bddBelow S) he
    have h3 : s = t := le_antisymm hs (h1.trans hu)
    rw [h3, show a.η t = (c : ℂ) from hSm] at hη
    have : c = b := by exact_mod_cast hη
    linarith
  · exact N6_1C.not_exposed_of_eta hg hW hW0 htl hc0 le_rfl hSm
      ((N2_6.exposed_iff_alive a.toDrive hW hx0 t).2 h)

/-- The set `K` meets each piece of a countable decomposition in a family of small weight. -/
def Small {ι : Type*} (l r : ι → ℝ) (d : ι → ℝ≥0∞) (K : Set ℝ) : Prop :=
  ∃ (C : Set ℝ) (A : ℕ × ℕ → Set ℝ) (δ : ℕ × ℕ → ℝ), C.Countable ∧ K ⊆ C ∪ ⋃ j, A j ∧
    ∀ j, 0 < δ j ∧ ∑' i, {i | r i - l i ≤ δ j ∧ (A j ∩ Icc (l i) (r i)).Nonempty}.indicator d i ≠ ∞

theorem chordal_eq_map {k : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage} (hX : Measurable X)
    (hlaw : e.law.map X = stageLaw k w) (hg : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt) :
    chordal k w = e.law.map fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) := by
  show (stageLaw k w).map Stage.path = _
  rw [← hlaw]
  have h1 : ∀ᵐ x ∂e.law.map X, x ∈ PathMeasurable.good := by
    rw [ae_map_iff (p := fun x : Stage => x ∈ PathMeasurable.good) hX.aemeasurable
      PathMeasurable.measurableSet_good]
    exact hg.mono fun f h => PathMeasurable.good_of_generated h.1
  rw [Measure.map_congr (h1.mono fun x hx => PathMeasurable.path_eq_raw hx),
    Measure.map_map PathMeasurable.measurable_path' hX]
  rfl

/-- **Small families for the chordal law.** -/
theorem chordal_small {k ρ : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hρ : -2 < ρ) (hρ₂ : k / 2 - 4 < ρ)
    (hρ₃ : ρ < k / 2 - 2) {m : Marks} (hl : (wl m ρ).legal) {ι : Type*} [Countable ι]
    {l r : ι → ℝ} (hlr : ∀ i, l i < r i) (d : ι → ℝ≥0∞)
    (hd : ∑' i, d i * ENNReal.ofReal ((r i - l i) ^ al k ρ) ≠ ∞) :
    ∀ᵐ c ∂chordal k (wl m ρ), Small l r d (c.realTrace ∩ Ioi 0) := by
  obtain ⟨e, X, 𝓖, W, V, VL, B, hstd, hP, hXm, hlaw, hLf, hgood⟩ := exists_lf hk hk4 hρ hρ₃ hl
  rw [chordal_eq_map hXm hlaw (hgood.mono fun ω h => h.1)]
  refine ae_map_of_ae (PathMeasurable.measurable_path'.comp hXm) (p := fun c : Curve =>
    Small l r d (c.realTrace ∩ Ioi 0)) ?_
  filter_upwards [hgood, hLf.neg (by linarith) hlr d hd] with ω h1 h2
  obtain ⟨C, A, δ, hC, hK, hA⟩ := h2
  have h3 := h1.1
  show Small l r d ((Curve.ofRaw (PathMeasurable.raw (X ω))).realTrace ∩ Ioi 0)
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h3.1)]
  refine ⟨C, A, δ, hC, fun x hx => hK ?_, hA⟩
  have := Hs_of_hit h3.1 h3.2.1 h3.2.2.1.1 h3.2.2.2 hx.1 hx.2
  have e : wr W ω = fun s : ℝ => (X ω).W s.toNNReal := funext fun s => h1.2.1 _
  rwa [e]

/-- **Rich families for the chordal law.** -/
theorem chordal_rich {k ρ : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hρ : -2 < ρ) (hρ₂ : k / 2 - 4 < ρ)
    (hρ₃ : ρ < k / 2 - 2) {m : Marks} (hl : (wl m ρ).legal)
    {η x₀ x₁ c₀ L₀ : ℝ} (hη : 0 < η) (hη1 : η < al k ρ) (hx0 : 0 < x₀) (hc0 : 0 < c₀) (hL0 : 0 < L₀)
    {εs : ℕ → ℝ} (hε0 : ∀ n, 0 < εs n) (hεt : Tendsto εs atTop (𝓝 0)) {S : ℕ → Finset ℕ}
    {l r w : ℕ → ℕ → ℝ} {e : ℕ → ℕ → ℕ → ℝ}
    (hF : ∀ n, Fam (al k ρ) η x₀ x₁ c₀ L₀ (εs n) (S n) (l n) (r n) (w n) (e n))
    (hs : ∀ n, ∀ i ∈ S n, r n i - l n i ≤ εs n) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ¬ ∀ᵐ y ∂chordal k (wl m ρ), ¬ ∃ᶠ n in atTop,
      Rich (al k ρ) c L (εs n) (S n) (l n) (r n) (w n) (e n) y.realTrace := by
  obtain ⟨e', X, 𝓖, W, V, VL, B, hstd, hP, hXm, hlaw, hLf, hgood⟩ := exists_lf hk hk4 hρ hρ₃ hl
  obtain ⟨c, L, hc, hL, h⟩ := hLf.pos (hgood.mono fun ω h => h.2.2) hk4 (by linarith) (by linarith) hρ₃
    hη hη1 hx0 hc0 hL0 hε0 hεt hF hs (A := fun ω => (X ω).path.realTrace) (by
      filter_upwards [hgood] with ω h1 x y hx ⟨s, h2, h3⟩
      have e : wr W ω = fun s : ℝ => (X ω).W s.toNNReal := funext fun s => h1.2.1 _
      rw [e] at h2 h3
      exact hit_of_swallow h1.1.1 h1.1.2.1 h1.1.2.2.1.1 h1.1.2.2.2 hx h2 h3)
  refine ⟨c, L, hc, hL, fun hcon => h ?_⟩
  rw [chordal_eq_map hXm hlaw (hgood.mono fun ω h => h.1)] at hcon
  have h1 := ae_of_ae_map (PathMeasurable.measurable_path'.comp hXm).aemeasurable hcon
  filter_upwards [h1, hgood] with ω h2 h3
  simp only [Function.comp_apply] at h2
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h3.1.1)] at h2
  exact h2

end IGBlueprint.Lib.ExtMillerWu
