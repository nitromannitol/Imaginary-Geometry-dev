import IGBlueprint.Lib.N27_4_PullFlat
import IGBlueprint.Lib.N27_4_ClockSide

/-!
# Node 27.4: side and signed height of a contact through a chart

A chart with transported positions and secant angles carries the side and the signed height gap of a
contact of the two full lines to the matching contact of the two visible segments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE


theorem pull_straight {s t : ℝ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {a b A B : Passage} {σ τ : ℝ → ℝ}
    (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hl : PairLift H f L)
    (ha : ContinuousOn σ (Ico 0 1)) (hma : StrictMonoOn σ (Ico 0 1))
    (hb : ContinuousOn τ (Ico 0 1)) (hmb : StrictMonoOn τ (Ico 0 1))
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : a.pairedAt b s t) (hH : a.pos s ∈ H)
    (hfa : ∀ u ∈ Ioo (0 : ℝ) 1, f (a.pos u) = A.pos (σ u))
    (hfb : ∀ v ∈ Ioo (0 : ℝ) 1, f (b.pos v) = B.pos (τ v))
    (hsa : ∀ p ∈ secantDomain (Ico (0 : ℝ) 1),
      a.arg p.1 p.2 + L (a.pos p.1) (a.pos p.2) = A.arg (σ p.1) (σ p.2))
    (hsb : ∀ p ∈ secantDomain (Ico (0 : ℝ) 1),
      b.arg p.1 p.2 + L (b.pos p.1) (b.pos p.2) = B.arg (τ p.1) (τ p.2))
    {F : Flattening} (hF : F.straight A (σ s)) :
    ∃ G : Flattening, G.straight a s ∧
      (∀ᶠ v in 𝓝 t, G.F (b.pos v) = F.F (B.pos (τ v))) ∧
      (∀ᶠ u in 𝓝[>] s, G.angle a s u = F.angle A (σ s) (σ u)) ∧
      (∀ᶠ v in 𝓝[<] t, G.angle b v t = F.angle B (τ v) (τ t)) := by
  obtain ⟨⟨d₁, hd1, -, hac, hai, -⟩, ⟨d₂, hd2, -, hbc, hbi, -⟩, hst⟩ := hp
  obtain ⟨hF1, hF2, N, hN, hNm, hNi⟩ := hF
  obtain ⟨G, hG, U, hU, hGU, hGL⟩ := pull_flat hH hd hi hl hF1
  have hI : Icc (s - d₁) (s + d₁) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hJ : Icc (t - d₂) (t + d₂) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hUt : U ∈ 𝓝 (b.pos t) := by
    rw [← hst]
    exact hU
  let X : Set ℝ := a.pos ⁻¹' U ∩ (Icc (s - d₁) (s + d₁) ∩ Ioo (0 : ℝ) 1)
  let Y : Set ℝ := b.pos ⁻¹' U ∩ (Icc (t - d₂) (t + d₂) ∩ Ioo (0 : ℝ) 1)
  have hX : X ∈ 𝓝 s := Filter.inter_mem ((hac.continuousAt hI).preimage_mem_nhds hU)
    (Filter.inter_mem hI (Ioo_mem_nhds hs.1 hs.2))
  have hY : Y ∈ 𝓝 t := Filter.inter_mem ((hbc.continuousAt hJ).preimage_mem_nhds hUt)
    (Filter.inter_mem hJ (Ioo_mem_nhds ht.1 ht.2))
  have hsX : s ∈ X := mem_of_mem_nhds hX
  have htY : t ∈ Y := mem_of_mem_nhds hY
  have ea : ∀ u ∈ X, G.F (a.pos u) = F.F (A.pos (σ u)) := fun u hu =>
    (hGU hu.1).trans (congrArg (fun x => F.F x) (hfa u hu.2.2))
  have eb : ∀ v ∈ Y, G.F (b.pos v) = F.F (B.pos (τ v)) := fun v hv =>
    (hGU hv.1).trans (congrArg (fun x => F.F x) (hfb v hv.2.2))
  have hco : ∀ u ∈ Ioo (0 : ℝ) 1, u ∈ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1.le, hu.2⟩
  have hσ : ContinuousAt σ s := (clock_side hs ha hma).1
  refine ⟨G, ⟨hG, (ea s hsX).trans hF2, X ∩ σ ⁻¹' N,
    Filter.inter_mem hX (hσ.preimage_mem_nhds hN), fun u hu v hv huv => ?_, fun u hu => ?_⟩, ?_, ?_, ?_⟩
  · show (G.F (a.pos u)).re < (G.F (a.pos v)).re
    rw [ea u hu.1, ea v hv.1]
    exact hNm hu.2 hv.2 (hma (hco u hu.1.2.2) (hco v hv.1.2.2) huv)
  · rw [ea u hu.1]
    exact hNi _ hu.2
  · filter_upwards [hY] with v hv
    exact eb v hv
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hX] with u hsu hu
    have hne : a.pos s ≠ a.pos u := fun h => (ne_of_lt hsu) (hai hsX.2.1 hu.2.1 h)
    have h1 : a.arg s u + L (a.pos s) (a.pos u) = A.arg (σ s) (σ u) :=
      hsa (s, u) ⟨hco s hs, hco u hu.2.2, hsu⟩
    show a.arg s u + G.L (a.pos s) (a.pos u) = A.arg (σ s) (σ u) + F.L (A.pos (σ s)) (A.pos (σ u))
    rw [hGL _ hsX.1 _ hu.1 hne, ← add_assoc, h1, hfa s hs, hfa u hu.2.2]
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hY] with v hvt hv
    have hne : b.pos v ≠ b.pos t := fun h => (ne_of_lt hvt) (hbi hv.2.1 htY.2.1 h)
    have h1 : b.arg v t + L (b.pos v) (b.pos t) = B.arg (τ v) (τ t) :=
      hsb (v, t) ⟨hco v hv.2.2, hco t ht, hvt⟩
    show b.arg v t + G.L (b.pos v) (b.pos t) = B.arg (τ v) (τ t) + F.L (B.pos (τ v)) (B.pos (τ t))
    rw [hGL _ hv.1 _ htY.1 hne, ← add_assoc, h1, hfb v hv.2.2, hfb t ht]

theorem pull_signed {k d : ℝ} {e : Side} {s t : ℝ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {a b A B : Passage} {σ τ : ℝ → ℝ}
    (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hl : PairLift H f L)
    (ha : ContinuousOn σ (Ico 0 1)) (hma : StrictMonoOn σ (Ico 0 1))
    (hb : ContinuousOn τ (Ico 0 1)) (hmb : StrictMonoOn τ (Ico 0 1))
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : a.pairedAt b s t) (hH : a.pos s ∈ H)
    (hfa : ∀ u ∈ Ioo (0 : ℝ) 1, f (a.pos u) = A.pos (σ u))
    (hfb : ∀ v ∈ Ioo (0 : ℝ) 1, f (b.pos v) = B.pos (τ v))
    (hsa : ∀ p ∈ secantDomain (Ico (0 : ℝ) 1),
      a.arg p.1 p.2 + L (a.pos p.1) (a.pos p.2) = A.arg (σ p.1) (σ p.2))
    (hsb : ∀ p ∈ secantDomain (Ico (0 : ℝ) 1),
      b.arg p.1 p.2 + L (b.pos p.1) (b.pos p.2) = B.arg (τ p.1) (τ p.2))
    (hoa : a.offset = A.offset) (hob : b.offset = B.offset)
    (hon : A.onSide B (σ s) (τ t) e)
    (hsig : A.signed B k (σ s) (τ t) e d) :
    a.onSide b s t e ∧ a.signed b k s t e d := by
  obtain ⟨ct, mt, -⟩ := clock_side ht hb hmb
  obtain ⟨-, -, rs⟩ := clock_side hs ha hma
  have hlt : Tendsto τ (𝓝[<] t) (𝓝[<] (τ t)) := mt.le
  constructor
  · obtain ⟨-, F, hF, hh⟩ := hon
    obtain ⟨G, hG, hb1, -, -⟩ :=
      pull_straight hd hi hl ha hma hb hmb hs ht hp hH hfa hfb hsa hsb hF
    refine ⟨hp, G, hG, ?_⟩
    filter_upwards [hb1, ct.tendsto.eventually hh] with v h1 h2
    show 0 ≤ -e.sign * (G.F (b.pos v)).im
    rw [h1]
    exact h2
  · obtain ⟨-, F, hF, ⟨h1, h2⟩, m, n, ⟨hm, hn⟩, hgap⟩ := hsig
    obtain ⟨G, hG, hb1, ha2, hb2⟩ :=
      pull_straight hd hi hl ha hma hb hmb hs ht hp hH hfa hfb hsa hsb hF
    have hbl : ∀ᶠ v in 𝓝[<] t, G.F (b.pos v) = F.F (B.pos (τ v)) :=
      hb1.filter_mono nhdsWithin_le_nhds
    have h2' : ∃ᶠ u in Filter.map τ (𝓝[<] t), 0 < F.height e B u := by
      rw [mt]
      exact h2
    refine ⟨hp, G, hG, ⟨?_, ?_⟩, m, n, ⟨?_, ?_⟩, ?_⟩
    · filter_upwards [hbl, hlt.eventually h1] with v e1 e2
      show 0 ≤ -e.sign * (G.F (b.pos v)).im
      rw [e1]
      exact e2
    · refine ((Filter.frequently_map.1 h2').and_eventually hbl).mono fun v hv => ?_
      show 0 < -e.sign * (G.F (b.pos v)).im
      rw [hv.2]
      exact hv.1
    · filter_upwards [ha2, rs.eventually hm] with u e1 e2
      exact e1.trans e2
    · filter_upwards [hb2, hbl, hlt.eventually hn] with v e1 e2 e3
      rw [e1, e3, e2]
    · rw [hoa, hob]
      exact hgap

end IGBlueprint.Lib.N27_4
