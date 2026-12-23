import IGBlueprint.Lib.N10_7FinLdr
import IGBlueprint.Lib.N8_1FinBack
import IGBlueprint.Lib.N8_1FinShift

/-!
# Node 10.9, step S1: the side disk read in another scale

The deterministic lemmas of 10.7 are stated for marks beyond the point `T 1` of the side disk. The chart followed by a
dilation is again a chart of the side disk, so they hold for marks beyond `T a`, for every `a > 0`:
`bot_far_at`, `bot_lad_at`, `split_le_at`, `top_lad_at`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9MkFin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N7_3Fin hiding pth

theorem dil_low {a : ℝ} (ha : 0 < a) (r : ℝ) (q : Sph) : dilation a q ∈ lowC r ↔ q ∈ lowC (a⁻¹ * r) := by
  induction q using OnePoint.rec with
  | infty => exact iff_of_false (pole_lowC r) (pole_lowC _)
  | coe z =>
    show pt ((a : ℂ) * z) ∈ _ ↔ pt z ∈ _
    rw [mem_lowC, mem_lowC, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, le_inv_mul_iff₀ ha]

/-- The two charts have the same low sets, with radii in the ratio `b`. -/
def Res (Φ' Φ : SphereMap) (b : ℝ) : Prop := ∀ q r, Φ' q ∈ lowC r ↔ Φ q ∈ lowC (b * r)

theorem res_dil {a : ℝ} (ha : 0 < a) (D : SphereMap) : Res (dilation a ∘ D) D a⁻¹ := fun q r => dil_low ha r (D q)

theorem res_exch {a : ℝ} (ha : 0 < a) (D : SphereMap) : Res (exchange ∘ dilation a ∘ D) (exchange ∘ D) a := by
  intro q r
  show exchange (dilation a (D q)) ∈ _ ↔ exchange (D q) ∈ _
  have h := N17_2Rev.dilation_exchange (inv_pos.2 ha) (D q)
  rw [inv_inv] at h
  rw [← h, dil_low (inv_pos.2 ha), inv_inv]

theorem Res.comp {Φ' Φ : SphereMap} {b : ℝ} (h : Res Φ' Φ b) (f : SphereMap) : Res (Φ' ∘ f) (Φ ∘ f) b :=
  fun q r => h (f q) r

theorem lev_mul (b ρ L x : ℝ) : b * lev ρ L x = lev (b * ρ) L x := by unfold lev; ring

theorem Res.lad {Φ' Φ : SphereMap} {b : ℝ} (h : Res Φ' Φ b) {s : Side} {ρ L : ℝ} {N : ℕ} {y : ℕ → ℝ}
    (hl : Lad s Φ' ρ L N y) : Lad s Φ (b * ρ) L N y :=
  ⟨hl.nn, fun j hj x h0 h1 h2 => hl.hi j hj x h0 h1 ((h _ _).2 (by rwa [lev_mul])),
    fun j hj x h1 => by rw [← lev_mul]; exact (h _ _).1 (hl.lo j hj x h1)⟩

theorem Res.split {Φ' Φ : SphereMap} {b : ℝ} (h : Res Φ' Φ b) (γ : Curve) (x y : ℝ) :
    N10_7Fin.SplitAt Φ' γ x y ↔ N10_7Fin.SplitAt Φ γ (b * x) (b * y) := by
  unfold N10_7Fin.SplitAt
  simp only [h _ x, h _ y]

theorem Res.piece {Φ' Φ : SphereMap} {b : ℝ} (h : Res Φ' Φ b) {p : Pass} {r : ℝ} {n : ℕ} :
    PieceHigh p Φ' r n ↔ PieceHigh p Φ (b * r) n := by
  unfold PieceHigh
  simp only [h _ r]

/-- The bank of the disk in the new scale. -/
def dT (a : ℝ) (ha : 0 < a) (T : ℝ ≃o ℝ) : ℝ ≃o ℝ := (OrderIso.mulLeft₀ a⁻¹ (inv_pos.2 ha)).trans T

theorem dT_apply {a : ℝ} (ha : 0 < a) (T : ℝ ≃o ℝ) (x : ℝ) : dT a ha T x = T (a⁻¹ * x) := rfl

/-- **The side disk in another scale.** -/
theorem dsk_dil {s : Side} {D : SphereMap} {T : ℝ ≃o ℝ} (hD : Dsk s D T) {a : ℝ} (ha : 0 < a) :
    Dsk s (dilation a ∘ D) (dT a ha T) where
  cht := by
    refine N9_3Fin.Cht.comp ?_ hD.cht
    rw [N17_2Chart.dilation_eq]
    exact (N7_3Fin.Emb.aff ha 0).cht
  zero := by
    show dilation a (D (pt 0)) = _
    rw [hD.zero]
    show pt ((a : ℂ) * 0) = _
    rw [mul_zero]
  inf := by
    show dilation a (D pole) = _
    rw [hD.inf]; rfl
  t0 := by rw [dT_apply, mul_zero, hD.t0]
  bank := fun x hx => by
    show dilation a (D _) = _
    rw [dT_apply, hD.bank _ (mul_nonneg (inv_pos.2 ha).le hx)]
    show pt ((a : ℂ) * ((s.sign * (a⁻¹ * x) : ℝ) : ℂ)) = pt ((s.sign * x : ℝ) : ℂ)
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp

variable {D : SphereMap} {T : ℝ ≃o ℝ} {p : Pass} {a : ℝ}

theorem dT_inv (ha : 0 < a) (T : ℝ ≃o ℝ) : dT a⁻¹ (inv_pos.2 ha) T 1 = T a := by rw [dT_apply, inv_inv, mul_one]

theorem bot_far_at (ha : 0 < a) (hD : Dsk p.side D T) (hm : ∀ i ∈ p.data.steps, T a ≤ i.1) {r : ℝ} (hr : r < a) :
    FarHigh p D r := by
  have h := bot_far (dsk_dil hD (inv_pos.2 ha)) (by rwa [dT_inv ha]) (r := a⁻¹ * r)
    (by rwa [inv_mul_lt_iff₀ ha, mul_one])
  have e : a⁻¹⁻¹ * (a⁻¹ * r) = r := by field_simp
  have hR := res_dil (inv_pos.2 ha) D
  refine ⟨fun h2 => h.1 ((hR _ _).2 (by rwa [e])), fun i hi x hx h2 => h.2 i hi x hx ((hR _ _).2 (by rwa [e]))⟩

/-- **The ladder of the second pass at the bottom end.** -/
theorem bot_lad_at (ha : 0 < a) (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hD : Dsk p.side D T) {m : ℕ}
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true)
    (hm : ∀ i ∈ p.data.steps, T a ≤ i.1) {ρ L : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < a) (hL : 0 < L) {N : ℕ}
    (hs : (p.cursor 0).w.ready → ∀ j ≤ N + 1, N10_7Fin.SplitAt D (pth p 0) (lev ρ L (8 * j + 1)) (lev ρ L (8 * j + 4)))
    (hhigh : ∀ n ≤ m, 0 < n → PieceHigh p D ρ n) :
    ∃ y : ℕ → ℝ, Lad p.side.opp (D ∘ p.retained.chart ∘ exchange) (lev ρ L 8) L N y ∧
      ∀ i ∈ p.remaining.flip.steps, i.1 ≤ y 0 := by
  have hr := res_dil (inv_pos.2 ha) D
  have e : ∀ x, a⁻¹⁻¹ * (a⁻¹ * x) = x := fun x => by field_simp
  obtain ⟨y, h2, h3⟩ := bot_lad (N := N) (ρ := a⁻¹ * ρ) hk hu hR (dsk_dil hD (inv_pos.2 ha)) h0 h1
    (by rwa [dT_inv ha]) (mul_pos (inv_pos.2 ha) hρ) (by rwa [inv_mul_lt_iff₀ ha, mul_one]) hL
    (fun hw j hj => by
      rw [hr.split, ← lev_mul, ← lev_mul, e, e]; exact hs hw j hj)
    (fun n hn hn0 => by rw [hr.piece, e]; exact hhigh n hn hn0)
  refine ⟨y, ?_, h3⟩
  have h4 := Res.lad (hr.comp (p.retained.chart ∘ exchange)) h2
  rwa [← lev_mul, e] at h4

/-- **The ladder of the first pass at the top end.** -/
theorem top_lad_at (ha : 0 < a) {s : Side} (hD : Dsk s D T) {ρ L : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ a) (hL : 0 < L) (N : ℕ)
    {l : Marks} (hm : ∀ i ∈ l, i.1 ≤ T a⁻¹) :
    ∃ y : ℕ → ℝ, Lad s (exchange ∘ D) ρ L N y ∧ ∀ i ∈ l, i.1 ≤ y 0 := by
  obtain ⟨y, h2, h3⟩ := top_lad (dsk_dil hD ha) (ρ := a⁻¹ * ρ) (mul_pos (inv_pos.2 ha) hρ)
    (by rwa [inv_mul_le_iff₀ ha, mul_one]) hL N (l := l) (by rwa [dT_apply, mul_one])
  refine ⟨y, ?_, h3⟩
  have h4 := Res.lad (res_exch ha D) h2
  rwa [show a * (a⁻¹ * ρ) = ρ by field_simp] at h4

/-- **The first piece splits between two levels.** -/
theorem split_le_at {k : ℝ} (hk : ordinary k) {β BB : ℝ} (hβ : 0 < β) (hBB : 0 ≤ BB) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {w : Word} {s : Side} {D : SphereMap} {T : ℝ ≃o ℝ} {a L : ℝ}, w.ready →
      Dsk s D T → (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ BB) →
      (∀ z ∈ Ico 0 (T c₀), -2 + β ≤ w.cum s z) → (∀ m ∈ w.sites s, 0 < s.sign * m → T c₀ ≤ s.sign * m) →
      0 < a → a ≤ c₀ → 0 ≤ L →
      chordal k w {c | ¬ N10_7Fin.SplitAt D c a (Real.exp (-(3 * L)) * a)} ≤ ENNReal.ofReal (C * Real.exp (-c * L)) := by
  obtain ⟨C, c, hC, hc, H⟩ := split_le hk hβ hBB
  refine ⟨C, c, hC, hc, fun {w s D T a L} hw hD h1 h2 h3 h4 ha ha1 hL => ?_⟩
  have h := H hw (dsk_dil hD (inv_pos.2 hc₀)) h1 h2 (by rwa [dT_inv hc₀]) (by rwa [dT_inv hc₀])
    (mul_pos (inv_pos.2 hc₀) ha) (by rwa [inv_mul_le_iff₀ hc₀, mul_one]) hL
  have hr := res_dil (inv_pos.2 hc₀) D
  have e : ∀ x, c₀⁻¹⁻¹ * (c₀⁻¹ * x) = x := fun x => by field_simp
  have e' : ∀ x, c₀⁻¹⁻¹ * (Real.exp (-(3 * L)) * (c₀⁻¹ * x)) = Real.exp (-(3 * L)) * x := fun x => by field_simp
  simpa only [hr.split, e, e'] using h

end IGBlueprint.Lib.N10_9MkFin
