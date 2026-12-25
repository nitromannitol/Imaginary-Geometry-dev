import IGBlueprint.Lib.N29_13FinLps
import IGBlueprint.Lib.N29_13FinLapFam

/-!
# Node 29.13: the heights of a path which runs along itself with turns

`no_lap_in`: two rays which follow a path at two times where it runs along itself with `i` additional turns, with one phase
and with matched heights: the offsets of the rays differ by `i` turns. `lap_offset`: for the angles of the two sheets this
means `i r = 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N37_1Fin (angUp)

variable {z : ℝ → ℂ} {ℓ : ℝ × ℝ → ℂ} {R : ℝ → ℝ} {a b t v v' k : ℝ} {c c' : Passage} {N i : ℤ}

/-- **The offsets of matched rays.** -/
theorem no_lap_in (hPa : Ph z ℓ a b c t v N) (hPb : Ph z ℓ a b c' (R t) v' N) (hat : a < t) (hb : R t ≤ b)
    (hc : ContinuousOn R (Ici a)) (hmono : StrictMonoOn R (Ici a)) (hlt : ∀ u ∈ Ici a, u < R u)
    (hR : ∀ u ∈ Ici a, z (R u) = deck i (z u)) (hℓ : ∀ u v, a ≤ u → u < v → ℓ (R u, R v) = ℓ (u, v))
    (hin : c.matchedIn c' k v v') : c.offset = c'.offset + chi k * (fullTurn * i) := by
  obtain ⟨u, -, w, -, huv, hwv, -, hag⟩ := hin
  obtain ⟨δ, hδ, σ, h0, hσ, hN⟩ := hPa
  obtain ⟨δ', hδ', σ', h0', hσ', hN'⟩ := hPb
  have hat' : t ∈ Ici a := hat.le
  have hx : c.pos v = c'.pos v' := by
    rw [← h0, ← h0', hσ.pos t ⟨by linarith, by linarith⟩, hσ'.pos (R t) ⟨by linarith, by linarith⟩]
    show Complex.exp (z t) = Complex.exp (z (R t))
    rw [hR t hat', N29_1.exp_deck]
  have hev := hag v ⟨huv.le, le_rfl⟩ v' ⟨hwv.le, le_rfl⟩ hx
  have hRt : Tendsto R (𝓝[<] t) (𝓝 (R t)) :=
    ((hc.continuousAt (Ici_mem_nhds hat)).tendsto).mono_left nhdsWithin_le_nhds
  have q1 : Tendsto σ (𝓝[<] t) (𝓝 v) := by
    have := (hσ.cont.continuousAt (Icc_mem_nhds (show t - δ < t by linarith) (by linarith))).tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have q2 : Tendsto (fun r => σ' (R r)) (𝓝[<] t) (𝓝 v') := by
    have := (hσ'.cont.continuousAt (Icc_mem_nhds (show R t - δ' < R t by linarith) (by linarith))).tendsto
    rw [h0'] at this
    exact this.comp hRt
  have h2 := ((q1.prodMk_nhds q2).prodMk_nhds
    ((tendsto_const_nhds (x := v)).prodMk_nhds (tendsto_const_nhds (x := v')))).eventually hev
  obtain ⟨r, g1, g2, g3, g4, g5⟩ := (h2.and ((q1.eventually (Ioi_mem_nhds huv)).and
    ((q2.eventually (Ioi_mem_nhds hwv)).and ((hRt.eventually (Ioi_mem_nhds (show R t - δ' < R t by linarith))).and
      (Ioo_mem_nhdsLT (show max a (t - δ) < t from max_lt hat (by linarith))))))).exists
  have g6 : a < r := (le_max_left _ _).trans_lt g5.1
  have g7 : t - δ < r := (le_max_right _ _).trans_lt g5.1
  have g8 : r < t := g5.2
  have g9 : R r < R t := hmono g6.le hat' g8
  have m1 : r ∈ Icc (t - δ) (t + δ) := ⟨g7.le, by linarith⟩
  have m2 : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have m1' : R r ∈ Icc (R t - δ') (R t + δ') := ⟨le_of_lt g4, by linarith⟩
  have m2' : R t ∈ Icc (R t - δ') (R t + δ') := ⟨by linarith, by linarith⟩
  have p1 : σ r < v := h0 ▸ hσ.mono m1 m2 g8
  have p2 : σ' (R r) < v' := h0' ▸ hσ'.mono m1' m2' g9
  have p3 : c.pos (σ r) = c'.pos (σ' (R r)) := by
    rw [hσ.pos r m1, hσ'.pos (R r) m1']
    show Complex.exp (z r) = Complex.exp (z (R r))
    rw [hR r g6.le, N29_1.exp_deck]
  have key : c.offset + chi k * c.arg (σ r) v = c'.offset + chi k * c'.arg (σ' (R r)) v' :=
    g1 ⟨le_of_lt g2, p1.le⟩ ⟨le_of_lt g3, p2.le⟩ ⟨huv.le, le_rfl⟩ ⟨hwv.le, le_rfl⟩ p1 p2 p3 hx
  have e1 : c.arg (σ r) v = yarg z ℓ r t + fullTurn * N := by
    rw [← h0]
    exact hN r t g6.le g8 ((hlt t hat').le.trans hb) m1 m2
  have e2 : c'.arg (σ' (R r)) v' = yarg z ℓ (R r) (R t) + fullTurn * N := by
    rw [← h0']
    exact hN' (R r) (R t) (g6.le.trans (hlt r g6.le).le) g9 hb m1' m2'
  have e3 : yarg z ℓ (R r) (R t) = yarg z ℓ r t + i * fullTurn := by
    unfold yarg
    rw [hℓ r t g6.le g8, hR r g6.le, hR t hat', N29_1.expTurn_deck]
    ring
  rw [e1, e2, e3] at key
  linear_combination key

/-- The angles of the two sheets. -/
theorem lap_offset {p : Seed} (hp : p.good) (hk : flowing p.q) {φ : ℝ} {L L' : Lab} {n n' : ℕ} {γ γ' : Ray}
    (h : (cp p.q φ L n γ).offset = (cp p.q (angUp p φ (-i)) L' n' γ').offset + chi p.q * (fullTurn * i)) : i = 0 := by
  have h1 := angUp_shift hp hk φ i
  have h2 : (Seed.flow p.q 0 0).σ = chi p.q := rfl
  have h3 : -φ * chi p.q = -(angUp p φ (-i)) * chi p.q + chi p.q * (fullTurn * i) := by
    have : -φ * (Seed.flow p.q 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow p.q 0 0).r =
      -(angUp p φ (-i)) * (Seed.flow p.q 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow p.q 0 0).r +
        chi p.q * (fullTurn * i) := h
    rw [Int.cast_zero, zero_mul, h2] at this
    linarith
  rw [h2] at h1
  have hT : fullTurn ≠ 0 := ne_of_gt (by unfold fullTurn; positivity)
  have h4 : (p.A + chi p.q) * fullTurn = p.r := by
    show (p.r / fullTurn - chi p.q + chi p.q) * fullTurn = p.r
    rw [sub_add_cancel, div_mul_cancel₀ _ hT]
  have h5 : p.r * i = 0 := by rw [← h4]; linear_combination h1 - h3
  have h6 : (i : ℝ) = 0 := (mul_eq_zero.1 h5).resolve_left (r_pos hp).ne'
  exact_mod_cast h6

end IGBlueprint.Lib.N29_13Fin
