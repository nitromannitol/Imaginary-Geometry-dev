import IGBlueprint.Lib.N72_8FinTtcRid
import IGBlueprint.Lib.N72_8FinTtcOkk
import IGBlueprint.Lib.N72_3FinNulDefs

/-!
# Node 72.8, `TurnCone`: the proof of the repaired text

`turnConeS : TurnConeS`. The lists are `hgts p` (heights at the circle) and `gaps p` (the values `gapOf p s m N`), the full sets are the good samples (`Ttl.exists_nice`) and the walks which stay in the
closed half-plane (`tameW`). `stand` gives the stage on the right of the lap (`cap_slit`), `back` the way back to the cone (`ride_back`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin IGBlueprint.Lib.N72_8Fin.Tsn
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open QuantumZipper (Hbar)

/-- The gaps. -/
def gaps (p : ConeProfile) : Set ℝ := range fun z : Side × (ℤ × ℤ) => gapOf p z.1 z.2.1 z.2.2

theorem sides_countable : (univ : Set Side).Countable :=
  ((countable_singleton Side.left).insert Side.right).mono fun s _ => by cases s <;> simp

theorem gaps_countable (p : ConeProfile) : (gaps p).Countable := by
  have h : ((univ : Set Side) ×ˢ (univ : Set (ℤ × ℤ))).Countable := sides_countable.prod countable_univ
  refine (h.image fun z : Side × (ℤ × ℤ) => gapOf p z.1 z.2.1 z.2.2).mono ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨z, ⟨mem_univ _, mem_univ _⟩, rfl⟩

variable {D : Dat} {m N : ℤ} {r₁ : ℝ} {Γ : ℂ → ℂ} {n : ℝ → ℝ}

/-- **The way back.** -/
theorem Geo.back (g : Geo D r₁ m Γ n) (h : D.Ok) {ρ : ℝ} (hρ : ρ < r₁) (hs : ∀ o ∈ Icc 0 (D.σ D.r), ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < ρ ∧ D.Y.path.run o = pt z)
    {y₀ : ℝ} (hy : y₀ ∈ Ioo (-r₁) 0) (hy2 : D.R.F (realPt y₀) = D.X.run D.t) {E₀ : Set StS}
    (hR : ∃ w' X' h', (w', (X', h')) ∈ E₀ ∧ ∃ Φ a' x₀ ρ ε κ, Φ x₀ = Γ y₀ ∧
      RealRide (dual D.p.K) (W := hWin) (shift D.h (-gapOf D.p D.s m N)) (fun o => Γ (value (D.Y.path.run o))) (D.σ D.t) w' X' h' Φ a' 0 x₀ ρ ε κ) :
    RideAt D.p E₀ D.x D.s D.X D.t := by
  obtain ⟨w', X', h', hE, Φ, a', x₀, ρ', ε', κ', hΦ, R⟩ := hR
  have hy' : y₀ ∈ Ioo (-r₁) r₁ := ⟨hy.1, hy.2.trans g.rad⟩
  have e0 : Γ y₀ = (((Γ y₀).re : ℝ) : ℂ) := Complex.ext rfl (by rw [g.land_real h hy hy2, Complex.ofReal_im])
  obtain ⟨c, c1, c2, -, c4, c5⟩ := g.real_of h hy e0
  obtain ⟨z, hz, hz0⟩ := h.land
  have k1 := g.key y₀ (Geo.real_in hy').1 (Geo.real_in hy').2
  rw [e0, show D.Z (pt (((Γ y₀).re : ℝ) : ℂ)) = realPt c from c1, show D.R.F (pt (y₀ : ℂ)) = realPt z from hy2.trans hz] at k1
  have hne := h.fb_ne g.lt g.nB (Ioo_subset_Icc_self hy')
  rw [c2] at hne
  obtain ⟨ε₀, hε₀, W, hW, hWi, hC, hn⟩ := bk_near h c1 c4 c5 k1 hne.2 hz0
  obtain ⟨t0, t1, t2, -⟩ := h.st.time
  obtain ⟨Φ₂, a₂, a₀, x₂, ρ₂, ε₂, κ₂, R₂⟩ := ride_back h R (hΦ.trans e0) hε₀ hW hWi hC hn t1 t2 rfl h.st.clk h.st.mono fun o ho => by
    have i1 : D.σ o ∈ Icc 0 (D.σ D.r) := ⟨(h.st.maps ho).1.le, h.st.mono.monotoneOn ho ⟨(t1.trans t2).le, le_rfl⟩ ho.2⟩
    obtain ⟨ζ, z1, z2, z3⟩ := hs _ i1
    have i2 := (h.st.run o ho).2
    rw [show D.Y.path.run (D.σ o) = pt ζ from z3] at i2
    show value (D.X.run o) = value (coverShift (-m) (D.f (D.Z (pt (Γ (value (D.Y.path.run (D.σ o))))))))
    rw [z3, show value (pt ζ) = ζ from rfl, g.key ζ z1 (z2.trans hρ), N59_2Fin.coverShift_neg, i2]
  exact ⟨W, hW, hWi, w', X', h', hE, Φ₂, a₂, a₀, x₂, ρ₂, ε₂, κ₂, R₂⟩

/-- **The stage on the right of the lap, and the way back.** -/
theorem stand (h : D.Ok) : ∃ gp ∈ gaps D.p, 0 < gp ∧ gp < 2 * lam (dual D.p.K) ∧ ∃ Γ a r q T₁ t₀ t₁ y₀ ν,
    CapSlit (dual D.p.K) gp (hgts D.p) D.w₁ D.X₁ D.h D.w D.Y D.g Γ a r q T₁ t₀ t₁ y₀ ν ∧
      ∀ E₀ : Set StS, (∃ w' X' h', (w', (X', h')) ∈ E₀ ∧ ∃ Φ a' x₀ ρ ε κ, Φ x₀ = Γ y₀ ∧
        RealRide (dual D.p.K) (W := hWin) (shift D.h (-gp)) (fun o => Γ (value (D.Y.path.run o))) t₀ w' X' h' Φ a' 0 x₀ ρ ε κ) → RideAt D.p E₀ D.x D.s D.X D.t := by
  obtain ⟨ρ, hρ, hs⟩ := h.stay
  obtain ⟨y₀, y1, y2, y3, y4⟩ := h.land_at
  obtain ⟨r₁, r1, r2⟩ := exists_between hρ.2
  obtain ⟨m, Γ, n, g⟩ := h.exists_geo (hρ.1.trans r1) r2
  obtain ⟨a, ha, h0⟩ := g.exists_arg h
  obtain ⟨N, hf, -⟩ := g.cap_fld h ha
  have hy : y₀ ∈ Ioo (-r₁) 0 := ⟨by linarith [(abs_lt.1 (y3 ρ hs)).1], y1⟩
  obtain ⟨g0, g1⟩ := Geo.gap_pos h (g.gap_eq h ha h0 hf)
  exact ⟨_, ⟨(D.s, (m, N)), rfl⟩, g0, g1, Γ, a, r₁, D.q, _, _, _, y₀, _, g.cap_slit h ha h0 hf hρ.1 r1 hs hy y2 y4, fun E₀ hR => g.back h r1 hs hy y4 hR⟩

/-- **The text `TurnConeS`.** -/
theorem turnConeS : TurnConeS := by
  intro p hp
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1.1
  obtain ⟨E₁, hE₁, hn⟩ := Ttl.exists_nice hk
  refine ⟨hgts p, gaps p, hgts_countable p, gaps_countable p, E₁, hE₁, tameW (dual p.K), tame_full hk, fun E _ hE S _ hS1 hS2 => ?_⟩
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x hgd hf hsh d hd s t ht hr hm w Y g hg e hc
  obtain ⟨R, q, W, l, r, σ, ν, hc⟩ := hc
  obtain ⟨c, -, -, -, y, z, -, hz, -⟩ := id hr
  have hz0 : z ≠ 0 := fun e0 => hm z hz (Or.inl e0)
  obtain ⟨U, f, a, b, O, V, G, A, lB, rB, q₀, w₀, v, s₀, s₁, Z, α, w₁, X₁, h, κ, m1, hok⟩ :=
    ok_of hp (fun w X h hh => hn w X h (hE hh)) hS1 hS2 (hgd hf) hd.rcd hd.lap.2.1 ⟨z, hz, hz0⟩ hg hc
  obtain ⟨gp, k1, k2, k3, k4⟩ := stand hok
  exact ⟨w₁, X₁, h, m1, gp, k1, k2, k3, k4⟩

end IGBlueprint.Lib.N72_8Fin.Ttc
