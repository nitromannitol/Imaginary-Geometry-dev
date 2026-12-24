import IGBlueprint.Lib.N69_2FinPgmCut
import IGBlueprint.Lib.N69_2FinGstFlw
import IGBlueprint.Lib.N69_2FinStaSmp

/-!
# Node 69.2, `PortGerm`: the joint without a gap

If the gap of the joint is zero, the stem itself ends at the port, and the bank lands there with the stem. **`port_first`** (deterministic): the bank goes on as the walk of the next copy. Both
are flow lines (compared at the corner by `flow_go` and `rigid_mov`), or both run along the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW ready_iff Path wside)
open IGBlueprint.Lib.N59_1Fin (clean LandsAt LineAt Restart Tested Tip Ahead ev part_param arc_simple)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N65_4Fin (Spot)
open IGBlueprint.Lib.N69_3Fin (toO toO_cont jS jB jG)
open QuantumZipper (Hbar)

variable {a : Arrival} {C : Set Sample} {W A S' : Curve} {t r α : ℝ} {j m : ℕ} {s σ : Side}

/-! ### The start of the walk of a copy -/

/-- **The two weights at the source of a later copy.** -/
theorem start_cums (hk : flowing a.k) (hz : Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (hθ : a.θ = Side.right.θ) (j : ℕ) (ψ : ℝ) :
    (turnW a.k ((stp a (j+1)).word a.k 0 0) ψ).cum (jS a) 0 = jG a j ψ ∧ (turnW a.k ((stp a (j+1)).word a.k 0 0) ψ).cum (jS a).opp 0 = jB a j ψ / lam a.k := by
  have hsv := stp_valid (i := j+1) hz hb (gap_ne hz.mid)
  have key : ∀ (s : Side) (v : ℝ), (∀ᶠ t in 𝓝[>] (0:ℝ), (stp a (j+1)).reading a.k ψ s (s.sign * t) = v) → (turnW a.k ((stp a (j+1)).word a.k 0 0) ψ).cum s 0 = v := fun s v h => by
    have h1 := N69_3Fin.cum_root hk hsv ψ s
    rw [sub_zero] at h1
    have h2 : Tendsto (fun t : ℝ => s.sign * t) (𝓝[>] 0) (𝓝[{x | 0 < s.sign * (x - 0)}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => s.sign * t) (𝓝 0) (𝓝 (s.sign * 0)) := (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show 0 < s.sign * (s.sign * t - 0)
        rw [sub_zero, ← mul_assoc, N69_3Fin.sg_sq, one_mul]; exact ht
    obtain ⟨t, h3, h4⟩ := ((h2.eventually h1).and h).exists
    exact h3.symm.trans h4
  exact ⟨key _ _ (N69_3Fin.start_out hz hb hx hθ j ψ), key _ _ (N69_3Fin.start_in hz hb hx hθ hk j ψ)⟩

/-- **The walk of a later copy starts along the line**, if the weight of the joint is at most `-2`. -/
theorem start_line (hk : flowing a.k) (hz : Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (hθ : a.θ = Side.right.θ)
    (hP : Path a.k (stp a (j+1)) [ev s] (ofV a (j+1))) (hWs : (N47_2Fin.Wal.wk a.k (stp a (j+1)) s (ofV a (j+1))).Simple)
    (hWc : (N47_2Fin.Wal.wk a.k (stp a (j+1)) s (ofV a (j+1))).trace ⊆ closure half) (hG : jG a j s.θ ≤ -2) (hB : 0 ≤ jB a j s.θ) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ z, 0 < (jS a).sign * (z - a.x) ∧ ((N47_2Fin.Wal.wk a.k (stp a (j+1)) s (ofV a (j+1))).map (toO a (j+1))).part 0 r = linePiece a.x z := by
  obtain ⟨c1, c2⟩ := start_cums hk hz hb hx hθ j s.θ
  have hl : 0 < lam a.k := N4_3.lam_pos hk.1
  have hit : (Outward.initial a.k (stp a (j+1)) (ofV a (j+1))).state.turn a.k s.θ = turnW a.k ((stp a (j+1)).word a.k 0 0) s.θ := ini_turn'
  have hnr : ¬ ((Outward.initial a.k (stp a (j+1)) (ofV a (j+1))).state.turn a.k (ev s).θ).ready := fun h => by
    have h1 : -2 < (turnW a.k ((stp a (j+1)).word a.k 0 0) s.θ).cum (jS a) 0 := by rw [← hit]; exact (ready_iff.1 h).2 _
    rw [c1] at h1; exact absurd h1 (not_lt.2 hG)
  obtain ⟨S, ⟨p, hp, q, hq, e⟩, h | h⟩ := N69_3Fin.first_head (u := [ev s]) (i := ev s) hk (fun i hi j hj => by
    rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le) hP rfl
    (fun _ => ENNReal.zero_lt_top) (fun _ => ENNReal.zero_lt_top)
  · exact absurd h.1 hnr
  have hw : wside (Outward.initial a.k (stp a (j+1)) (ofV a (j+1))) a.k (ev s) = jS a := N69_3Fin.side_eq fun h5 => by
    have ho : ((Outward.initial a.k (stp a (j+1)) (ofV a (j+1))).state.turn a.k (ev s).θ).ordered := by
      show ((Outward.initial a.k (stp a (j+1)) (ofV a (j+1))).state.turn a.k s.θ).ordered
      rw [hit]; exact N42_1Fin.turnW_ordered (N5_2.word_ordered _ _ 0 0) _
    have h6 := N42_1Fin.wside_dead ho hnr
    rw [h5] at h6
    have h7 : (turnW a.k ((stp a (j+1)).word a.k 0 0) s.θ).cum (jS a).opp 0 ≤ -2 := by rw [← hit]; exact h6
    rw [c2] at h7
    have := div_nonneg hB hl.le
    linarith
  rw [h.2, hw] at e
  obtain ⟨r, hr, z, h1, h2⟩ := N69_3Fin.line_start hz j hWs hWc hp hq e
  exact ⟨r, hr, z, by rw [mul_sub]; linarith, h2⟩

/-! ### The corner -/

/-- The tip at the root of a half-plane. -/
theorem root_tip (σ : Side) : Tip (-σ.sign) σ (wall σ 0) 0 (fun z => z) (fun _ => 0) :=
  { plate := N28_2P2.plate_id
    closed := wall_closed σ 0
    disj := fun z hz h => absurd h.1 (show 0 < z.im from hz).ne'
    tip := Complex.ofReal_zero.symm
    mem := ⟨by simp, by simp⟩
    bd := fun s x hx => by
      by_cases h : σ.sign * (x - 0) ≤ 0
      · exact Or.inl ⟨by simp, by simpa using h⟩
      · refine Or.inr ⟨by simp, ?_⟩
        have hx : 0 < s.sign * x := hx
        rw [not_le, sub_zero] at h
        obtain rfl : s = σ := N59_1Fin.side_unique hx h
        rw [Complex.ofReal_re]
        cases s <;> simp only [Side.sign] at hx ⊢ <;> linarith
    flat := fun x _ _ => tendsto_const_nhds
    side := by cases σ <;> simp [Side.sign]
    free := fun x hx h => by
      have hx : 0 < σ.sign * x := hx
      have := h.2
      rw [Complex.ofReal_re, sub_zero] at this
      exact absurd hx (not_lt.2 this) }

/-- **The continuation at the corner is a sample in the chart of the corner.** -/
theorem corner_smp (S : Slit a.stem a.z a.x a.port a.seam) {φ : ℝ} (htie : a.chosen.opp.sign * lam a.k - φ = arriveHeight a.k a.index a.chosen - a.θ * chi a.k)
    {w₂ : Word} {c₂ : Curve} (h₂ : (w₂, (c₂, sngU a a.unzipped)) ∈ bothOf C) (hs₂ : c₂.trace ⊆ closure half) (h0 : c₂.start = pt 0) :
    ∃ w₃ c₃, (w₃, (c₃, coordField hWin (fun v => hf a.stem (a.port a.chosen + v)) (fun v => a.stem.hydroArg (a.port a.chosen + v)) (chi a.k) (shift a.h φ))) ∈ C ∧
      c₃.trace ⊆ closure half ∧ c₃.start = pt 0 ∧ c₃.map (a.stem.hydroChart ∘ translate (a.port a.chosen : ℂ)) = c₂.map (a.place a.chosen) := by
  have hfe := field_eq S htie
  set σ := a.chosen with hσ
  set G := coordField hWin (fun v => hf a.stem (a.port σ + v)) (fun v => a.stem.hydroArg (a.port σ + v)) (chi a.k) (shift a.h φ) with hG
  have hfe : sngU a a.unzipped = σ.select (N43_3Fin.flip G) G := hfe
  have hmir := N1_1.iso_toRight σ
  have hmc : ContinuousOn σ.toRight (closure half) := hmir.continuous.continuousOn
  have hmaps : MapsTo σ.toRight (closure half) (closure half) := by
    have h1 : MapsTo σ.toRight half half := by
      rintro _ ⟨z, hz, rfl⟩
      cases σ
      · exact ⟨-(star z), by show 0 < (-(star z)).im; simpa using (show 0 < z.im from hz), rfl⟩
      · exact ⟨z, hz, rfl⟩
    exact h1.closure hmir.continuous
  obtain ⟨w₃, h₃⟩ : ∃ w₃, (w₃, (c₂.map σ.toRight, G)) ∈ C := by
    rw [hfe] at h₂
    cases h : σ
    · rw [h] at h₂
      refine ⟨w₂.swap, ?_⟩
      have h4 : (w₂.swap, (c₂.map mirror, N43_3Fin.flip (N43_3Fin.flip G))) ∈ C := h₂.2
      rw [N43_3Fin.flip_flip] at h4; exact h4
    · rw [h] at h₂
      refine ⟨w₂, ?_⟩
      show (w₂, (c₂.map id, G)) ∈ C
      rw [N1_1.map_id]; exact h₂.1
  have hs₃ : (c₂.map σ.toRight).trace ⊆ closure half := by
    rw [N19_2.trace_map_eq hs₂ hmc]; rintro _ ⟨p, hp, rfl⟩; exact hmaps (hs₂ hp)
  have hFB : ContinuousOn (a.stem.hydroChart ∘ translate (a.port σ : ℂ)) (closure half) :=
    S.contF.comp (N47_2Fin.turn_translate (a.port σ)).cont.continuousOn (N47_2Fin.turn_translate (a.port σ)).maps'
  refine ⟨w₃, c₂.map σ.toRight, h₃, hs₃, ?_, N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hs₂ hmc hmaps hFB⟩
  have h1 := (N59_2Fin.map_facts' (N4_1.isCompact_trace c₂) subset_rfl (hmc.mono hs₂)).1
  rw [h1, h0]
  have : σ.toRight (pt 0) = pt 0 := by
    cases σ
    · show pt (-(star (0:ℂ))) = pt 0; simp
    · rfl
  exact this

/-- **The continuation at the corner and the walk of the next copy.** -/
theorem corner_flow (S : Slit a.stem a.z a.x a.port a.seam) (hk : 0 < a.k) (hR : Rigid a.k C) (hC : ∀ p ∈ C, Reads a.k p.1 p.2.2)
    (ht : (turnV a (j+1) : ℝ) = -((jS a).sign * m)) (hα : α = s.θ + (jS a).sign * (2 * π * m)) {w₁ w₂ : Word} {c₁ c₂ : Curve}
    (h₁ : (w₁, (c₁, coordField hWin (fun v => hf a.stem (a.port (jS a) + v)) (fun v => a.stem.hydroArg (a.port (jS a) + v)) (chi a.k) (shift a.h (α * chi a.k)))) ∈ C)
    (h₂ : (w₂, (c₂, shift (ofV a (j+1)) (s.θ * chi a.k))) ∈ C) (hc0 : c₁.start = pt 0) (hs₁ : c₁.trace ⊆ closure half) (hs₂ : c₂.trace ⊆ closure half) :
    (c₁.map (a.stem.hydroChart ∘ translate (a.port (jS a) : ℂ))).initialAgreement (c₂.map (toO a (j+1))) := by
  have hg := gap_ne (i := j+1) S.mid
  have hfin : fin a (j+1) 0 := Or.inr (by simpa using hg)
  have him : imR a (j+1) 0 = a.port (jS a) := by rw [imR_zero]; exact N69_3Fin.jS_src a j
  have htn : turnN a (j+1) 0 = turnV a (j+1) := by
    unfold turnN
    rw [zero_add, ite_eq_right (fun h : gapV a (j+1) < 0 ∧ 0 < gapV a (j+1) => lt_asymm h.1 h.2),
      ite_eq_right (fun h : 0 < gapV a (j+1) ∧ gapV a (j+1) < 0 => lt_asymm h.1 h.2), ite_self, add_zero]
  obtain ⟨N, η, ρ₀, hρ₀, hN, hN0, hNr, hNt, hNη⟩ := port_mov S hg hfin him
  set σ := jS a with hσ
  have e0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hy : (N ((0 : ℝ) : ℂ)).re = 0 := by rw [e0]; exact hN0
  have hw : 0 < a.width := sub_pos.2 (S.mid.1.trans S.mid.2)
  have hss : σ.sign * σ.sign = 1 := N69_3Fin.sg_sq σ
  have hc := hN.rcont (x := 0) (mem_ball_self hρ₀)
  have hev : ∀ᶠ x : ℝ in 𝓝 0, 0 < σ.sign * ((N x).re - (-σ.sign)) := by
    have h1 : ContinuousAt (fun x : ℝ => σ.sign * ((N x).re - (-σ.sign))) 0 := continuousAt_const.mul (hc.sub continuousAt_const)
    refine h1.eventually (lt_mem_nhds (show 0 < σ.sign * ((N ((0 : ℝ) : ℂ)).re - (-σ.sign)) from ?_))
    rw [hy, zero_sub, neg_neg, hss]; exact one_pos
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ρ := min ρ₀ (min ρ₁ a.width) with hρd
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min hρ₁ hw)
  have hle : ρ ≤ ρ₀ := min_le_left _ _
  have hM := hN.small hle
  have hsb : ∀ z ∈ ball ((0 : ℝ) : ℂ) ρ, z ∈ ball (0 : ℂ) ρ₀ := fun z hz => by rw [e0] at hz; exact ball_subset_ball hle hz
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) ρ → |x| < ρ := fun x hx => by
    rwa [e0, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hx
  have tB : Tip (-σ.sign) σ (wall σ (N ((0 : ℝ) : ℂ)).re) (N ((0 : ℝ) : ℂ)).re (fun z => z) (fun _ => 0) := by rw [hy]; exact root_tip σ
  have hsee := port_seen (σ := σ) (c := fullTurn * turnN a (j+1) 0) (p := α) (q := s.θ) S hg hM (fun z hz => hNr z (ball_subset_ball hle hz)) (fun z => hNη z)
    (by rw [htn, ht, hα]; unfold fullTurn; ring)
  have hplace : ∀ z ∈ Hbar, (a.stem.hydroChart ∘ translate (a.port σ : ℂ)) (pt z) = pt (hf a.stem (a.port σ + z)) := fun z hz => by
    have hz : 0 ≤ z.im := hz
    show a.stem.hydroChart (pt (z + (a.port σ : ℂ))) = _
    rw [S.f_pt (by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz), add_comm]
  have hFB : ContinuousOn (a.stem.hydroChart ∘ translate (a.port σ : ℂ)) (closure half) :=
    S.contF.comp (N47_2Fin.turn_translate (a.port σ)).cont.continuousOn (N47_2Fin.turn_translate (a.port σ)).maps'
  have hx0 : a.stem.hydroChart (realPt (a.port σ)) = realPt a.x := (S.corner _).2 (by cases σ; exacts [Or.inl rfl, Or.inr rfl])
  have hz0 : (a.stem.hydroChart ∘ translate (a.port σ : ℂ)) (pt 0) = realPt a.x := by
    show a.stem.hydroChart (pt (0 + (a.port σ : ℂ))) = _; rw [zero_add]; exact hx0
  refine rigid_mov (F₁ := a.stem.hydroChart ∘ translate (a.port σ : ℂ)) (F₂ := toO a (j+1)) hk hR hC hρ hM tB (fun z hz => wall_mov hM hz) (fun x hx =>
      hb₁ x (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact (hreal x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))) hsee h₁
    (by rw [self_coord]; exact h₂) hc0 hs₁ hs₂ hFB (toO_cont S hg) (fun z hz hz' w hw e => ?_) (fun z hz hz' e => ?_)
  · have e : w = N z := e
    rw [hplace z hz', e, hNt z (hsb z hz) hz']
  · rw [hz0, hplace z hz'] at e
    have hz' : 0 ≤ z.im := hz'
    rcases hz'.eq_or_lt with h1 | h1
    · have h2 : z = (z.re : ℂ) := N59_1Fin.real_of h1.symm
      rw [h2] at e hz ⊢
      rw [← Complex.ofReal_add, ← S.f_real] at e
      have h4 := (hreal _ hz).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h5 : a.width = a.port .right - a.port .left := rfl
      rw [abs_lt] at h4
      have h6 := (S.corner _).1 e
      suffices z.re = 0 by rw [this, e0]
      cases h : σ <;> rw [h] at h6 <;> rcases h6 with h6 | h6 <;> linarith [h4.1, h4.2]
    · exfalso
      have h2 : hf a.stem (a.port σ + z) ∈ H := (S.ext_sub_H (S.bij.mapsTo (show 0 < ((a.port σ : ℂ) + z).im by
        rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact h1))).1
      have h3 : hf a.stem (a.port σ + z) = (a.x : ℂ) := OnePoint.coe_injective e
      rw [h3] at h2
      exact lt_irrefl (0:ℝ) (by simpa using (show 0 < ((a.x : ℝ) : ℂ).im from h2))

end IGBlueprint.Lib.N69_2Fin
