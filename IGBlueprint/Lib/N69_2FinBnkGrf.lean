import IGBlueprint.Lib.N69_2FinBnkGrd

/-!
# Node 69.2, `BankStep`: `GoStep` at the free real points

`Mov.low`: the outward chart near a real point keeps the lower half-plane. `lap_free`: the lap of a free real point of a copy. **`go_free`**: the bank and the walk of a copy which arrive together
at a real point outside the slit go on together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co neg)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead Track clean clean_valid Over real_mem Loaded ball_conj)
open IGBlueprint.Lib.N65_4Fin (Spot turnAngle)
open IGBlueprint.Lib.N67_1Fin (Pic Both both_of co_comp co_move co_move_neg co_lift)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open IGBlueprint.Lib.N69_3Fin (toO)
open QuantumZipper (Hbar)

variable {M : ℂ → ℂ} {η : ℂ → ℝ} {y ρ : ℝ} {z : ℂ}

/-- **The lower half of the disc goes to the lower half-plane.** -/
theorem Mov.low (hM : Mov M η y ρ) (hz : z ∈ ball (y : ℂ) ρ) (h : M z ∈ Hbar) : z ∈ Hbar := by
  by_contra hn
  have hn : z.im < 0 := not_le.1 hn
  have hid := N28_2P2.plate_id
  have hO : Over M (fun z => z) (ball (y : ℂ) ρ) := ⟨isOpen_ball, fun z hz => ball_conj hz, fun z hz h => ⟨M z, hM.up z hz h, rfl⟩, fun x hx => by
    rintro ⟨w, hw, e⟩
    have hw : 0 < w.im := hw
    rw [show w = M x from e, hM.real x hx] at hw; exact lt_irrefl _ hw⟩
  have hL : Loc (ball (y : ℂ) ρ) M η := ⟨hM.diff.continuousOn.mono inter_subset_left, hM.diff.mono inter_subset_left, hM.inj.mono inter_subset_left, hM.lift⟩
  have hρ : 0 < ρ := pos_of_mem_ball hz
  have hyb : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  have h1 := (loc_diff hL hid hO).analyticOnNhd isOpen_ball
  have h2 := hM.diff.analyticOnNhd isOpen_ball
  -- a point of the upper half of the disc
  set p : ℂ := conj z with hp
  have hpb : p ∈ ball (y : ℂ) ρ := ball_conj hz
  have hpH : p ∈ H := by show 0 < (conj z).im; rw [Complex.conj_im]; linarith
  have h3 : N59_1Fin.trans M (fun z => z) =ᶠ[𝓝 p] M := by
    filter_upwards [(isOpen_ball.inter N59_2Fin.isOpen_uh).mem_nhds ⟨hpb, hpH⟩] with w hw
    exact loc_eq hL hid hO hw.1 (N59_1Fin.H_sub hw.2)
  have h4 := h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_ball _ _).isPreconnected hpb h3 hz
  have h5 := (loc_sign hL hid hO hz).2.1 hn
  rw [h4] at h5
  exact absurd h (not_le.2 h5)

variable {K : ℝ} {u : ℂ} {a : Arrival} {i : ℕ} {Ψ : SphereMap} {S : Curve} {l : ℝ} {s : Side}

/-- **The lap of a free real point.** -/
theorem lap_free (hU : Unfold u a S l Ψ) (hf : fin a i y) (hout : imR a i y ∉ Icc (a.port .left) (a.port .right)) :
    ∃ τ ∈ Ioo (lapV a l i) (lapV a l i + 1), outF a i Ψ (realPt y) = lapAt τ := by
  have h1 : Ψ (realPt (imR a i y)) ∈ lapAt '' Ioo l (l + 1) := hU.free ▸ mem_image_of_mem Ψ (Or.inr (mem_image_of_mem _ hout))
  obtain ⟨τ, hτ, e⟩ := h1
  refine ⟨τ + shfV a i, by unfold lapV; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
  have h2 : outF a i Ψ (realPt y) = coverShift (shfV a i) (Ψ (Rm a i (exchange (exchange (realPt y))))) := rfl
  rw [h2, N3_2.exchange_exchange, Rm_real hf, ← e, shift_lap]

variable {k : ℝ} {C : Set Sample} {G : ∀ d : DiskRadii, Word × Fld (diskRadiiNest d).middle.inside → Curve}
  {Q : ∀ d : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ d : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest d).middle.inside}
  {A Z W S' T : Curve} {t v t' y₁ r r' : ℝ} {φ κ : ℝ → ℝ} {m : ℕ} {σ : Side}

/-- The turns at a point of a lap. -/
theorem turn_of {τ : ℝ} (h : σ.sign * τ ∈ Ioo (-(m + 1 : ℝ)) (-m)) : τ ≠ (⌊τ⌋ : ℝ) ∧ (((if τ < 0 then ⌊τ⌋ + 1 else ⌊τ⌋ : ℤ) : ℝ) = -(σ.sign * m)) ∧ (τ < 0 ↔ σ = .right) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  cases σ
  · have h : (-1 : ℝ) * τ ∈ Ioo (-(m + 1 : ℝ)) (-m) := h
    have h1 : ⌊τ⌋ = (m : ℤ) := Int.floor_eq_iff.2 ⟨by push_cast; linarith [h.2], by push_cast; linarith [h.1]⟩
    have h2 : ¬ τ < 0 := by linarith [h.2]
    refine ⟨fun e => ?_, ?_, ?_⟩
    · rw [h1] at e; push_cast at e; linarith [h.2]
    · rw [ite_eq_right h2, h1]; show _ = -((-1 : ℝ) * m); push_cast; ring
    · exact ⟨fun h => absurd h h2, fun h => by cases h⟩
  · have h : (1 : ℝ) * τ ∈ Ioo (-(m + 1 : ℝ)) (-m) := h
    have h1 : ⌊τ⌋ = -(m : ℤ) - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩
    have h2 : τ < 0 := by linarith [h.2]
    refine ⟨fun e => ?_, ?_, ?_⟩
    · rw [h1] at e; push_cast at e; linarith [h.1]
    · rw [ite_eq_left h2, h1]; show _ = -((1 : ℝ) * m); push_cast; ring
    · exact ⟨fun _ => rfl, fun _ => h2⟩

/-- **The step at a free real point.** -/
theorem go_free (hk : 0 < a.k) (hC : Loaded a.k C G Q E) (hu : u ∈ H) (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hbv : a.b.valid) (hsv : (stp a i).valid)
    (hi : i ≤ a.index.natAbs) (hZ : Z.Simple) (hW : W.Simple) (hWc : W.trace ⊆ closure half) (hT : (W.map (outF a i Ψ)).Simple) (hX : (Z.map (coverOut u)).Simple)
    (p : Pic (coverOut u) Z φ) (sp : StrictMonoOn φ (Icc 0 1)) (q : Pic (outF a i Ψ) W κ) (sq : StrictMonoOn κ (Icc 0 1))
    (hB : Track C a.k s.θ (clean (stp a i)) (shift (ofV a i) (s.θ * chi a.k)) 0 (Curve.const (realPt 0)) W)
    (hA : Spot C a.k (turnAngle s σ m) (clean a.b) (shift a.h (turnAngle s σ m * chi a.k)) r S' A σ t' y₁)
    (hm1 : Meet (Z.map (coverOut u)) A (φ t) t') (hm2 : Ahead (Z.map (coverOut u)) A (φ t) t') (hlap : σ.sign * lapOf (Z.run t) ∈ Ioo (-(m + 1 : ℝ)) (-m))
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hZt : Z.run t ≠ pole) (hZ0 : Z.run t ≠ pt 0) (hr1 : coverOut u (Z.run t) = realPt y₁)
    (hf : fin a i y) (hy : W.run v = realPt y) (hy0 : y ≠ 0) (hout : imR a i y ∉ Icc (a.port .left) (a.port .right))
    (hm : Meet Z (W.map (outF a i Ψ)) t (κ v)) : Ahead Z (W.map (outF a i Ψ)) t (κ v) := by
  have hz := hS.slit
  have hg := gap_ne (i := i) hz.mid
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hrun : Z.run t = (W.map (outF a i Ψ)).run (κ v) := by obtain ⟨a, -, b, -, e⟩ := hm; exact (N59_1Fin.arc_run e).2
  -- the lap and the turns
  obtain ⟨τ, hτ, hFτ⟩ := lap_free hU hf hout
  have hZτ : Z.run t = lapAt τ := by rw [hrun, q.run v hvI, hy, hFτ]
  rw [hZτ, lapOf_lap] at hlap
  obtain ⟨n1, n2, n3⟩ := turn_of hlap
  obtain ⟨-, hturn⟩ := turn_lap hz hS.lap hi hg hU hτ hFτ n1
  have hside := side_lap hS hU hi hf hout hy0 hτ hFτ
  have hs0 : 0 < σ.sign * (y - 0) := by
    cases σ
    · rw [ite_eq_right (fun h => by cases n3.1 h)] at hside
      show 0 < (-1 : ℝ) * _; linarith
    · rw [ite_eq_left (n3.2 rfl)] at hside
      show 0 < (1 : ℝ) * _; linarith
  -- the outward chart
  obtain ⟨y₀, M, η, ρ₀, hρ₀, e0, hM₀, hM0, hb₀, hη₀, hre₀⟩ := exists_mov hz hg hf hout
  obtain ⟨Θ, ρ, hρ, gl⟩ := exists_glo hM₀ hρ₀
  have hsb : ball (y₀ : ℂ) ρ ⊆ ball (y₀ : ℂ) ρ₀ := ball_subset_ball hρ.2
  have hM := hM₀.small hρ.2
  have hyb : (y₀ : ℂ) ∈ ball (y₀ : ℂ) ρ := mem_ball_self hρ.1
  have hWcl : ∀ r ∈ Icc (0 : ℝ) 1, W.run r ∈ closure half := fun r hr => hWc (mem_image_of_mem _ hr)
  have hout' : ∀ r ∈ Icc (0 : ℝ) 1, coverOut u (outF a i Ψ (W.run r)) = toO a i (W.run r) := fun r hr => mt_out hS hU (hWcl r hr)
  obtain rfl : y₁ = y₀ := by
    refine N43_3Fin.realPt_injective (hr1.symm.trans (Eq.trans ?_ e0))
    rw [hrun, q.run v hvI, hout' v hvI, hy]
  have hFre : Fre a i M y₁ ρ (turnN a i y) := ⟨hg, fun z hz => hb₀ z (hsb hz), fun x hx => hre₀ x (hsb hx)⟩
  have hseen : Seen a.k M η y₁ ρ (shift a.h (turnAngle s σ m * chi a.k)) (shift (ofV a i) (s.θ * chi a.k)) :=
    seen_out hz hg hM hFre.back (c := fullTurn * turnN a i y) (fun z hz => hη₀ z ⟨hsb hz.1, hz.2⟩) (by
      rw [hturn, n2]; unfold turnAngle fullTurn; ring)
  have hΘ : Θ (W.run v) = realPt y₁ := by
    have := gl.back y₁ hyb
    rw [hM.eq hyb, hM0] at this
    rw [hy]; exact this
  -- the maps agree along the walk
  have hag : ∀ᶠ r in 𝓝 v, coverOut u (outF a i Ψ (W.run r)) = Θ (W.run r) := by
    filter_upwards [near_seen gl hρ.1 hΘ, Icc_mem_nhds hv.1 hv.2] with r hr hrI
    obtain ⟨z, hz1, hz2, hz3⟩ := hr
    have h1 : M z ∈ Hbar := N10_8Fin.mem_closed.1 (hz3 ▸ hWcl r hrI)
    rw [hout' r hrI, hz2, hz3, hFre.back z hz1 (hM.low hz1 h1)]
  obtain ⟨θ, pθ, sθ⟩ := N67_1Fin.inj_pic gl.cont gl.inj hW
  have hWΘ := N67_1Fin.simple_map hW gl.cont gl.inj
  have B1 : Both (fun r => value (coverOut u (outF a i Ψ (W.run r)))) (fun r => value ((W.map Θ).run r)) v (θ v) :=
    (both_ev (hag.mono fun r h => congrArg value h)).trans (both_fin pθ sθ hv)
  have hθ := pθ.inner sθ hv
  have hAt : A.run t' ≠ pole := by rw [hA.real]; exact OnePoint.coe_ne_infty _
  have hWt : (W.map Θ).run (θ v) ≠ pole := by rw [pθ.run v hvI, hΘ]; exact OnePoint.coe_ne_infty _
  have hFt : coverOut u (Z.run t) ≠ pole := by rw [hr1]; exact OnePoint.coe_ne_infty _
  -- down
  have h1 := go_down hZ hT hX hA.simple p sp q sq ht hv hA.time.2.le hZt hFt hm hm1
  have h2 := meet_co hA.simple hWΘ ⟨hA.time.1, hA.time.2.le⟩ ⟨hθ.1, hθ.2.le⟩ hAt hWt (h1.trans B1.inc)
  have h3 : MeetF Θ A W t' v := by
    obtain ⟨a₁, ha₁, b₁, hb₁, e⟩ := h2
    obtain ⟨b₂, hb₂, rfl⟩ : b₁ ∈ θ '' Icc 0 1 := by
      have := intermediate_value_Icc zero_le_one pθ.cts
      rw [pθ.zero, pθ.one] at this; exact this ⟨hb₁.1, hb₁.2.le.trans hθ.2.le⟩
    have h4 : b₂ < v := (sθ.lt_iff_lt hb₂ hvI).1 hb₁.2
    exact ⟨a₁, ha₁, b₂, ⟨hb₂.1, h4⟩, e.trans (pθ.part _ _ hb₂.1 h4.le hv.2.le)⟩
  -- the comparison
  obtain ⟨p₁, hp₁, q₁, hq₁, e⟩ := mov_spot hk hC hρ.1 hM gl hA hB hv (by rw [hM0]; exact hs0) hseen (chg_out hbv hsv hρ.1 hM hFre)
    (read_out hbv hsv hρ.1 hM hFre (by rw [hturn, n2])) h3
  have hq₁I : q₁ ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le.trans hq₁.1.le, hq₁.2⟩
  have h5 : Ahead A (W.map Θ) t' (θ v) := ⟨p₁, hp₁, θ q₁, ⟨sθ hvI hq₁I hq₁.1, (pθ.mem hq₁I).2⟩, e.trans (pθ.part _ _ hv.1.le hq₁.1.le hq₁.2).symm⟩
  have h6 := (co_ahead hA.simple hWΘ hA.time.1.le hθ.1.le h5 hAt).trans B1.out.symm
  -- up
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu hZ0
  have hco := N59_2Fin.continuousAt_coverOut hu hZ0
  have hN : {x : Sph | x ∈ O ∧ coverOut u x ≠ pole} ∈ 𝓝 (Z.run t) := inter_mem hO (hco.preimage_mem_nhds (isOpen_ne.mem_nhds hFt))
  have hN' : (fun ζ : ℂ => pt ζ) ⁻¹' {x : Sph | x ∈ O ∧ coverOut u x ≠ pole} ∈ 𝓝 (value (Z.run t)) := by
    refine OnePoint.continuous_coe.continuousAt.preimage_mem_nhds ?_
    rw [show ((value (Z.run t) : ℂ) : OnePoint ℂ) = Z.run t from fin_val hZt]; exact hN
  refine go_up hZ hT hX hA.simple p sp q sq ht hv hA.time.1.le hZt hFt hrun hN' (fun x hx x' hx' e => ?_) hm2 h6
  have h7 : coverOut u (pt x) = coverOut u (pt x') := by rw [← fin_val hx.2, ← fin_val hx'.2]; exact congrArg pt e
  exact OnePoint.coe_injective (hi hx.1 hx'.1 h7)

end IGBlueprint.Lib.N69_2Fin
