import IGBlueprint.Lib.N69_2FinGstFlw
import IGBlueprint.Lib.N69_2FinGstLoc
import IGBlueprint.Lib.N69_2FinResG

/-!
# Node 69.2: `GoStep`

`port_case` (deterministic): the bank and the right walk of the first copy go on together at the right port. **`goStep : Inps → GoStep`** joins the cases: the interior points and the points
of the slit (`goIn`), the free real points (`go_free_loc`), the ports (`port_avoid`, `port_case`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead Track Tested clean LandsAt)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N65_4Fin (Spot turnAngle joined parentArm)
open IGBlueprint.Lib.N67_1Fin (Pic Both LandBoth)
open IGBlueprint.Lib.N69_3Fin (toO)

variable {K : ℝ} {w : Word} {u : ℂ} {a : Arrival} {i : ℕ} {Ψ : SphereMap} {S S' Z W A : Curve} {l t v t' y r : ℝ} {φ κ : ℝ → ℝ} {m : ℕ} {σ : Side} {C : Set Sample}

/-- The index is at most `0` if a point of the first copy goes to the right port. -/
theorem idx_right (hm : a.port .left < a.seam ∧ a.seam < a.port .right) (hf : fin a 0 y) (hv : imR a 0 y = a.port .right) : a.index ≤ 0 := by
  by_contra hn
  have hl : ¬ 0 = a.index.natAbs := by omega
  have hg := gap_ne (i := 0) hm
  have hex : gapV a 0 + y ≠ 0 := fun h => hf.resolve_left hl (by linarith)
  have h1 : clsV a = a.port .right := by unfold clsV; exact congrArg a.port (ite_eq_right (show ¬ a.index < 0 by omega))
  have h2 : (imR a 0 y - srcV a 0) * (gapV a 0 + y) = gapV a 0 * y := by
    unfold imR; rw [ite_eq_right hl, add_sub_cancel_right]; exact div_mul_cancel₀ _ hex
  rw [hv, ← h1, show clsV a - srcV a 0 = gapV a 0 from rfl] at h2
  exact mul_self_ne_zero.2 hg (by linarith)

/-- **The step at the right port.** -/
theorem port_case (hu : u ∈ H) (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (h : RPort a y) (hk : flowing a.k) (hb : a.b.valid) (hθ : a.θ = Side.right.θ)
    (hR : Rigid a.k C) (hC : ∀ p ∈ C, Reads a.k p.1 p.2.2)
    (hst : let W := turnW a.k ((sngD a).word a.k 0 0) 0
      W.ready → Tested a.k (bothOf C) W (sampleStage (a.k, W, sngU a a.unzipped)) (sngU a a.unzipped))
    (hZ : Z.Simple) (hW : W.Simple) (hWc : W.trace ⊆ closure half) (h0 : W.run 0 = realPt 0) (hT : (W.map (outF a 0 Ψ)).Simple)
    (p : Pic (coverOut u) Z φ) (sp : StrictMonoOn φ (Icc 0 1)) (q : Pic (outF a 0 Ψ) W κ) (sq : StrictMonoOn κ (Icc 0 1))
    (hB : Track C a.k Side.right.θ (clean (stp a 0)) (shift (ofV a 0) (Side.right.θ * chi a.k)) 0 (Curve.const (realPt 0)) W)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hyv : W.run v = realPt y) (hln : ∀ s ∈ Icc 0 v, ∃ x ∈ Icc 0 y, W.run s = realPt x)
    (hP : a.stem = (Z.map (coverOut u)).part 0 (φ t))
    (hA : Spot (bothOf C) a.k (turnAngle .right σ m) (clean a.b) (shift a.h (turnAngle .right σ m * chi a.k)) r S' A σ t' a.x)
    (hm1 : Meet (Z.map (coverOut u)) A (φ t) t') (hm2 : Ahead (Z.map (coverOut u)) A (φ t) t')
    (hL : LandsAt A t' → LandBoth a.k (shift a.h (turnAngle .right σ m * chi a.k)) r σ S' A t' a.x)
    (hZt : Z.run t ≠ pole) (hZ0 : Z.run t ≠ pt 0) (hrun : Z.run t = (W.map (outF a 0 Ψ)).run (κ v)) : Ahead Z (W.map (outF a 0 Ψ)) t (κ v) := by
  have hz := hS.slit
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hWcl : ∀ r ∈ Icc (0 : ℝ) 1, W.run r ∈ closure half := fun r hr => hWc (mem_image_of_mem _ hr)
  have hout' : ∀ r ∈ Icc (0 : ℝ) 1, coverOut u (outF a 0 Ψ (W.run r)) = toO a 0 (W.run r) := fun r hr => mt_out hS hU (hWcl r hr)
  have hr1 : coverOut u (Z.run t) = realPt a.x := by rw [hrun, q.run v hvI, hout' v hvI, hyv, h.out_y.1]
  have hFt : coverOut u (Z.run t) ≠ pole := by rw [hr1]; exact OnePoint.coe_ne_infty _
  obtain ⟨hlan, b, hb', c, hc, hbc⟩ := meet_ray hz (p.inner sp ht) hP hm1 hA.simple hA.time hA.real
  have htie := tie_side hz hS.jump.1 hA.simple hA.time hb' hc hbc hA.real hA.off hA.side (hL hlan)
  have hch : a.chosen = σ := side_chosen (tie_index hk (θ := Side.right.θ) (σ := σ) (m := m) (n := a.index) (by rw [hθ] at htie; exact htie))
  have hch' : a.chosen = .right := by unfold Arrival.chosen; exact ite_eq_left h.idx
  obtain rfl : σ = .right := hch.symm.trans hch'
  have h1 := port_step h hk hb hS.hit.2 hθ hch' hR hC hst htie hA hlan hb' hc hbc hB hv hyv hln
  have h2 := port_go h hA.simple hA.time hA.real hW hWc h0 hv hyv hln h1
  have h3 : Both (fun r => value (toO a 0 (W.run r))) (fun r => value (coverOut u (outF a 0 Ψ (W.run r)))) v v := both_ev (by
    filter_upwards [Icc_mem_nhds hv.1 hv.2] with r hr
    rw [hout' r hr])
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu hZ0
  have hco := N59_2Fin.continuousAt_coverOut hu hZ0
  have hN : {x : Sph | x ∈ O ∧ coverOut u x ≠ pole} ∈ 𝓝 (Z.run t) := inter_mem hO (hco.preimage_mem_nhds (isOpen_ne.mem_nhds hFt))
  have hN' : (fun ζ : ℂ => pt ζ) ⁻¹' {x : Sph | x ∈ O ∧ coverOut u x ≠ pole} ∈ 𝓝 (value (Z.run t)) := by
    refine OnePoint.continuous_coe.continuousAt.preimage_mem_nhds ?_
    rw [show ((value (Z.run t) : ℂ) : OnePoint ℂ) = Z.run t from fin_val hZt]; exact hN
  refine go_up_loc hZ hT (loc_img hu hZ p sp ht hZ0) hA.simple p sp q sq ht hv hA.time.1.le hZt hFt hrun hN' (fun x hx x' hx' e => ?_) hm2 (h2.trans h3.out)
  have h7 : coverOut u (pt x) = coverOut u (pt x') := by rw [← fin_val hx.2, ← fin_val hx'.2]; exact congrArg pt e
  exact OnePoint.coe_injective (hi hx.1 hx'.1 h7)

/-- **`GoStep`**: the bank and the walk of a copy go on together. -/
theorem goStep (I : N68_1Fin.Inps) : GoStep := by
  intro K w u hK hw hu
  have hkf : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  obtain ⟨E, -, hE⟩ := low_good (w := w) hK hw hu hz
  obtain ⟨C₁, hC₁, G, Q, E₁, hL₁⟩ := N59_1Fin.exists_loaded hkf.1
  obtain ⟨S₀, hS₀, hR, hRd⟩ := N62_8Fin.rigidStep hkf
  have hC := both_carrier hkf.1 hS₀
  filter_upwards [goIn I K w u hK hw hu, hE, bank_ctx I hK hw hu hz, low_track hK hw hu hC₁, low_track hK hw hu hS₀, I.lapRule K hK _ hC₁ w hw u hu,
    I.lapRule K hK _ hC w hw u hu, port_avoid hK hw hu, low_path hK hw hu, sng_strand (w := w) hK hu hC] with g g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  intro hgen l Ψ hS hU i hi s t ht v hv hm
  have hin := g1 hgen l Ψ hS hU i hi s t ht v hv hm
  have hLG := g2 _ _ hS
  obtain ⟨hZj, φ, B⟩ := g3 hgen s
  have hti := hLG.tri i hi
  have h4 := g4 hS.hit i hi s
  have h5 := g5 hS.hit i hi s
  have h8 := g8 hS.hit i hi s
  have h9 := g9 hS.hit i hi s
  have h10 := g10 hS.hit
  have h6 := g6 s t ht
  have h7 := g7 s t ht
  have hbv : (low K w u g).b.valid := N47_2Fin.outerSteps_valid K w
  have ek : (low K w u g).k = dual K := rfl
  have eb : (low K w u g).b = w.outerSteps K := rfl
  have eh : (low K w u g).h = centeredOut (dual K) g := rfl
  have eθ := hLG.eθ
  rw [show joined (fusedAt K w g u) s = geometricBanks K w u g s from hZj.symm, show parentArm (fusedAt K w g u) s = (geometricBanks K w u g s).map (coverOut u) from by rw [hZj]; rfl] at h6 h7
  rw [← ek] at hR hRd
  generalize low K w u g = a at *
  set Z := geometricBanks K w u g s with hZdef
  have hz' := hS.slit
  have hg := gap_ne (i := i) hz'.mid
  obtain ⟨κ, p, hs⟩ := mt_clock (Ψ := Ψ) hS hU hti s
  obtain ⟨m1, -, -, -, m5, m6⟩ := mt_facts (Ψ := Ψ) hS hU hti s
  have hch : halfChord (wlkV K a i s) := by cases s; exacts [hti.hL, hti.hR]
  obtain ⟨v', hv', rfl⟩ : v ∈ κ '' Icc 0 1 := by
    have := intermediate_value_Icc zero_le_one p.cts
    rw [p.zero, p.one] at this; exact this ⟨hv.1.le, hv.2.le⟩
  have hv'' : v' ∈ Ioo (0:ℝ) 1 := ⟨hv'.1.lt_of_ne fun e => hv.1.ne' (e ▸ p.zero), hv'.2.lt_of_ne fun e => hv.2.ne (e ▸ p.one)⟩
  have hrun : Z.run t = (mtV K a i Ψ s).run (κ v') := by obtain ⟨a, -, b, -, e⟩ := hm; exact (N59_1Fin.arc_run e).2
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hZcl : Z.run t ∈ closure half := B.sub (mem_image_of_mem _ htI)
  have hZ0 : Z.run t ≠ pt 0 := N67_1Fin.ne_of_start B.simple B.start t ⟨ht.1, ht.2.le⟩
  have hZt : Z.run t ≠ pole := fun e => ht.2.ne (B.simple htI ⟨zero_le_one, le_rfl⟩ (e.trans B.finish.symm))
  have hpcl : (wlkV K a i s).run v' ∈ closure half := m5 (mem_image_of_mem _ hv')
  have hcov : coverOut u (Z.run t) = toO a i ((wlkV K a i s).run v') := by
    rw [hrun, show (mtV K a i Ψ s).run (κ v') = outF a i Ψ ((wlkV K a i s).run v') from p.run v' hv']; exact mt_out hS hU hpcl
  have hhalf : toO a i ((wlkV K a i s).run v') ∈ half → Ahead Z (mtV K a i Ψ s) t (κ v') := fun h =>
    hin ((N49_5Fin.cover_half hu hZcl hZ0).1 (hcov ▸ h))
  rcases N5_2Fin.closure_half_cases' hpcl with h | h | ⟨y, hy⟩
  · exact hhalf (toO_half hz' hg h)
  · exact absurd (m6 hv' ⟨zero_le_one, le_rfl⟩ (h.trans hch.2.1.symm)) hv''.2.ne
  have h0 : (wlkV K a i s).run 0 = realPt 0 := by rw [show (wlkV K a i s).run 0 = pt 0 from hch.1]; exact congrArg pt Complex.ofReal_zero.symm
  have hy0 : y ≠ 0 := fun e => hv''.1.ne' (m6 hv' ⟨le_rfl, zero_le_one⟩ (by rw [hy, h0, e]))
  rw [hy] at hcov hhalf
  have hf : fin a i y := by
    by_contra hn
    refine h6.1 (hcov.trans ?_)
    show a.stem.hydroChart (Rm a i (realPt y)) = pole
    rw [Rm_real_pole hn, hz'.f_pole]
  have hpart : (Z.map (coverOut u)).part 0 (φ t) = (Z.part 0 t).map (coverOut u) := by
    have := B.pic.part 0 t le_rfl ht.1.le ht.2.le
    rwa [B.pic.zero] at this
  have hsv : (stp a i).valid := stp_valid hz' hbv hg
  have htoO : toO a i (realPt y) = a.stem.hydroChart (realPt (imR a i y)) := by
    show a.stem.hydroChart (Rm a i (realPt y)) = _; rw [Rm_real hf]
  by_cases hout : imR a i y ∈ Icc (a.port .left) (a.port .right)
  swap
  · -- a free real point
    have hre : ∃ y₁ : ℝ, coverOut u (Z.run t) = realPt y₁ := by
      refine ⟨(N59_2Fin.hf a.stem ((imR a i y : ℝ) : ℂ)).re, hcov.trans (htoO.trans ((hz'.f_real _).trans ?_))⟩
      exact congrArg pt (hz'.out_real hout).2
    obtain ⟨y₁, hy₁⟩ := hre
    obtain ⟨m, σ, ⟨r, S', A, t1, hM, hAh, hSp, -, -⟩, hlap⟩ := h6.2 (φ t) (B.pic.inner B.strict ht) hpart y₁ hy₁
    rw [← eb, ← eh] at hSp
    rw [← ek] at hL₁ hSp h4 hkf
    exact go_free_loc hkf.1 hL₁ hu hS hU hbv hsv hi B.simple m6 m5 m1 B.pic B.strict p hs h4 hSp hM hAh hlap ht hv'' hZt hZ0 hy₁ hf hy hy0 hout hm
  by_cases hports : ∃ τ : Side, imR a i y = a.port τ
  swap
  · -- a point of the slit
    push Not at hports
    refine hhalf ?_
    obtain ⟨r, hr, e⟩ := hz'.inner_mem hout
    rw [htoO, ← e]
    refine hz'.run_half ⟨hr.1, hr.2.lt_of_ne fun h1 => ?_⟩
    rw [h1, hz'.run_one] at e
    rcases (hz'.corner _).1 e.symm with h2 | h2
    · exact hports .left h2
    · exact hports .right h2
  obtain ⟨τ, hτ⟩ := hports
  by_cases hex : i = 0 ∧ s = .right ∧ τ = .right
  swap
  · exact absurd hy (h8 τ y hy0 hf hτ hex v' hv'')
  obtain ⟨rfl, rfl, rfl⟩ := hex
  -- the right port
  have hpos : 0 < y := by
    have h1 : 0 < (1:ℝ) * y := (port_side hz' hi hf hτ hy0).1
    linarith
  have hRP : RPort a y := ⟨hz', idx_right hz'.mid hf hτ, hf, hτ, hpos⟩
  have hln := right_line (K := K) hkf ek eθ hz' hbv h9 h0 h5 hf hτ hpos hv'' hy
  obtain ⟨t₀, ht₀, hZS⟩ := B.stem rfl
  have hZt₀ : Z.run t₀ = lapAt l := by
    rw [← hS.finish, ← hZS]; exact (N67_1Fin.run_p1 _ _ _).symm
  have hZt' : Z.run t = lapAt l := by
    rw [hrun, show (mtV K a 0 Ψ .right).run (κ v') = outF a 0 Ψ ((wlkV K a 0 .right).run v') from p.run v' hv', hy]
    show coverShift (shfV a 0) (Ψ (Rm a 0 (exchange (exchange (realPt y))))) = _
    rw [N3_2.exchange_exchange, Rm_real hf, hτ, hU.east, shift_lap]
    congr 1; unfold shfV; split_ifs <;> simp
  obtain rfl : t = t₀ := B.simple htI ⟨ht₀.1.le, ht₀.2.le⟩ (hZt'.trans hZt₀.symm)
  have hP : a.stem = (Z.map (coverOut u)).part 0 (φ t) := by rw [hpart, hZS, hS.image]
  have hx1 : coverOut u (Z.run t) = realPt a.x := hcov.trans hRP.out_y.1
  obtain ⟨m, σ, ⟨r, S', A, t1, hM, hAh, hSp, -, hL⟩, -⟩ := h7.2 (φ t) (B.pic.inner B.strict ht) hpart _ hx1
  rw [← eh] at hSp hL
  rw [← eb] at hSp
  rw [← ek] at hSp hL h5 hkf h10
  exact port_case hu hS hU hRP hkf hbv eθ hR hRd h10 B.simple m6 m5 h0 m1 B.pic B.strict p hs h5 ht hv'' hy hln hP hSp hM hAh hL hZt hZ0 hrun

end IGBlueprint.Lib.N69_2Fin
