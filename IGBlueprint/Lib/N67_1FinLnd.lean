import IGBlueprint.Lib.N67_1FinBth
import IGBlueprint.Lib.N67_1FinBrk
import IGBlueprint.Lib.N65_4FinRay
import IGBlueprint.Lib.N51_3FinBrb

/-!
# Node 67.1: a bank which lands is a landing ray

At interior points the bank runs along the rays of a dense list (`RideStep` of 65.4). `ride_lands`: if the bank is in the half-plane between two times and is real at the
second time, then a ray of the list lands there. So the bank does not land at a mark (`N67_1Fin.no_mark`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_2Fin (Lands lands_iff)
open IGBlueprint.Lib.N28_2Fin (Co Fol neg LocArc)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N50_2Fin.TailE (Rd)
open IGBlueprint.Lib.N65_4Fin (Rides RayGood RideStep fol_go fol_unique)

variable {K : ℝ} {w : Word} {z : ℕ → ℂ} {g : HField} {s : Side} {X : Curve}

/-- An increasing homeomorphism of the line onto an interval. -/
theorem exists_line {a b : ℝ} (hab : a < b) : ∃ ψ : ℝ → ℝ, Continuous ψ ∧ StrictMono ψ ∧ (∀ u, ψ u ∈ Ioo a b) ∧ Tendsto ψ atTop (𝓝 b) := by
  refine ⟨fun u => a + (b - a) * Real.sigmoid u, by fun_prop, fun u v huv => ?_, fun u => ?_, ?_⟩
  · have := Real.sigmoid_strictMono huv
    have h : 0 < b - a := by linarith
    show a + _ < a + _
    nlinarith
  · have h1 := Real.sigmoid_pos u
    have h2 := Real.sigmoid_lt_one u
    constructor <;> nlinarith
  · have := (Real.tendsto_sigmoid_atTop.const_mul (b - a)).const_add a
    simpa using this

/-- The almost sure facts on the rays of a dense list. -/
structure Rays (K : ℝ) (w : Word) (z : ℕ → ℂ) (g : HField) : Prop where
  good : RayGood K w z g
  fine : ∀ i, ∀ s : Side, N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g))
  esc : ∀ i, ∀ s : Side, ∀ L ⊆ H, IsCompact L → ∃ a ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
    ∀ t ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g), a < t → Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) t ∉ L
  rd : ∀ i, ∀ s : Side, ∃ q φ E κ, Rd (z i) (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g))
    (Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) (halfPath (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) q φ E κ
  land : ∀ i, ∀ s : Side, ∃ q ∈ frontier half, Lands (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) q
  mark : ∀ i, ∀ s : Side, ∀ x ∈ (w.outerSteps K).changes, x ≠ 0 → ¬ Lands (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) (realPt x)

theorem rays_ae (R : N43_2Fin.R25.Repaired25_6) (hK : narrow K) (hw : w.twoEnded K) (hz : denseList hWin z) : ∀ᵐ g ∂w.field K, Rays K w z g := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have hb := N47_2Fin.outerSteps_valid K w
  have hbr := N51_3Fin.two_branching hK.1 hw
  have hall : ∀ᵐ h ∂(w.outerSteps K).law, ∀ i, ∀ s : Side,
      N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) h) ∧
      (∀ L ⊆ H, IsCompact L → ∃ a ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) h, ∀ t ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) h, a < t →
        Xr (dual K) s.θ (w.outerSteps K) (z i) h t ∉ L) ∧
      (∃ q φ E κ, Rd (z i) (Xr (dual K) s.θ (w.outerSteps K) (z i) h) (Lv (dual K) s.θ (w.outerSteps K) (z i) h)
        (halfPath (dual K) s.θ (w.outerSteps K) (z i) h) q φ E κ) ∧
      (∃ q ∈ frontier half, Lands (dual K) s.θ (w.outerSteps K) (z i) h q) ∧
      ∀ x ∈ (w.outerSteps K).changes, x ≠ 0 → ¬ Lands (dual K) s.θ (w.outerSteps K) (z i) h (realPt x) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => ?_
    filter_upwards [N43_2Fin.ae_fine_half (θ := s.θ) hk hb (hzH i), N43_2Fin.ae_escape (θ := s.θ) N31_2Fin.n31_2 hk hb (hzH i),
      N50_2Fin.TailE.rd_ae (θ := s.θ) hk hb (hzH i), N43_2Fin.landStep N31_2Fin.n31_2 (dual K) s.θ _ (z i) hk hb (hzH i),
      no_mark (θ := s.θ) R hK.1 hw (hzH i)] with h h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  rw [← N56_9Fin.out_law] at hall
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable hall, N65_4Fin.rayStep K w hK hbr z hz] with g h1 h2
  exact ⟨h2, fun i s => (h1 i s).1, fun i s => (h1 i s).2.1, fun i s => (h1 i s).2.2.1, fun i s => (h1 i s).2.2.2.1, fun i s => (h1 i s).2.2.2.2⟩

namespace Rays

theorem down (i : ℕ) (s : Side) : ∀ b ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g), ∀ a ≤ b,
    a ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) := fun _ ⟨n, hn⟩ _ ha => ⟨n, ha.trans hn⟩

variable (h : Rays K w z g)
include h

theorem isOpen (i : ℕ) (s : Side) : IsOpen (Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) := (N43_2Fin.path_of_fine (h.fine i s)).op

theorem arc (i : ℕ) (s : Side) : ∀ t ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
    LocArc (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) t := fun t ht => by
  obtain ⟨d, hd, h1, h2, h3, -⟩ := ((h.fine i s).isPath (p := .flow (dual K) 0 0) (θ := s.θ) (j := 0)).arc t ht
  exact ⟨d, hd, h2.congr fun r hr => ((h.fine i s).pos_eq (h1 hr)).symm, h3.congr fun r hr => (h.fine i s).pos_eq (h1 hr)⟩

theorem half (i : ℕ) (s : Side) : ∀ t ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
    Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) t ∈ H := fun _ ht => (N43_2Fin.path_of_fine (h.fine i s)).maps ht

/-- **The bank lands with a ray.** -/
theorem ride_lands {a t y : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) (hX : ∀ r ∈ Ioo a t, ∃ O ∈ 𝓝 r, InjOn X.run O)
    (hh : ∀ r ∈ Ioo a t, X.run r ∈ IGBlueprint.half)
    (hy : X.run t = realPt y) (hR : ∀ r ∈ Ioo a t, Rides K w z s g X r) :
    ∃ i, Lands (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) (realPt y) := by
  obtain ⟨ψ, c1, c2, c3, c4⟩ := exists_line hat
  have hrun := N17_2Window.continuous_run X
  have hI : ∀ u, ψ u ∈ Icc (0:ℝ) 1 := fun u => ⟨ha.trans (c3 u).1.le, (c3 u).2.le.trans ht⟩
  set x : ℝ → ℂ := fun u => value (X.run (ψ u)) with hx
  have hpt : ∀ u, pt (x u) = X.run (ψ u) := fun u => by
    obtain ⟨p, -, e⟩ := hh _ (c3 u); show pt (value _) = _; rw [← e]; rfl
  have hxH : ∀ u, x u ∈ H := fun u => by
    obtain ⟨p, hp, e⟩ := hh _ (c3 u); show value _ ∈ H; rw [← e]; exact hp
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (f := fun u => X.run (ψ u)) (N4_5.continuousAt_value (by rw [← hpt]; exact OnePoint.coe_ne_infty _)) (hrun.comp c1).continuousAt
  have hxa : ∀ u, LocArc x u := fun u => by
    obtain ⟨O, hO, hi⟩ := hX _ (c3 u)
    obtain ⟨d, hd, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (c1.continuousAt.preimage_mem_nhds hO)
    rw [Real.closedBall_eq_Icc] at h1
    exact ⟨d, hd, hxc.continuousOn, fun p hp q hq e => c2.injective (hi (h1 hp) (h1 hq) (by rw [← hpt, ← hpt]; exact congrArg pt e))⟩
  -- the rides in the new clock
  have hr : ∀ u, ∃ i, ∃ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
      Both x (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) u τ := fun u => by
    obtain ⟨i, τ, hτ, hG⟩ := hR _ (c3 u)
    exact ⟨i, τ, hτ, (both_of (y := fun r => value (X.run r)) univ_mem c1.continuousOn (c2.strictMonoOn _) fun _ _ => rfl).trans (both_germ hG)⟩
  obtain ⟨i, τ₀, hτ₀, hB⟩ := hr 0
  set y' := Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) with hy'
  set B := Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) with hBd
  have oB : IsOpen B := h.isOpen i s
  have dB : ∀ b ∈ B, ∀ a ≤ b, a ∈ B := down i s
  have aB : ∀ b ∈ B, LocArc y' b := h.arc i s
  obtain ⟨u₀, hu₀, σ, hσ0, hF⟩ := hB.out
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 oB τ₀ hτ₀
  obtain ⟨u, hu, -, hu2⟩ := hF.short hu₀ (half_pos hε)
  have hF' := hF.mono' le_rfl hu.2
  have huB : σ u ∈ B := by
    refine hεB (Metric.mem_ball.2 ?_)
    have h5 := (hF'.maps (r := u) ⟨hu.1.le, le_rfl⟩).1
    rw [hσ0] at h5 hu2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have go : ∀ U, u ≤ U → ∃ τ, Fol x y' 0 U τ ∧ τ 0 = τ₀ ∧ τ U ∈ B := fun U hU => by
    obtain ⟨τ, t1, t2, t3⟩ := fol_go (A := univ) (B := B) (x := x) (y := y') (fun _ _ _ _ => mem_univ _) dB oB (fun a _ => hxa a) aB
      (fun U _ => by
        obtain ⟨M, hM, hM'⟩ := h.esc i s (x '' Icc 0 U) (by rintro _ ⟨v, -, rfl⟩; exact hxH v) (isCompact_Icc.image hxc)
        exact ⟨M, hM, hM'⟩)
      (fun a _ b hb e hc => by
        obtain ⟨j, τ', hτ', hB'⟩ := hr a
        have k1 : Co (neg y') (neg (Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g))) (-b) (-τ') := hc.symm.trans hB'.inc
        have k2 := h.good.keep i j s b hb τ' hτ' (e.symm.trans (Co.pos hB'.out).symm) k1
        exact hB'.out.trans k2.symm)
      hF' hu.1 huB (mem_univ U) hU
    exact ⟨τ, t2, (t1 ⟨le_rfl, hu.1.le⟩).trans hσ0, t3⟩
  -- the end
  obtain ⟨q, -, hq⟩ := h.land i s
  refine ⟨i, ?_⟩
  have hq' := lands_iff.1 hq
  suffices e : q = realPt y from e ▸ hq
  have l1 : Tendsto (fun U => pt (x U)) atTop (𝓝 (realPt y)) := by
    simp only [hpt]; rw [← hy]; exact (hrun.tendsto t).comp c4
  by_contra hne
  obtain ⟨O, O', o1, o2, o3, o4, o5⟩ := t2_separation hne
  have hP := N43_2Fin.path_of_fine (h.fine i s)
  obtain ⟨m, hm, h1⟩ := (N43_2Fin.mem_late hP.ne).1 (hq'.eventually (o1.mem_nhds o3))
  have hsub : Icc τ₀ m ⊆ B := fun r hr => dB m hm r hr.2
  have hcp : IsCompact ((fun r => pt (y' r)) '' Icc τ₀ m) := isCompact_Icc.image_of_continuousOn fun r hr =>
    (ContinuousAt.comp (f := y') OnePoint.continuous_coe.continuousAt (aB r (hsub hr)).contAt).continuousWithinAt
  have hyn : realPt y ∉ (fun r => pt (y' r)) '' Icc τ₀ m := by
    rintro ⟨r, hr, e⟩
    exact N7_3Fin.realPt_not_half y ⟨y' r, h.half i s r (hsub hr), e⟩
  obtain ⟨U, ⟨U1, U2⟩, U3⟩ := (((l1.eventually (o2.mem_nhds o4)).and (l1.eventually (hcp.isClosed.isOpen_compl.mem_nhds hyn))).and
    (eventually_ge_atTop u)).exists
  obtain ⟨τ, t1, t2, t3⟩ := go U U3
  have hU0 : (0:ℝ) ≤ U := (hu.1.le).trans U3
  have t4 : y' (τ U) = x U := t1.pos U ⟨hU0, le_rfl⟩
  have t5 : τ₀ ≤ τ U := t2 ▸ (t1.maps (r := U) ⟨hU0, le_rfl⟩).1
  rcases le_or_gt (τ U) m with t6 | t6
  · exact U2 ⟨τ U, ⟨t5, t6⟩, congrArg pt t4⟩
  · exact disjoint_left.1 o5 (by have t7 : pt (y' (τ U)) ∈ O := h1 ⟨t3, t6⟩; rwa [t4] at t7) U1

end Rays

end IGBlueprint.Lib.N67_1Fin
