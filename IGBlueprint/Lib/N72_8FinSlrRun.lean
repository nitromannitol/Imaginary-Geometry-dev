import IGBlueprint.Lib.N72_8FinSlrCht
import IGBlueprint.Lib.N72_8FinSlrCal
import IGBlueprint.Lib.N62_8FinRig
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N27_3FinArg

/-!
# Node 72.8: `RideRun`

Rides give walks, up to a constant. The walk is the partner of a restart of the strand of the ride, just before the time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Slr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_plate)
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_7Fin.Abf (mu)
open IGBlueprint.Lib.N72_8Fin.Lnr (pl pl_valid hcap_pts)
open QuantumZipper (Hbar)

/-- The walk before the first turn. -/
theorem take_none (k : ℝ) (b : Steps) (u : BoundaryPlan) (G : HField) : (Outward.result k b (u.take 0) G).state.past = Curve.const (realPt 0) := by
  have h : Outward.count k b (u.take 0) G = 0 := Nat.sInf_eq_zero.2 (Or.inl (Or.inr (Nat.zero_le _)))
  unfold Outward.result
  rw [h]; rfl

theorem part_none {R : Curve} (h : R.start = pt 0) : R.part 0 0 = Curve.const (realPt 0) := by
  unfold Curve.part Curve.const
  refine congrArg _ (funext fun s => ?_)
  show R.run (0 + (0 - 0) * s) = _
  rw [sub_zero, zero_mul, add_zero]
  exact h.trans (congrArg pt Complex.ofReal_zero.symm)

/-- **A piece of the walk goes to a piece of the bank.** -/
theorem piece_clock {f : SphereMap} (hf : ContinuousOn f (closure half)) {R B : Curve} (hR : R.trace ⊆ closure half) {l m : ℝ} (hlm : l ≤ m) {ψ : ℝ → ℝ} (h1 : ContinuousOn ψ (Icc l m))
    (h2 : MonotoneOn ψ (Icc l m)) (h3 : MapsTo ψ (Icc l m) (Icc 0 1)) (h4 : ∀ o ∈ Icc l m, f (R.run (ψ o)) = B.run o) : (R.part (ψ l) (ψ m)).map f = B.part l m := by
  have km : ∀ u ∈ Icc (0 : ℝ) 1, l + (m - l) * u ∈ Icc l m := fun u hu =>
    ⟨by have := mul_nonneg (sub_nonneg.2 hlm) hu.1; linarith, by have := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hlm); linarith⟩
  have c0 : ContinuousOn (fun u : ℝ => R.run (ψ (l + (m - l) * u))) (Icc 0 1) := (N17_2Window.continuous_run R).comp_continuousOn (h1.comp (by fun_prop) km)
  rw [N47_2Fin.part_of (d := R) (G := fun o => R.run (ψ o)) hlm h1 h2 fun _ _ => rfl, N47_2Fin.map_ofFun c0 (hf.mono ?_)]
  · exact N1_2.ofFun_congr fun u hu => h4 _ (km u hu)
  · rintro _ ⟨u, hu, rfl⟩; exact hR ⟨_, h3 (km u hu), rfl⟩

/-- **Rides give walks, up to a constant.** -/
theorem rideRun : RideRun := by
  intro p hp S hS s
  have hk : flowing (dual p.K) := N19_1Cor.dual_flow hp.1.1
  obtain ⟨S₀, hS₀, hR, -⟩ := N62_8Fin.rigidStep hk
  obtain ⟨C, hC, hCS, hpar⟩ := exists_car (s := s) hk hS₀ (A := S (d2 (dual p.K) s) (pl s)) (hS _ _ d2_valid pl_valid (d2_permits hk))
  refine ⟨C, hC, fun x X hXs hXh t ht P hPH hXP W θ hWH hPW hWi hr N hN htN E => ?_⟩
  obtain ⟨v, Y, h, φ, a, s₀, ρ, ε, κ, r⟩ := hr
  have hε := r.eps
  have hφ : pt (φ (Y.η s₀.toNNReal)) = X.run t := by rw [← r.at_]; exact (r.run s₀ ⟨by linarith, by linarith⟩).2.symm
  have m0 : Y.η s₀.toNNReal ∈ ball (Y.η s₀.toNNReal) ρ := mem_ball_self r.rad
  have cφ : ContinuousAt (fun z => pt (φ z)) (Y.η s₀.toNNReal) :=
    OnePoint.continuous_coe.continuousAt.comp (r.diff.differentiableAt (isOpen_ball.mem_nhds m0)).continuousAt
  obtain ⟨δ₀, hδ₀, hδN⟩ := Metric.eventually_nhds_iff_ball.1 (cφ.eventually (hN.mem_nhds (show pt (φ (Y.η s₀.toNNReal)) ∈ N by rw [hφ]; exact htN)))
  obtain ⟨r₁, h1, s₁, h2, h3, h4, G, ⟨hGS, hWs, hWh⟩, hGf, l, hl, m, hm, ψ, k1, k2, k3, k4⟩ := tip_go (Y := wl (dual p.K) s) (F := fun G => shift G (s.θ * chi (dual p.K)))
    (E := {G | G ∈ S (d2 (dual p.K) s) (pl s) ∧ (wl (dual p.K) s G).Simple ∧ halfChord (wl (dual p.K) s G)}) hR hCS (fun r₀ hr₀ => by
      obtain ⟨r, hr, h1⟩ := hpar r₀ hr₀
      refine ⟨r, hr, fun q hq hs => ?_⟩
      obtain ⟨G, g1, g2, g3, g4, g5⟩ := h1 q hq hs
      exact ⟨G, ⟨g1, g2, g3⟩, g4, g5⟩) r (δ := min δ₀ ρ) (lt_min hδ₀ r.rad) (min_le_right _ _)
  have h4' : ∀ z ∈ Hbar, ‖z‖ ≤ r₁ → zipMap Y s₁ z ∈ ball (Y.η s₀.toNNReal) ρ := fun z hz hn => ball_subset_ball (min_le_right _ _) (h4 z hz hn)
  have hPl := zip_plate r.reg h2 h3.le
  obtain ⟨f1, f2, f3, f4, f5⟩ := cf_facts h1 hPl h4' r.diff r.inj r.maps hWH hWi r.lift
  set f := cf φ (zipMap Y s₁) r₁ with hf
  set R := wl (dual p.K) s G with hRd
  have hlm : l < m := hl.2.trans hm.1
  have k4' : ∀ o ∈ Icc l m, f (R.run (ψ o)) = X.run o := fun o ho => by
    obtain ⟨z, -, -, z3, z4⟩ := k4 o ho
    rw [z3, z4]; rfl
  have htI : t ∈ Ioo l m := ⟨hl.2, hm.1⟩
  have hhalf : ∀ o ∈ Icc l m, R.run (ψ o) ∈ pt '' points (hCap (1/4)) := fun o ho => by
    obtain ⟨z, z1, z2, z3, -⟩ := k4 o ho
    exact ⟨z, hcap_pts.2 ⟨z1, z2⟩, z3.symm⟩
  have capH : pt '' points (hCap (1/4)) ⊆ half := image_mono fun z hz => (hcap_pts.1 hz).1
  obtain ⟨c1, c2, -, -⟩ := N72_6Fin.Car.chart_facts f1 f2
  obtain ⟨n, hcal⟩ := calib_open (f := f) (a := ca (zipMap Y s₁) a (zipArg Y s₁) r₁) hXs hXh hWs hWh f1.1.1.2.2.1.injOn c2 c1 f4 hl.1 hm.2 k1 k2 k3 k4' htI
    (capH (hhalf t (Ioo_subset_Icc_self htI)))
  have hlI : l ∈ Icc l m := ⟨le_rfl, hlm.le⟩
  have hmI : m ∈ Icc l m := ⟨hlm.le, le_rfl⟩
  have trc : (R.part (ψ l) (ψ m)).trace ⊆ pt '' points (hCap (1/4)) := by
    rw [N60_4Fin.part_tr R (k3 hlI).1.le (k2.monotoneOn hlI hmI hlm.le) (k3 hmI).2.le]
    rintro _ ⟨o, ho, rfl⟩
    obtain ⟨o', ho', rfl⟩ := intermediate_value_Icc hlm.le k1 ho
    exact hhalf o' ho'
  refine ⟨(θ - s.θ + n * fullTurn) * chi (dual p.K), l, hl, m, hm, f '' half, f, fun z => ca (zipMap Y s₁) a (zipArg Y s₁) r₁ z + n * fullTurn, d2 (dual p.K) s, pl s, pt '' points (hCap (1/4)), hCap (1/4), G,
    f1, f2, f3, ?_, ⟨f4.1.add continuousOn_const, fun z hz => N27_3Fin.argOf_add_turn (f4.2 z hz) n⟩, d2_valid, pl_valid, d2_permits hk,
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (hCap (1/4)).isOpen, capH, (inter_eq_left.2 capH).symm, hGS, fld_tip hWH hWi r h1 h2 h3 h4' hGf _,
    0, Nat.zero_lt_one, fun i hi => ?_, 0, ⟨le_rfl, zero_le_one⟩, ψ l, ⟨(k3 hlI).1.le, (k3 hlI).2.le⟩, ψ m, ⟨k2.monotoneOn hlI hmI hlm.le, (k3 hmI).2.le⟩, ?_, trc, ?_, fun o ho _ => ?_, hcal⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨g1, g2⟩ := small_im h1 hw
    exact hδN _ (ball_subset_ball (min_le_left _ _) (h4 _ g1 g2))
  · obtain rfl := List.mem_singleton.1 hi
    show s.θ = s.θ + π - π
    ring
  · rw [take_none]; exact part_none hWh.1
  · exact piece_clock f1.1.2 hWh.2.2 hlm.le k1 k2.monotoneOn (k3.mono_right Ioo_subset_Icc_self) k4'
  · refine capH (trc ?_)
    rw [N60_4Fin.part_tr R (k3 hlI).1.le (k2.monotoneOn hlI hmI hlm.le) (k3 hmI).2.le]; exact ⟨o, ho, rfl⟩

end IGBlueprint.Lib.N72_8Fin.Slr
