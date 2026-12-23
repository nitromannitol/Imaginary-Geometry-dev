import IGBlueprint.Lib.N72_8FinFtrRun
import IGBlueprint.Lib.N72_8FinFtrGap
import IGBlueprint.Lib.N72_8FinFtrWid
import IGBlueprint.Lib.N72_8FinFtrOld
import IGBlueprint.Lib.N72_8FinLan
import IGBlueprint.Lib.N72_8FinLanAng
import IGBlueprint.Lib.N72_8FinHelCur
import IGBlueprint.Lib.N72_6FinCrtDet

/-!
# Node 72.8, B2: the right bank rides through the foot

`before_foot`: shortly before the foot the right bank is over the collision disk (not random). `after_foot`: behind the foot it is the old right side.
**`footRid_of_stage`**: `FootRid` from `OldRay`, `WallRay` and `FootStage`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (markedLaw)
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full exists_sm)
open IGBlueprint.Lib.N72_7Fin (seam Cur bank_tail bank_ends)
open Lan

namespace Ftr

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {t : ℝ}

/-- **Shortly before the foot the right bank is over the collision disk.** The other landings are at the points `y ≥ 0` of the lap. -/
theorem before_foot (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : (banks p x .right).run t = d.embed (realPt d.foot)) : ∃ r₀ < t, 0 < r₀ ∧ ∀ v ∈ Ioo r₀ t, (banks p x .right).run v ∈ d.embed '' half := by
  have hE : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1.2
  have hf : d.foot < 0 := hd.rcd.2.1.1.2
  set Q : Set Sph := closure (realPt '' Ici 0) with hQ
  have Qs : Q ⊆ closure half := closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact real_cl y) isClosed_closure
  have n0 : realPt d.foot ∉ Q := fun h1 => by
    have o : IsOpen (pt '' {z : ℂ | z.re < 0}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_re continuous_const)
    obtain ⟨_, ⟨z, hz, rfl⟩, y, hy, h2⟩ := mem_closure_iff.1 h1 _ o ⟨(d.foot : ℂ), by simpa using hf, rfl⟩
    have h3 : (y : ℂ) = z := OnePoint.coe_injective h2
    rw [← h3] at hz
    exact absurd (show y < 0 by simpa using hz) (not_lt.2 hy)
  have n1 : d.embed (realPt d.foot) ∉ d.embed '' Q := by
    rintro ⟨q, hq, h1⟩
    exact n0 (N72_6Fin.emb_inj hg hd.rcd (Qs hq) (real_cl _) h1 ▸ hq)
  have n2 : ∀ᶠ v in 𝓝 t, (banks p x .right).run v ∈ (d.embed '' Q)ᶜ := (N17_2Window.continuous_run _).continuousAt.eventually
    ((isClosed_closure.isCompact.image_of_continuousOn (hE.mono Qs)).isClosed.isOpen_compl.mem_nhds (by rw [h]; exact n1))
  obtain ⟨η, hη, n3⟩ := Metric.eventually_nhds_iff_ball.1 n2
  refine ⟨max (t / 2) (t - η), max_lt (by linarith [ht.1]) (by linarith), lt_max_of_lt_left (by linarith [ht.1]), fun v hv => ?_⟩
  have v0 : 0 < v := (by linarith [ht.1] : 0 < t / 2).trans ((le_max_left _ _).trans_lt hv.1)
  have v1 := n3 v (by rw [Real.ball_eq_Ioo]; exact ⟨(le_max_right _ _).trans_lt hv.1, by linarith [hv.2]⟩)
  rcases before_cases hg hp hs hd (s := .right) ht h ⟨v0, hv.2⟩ with h1 | ⟨y, h1⟩
  · exact h1
  exfalso
  obtain ⟨hb, hh⟩ := bank_half hs .right
  obtain ⟨θ, hθ, e1, e2⟩ := wall_part hg hp hs hd .right
  obtain rfl : θ = t := hb (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self ht) (e1.trans h.symm)
  have hW : (d.walls .right).trace ⊆ closure half := (hd.root.walls .right).2.2.1.trans hd.root.sub
  have h3 : (banks p x .right).run v ∈ d.embed '' (d.walls .right).trace := by
    rw [← N72_7Fin.map_tr (hE.mono hW), ← e2, N15_1.trace_part _ le_rfl ht.1.le ht.2.le]
    exact ⟨v, ⟨v0.le, hv.2.le⟩, rfl⟩
  obtain ⟨_, ⟨s, hs', rfl⟩, h4⟩ := h3
  have h5 : (d.walls .right).run s = realPt y := N72_6Fin.emb_inj hg hd.rcd (hW ⟨s, hs', rfl⟩) (real_cl y) (h4.trans h1)
  have hrec := hd.rcd.2.1
  obtain ⟨-, r1, -, r2, -, -, -, -, -, -, -, -, -, -, r3⟩ := hrec
  have s0 : s ≠ 0 := fun h0 => by
    rw [h0] at h5
    exact OnePoint.infty_ne_coe _ ((r2 .right).1.symm.trans h5)
  have s1 : s ≠ 1 := fun h0 => by
    rw [h0] at h4
    have h6 : (d.walls .right).run 1 = realPt d.foot := r1
    rw [h6] at h4
    exact hv.2.ne (hb ⟨v0.le, (hv.2.trans ht.2).le⟩ (Ioo_subset_Icc_self ht) (h4.symm.trans h.symm))
  rcases r3 .right s ⟨lt_of_le_of_ne hs'.1 (Ne.symm s0), lt_of_le_of_ne hs'.2 s1⟩ ⟨y, h5.symm⟩ with ⟨j, hj, -, y', hy', h6⟩ | ⟨-, h6, -⟩
  · have h7 : y' = y := N7_3Fin.realPt_inj (h6.trans h5)
    have h8 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    refine v1 ⟨realPt y, subset_closure ⟨y, ?_, rfl⟩, h1.symm⟩
    show (0 : ℝ) ≤ y
    linarith [hy'.1]
  · cases h6

/-- **Behind the foot the right bank is the old right side.** -/
theorem after_foot (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : (banks p x .right).run t = d.embed (realPt d.foot)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (e : (d.old .right).run u = (banks p x .right).run t) :
    ∃ u' > t, ∃ κ : ℝ → ℝ, κ t = u ∧ ContinuousOn κ (Icc t u') ∧ StrictMonoOn κ (Icc t u') ∧ ∀ r ∈ Icc t u', (d.old .right).run (κ r) = (banks p x .right).run r := by
  obtain ⟨hb, -⟩ := bank_half hs .right
  have ho : (d.old .right).Simple := hd.lap.2.1
  have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨c, hc, e1, a, ha, e2⟩ := bank_tail hg hp hs hd .right
  obtain rfl : c = t := hb (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self ht) (e1.trans h.symm)
  have e3 : (d.old .right).run a = (banks p x .right).run c := by rw [← N60_4Fin.part_start (d.old .right) a 1, ← e2, N60_4Fin.part_start]
  obtain rfl : a = u := ho ha (Ioo_subset_Icc_self hu) (e3.trans e.symm)
  obtain ⟨κ, k⟩ := exists_sm ⟨hc.1.le, hc.2⟩ ⟨ha.1, hu.2⟩ (fun h1 => one_ne_zero (hb i1 i0 h1)) (fun h1 => one_ne_zero (ho i1 i0 h1)) e2
  exact ⟨1, hc.2, κ, k.zero, k.cont, k.mono, k.run⟩

end Ftr

open Ftr

/-- **B2 from the rays and the stage at the foot.** -/
theorem footRid_of_stage (h1 : OldRay) (h2 : WallRay) (h3 : FootStage) : FootRid := by
  intro p hp C hC S hF
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1.1
  have hK : 4 < p.K := hp.1.1
  obtain ⟨E, hE, hG, hold⟩ := h1 p hp
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z := N43_1Fin.exists_dense hWin ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  have _ := N62_8Fin.countable_side
  have _ := hE.to_subtype
  obtain ⟨G, G1, G2, G3⟩ := back_dense hk
  have k1 := ae_all_iff.2 fun e : E => out_ae (hG e.1 e.2) (G3 (N47_2Fin.outerSteps_valid p.K e.1.word) hz (lst p))
  have k1' := ae_all_iff.2 fun e : E => ae_all_iff.2 fun h6 : 6 ≤ p.K => out_ae (hG e.1 e.2)
    (free_dense hk (by show 16 / p.K ≤ 8 / 3; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith) (N47_2Fin.outerSteps_valid p.K e.1.word) hz (lst p))
  have k2 := ae_all_iff.2 fun e : E => rayOk_ae hp.1 hC (hG e.1 e.2) hz
  have k3 := ae_all_iff.2 fun e : E => h2 p hp e.1 (hG e.1 e.2) z hz S hF
  have k4 := ae_all_iff.2 fun h6 : p.K < 6 => h3 p hp h6 G G1 G2 S hF
  filter_upwards [k1, k1', k2, k3, hold z hz S hF, k4, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)]
    with x a1 a1' a2 a3 a4 a5 hx q1 q2 d q3 t ht hft
  have hg : Good p x.1 := hx q1
  have hX : (banks p x .right).Simple := (bank_half q2 .right).1
  intro P hP hPt
  have hf0 := q3.rcd.2.1.1
  -- the time of the old side
  obtain ⟨ν₀, -, -, o1, o2⟩ := old_clock hg q3 (m := id) (I := {d.foot}) continuousOn_id (strictMono_id.strictMonoOn _) (by rintro _ rfl; exact hf0)
  have hu₀ : ν₀ d.foot ∈ Ioo (0 : ℝ) 1 := o1 rfl
  have eo : (d.old .right).run (ν₀ d.foot) = (banks p x .right).run t := (o2 _ rfl).trans hft.symm
  have eo' : (d.old .right).run (ν₀ d.foot) = pt P := eo.trans hPt
  obtain ⟨e, heE, heO, hray⟩ := a4 q1 q2 d q3 (ν₀ d.foot) hu₀ (by rw [eo']; exact proj_disc hP)
  rw [eo'] at heO
  obtain ⟨m, n, hcal⟩ := angStep p hp e (hG e heE) x .right P hP heO
  obtain ⟨i₀, hi₀⟩ := hray m n (by rw [eo']; exact hcal)
  obtain ⟨r₀, hr₀, hr0, hbef⟩ := before_foot hg hp q2 q3 ht hft
  have wall : ∃ r₀ < t, ∀ v ∈ Ioo r₀ t, coneProjection ((banks p x .right).run v) ∈ e.O → Cal p e x .right (ang p .right m n) (value ((banks p x .right).run v)) →
      ∃ i, Runs p e x (ang p .right m n) (z i) (banks p x .right) v :=
    ⟨r₀, hr₀, fun v hv h4 h5 => a3 ⟨e, heE⟩ q1 q2 d q3 .right t ht hft v ⟨hr0.trans hv.1, hv.2⟩ (hbef v hv) h4 m n h5⟩
  have aft := after_foot hg hp q2 q3 ht hft hu₀ eo
  obtain ⟨i, hi⟩ : ∃ i, Runs p e x (ang p .right m n) (z i) (banks p x .right) t := by
    rcases lt_or_ge p.K 6 with h6 | h6
    · obtain ⟨w, Z, g, R, W, l, σ, ν, hmem, hS⟩ := a5 h6 q1 q2 d q3 t ht hft
      have m0 : R.center ∈ R.base := ⟨by linarith [hS.rad], by linarith [hS.rad]⟩
      have e3 : ν R.center = ν₀ d.foot := q3.lap.2.1 (Ioo_subset_Icc_self (hS.oldi m0)) (Ioo_subset_Icc_self hu₀) (by
        rw [eo, ← hS.old _ m0, ← hS.at_, (hS.run t ⟨hS.time.2.le, le_rfl⟩).2])
      exact runs_of_foot (hG e heE).isOpen hS hX ht (a2 ⟨e, heE⟩) (fun i j R' τ β hB => a1 ⟨e, heE⟩ i j (.right, m, n) (.right, m, n) w Z g hmem R' τ β hB)
        (e3 ▸ hi₀) hP hPt hcal heO (e3 ▸ aft) wall
    · have hE : MapsTo d.embed half half := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := q3.rcd.1; exact fun y hy => h ⟨y, hy, rfl⟩
      have dis : ∃ r₀ < t, ∀ v ∈ Ioo r₀ t, ∀ r ∈ Icc 0 (ν₀ d.foot), (d.old .right).run r ≠ (banks p x .right).run v := ⟨r₀, hr₀, fun v hv r hr h5 => by
        obtain ⟨y, h7⟩ := old_lap q3 (Ioo_subset_Icc_self hu₀) ⟨hf0.1.le, hf0.2.le⟩ (o2 _ rfl) r hr
        obtain ⟨y', hy', h8⟩ := hbef v hv
        have h9 := N72_6Fin.emb_inj hg q3.rcd (subset_closure hy') (real_cl y) (h8.trans (h5.symm.trans h7))
        exact N7_3Fin.realPt_not_half y (h9 ▸ hy')⟩
      have hcal' := hcal
      obtain ⟨D, F, α, W', c, z₀, hz₀, hF'⟩ := hcal'
      exact runs_of_meet (hG e heE).isOpen hX ht (a2 ⟨e, heE⟩) hi₀ (fun τ₁ b1 b2 i τ b3 b4 => wide_co c hu₀.1 ⟨P, ⟨z₀, hz₀, hF'⟩, hPt⟩ eo dis ((a2 ⟨e, heE⟩).fine .right m n i₀)
        ((a2 ⟨e, heE⟩).fine .right m n i) (a1' ⟨e, heE⟩ h6 i₀ i (.right, m, n)) b1 b2 b3 b4) hP hPt hcal heO aft wall
  refine rid_of_runs hX ht ((a2 ⟨e, heE⟩).fine .right m n i) ((a2 ⟨e, heE⟩).rds .right m n i) hi (fun P' _ hP' => ?_) P hP hPt
  rw [← OnePoint.coe_injective (hPt.symm.trans hP')]; exact hcal

end IGBlueprint.Lib.N72_8Fin
