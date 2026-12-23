import IGBlueprint.Lib.N63_6FinIncl
import IGBlueprint.Lib.N27_4FinNear

/-!
# Node 63.6: the tip has one preimage

`tip_only`: the boundary extension of the inverse Loewner map at time `T` takes the value of the tip only at `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap drv_cont drv_zero zip_eq zip_plate pt_zip trace_eta)
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)

/-- The increments of the inverse Loewner maps are close to the identity. -/
theorem near_id {w : Word} {a : Stage} (h : Reg w a) (hl : a.life = ⊤) {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ≥0, 0 < r ∧ r < T ∧ ∃ F : ℂ → ℂ, ∀ z ∈ QuantumZipper.H, F z ∈ QuantumZipper.H ∧ ‖F z - z‖ ≤ ε ∧
      zipMap a T z = zipMap a r (F z) := by
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [hl]; exact le_top
  set W := a.toDrive.realDriver with hWdef
  have hW := drv_cont h
  have hW0 := drv_zero h
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, 48 * m + 8 * m ≤ ε := ⟨ε / 56, by positivity, by linarith⟩
  have hev : ∀ᶠ r : ℝ in 𝓝 (T:ℝ), |W r - W T| < m ∧ (T : ℝ) - r < m ^ 2 := by
    refine ((hW.tendsto (T:ℝ)).eventually (Metric.ball_mem_nhds _ hm0)).and ?_
    have h1 : Tendsto (fun r : ℝ => (T : ℝ) - r) (𝓝 (T:ℝ)) (𝓝 ((T : ℝ) - T)) := (continuous_const.sub continuous_id).tendsto _
    rw [sub_self] at h1
    exact h1.eventually (gt_mem_nhds (by positivity))
  obtain ⟨r₀, hr₀, hsub⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, show (0:ℝ) < T from hT⟩
  obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt hr₀ (show (0:ℝ) < T from hT))
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr1
  have hrr : r₀ < r := (le_max_left _ _).trans_lt hr1
  obtain ⟨r, rfl⟩ : ∃ r' : ℝ≥0, r = r' := ⟨r.toNNReal, (Real.coe_toNNReal r hr0.le).symm⟩
  have hVc := QuantumZipper.RS.continuous_shiftDrive hW r
  have hV0 := QuantumZipper.RS.shiftDrive_zero W r
  have hu : (0:ℝ) ≤ T - r := by linarith
  have hVM : ∀ s ∈ Icc (0:ℝ) (T - r), |shiftDrive W r s| ≤ 2 * m := by
    intro s hs
    show |W (r + s) - W r| ≤ _
    have h1 := (hsub (show r + s ∈ Ioc r₀ (T:ℝ) from ⟨by linarith [hs.1], by linarith [hs.2]⟩)).1
    have h2 := (hsub (show (r:ℝ) ∈ Ioc r₀ (T:ℝ) from ⟨hrr, hr2.le⟩)).1
    rw [abs_lt] at h1 h2
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hsq : Real.sqrt (T - r) ≤ m := Real.sqrt_le_iff.2 ⟨hm0.le, (hsub ⟨hrr, hr2.le⟩).2.le⟩
  refine ⟨r, NNReal.coe_pos.1 hr0, NNReal.coe_lt_coe.1 hr2, fwdMapInv (shiftDrive W r) (T - r), fun z hz => ?_⟩
  have h1 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hVc hV0 hu hz
  refine ⟨h1.1, ?_, ?_⟩
  · have h2 := norm_fwdMap_sub_self_le hVc hV0 hu hVM h1 ⟨hu, le_rfl⟩
    rw [QuantumZipper.RS.fwdMap_fwdMapInv hVc hV0 hu hz, norm_sub_rev] at h2
    linarith
  · rw [zip_eq h (hall T) hz, zip_eq h (hall _) h1.1]
    show fwdMapInv W T z = fwdMapInv W r _
    rw [← QuantumZipper.RS.fwdMapInv_add_shift hW hW0 hr0.le hu hz]
    congr 1; ring

/-- A point of the closed half-plane whose image is off the trace is seen. -/
theorem seen_off {w : Word} {a : Stage} (h : Reg w a) {r : ℝ≥0} (hr : 0 < r) (hl : (r : ℝ≥0∞) ≤ a.life) {p : ℂ} (hp : p ∈ Hbar)
    (hq : zipMap a r p ∉ a.η '' Icc 0 r) : pt p ∈ Seen (a.zipChart r) (a.segment r) := by
  rcases (show (0:ℝ) ≤ p.im from hp).lt_or_eq with h1 | h1
  · exact Or.inl ⟨p, h1, rfl⟩
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, p = x := ⟨p.re, Complex.ext rfl (by rw [← h1, ofReal_im])⟩
    have h2 : a.zipChart r (realPt x) ∉ (a.segment r).trace := by
      rw [show realPt x = pt (x:ℂ) from rfl, ← pt_zip (h.geo hr hl) hp]
      exact fun h3 => hq ((trace_eta h hr).1 h3)
    rcases lt_trichotomy x 0 with h3 | h3 | h3
    · exact Or.inr (Or.inr (Or.inr ⟨.left, x, by simpa [Side.ray, Side.sign] using h3, rfl, h2⟩))
    · subst h3; exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr ⟨.right, x, by simpa [Side.ray, Side.sign] using h3, rfl, h2⟩))

/-- **The tip has one preimage.** -/
theorem tip_only {w : Word} {a : Stage} (h : Reg w a) (hl : a.life = ⊤) {T : ℝ≥0} (hT : 0 < T) {μ : ℂ} (hμ : μ ∈ Hbar)
    (he : zipMap a T μ = a.η T) : μ = 0 := by
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [hl]; exact le_top
  have hP := zip_plate h hT (hall T)
  have h0 : (0:ℂ) ∈ Hbar := by show (0:ℝ) ≤ (0:ℂ).im; simp
  have hz0 : zipMap a T 0 = a.η T := by
    have h1 := pt_zip (h.geo hT (hall T)) h0
    rw [(h.geo hT (hall T)).tip] at h1
    obtain ⟨b, hb, hbW, hbη, hbZ, hbs, -⟩ := h.exists_fine hT (hall T)
    rw [← hbs, N6_4Fin.finish_segment hb.good hT, hbη T le_rfl] at h1
    exact OnePoint.coe_injective h1
  have hcl : closure QuantumZipper.H = Hbar := QuantumZipper.CA.Car.closure_H_eq_Hbar
  have hHb : QuantumZipper.H ⊆ Hbar := fun z hz => (show (0 : ℝ) < z.im from hz).le
  by_contra hne
  have hn : 0 < ‖μ‖ := norm_pos_iff.2 hne
  obtain ⟨r, hr0, hrT, F, hF⟩ := near_id h hl hT (ε := ‖μ‖ / 3) (by positivity)
  have hR := zip_plate h hr0 (hall r)
  have key : ∀ ν ∈ Hbar, zipMap a T ν = a.η T → ∃ p ∈ Hbar, ‖p - ν‖ ≤ ‖μ‖ / 3 ∧ zipMap a r p = a.η T := by
    intro ν hν hνe
    have hNB : (𝓝[QuantumZipper.H] ν).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [hcl]; exact hν)
    obtain ⟨l, hl'⟩ := Ultrafilter.exists_le (𝓝[QuantumZipper.H] ν)
    have hlH : ∀ᶠ z in (l : Filter ℂ), z ∈ QuantumZipper.H := hl' self_mem_nhdsWithin
    have hlν : Tendsto id (l : Filter ℂ) (𝓝 ν) := hl'.trans nhdsWithin_le_nhds
    have hbd : ∀ᶠ z in (l : Filter ℂ), F z ∈ closedBall ν (‖μ‖ / 3 + 1) ∩ Hbar := by
      filter_upwards [hlH, hlν.eventually (ball_mem_nhds ν one_pos)] with z hz hz1
      refine ⟨?_, hHb (hF z hz).1⟩
      rw [mem_closedBall, dist_eq_norm]
      have h2 := (hF z hz).2.1
      have h3 : ‖z - ν‖ < 1 := by rw [← dist_eq_norm]; exact hz1
      calc ‖F z - ν‖ = ‖(F z - z) + (z - ν)‖ := by ring_nf
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have hKc : IsCompact (closedBall ν (‖μ‖ / 3 + 1) ∩ Hbar) :=
      (isCompact_closedBall _ _).inter_right (by rw [← hcl]; exact isClosed_closure)
    obtain ⟨p, hp, hpl⟩ := hKc.ultrafilter_le_nhds (l.map F) (le_principal_iff.2 hbd)
    have hFp : Tendsto F (l : Filter ℂ) (𝓝 p) := hpl
    refine ⟨p, hp.2, ?_, ?_⟩
    · refine le_of_tendsto (hFp.sub hlν).norm ?_
      filter_upwards [hlH] with z hz using (hF z hz).2.1
    · have h1 : Tendsto (fun z => zipMap a r (F z)) (l : Filter ℂ) (𝓝 (zipMap a r p)) :=
        (hR.cont p hp.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hFp, hlH.mono fun z hz => hHb (hF z hz).1⟩)
      have h2 : Tendsto (zipMap a T) (l : Filter ℂ) (𝓝 (zipMap a T ν)) :=
        (hP.cont ν hν).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlν, hlH.mono fun z hz => hHb hz⟩)
      rw [hνe] at h2
      exact tendsto_nhds_unique h1 (h2.congr' (hlH.mono fun z hz => (hF z hz).2.2))
  obtain ⟨p, hp, hp1, hp2⟩ := key μ hμ he
  obtain ⟨q, hq, hq1, hq2⟩ := key 0 h0 hz0
  have hoff : a.η T ∉ a.η '' Icc 0 r := by
    rintro ⟨s, hs, hsT⟩
    have h1 := h.inj (hall s) (hall T) hsT
    rw [h1] at hs
    exact absurd hs.2 (not_le.2 hrT)
  have hg := h.geo hr0 (hall r)
  have h1 := hg.inj_seen (seen_off h hr0 (hall r) hp (by rw [hp2]; exact hoff)) (seen_off h hr0 (hall r) hq (by rw [hq2]; exact hoff))
    (by rw [← pt_zip hg hp, ← pt_zip hg hq, hp2, hq2])
  have h2 : p = q := OnePoint.coe_injective h1
  subst h2
  rw [sub_zero] at hq1
  have h3 : ‖μ‖ ≤ ‖p‖ + ‖p - μ‖ := by
    have := norm_sub_le p (p - μ)
    rwa [sub_sub_cancel] at this
  linarith

end IGBlueprint.Lib.N63_6Fin
