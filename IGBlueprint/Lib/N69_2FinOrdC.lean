import IGBlueprint.Lib.N69_2FinOrdB
import IGBlueprint.Lib.N62_7FinStm

/-!
# Node 69.2: a landed flow line does not cross its past

`free_ae`: almost surely the closed ray from an interior point satisfies `CurveFree`. The rays of the exhausting windows do not cross their past up to the exit times
(23.1, contained in `N28_2Fin.Fine`); the clock of the closed curve carries this to the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Lv Xr path_of_fine ae_fine_half landStep trk_fine lands_iff)
open IGBlueprint.Lib.N43_3Fin (whl whl_mid whl_zero whl_one whl_cont limit_whole limit_unique exists_clk)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem free_ae (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, CurveFree (halfPath k θ b z h) z := by
  filter_upwards [ae_fine_half (θ := θ) hk hb hz, landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h hf ⟨q, hq, hl⟩
  have hP := path_of_fine hf
  have hw := hf.walks
  have hd : ∀ t ∈ Lv k θ b z h, ∀ s ≤ t, s ∈ Lv k θ b z h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) (halfRay k θ b z h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z (halfRay k θ b z h)) (trk_fine hf)
  have he0 : halfPath k θ b z h = Curve.ofRaw (N43_3Fin.whole z (Xr k θ b z h) q φ hcont) :=
    limit_unique (Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c) ⟨_, hlim⟩) hlim
  have he : halfPath k θ b z h = Curve.ofFun (whl z (Xr k θ b z h) q φ) := by
    rw [he0, N17_2Chart.ofFun_eq (p := N43_3Fin.whole z (Xr k θ b z h) q φ hcont) fun u => rfl]
  obtain ⟨ψ, hψ⟩ := exists_clocked hcont.continuousOn
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, (halfPath k θ b z h).run (ψ u) = whl z (Xr k θ b z h) q φ u := fun u hu => by rw [he]; exact hψ.run u hu
  set A := halfPath k θ b z h
  set X := Xr k θ b z h with hX
  have mid : ∀ v ∈ Ioo (0 : ℝ) 1, value (A.run (ψ v)) = X (φ v) := fun v hv => by
    rw [hrun v ⟨hv.1.le, hv.2.le⟩, whl_mid hv]; rfl
  have hcψ := hψ.toClk.cont
  have hmψ := hψ.toClk.mono
  -- the clock
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1, ψ v = r := fun r hr => by
    obtain ⟨v, hv, e⟩ := hψ.toClk.surj ⟨hr.1.le, hr.2.le⟩
    refine ⟨v, ⟨lt_of_le_of_ne hv.1 fun h0 => ?_, lt_of_le_of_ne hv.2 fun h1 => ?_⟩, e⟩
    · rw [← h0, hψ.zero] at e; exact hr.1.ne e
    · rw [h1, hψ.one] at e; exact hr.2.ne' e
  intro a c ha hac hc1 y
  obtain ⟨va, hva, ea⟩ := key a ⟨ha, hac.trans hc1⟩
  obtain ⟨vc, hvc, ec⟩ := key c ⟨ha.trans hac, hc1⟩
  have hvv : va < vc := by
    by_contra hn
    have := hmψ ⟨hvc.1.le, hvc.2.le⟩ ⟨hva.1.le, hva.2.le⟩ (not_lt.1 hn)
    rw [ea, ec] at this; exact absurd hac (not_lt.2 this)
  set s := φ va with hs
  set t := φ vc with ht
  have hst : s < t := hc.mono hva hvc hvv
  obtain ⟨n, hn⟩ := hc.maps hvc
  have hread : ∀ τ ≤ t, X τ = (halfRay k θ b z h n).η τ + z := fun τ hτ => by
    show N25_6Fin.posAt _ _ _ + z = _
    rw [(hw.read (hτ.trans hn)).2]
  have back : ∀ τ ≤ t, ∃ v ∈ Ioo (0 : ℝ) 1, φ v = τ := fun τ hτ => ⟨E τ, hc.back τ (hd t (hc.maps hvc) τ hτ)⟩
  have hle : ∀ {v v' : ℝ}, v ∈ Ioo (0 : ℝ) 1 → v' ∈ Ioo (0 : ℝ) 1 → φ v ≤ φ v' → v ≤ v' := fun {v v'} h1 h2 h3 => (hc.mono.le_iff_le h1 h2).1 h3
  have img : y '' Icc a c = (fun τ => (halfRay k θ b z h n).η τ + z) '' Icc s t := by
    ext w; constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hvv.le (hcψ.mono (Icc_subset_Icc hva.1.le hvc.2.le)) (show r ∈ Icc (ψ va) (ψ vc) by rw [ea, ec]; exact hr)
      have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hva.1.trans_le hv.1, hv.2.trans_lt hvc.2⟩
      have h2 : φ v ≤ t := hc.mono.monotoneOn hv' hvc hv.2
      exact ⟨φ v, ⟨hc.mono.monotoneOn hva hv' hv.1, h2⟩, by show _ = value (A.run (ψ v)); rw [mid v hv', hread _ h2]⟩
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨v, hv, rfl⟩ := back τ hτ.2
      refine ⟨ψ v, ⟨ea ▸ hmψ ⟨hva.1.le, hva.2.le⟩ ⟨hv.1.le, hv.2.le⟩ (hle hva hv hτ.1), ec ▸ hmψ ⟨hv.1.le, hv.2.le⟩ ⟨hvc.1.le, hvc.2.le⟩ (hle hv hvc hτ.2)⟩, ?_⟩
      show value (A.run (ψ v)) = _
      rw [mid v hv, hread _ hτ.2]
  have past : ∀ w, w ∈ insert z (y '' Ioc 0 a) ↔ w - z ∈ (halfRay k θ b z h n).trace s := fun w => by
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · rw [sub_self]; exact mem_insert _ _
      · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hva.1.le (hcψ.mono (Icc_subset_Icc le_rfl hva.2.le)) (show r ∈ Icc (ψ 0) (ψ va) by
          rw [ea, hψ.zero]; exact ⟨hr.1.le, hr.2⟩)
        have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hv.1 fun h0 => by rw [← h0, hψ.zero] at hr; exact lt_irrefl _ hr.1, hv.2.trans_lt hva.2⟩
        have h2 : φ v ≤ s := hc.mono.monotoneOn hv' hva hv.2
        refine mem_insert_of_mem _ ⟨φ v, h2, ?_⟩
        show _ = value (A.run (ψ v)) - z
        rw [mid v hv', hread _ (h2.trans hst.le), add_sub_cancel_right]
    · rintro (h0 | ⟨τ, hτ, h0⟩)
      · exact Or.inl (sub_eq_zero.1 h0)
      · obtain ⟨v, hv, rfl⟩ := back τ ((mem_Iic.1 hτ).trans hst.le)
        have h1 : w = value (A.run (ψ v)) := by rw [mid v hv, hread _ ((mem_Iic.1 hτ).trans hst.le), h0]; ring
        have h2 : ψ v ≤ a := ea ▸ hmψ ⟨hv.1.le, hv.2.le⟩ ⟨hva.1.le, hva.2.le⟩ (hle hv hva hτ)
        rcases (hψ.toClk.maps ⟨hv.1.le, hv.2.le⟩).1.eq_or_lt with h3 | h3
        · refine Or.inl ?_
          rw [h1, ← h3, ← hψ.zero, hrun 0 ⟨le_rfl, zero_le_one⟩, whl_zero]; rfl
        · exact Or.inr ⟨ψ v, ⟨h3, h2⟩, h1.symm⟩
  have hη : ContinuousOn (halfRay k θ b z h n).η (Icc s t) := (hw.geo n).2.2.1.mono fun τ hτ => hτ.2.trans hn
  have hno := (hf.ord n).1
  refine ⟨fun hsub => (hno s t hst hn).1 ?_, fun G ε g1 g2 => ?_⟩
  · rw [N30_1Fin.portion_finiteTrace hst hη]
    rintro _ ⟨τ, hτ, rfl⟩
    have h1 := (past _).1 (hsub (img ▸ mem_image_of_mem _ hτ))
    rwa [add_sub_cancel_right] at h1
  · have h1 := N30_1Fin.side_of_noCross hno hst hn hη ((Homeomorph.addRight z).trans G) (ε := ε)
      (fun w hw hw0 => by
        have := (past _).1 (g1 (w + z) hw hw0)
        rwa [add_sub_cancel_right] at this)
      fun τ hτ => by
        obtain ⟨r, hr, e⟩ : (halfRay k θ b z h n).η τ + z ∈ y '' Icc a c := img ▸ mem_image_of_mem _ hτ
        show G ((halfRay k θ b z h n).η τ + z) ∈ _
        rw [← e]; exact g2 r hr
    have h2 : ∀ r ∈ Icc a c, ∃ τ ∈ Icc s t, (halfRay k θ b z h n).η τ + z = y r := fun r hr => by
      have : y r ∈ (fun τ => (halfRay k θ b z h n).η τ + z) '' Icc s t := img ▸ mem_image_of_mem _ hr
      exact this
    refine h1.imp (fun h3 r hr => ?_) fun h3 r hr => ?_
    all_goals
      obtain ⟨τ, hτ, e⟩ := h2 r hr
      rw [← e]; exact h3 τ hτ

end IGBlueprint.Lib.N69_2Fin
