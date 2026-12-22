import IGBlueprint.Lib.N43_3FinRstDefs
import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N30_5FinMixRun
import IGBlueprint.Lib.N30_5FinMk
import IGBlueprint.Lib.N30_5FinRan
import IGBlueprint.Lib.N28_4FinHist

/-!
# Node 43.3, `MeanStep`: the complete ray as a survey

`srv`, `run`: the survey of the one ray `halfRay k θ b z` and its run which completes the ray. `samples`, `adapted`,
`ae_esc`: the hypotheses of the nodes 30.2 and 30.5. `ae_complement`: the open set of the run is `H` off the first arc.
`sigma_eq`: the record of the run is the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rsm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N30_5FinMix (rC adapted_C)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- The survey of one ray. -/
def srv (k θ : ℝ) (b : Steps) (z : ℂ) : Survey 1 := ⟨.proper hWin b.mean, .flow k 0 0, fun _ => z, fun _ => θ⟩

/-- The ray as a family. -/
def rays (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) : Fin 1 → Ray := fun _ => halfRay k θ b z h

/-- The run which completes the ray. -/
def run (k θ : ℝ) (b : Steps) (z : ℂ) : SurveyRun (srv k θ b z) ({0} : Finset (Fin 1)).card HField :=
  rC (d := srv k θ b z) {0} id (rays k θ b z)

theorem ne_top : hWin ≠ ⊤ := half_greenian.2.1

theorem samples (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    (srv k θ b z).samples b.law id (rays k θ b z) := by
  have hP := isProb_law hk hb
  have hv := version (θ := θ) hk hb hz
  have hl : (Background.proper hWin b.mean).law = b.law := ite_eq_right ne_top
  exact ⟨N26_1Fin.flow_good k hk, hk.2, Or.inl rfl, half_fits hb, hP, ⟨aemeasurable_id, Measure.map_id.trans hl.symm⟩,
    fun _ => hv.2, N28_4Fin.indep_graph measurable_id (measurable_pi_iff.2 fun _ => hv.1)⟩

theorem adapted (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    Schedule.adapted (srv k θ b z).b.U (srv k θ b z).z b.law (run k θ b z).γ (run k θ b z).s .all :=
  adapted_C (samples hk hb hz)

theorem positive (h : HField) : h ∈ (run k θ b z).positive :=
  ⟨N30_5FinMix.nu {0} (Finset.mem_singleton_self 0), fun h => nomatch h⟩

/-- **The ray leaves every compact set.** -/
theorem ae_escapes (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, Ray.escapes hWin z (halfRay k θ b z h) := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have h1 := N43_1Fin.sample_proper (h := id) hHt (version (θ := θ) hk hb hz).2
  have h2 := N31_2Fin.n31_2.1 hWin b.mean k ⟨hHG, hHt, hHc, (N25_6Fin.mean_spec hb).1⟩ hk z hz θ
  change ∀ᵐ x ∂maximal (.flow k 0 0) (around hWin z) (fun w => b.mean (w + z) + θ * (Seed.flow k 0 0).σ), _ at h2
  rw [← h1.2] at h2
  filter_upwards [ae_of_ae_map h1.1 h2] with h h3 using h3

theorem obs (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : N30_5Fin.Obs b.law (run k θ b z) :=
  ⟨samples hk hb hz, adapted hk hb hz, Or.inr ((ae_escapes hk hb hz).mono fun _ hx _ _ => hx)⟩

theorem ae_esc (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, h ∈ N30_5Fin.esc (run k θ b z) :=
  (ae_escapes hk hb hz).mono fun _ hx => Or.inr fun _ _ => hx

/-! ### The open set -/

/-- **The arc of the ray in the half-plane is the complete range of the ray.** -/
theorem ae_range (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, H \ (halfPath k θ b z h).finiteTrace = H \ Ray.rangeAt hWin z (halfRay k θ b z h) := by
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
  have he : halfPath k θ b z h = Curve.ofRaw (whole z (Xr k θ b z h) q φ hcont) :=
    limit_unique (Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c)
      ⟨_, hlim⟩) hlim
  have h1 : ∀ w ∈ H, w ∈ (halfPath k θ b z h).finiteTrace ↔ w = z ∨ w ∈ Xr k θ b z h '' Lv k θ b z h := by
    intro w hwH
    show pt w ∈ (halfPath k θ b z h).trace ↔ _
    rw [he, N15_3G1Cut.trace_ofRaw]
    constructor
    · rintro ⟨u, hu⟩
      change whl z (Xr k θ b z h) q φ u = pt w at hu
      rcases u.2.1.eq_or_lt with h0 | h0
      · rw [← h0, whl_zero] at hu; exact Or.inl (OnePoint.coe_injective hu).symm
      rcases u.2.2.eq_or_lt with h3 | h3
      · rw [h3, whl_one] at hu
        rw [N17_2Far.isOpen_half.frontier_eq] at hq
        exact absurd ⟨w, hwH, hu.symm⟩ hq.2
      · rw [whl_mid ⟨h0, h3⟩] at hu
        exact Or.inr ⟨_, hc.maps ⟨h0, h3⟩, OnePoint.coe_injective hu⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, whl_zero⟩
      · obtain ⟨h3, h4⟩ := hc.back t ht
        refine ⟨⟨E t, h3.1.le, h3.2.le⟩, ?_⟩
        show whl z (Xr k θ b z h) q φ (E t) = _
        rw [whl_mid h3, h4]
  have h2 : ∀ w, w ∈ Ray.rangeAt hWin z (halfRay k θ b z h) ↔ w = z ∨ w ∈ Xr k θ b z h '' Lv k θ b z h := by
    intro w
    unfold Ray.rangeAt
    rw [mem_iUnion]
    have h3 : ∀ n, w ∈ (Ray.geometry hWin z (halfRay k θ b z h) n).finiteTrace ↔
        w = z ∨ w ∈ Xr k θ b z h '' Iic (Ray.endTime (around hWin z) (halfRay k θ b z h) n) := fun n => by
      obtain ⟨ht, hg⟩ := trk_fine hf n
      show pt w ∈ (Ray.geometry hWin z (halfRay k θ b z h) n).trace ↔ _
      rw [hg, Trk.trace_crv]
      exact (OnePoint.coe_injective (X := ℂ)).mem_set_image
    simp only [h3]
    constructor
    · rintro ⟨n, h | ⟨t, ht, rfl⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, ⟨n, ht⟩, rfl⟩
    · rintro (h | ⟨t, ⟨n, ht⟩, rfl⟩)
      · exact ⟨0, Or.inl h⟩
      · exact ⟨n, Or.inr ⟨t, ht, rfl⟩⟩
  ext w
  exact and_congr_right fun hwH => not_congr ((h1 w hwH).trans (h2 w).symm)

/-- **The open set of the run.** -/
theorem ae_complement (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, points ((run k θ b z).complement h) = H \ (halfPath k θ b z h).finiteTrace := by
  filter_upwards [N30_5Fin.closedFull _ _ b.law _ (obs (θ := θ) hk hb hz), ae_range (θ := θ) hk hb hz] with h h1 h2
  rw [h1.2, h2]
  congr 1
  exact subset_antisymm (iUnion_subset fun _ => subset_rfl)
    (subset_iUnion (fun j => ((run k θ b z).s h j).seen (srv k θ b z).b.U (srv k θ b z).z ((run k θ b z).γ h))
      (N30_5FinMix.nu {0} (Finset.mem_singleton_self 0)))

/-! ### The record -/

theorem origin_eq (h : HField) : (run k θ b z).origin h = 0 := ite_eq_right ne_top

/-- **The record of the run is the ray.** -/
theorem sigma_eq : readSigma b.law (run k θ b z).R = readSigma b.law (halfRay k θ b z) := by
  have hR : ∀ h, (run k θ b z).R h = List.ofFn fun _ : Fin ({0} : Finset (Fin 1)).card =>
      ((0 : Fin 1), RayCut.full, true, halfRay k θ b z h) := fun h => by
    show Schedule.record _ _ _ _ _ = _
    rw [N30_2Rec.record_eq]
    refine congrArg List.ofFn (funext fun i => ?_)
    have h0 : Request.origin (srv k θ b z).b.U (srv k θ b z).z ((run k θ b z).γ h) (List.ofFn ((run k θ b z).s h)) = 0 :=
      origin_eq h
    unfold N30_2Rec.rep1
    rw [h0]
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Prod.ext rfl ?_))
    show Ray.addIndex (halfRay k θ b z h) (-0) = halfRay k θ b z h
    funext n
    rw [neg_zero]
    exact N26_1Fin.addIndex_zero _
  refine le_antisymm (N42_1Fin.readSigma_mono_of (f := fun g : Ray => List.ofFn fun _ : Fin ({0} : Finset (Fin 1)).card =>
      ((0 : Fin 1), RayCut.full, true, g)) ?_ (ae_of_all _ hR))
    (N42_1Fin.readSigma_mono_of (f := fun l : Reports 1 => (N30_2Rec.entry l 0).2.2.2) ?_ (ae_of_all _ fun h => ?_))
  · exact N30_2Rec.measurable_ofFn fun _ => measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  · exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (N30_2Rec.measurable_entry 0)))
  · rw [hR]; rfl

end IGBlueprint.Lib.N43_3Fin.Rsm
