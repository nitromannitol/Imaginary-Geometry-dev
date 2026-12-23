import IGBlueprint.Lib.N56_9FinDefs
import IGBlueprint.Lib.N44_1FinRay
import IGBlueprint.Lib.N28_4FinNode

/-!
# Node 56.9: the rays as curves determine the field

`stemStep`: the step `StemStep`. For `8/3 < k < 4` the rays touch themselves, so the codes are not read off as parts of a simple curve. They
are the curve cut at its first exit from a fixed window (`geometry_through`), and the cut is a measurable function of the curve. Node 26.3
reads the field from the codes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_9Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_3Fin (whl whl_mid whl_zero whl_cont exists_clk limit_whole limit_unique)
open IGBlueprint.Lib.N44_1Fin.RayAux (exitW frozen26_3)

local notation "𝕀" => unitInterval

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem isOpen_exitW (z : ℂ) (n : ℕ) : IsOpen (exitW z n) := by
  have h : IsOpen {u : ℂ | u - z ∈ points (exhauster (around hWin z) n)} :=
    (exhauster (around hWin z) n).isOpen.preimage (continuous_id.sub continuous_const)
  have e : exitW z n = pt '' {u : ℂ | u - z ∈ points (exhauster (around hWin z) n)} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w + z, by simpa using hw, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u - z, hu, by rw [sub_add_cancel]⟩
  rw [e]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h

/-- **The codes are the curve cut at its exits.** -/
theorem geometry_through {h : HField} {q : Sph} (hf : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h)) (hl : Lands k θ b z h q)
    (hE : Exhausts (around hWin z) (exhauster (around hWin z))) (n : ℕ) :
    Ray.geometry hWin z (halfRay k θ b z h) n = (halfPath k θ b z h).through (exitW z n)ᶜ := by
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
  have hpath : halfPath k θ b z h = Curve.ofRaw (N43_3Fin.whole z (Xr k θ b z h) q φ hcont) :=
    limit_unique (Classical.epsilon_spec
      (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c) ⟨_, hlim⟩) hlim
  obtain ⟨ht, he⟩ := trk_fine hf n
  set T := Ray.endTime (around hWin z) (halfRay k θ b z h) n
  have hT : T ∈ Lv k θ b z h := ⟨n, le_rfl⟩
  have hET := (hc.back _ hT)
  have hp : ∀ t ≤ T, Xr k θ b z h t = (halfRay k θ b z h n).η t + z := fun t ht => by
    show N25_6Fin.posAt _ _ _ + z = _
    rw [(hw.read ht).2]
  obtain ⟨h1, h2, -⟩ := (hw.cons n).1
  have h3 := N6_1.through_ofRaw (N43_3Fin.whole z (Xr k θ b z h) q φ hcont) (U := (exitW z n)ᶜ)
    (τ := ⟨E T, hET.1.1.le, hET.1.2.le⟩) (fun u hu => ?_) (Or.inl ?_)
  · rw [he, N43_3Fin.crv_part hc hd hcont hT ht, hpath, h3]
    congr 1
    ext s
    show whl z (Xr k θ b z h) q φ _ = whl z (Xr k θ b z h) q φ _
    congr 1
    show ((CurveMeas.aff 0 (E T) s : 𝕀) : ℝ) = E T * s
    unfold CurveMeas.aff
    rw [projIcc_of_mem zero_le_one (show 0 + (E T - 0) * (s : ℝ) ∈ Icc (0 : ℝ) 1 by
      rw [zero_add, sub_zero]; exact unitInterval.mul_mem ⟨hET.1.1.le, hET.1.2.le⟩ s.2)]
    show 0 + (E T - 0) * (s : ℝ) = _
    ring
  · have hu' : (u : ℝ) < E T := hu
    show ¬ whl z (Xr k θ b z h) q φ u ∉ exitW z n
    rw [not_not]
    rcases u.2.1.eq_or_lt with h0 | h0
    · rw [← h0, whl_zero]
      exact ⟨0, (hE.1 n).1.1, by rw [zero_add]⟩
    · have hu1 : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨h0, hu'.trans hET.1.2⟩
      rw [whl_mid hu1]
      have h4 := (hc.lt_iff hu1 hT).2 hu'
      exact ⟨_, h2 _ h4, congrArg pt (hp _ h4.le)⟩
  · show whl z (Xr k θ b z h) q φ (E T) ∉ exitW z n
    rw [whl_mid hET.1, hET.2, hp T le_rfl]
    rintro ⟨w, hwV, e⟩
    exact h1 (add_right_cancel (OnePoint.coe_injective e) ▸ hwV)

theorem exhausts_half (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : Exhausts (around hWin z) (exhauster (around hWin z)) := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  exact N25_6Fin.exhausts_spec N22_1Fin.n22_1_of (flow_good hk)
    (N30_2Around.properData_around 0 hHG hHt hHc (N25_6Fin.mean_spec hb).1 hz)

/-- **The curve of a ray gives its codes.** -/
theorem ae_geometry (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∀ n, Ray.geometry hWin z (halfRay k θ b z h) n = (halfPath k θ b z h).through (exitW z n)ᶜ := by
  filter_upwards [ae_fine_half (θ := θ) hk hb hz, landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h hf ⟨q, _, hl⟩ n
  exact geometry_through hf hl (exhausts_half hk hb hz) n

/-- The curve of a ray is a function of the field. -/
theorem aem_path (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : AEMeasurable (fun h => halfPath k θ b z h) b.law := by
  have hHt := half_greenian.2.1
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right hHt
  have h1 := N28_4Fin.aem_geometry (h := id) hk (half_fits hb) (isProb_law hk hb)
    ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩ (version (θ := θ) hk hb hz).2
  exact CurveMeas.measurable_limitCurve.comp_aemeasurable h1

/-- **26.3 on the half-plane**: the codes of the rays from a dense list give the field. -/
theorem codes_field {z : SeedList} (hk : flowing k) (hb : b.valid) (hz : denseList hWin z) :
    ∃ f : (ℕ → ℕ → Curve) → HField, Measurable f ∧
      ∀ᵐ h ∂b.law, f (fun i n => Ray.geometry hWin (z i) (halfRay k θ b (z i) h) n) = h := by
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 ⟨i, rfl⟩
  have hP := isProb_law hk hb
  have hHt := half_greenian.2.1
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right hHt
  have hSF : SameField (.proper hWin b.mean) k b.law z (fun _ => θ) id fun h n => halfRay k θ b (z n) h :=
    ⟨hk, half_fits hb, hP, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun n => (version hk hb (hzH n)).2⟩
  obtain ⟨h1, h2⟩ := frozen26_3 (.proper hWin b.mean) k b.law z θ id _ hz hSF
  obtain ⟨h3, h4⟩ := h2 hHt
  obtain ⟨-, f, hfm, hf⟩ := h1 (Or.inr (h4 (h3 N44_1Fin.RayAux.scDomain_hWin)))
  exact ⟨f, hfm, hf⟩

theorem stemStep : StemStep := by
  intro k θ b z hk hb hz
  obtain ⟨f, hfm, hf⟩ := codes_field (θ := θ) hk hb hz
  have hm : ∀ i, AEMeasurable (fun h => halfPath k θ b (z i) h) b.law := fun i =>
    aem_path hk hb (hz.1 ⟨i, rfl⟩)
  have hcut : Measurable fun (c : ℕ → Curve) (i n : ℕ) => (c i).through (exitW (z i) n)ᶜ :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun n =>
      (N37_3.measurable_through (isOpen_exitW (z i) n).isClosed_compl).comp (measurable_pi_apply i)
  refine ⟨aemeasurable_pi_iff.2 hm, _, hfm.comp hcut, ?_⟩
  filter_upwards [hf, ae_all_iff.2 fun i => ae_geometry (θ := θ) hk hb (hz.1 ⟨i, rfl⟩ : z i ∈ H)] with h a1 a2
  have e : (fun i n => (halfPath k θ b (z i) h).through (exitW (z i) n)ᶜ) =
      fun i n => Ray.geometry hWin (z i) (halfRay k θ b (z i) h) n := funext fun i => funext fun n => (a2 i n).symm
  exact (congrArg f e).trans a1

end IGBlueprint.Lib.N56_9Fin
