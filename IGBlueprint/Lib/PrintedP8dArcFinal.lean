import IGBlueprint.Lib.PrintedP8dArcGlue
import IGBlueprint.Lib.PrintedP8dArcMean
import IGBlueprint.Lib.PrintedP8dZeroSplit
import IGBlueprint.Lib.N25_6FinLate
import IGBlueprint.Lib.N22_1FinCongr

/-!
The values on the arcs of the stopped line from `0`, for every measurable mean of the splitting.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib

/-! ### Stopping the ray does not change what was read before -/

theorem mean_of_absolute {e : PlaneRay} {T s : ℝ} (hs : s ≤ T) (p : Seed)
    (h0 : Tendsto e.η atBot (𝓝 0)) : EqOn ((e.absolute T).mean p s) (e.mean p s) (e.outside s) := by
  intro z hz
  have htrace : (e.absolute T).trace s = e.trace s := by
    rw [Lib.N22_1.trace_absolute, min_eq_right hs]
  have hext : (e.absolute T).exterior s = e.exterior s := by
    rw [Lib.N22_1.exterior_absolute, min_eq_right hs]
  by_cases hn : z ∈ e.exterior s
  · unfold PlaneRay.mean
    rw [hext, if_pos hn, if_pos hn, Lib.N22_1.extMean_absolute hs p]
  · have hz0 : z ≠ 0 := fun h => hz (h.symm ▸ mem_insert 0 _)
    have hne := Lib.N22_1.starts_exterior_of_tendsto h0 hz0
    have hle : e.loss z ≤ s := csSup_le hne fun t ht => le_of_not_gt fun h =>
      hn (Lib.N21_3.unboundedComp_anti (Lib.N21_3.trace_mono e h.le) ht)
    have hloss : (e.absolute T).loss z = e.loss z := by
      unfold PlaneRay.loss
      rw [Lib.N22_1.exterior_times_absolute hs hn]
    have hev : (fun t => (e.absolute T).extMean p t z) =ᶠ[𝓝[<] e.loss z] fun t => e.extMean p t z := by
      filter_upwards [self_mem_nhdsWithin (s := Iio (e.loss z))] with t ht
      exact congrFun (Lib.N22_1.extMean_absolute ((mem_Iio.1 ht).le.trans (hle.trans hs)) p) z
    unfold PlaneRay.mean
    rw [hext, if_neg hn, if_neg hn, hloss]
    unfold limUnder
    rw [Filter.map_congr hev]

theorem grounded_of_absolute {e : PlaneRay} {T s : ℝ} (hs : s ≤ T) (p : Seed) {U : Window}
    (m : ℂ → ℝ) (M : Fld U) (h0 : Tendsto e.η atBot (𝓝 0)) (hc : Continuous e.η)
    (hb : (e.absolute T).grounded p m s M) : e.grounded p m s M := by
  have htrace : (e.absolute T).trace s = e.trace s := by
    rw [Lib.N22_1.trace_absolute, min_eq_right hs]
  have hout : (e.absolute T).outside s = e.outside s := by unfold PlaneRay.outside; rw [htrace]
  have hext : (e.absolute T).exterior s = e.exterior s := by
    rw [Lib.N22_1.exterior_absolute, min_eq_right hs]
  have hmean := mean_of_absolute hs p h0
  have hopen : IsOpen (e.outside s) :=
    (Lib.N21_3.isClosed_trace e s h0 hc.continuousOn).isOpen_compl
  have hev (z : ℂ) (hz : z ∈ e.outside s) : (e.absolute T).mean p s =ᶠ[𝓝 z] e.mean p s :=
    (show ∀ᶠ w in 𝓝 z, w ∈ e.outside s from hopen.mem_nhds hz).mono hmean
  have hbanks : e.hasBanks p s := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact (InnerProductSpace.harmonicAt_congr_nhds (hev z hz)).1 (hb.1.1 z (hout.symm ▸ hz))
    · have hn : z ∉ e.exterior s := hz.2
      have h1 := hb.1.2 z (by rw [hout, hext]; exact hz)
      have hz0 : z ≠ 0 := fun h => hz.1 (h.symm ▸ mem_insert 0 _)
      have hne := Lib.N22_1.starts_exterior_of_tendsto h0 hz0
      have hle : e.loss z ≤ s := csSup_le hne fun t ht => le_of_not_gt fun h =>
        hn (Lib.N21_3.unboundedComp_anti (Lib.N21_3.trace_mono e h.le) ht)
      have hloss : (e.absolute T).loss z = e.loss z := by
        unfold PlaneRay.loss
        rw [Lib.N22_1.exterior_times_absolute hs hn]
      rw [hloss, hmean hz.1] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Iio (e.loss z))] with t ht
      exact congrFun (Lib.N22_1.extMean_absolute ((mem_Iio.1 ht).le.trans (hle.trans hs)) p) z
  refine ⟨hbanks, fun ψ hψ φ hφ => ?_⟩
  have h1 := hb.2 ψ (htrace.symm ▸ hψ) φ (htrace.symm ▸ hφ)
  rw [htrace] at h1
  have hsource : (e.absolute T).sourceTerm p s m ψ = e.sourceTerm p s m ψ := by
    funext z
    unfold PlaneRay.sourceTerm
    rw [hout]
    by_cases hz : z ∈ e.outside s
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have he : ψ * ((e.absolute T).mean p s - m) =ᶠ[𝓝 z] ψ * (e.mean p s - m) :=
        (hev z hz).mono fun w hw => by simp only [Pi.mul_apply, Pi.sub_apply, hw]
      rw [Lib.N22_1Fin.negLap_congr he]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  have hag : against (m + ψ * ((e.absolute T).mean p s - m)) φ
      = against (m + ψ * (e.mean p s - m)) φ := by
    unfold against
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hmean (hφ hz).2]
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  rw [h1, hag, hsource]

/-! ### The logarithm of the line, and its turns -/

theorem logPath_of_walks {V : Window} {γ : Ray} (h : Lib.N25_6Fin.Walks V γ) {n : ℕ} {t : ℝ}
    (ht : t ≤ Ray.endTime V γ n) : Ray.logPath V γ t = (γ n).tipLog t := by
  set m := sInf {k | t ≤ Ray.endTime V γ k} with hm
  have hmn : m ≤ n := Nat.sInf_le ht
  have htm : t ≤ Ray.endTime V γ m := Nat.sInf_mem (s := {k | t ≤ Ray.endTime V γ k}) ⟨n, ht⟩
  have h1 : ∀ k, m ≤ k → (γ m).tipLog t = (γ k).tipLog t := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ih.trans (h.tipLog_succ (htm.trans (h.past hk).1))
  show ((γ m).absolute t).tipLog t = _
  rw [N29_1.tipLog_absolute le_rfl]
  exact h1 n hmn

theorem offLine_deck {U : Window} {p : Seed} (a a' : OffRay) (J : Set ℝ) (j : ℤ)
    (h : ∀ u ∈ J, a.u u = deck j (a'.u u)) (v : ℝ) (K : Set ℂ) (M : Fld U)
    (h' : offLine p a' J (v - j * p.r) 0 K M) : offLine p a J v 0 K M := by
  intro s r hsr hsub hinj
  have hpos : ∀ u ∈ J, a.pos u = a'.pos u := by
    intro u hu
    show Complex.exp (a.u u) = Complex.exp (a'.u u)
    rw [h u hu]
    unfold deck
    rw [Complex.exp_add]
    have : Complex.exp ((fullTurn : ℂ) * (j : ℂ) * I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨j, by unfold fullTurn; push_cast; ring⟩
    rw [this, mul_one]
  obtain ⟨E, T, n, hc, hb, hpre, harc⟩ := h' s r hsr hsub fun x hx y hy hxy =>
    hinj hx hy (by rw [hpos x (hsub hx), hpos y (hsub hy), hxy])
  have hs : s ∈ J := hsub ⟨le_rfl, hsr.le⟩
  have hpiece : a.piece s r = a'.piece s r := by
    unfold OffRay.piece Passage.piece
    refine ofFun_congr fun u hu => ?_
    have h1 : s + (r - s) * u ∈ J := by
      refine hsub ⟨?_, ?_⟩
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hsr.le) hu.1)
      · have := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hsr.le)
        linarith
    change pt (a.pos _) = pt (a'.pos _)
    rw [hpos _ h1]
  refine ⟨E, T, n + j, hc, hb, by rw [hpiece, hpos s hs]; exact hpre, ?_⟩
  intro f G R hR hfc hfi hfd hfm hGc hG hbd ρ hρ
  have h2 := harc f (fun z => G z - (fullTurn : ℂ) * (j : ℂ) * I) R hR hfc hfi hfd hfm
    (hGc.sub continuousOn_const) (fun z hz => by
      have : Complex.exp ((fullTurn : ℂ) * (j : ℂ) * I) = 1 := by
        rw [Complex.exp_eq_one_iff]
        exact ⟨j, by unfold fullTurn; push_cast; ring⟩
      rw [Complex.exp_sub, this, div_one]
      exact hG z hz)
    (fun y hy => by
      obtain ⟨t, ht, hGy⟩ := hbd y hy
      refine ⟨t, ht, ?_⟩
      have htJ : t ∈ J := hsub (Ioo_subset_Icc_self ht)
      show G y - _ = a'.u t
      rw [hGy, h t htJ]
      unfold deck
      ring) ρ hρ
  have hAr : p.A = p.r / fullTurn - p.σ := rfl
  have hper : period p.q = fullTurn * p.σ := rfl
  have hft : (fullTurn : ℝ) ≠ 0 := by unfold fullTurn; positivity
  refine (congrArg (oddAcross ρ) (funext fun z => ?_)).mpr h2
  have him : (G z - (fullTurn : ℂ) * (j : ℂ) * I).im = (G z).im - fullTurn * j := by simp
  have hre : (G z - (fullTurn : ℂ) * (j : ℂ) * I).re = (G z).re := by simp
  rw [him, hre, hpos s hs, hAr, hper]
  push_cast
  field_simp
  ring

/-! ### The theorem -/

/-- **The values on the arcs of the stopped line from `0`**, from the two facts about simple arcs of a
ray: a common arc carries the values of its canonical parametrisation. -/
theorem zero_stopped_values_of (hS : CommonArc) (hC : ArcCanon) (b : Background) (p : Seed) (θ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (hU : b.U ≠ ⊤)
    (h₀ : 0 ∈ points b.U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ)
    (τ : Ω → ℝ)
    (hτ : RecordStop P
      (fun x s => (Ray.front b.U 0 (γ x) s, Ray.logPath (around b.U 0) (γ x) s)) τ)
    (hlive : ∀ᵐ x ∂P, Ray.live (around b.U 0) (γ x) (τ x)) :
    let H := fun x => (Ray.front b.U 0 (γ x) (τ x), Ray.logPath (around b.U 0) (γ x) (τ x))
    let K := fun x => (H x).1.finiteTrace
    let A := fun x => win (points b.U \ K x)
    ∀ M : Curve × ℂ → Fld b.U, Measurable M →
      SplitMean b P (readSigma P H) h A (fun x => M (H x)) →
      ∀ᵐ x ∂P, offLine p ⟨Ray.logPath (around b.U 0) (γ x)⟩
        ({t | Ray.live (around b.U 0) (γ x) t} ∩ Iic (τ x)) (θ * p.σ) 0 (K x) (M (H x)) := by
  intro H K A M hM hsplit
  have hV : around b.U 0 = b.U := Lib.N25_6Fin.around_zero _
  obtain ⟨hHae, hfacts, -, M1, hM1, hsplit1, -, hAt⟩ :=
    zero_split b p θ hp hk hb hU h₀ P h γ hl hr τ hτ hlive
  change AEMeasurable H P at hHae
  obtain ⟨hG, -, hm, -⟩ | ⟨h1, -⟩ := hb.1
  swap
  · exact absurd h1 hU
  -- the two means agree
  have huniq : (fun x => M (H x)) =ᵐ[P] fun x => M1 (H x) := by
    have hle : readSigma P H ≤ (inferInstance : MeasurableSpace Ω) := N42_1Fin.readSigma_le _
    have hG' : Measurable[readSigma P H] (hHae.mk H) := version_read hHae
    have hmeas (N : Curve × ℂ → Fld b.U) (hN : Measurable N) (φ : Test b.U) :
        AEStronglyMeasurable[readSigma P H] (fun x => N (H x) φ) P := by
      refine ⟨fun x => N (hHae.mk H x) φ,
        (((LQGMetric.measurable_distOn_apply φ).comp hN).comp hG').stronglyMeasurable, ?_⟩
      filter_upwards [hHae.ae_eq_mk] with x hx
      rw [← hx]
    exact mean_eq_of_green hle hl.1 (hmeas M hM) (hmeas M1 hM1) hsplit.2.2.2.2 hsplit1.2.2.2.2
  -- the rays
  have hr' := hr.2.2
  dsimp only at hr'
  rw [ite_eq_right hU, hV] at hr'
  set c : ℝ := θ * p.σ with hc
  set h' : Ω → Fld b.U := fun x => moveField b.U 0 c (h x)
  set m' : ℂ → ℝ := fun w => b.m (w + 0) + c with hm'def
  have hm' : Harmonic (points b.U) m' := by
    rw [show m' = fun w => b.m w + c from funext fun w => by simp only [hm'def, add_zero]]
    exact hm.add (InnerProductSpace.harmonicOnNhd_const c)
  have hprop : properData b.U m' := ⟨hG, hb.2.1, h₀, hU, hm'⟩
  have hpast (x : Ω) (s : ℝ) :
      (Ray.front b.U 0 (γ x) s, Ray.logPath (around b.U 0) (γ x) s) = pastAt b.U (γ x) s := by
    unfold Ray.front pastAt
    rw [hV, translate_zero_id, Lib.N1_1.map_id]
  have d : LineData p b.U m' P γ h' τ := by
    refine ⟨hp, hk, hprop, hr', ?_, ?_⟩
    · have e : (fun x s => pastAt b.U (γ x) s)
          = fun x s => (Ray.front b.U 0 (γ x) s, Ray.logPath (around b.U 0) (γ x) s) :=
        funext fun x => funext fun s => (hpast x s).symm
      rw [e]; exact hτ
    · rw [hV] at hlive; exact hlive
  have hE := Lib.N25_6Fin.exhausts_spec frozen22 d.good d.proper
  have hsrc : ∀ᵐ x ∂P, ∀ n, ∃ e : PlaneRay, N27_5.GoodRay e ∧ e.canonical ∧ ∃ j : ℤ,
      γ x n = (e.addIndex j).exitRay (exhauster b.U n) := by
    refine ae_all_iff.2 fun n => ?_
    have L := Classical.choice (levelSplit d n)
    have h1 := canon_source hp hk d.proper (hE.1 n).1
    rw [← L.law.2] at h1
    exact ae_of_ae_map L.law.1 h1
  filter_upwards [huniq, hAt, hsrc, d.walks, hfacts] with x hMx ⟨n, N0, htn, hgr, hKx, hM1x⟩ hs hw hf
  obtain ⟨e, hgood, hcan, j, he⟩ := hs n
  obtain ⟨hKc, -, -, -, hKU, -, -⟩ := hf
  set W := exhauster b.U n with hW
  have hWw : exitWindow W b.U := (hE.1 n).1
  set T := e.exitTime W with hT
  have hcont : Continuous e.η := hgood.log.cont
  have h0 : Tendsto e.η atBot (𝓝 0) := hgood.log.zero
  have he' : γ x n = (e.addIndex j).absolute T := he
  have hend : Ray.endTime b.U (γ x) n = T := by
    have hbdd : Bornology.IsBounded (points W) := hWw.2.2.1.isBounded.subset subset_closure
    have hit := Lib.N22_1.generated_has_exit hgood.generated hWw.1 hbdd
    have h1 := (Lib.N22_1.exitRay_stopped_of_hit (e := e.addIndex j) hWw.1 hcont h0 hit).1
    show (γ x n).exitTime W = T
    rw [he]
    exact h1
  set t := τ x with ht
  have htT : t ≤ T := (htn.trans_eq hend).le
  have htrace : (γ x n).trace t = e.trace t := by
    rw [he']
    rw [Lib.N22_1.trace_absolute, min_eq_right htT]
    rfl
  have hKe : K x = e.trace t := hKx.trans htrace
  have hgr' : (e.addIndex j).grounded p m' t N0 := by
    rw [he'] at hgr
    exact grounded_of_absolute htT p m' N0 h0 hcont hgr
  have hApts : points (A x) = points b.U \ e.trace t := by
    rw [← hKe]
    show points (win (points b.U \ K x)) = _
    exact points_restOf b.U (H x)
  have hAle : A x ≤ b.U := fun z hz => by
    have h1 : z ∈ points (A x) := hz
    rw [hApts] at h1
    exact h1.1
  have hKc' : IsCompact (e.trace t) := hKe ▸ hKc
  have hKU' : e.trace t ⊆ points b.U := hKe ▸ hKU
  -- the values of the two fields
  obtain ⟨g, hg, hrep⟩ := Lib.N22_1.grounded_represents_harmonic (e := e.addIndex j) p t hG.2 hAle
    hApts hm' hKc' hKU' hgr'
  have hsh : ∀ z ∈ points (A x), hvalue (M (H x)) z = hvalue N0 z - c := by
    intro z hz
    have hrep' : Represents (M (H x)) (points (A x)) (fun z => g z - c) := by
      intro φ hφ
      rw [hMx, hM1x, Lib.N25_2Pin.shift_apply N0 (-c) φ, hrep φ hφ]
      have i1 : Integrable fun z => g z * φ z := N30_2EnergyLocalRep.integrable_mul_test (U := A x)
        (fun z hz => (hg z hz).1.continuousAt.continuousWithinAt)
        ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
      have i2 : Integrable fun z => c * φ z :=
        (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
      have e1 : (fun z => (g z - c) * φ z) = fun z => g z * φ z - c * φ z := funext fun z => by ring
      rw [e1, integral_sub i1 i2, integral_const_mul]
      unfold mass
      ring
    rw [N26_2.hvalue_eq (A x).isOpen hAle (hg.sub (InnerProductSpace.harmonicOnNhd_const c)) hrep' hz,
      N26_2.hvalue_eq (A x).isOpen hAle hg hrep hz]
    rfl
  have hoff := offLine_of hS hC hp hk hgood hcan (t := t) (U := b.U) (A := A x)
    ⟨0, h₀⟩ hG.2 hAle hApts hm' hKc' hKU' j hgr' ⟨e.tipLog⟩
    ({t | Ray.live (around b.U 0) (γ x) t} ∩ Iic t) inter_subset_right
    (fun u _ => hgood.exp_tip u) (fun _ _ => rfl) c (M (H x)) hsh
  rw [hKe]
  refine offLine_deck _ ⟨e.tipLog⟩ _ j (fun u hu => ?_) _ _ _ hoff
  have huT : u ≤ T := le_trans hu.2 htT
  show Ray.logPath (around b.U 0) (γ x) u = deck j (e.tipLog u)
  rw [hV, logPath_of_walks hw (huT.trans_eq hend.symm), he', N29_1.tipLog_absolute huT,
    N29_1.tipLog_addIndex]

end IGBlueprint.PrintedIV.P8d
