import IGBlueprint.Lib.N37_2FinCur

/-!
# Node 37.2: the mean in the chart at a tip

`corr_harmonic`, `term_harmonic`: the correction of an opening and the chart term of a ray are harmonic. `mean_harmonic`: a field with a
harmonic mean on a domain has a harmonic mean in the chart at the tip. `odd_of_res`: if the field in the chart minus the mean without
forces, and the residual in the chart, vanish at the bank, then the mean minus the mean without forces is odd across the bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.PlaneTurn N22_1Fin N30_4FinSMe N30_4Fin

theorem comb_harmonic {A : Set ℂ} (hA : IsOpen A) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f A) (hg : DifferentiableOn ℂ g A)
    (a b c e : ℝ) : Harmonic A fun z => a * (f z).im + b * (f z).re + c * (g z).im + e := fun z hz => by
  have h1 := hf.analyticAt (hA.mem_nhds hz)
  have h2 := hg.analyticAt (hA.mem_nhds hz)
  exact (((h1.harmonicAt_im.const_smul (c := a)).add (h1.harmonicAt_re.const_smul (c := b))).add
    (h2.harmonicAt_im.const_smul (c := c))).add (InnerProductSpace.harmonicAt_const e)

theorem harmonic_congr {A : Set ℂ} (hA : IsOpen A) {f g : ℂ → ℝ} (h : EqOn f g A) (hg : Harmonic A g) : Harmonic A f :=
  fun z hz => (InnerProductSpace.harmonicAt_congr_nhds (h.eventuallyEq_of_mem (hA.mem_nhds hz))).2 (hg z hz)

theorem corr_harmonic {w v ρ R x : ℝ} {z : ℂ} (hR : 0 < R) (hz : 8 * R < z.im) (q b : ℝ) :
    Harmonic (ball (0 : ℂ) (3 * R)) ((before w v ρ z R x).correction q b) := by
  obtain ⟨⟨g, hg⟩, ⟨d, hd⟩⟩ := logsExist w v ρ z R x hR hz
  have hB : IsPreconnected (ball (0 : ℂ) (3 * R)) := (convex_ball _ _).isPreconnected
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (3 * R) := mem_ball_self (by positivity)
  have hl : EqOn (before w v ρ z R x).lift g (ball (0 : ℂ) (3 * R)) := logAt_unique hB h0 hg
  have hdl : EqOn (before w v ρ z R x).dlift d (ball (0 : ℂ) (3 * R)) := logAt_unique hB h0 hd
  refine harmonic_congr isOpen_ball (fun u hu => ?_) (comb_harmonic isOpen_ball hg.1 hd.1
    ((before w v ρ z R x).a.strength q) b (-chi q) 0)
  show _ * ((before w v ρ z R x).lift u).im + _ * ((before w v ρ z R x).lift u).re -
    _ * ((before w v ρ z R x).dlift u).im = _
  rw [hl hu, hdl hu]; ring

theorem term_harmonic {e : PlaneRay} {s : ℝ} (hg : e.geometricTo s) (p : Seed) : Harmonic (e.exterior s) (e.chartTerm p s) := by
  have hf : reciprocalDisk (e.trace s) s (e.inv s) := (hg.2.2.2 s le_rfl).2.1.1
  have ho : IsOpen (e.exterior s) := by
    rw [(N24_3Fin.ray_trace hg le_rfl).2.1]
    exact (N24_3Fin.hull_trace hg le_rfl).isOpen_ext
  refine harmonic_congr ho (fun u _ => ?_) (comb_harmonic ho (N21_3.extLog_Q_spec hf).1 (N21_3.extLog_L_spec hf).1
    p.a p.b (-p.σ) (p.b * s - π * p.σ))
  unfold PlaneRay.chartTerm
  ring

variable {e : PlaneRay} {s R : ℝ} {p : Seed} {U A : Window}

/-- The added function of the field at a tip is harmonic. -/
theorem add_harmonic (hg : e.geometricTo s) (hR : 0 < R) (hR' : 8 * R < 1) (θ : ℝ) : Harmonic (halfDisk (2 * R))
    fun w => θ * p.σ + (e.tipChart p s R).correction p.q p.b w - e.chartTerm p s (e.capMap p s R w) := fun w hw => by
  have hz : 8 * R < (tz e s).im := by rw [tz_im]; exact hR'
  have hw3 : w ∈ ball (0 : ℂ) (3 * R) := by
    have : ‖w‖ < 2 * R := mem_ball_zero_iff.1 hw.2
    rw [mem_ball_zero_iff]; linarith
  have h1 := corr_harmonic (w := -e.U s) (v := -e.V s) (ρ := p.ρ) (x := tx e p s R) hR hz p.q p.b w hw3
  obtain ⟨hd, -, hm⟩ := capMap_conf (p := p) hg hR hR'
  have ho : IsOpen (halfDisk (2 * R)) := by rw [← points_hCap]; exact (hCap (2 * R)).isOpen
  have h2 := N4_1.harmonicAt_comp (term_harmonic hg p _ (hm hw)) (hd.analyticAt (ho.mem_nhds hw))
  exact ((InnerProductSpace.harmonicAt_const (θ * p.σ)).add h1).sub h2

/-- **The mean in the chart.** -/
theorem mean_harmonic (hg : e.geometricTo s) (hR : 0 < R) (hR' : 8 * R < 1) (θ : ℝ) (hAU : A ≤ U)
    (hm : MapsTo (e.capMap p s R) (halfDisk (2 * R)) (points A)) {M : Fld U} (hM : HarmonicDist M (points A)) :
    Harmonic (halfDisk (2 * R)) (hvalue (e.capField p s R 0 θ M)) ∧
    Represents (e.capField p s R 0 θ M) (halfDisk (2 * R)) (hvalue (e.capField p s R 0 θ M)) ∧
    ∀ (h : Fld U) (φ : Test (hCap (2 * R))), e.capField p s R 0 θ h φ =
      pullAdd (hCap (2 * R)) (e.capMap p s R) (fun _ => 0) (h - M) φ + e.capField p s R 0 θ M φ := by
  set F := e.capMap p s R with hF
  set G : ℂ → ℝ := fun w => θ * p.σ + (e.tipChart p s R).correction p.q p.b w - e.chartTerm p s (F w) with hG
  have ho : IsOpen (halfDisk (2 * R)) := by rw [← points_hCap]; exact (hCap (2 * R)).isOpen
  have hc : ∀ k : Fld U, e.capField p s R 0 θ k = pullAdd (hCap (2 * R)) F G k := fun k => by
    unfold PlaneRay.capField
    simp only [add_zero]
    rfl
  obtain ⟨hd, hi, -⟩ := capMap_conf (p := p) hg hR hR'
  have hGh : Harmonic (halfDisk (2 * R)) G := add_harmonic hg hR hR' θ
  have hval := N30_2Fin.HD.value A.isOpen hAU hM
  have hgh : Harmonic (halfDisk (2 * R)) fun w => hvalue M (F w) + G w := fun w hw =>
    (N4_1.harmonicAt_comp (hval.1 _ (hm hw)) (hd.analyticAt (ho.mem_nhds hw))).add (hGh w hw)
  rw [← points_hCap] at hd hi hm
  have hGc : ContinuousOn G (points (hCap (2 * R))) := by rw [points_hCap]; exact HD.cont hGh
  have hs := fun (k : Fld U) (φ : Test (hCap (2 * R))) => push_split hAU hd hi hm hGc (h := k) hM φ
  have hz : ∀ φ : Test (hCap (2 * R)), pullAdd (hCap (2 * R)) F (fun _ => 0) (M - M) φ = 0 := fun φ => by
    obtain ⟨ψ, hψ, -⟩ := N21_2Fin.exists_push hd hi (fun w hw => hAU (hm hw)) φ
    rw [hψ.apply hd hi (fun w hw => hAU (hm hw)) continuousOn_const, sub_self]
    simp
  have hrep : Represents (e.capField p s R 0 θ M) (halfDisk (2 * R)) fun w => hvalue M (F w) + G w := fun φ _ => by
    rw [hc, hs M φ, hz, zero_add]
  have hHD : HarmonicDist (e.capField p s R 0 θ M) (points (hCap (2 * R))) := by
    rw [points_hCap]; exact ⟨_, hgh, hrep⟩
  have h2 := N30_2Fin.HD.value (hCap (2 * R)).isOpen subset_rfl hHD
  rw [N25_5Fin.coe_hCap] at h2
  refine ⟨h2.1, h2.2, fun h φ => ?_⟩
  have hφ : tsupport (φ : ℂ → ℝ) ⊆ halfDisk (2 * R) := by rw [← points_hCap]; exact φ.tsupport_subset
  rw [hrep φ hφ, hc, hs h φ]

/-- **The mean is odd across the bank.** -/
theorem odd_of_res (hg : e.geometricTo s) (hR : 0 < R) (hR' : 8 * R < 1) (θ : ℝ) (hAU : A ≤ U)
    (hm : MapsTo (e.capMap p s R) (halfDisk (2 * R)) (points A)) {h M : Fld U} (hM : HarmonicDist M (points A))
    (h1 : Nice (2 * R) (cen p.q (2 * R) (e.capField p s R 0 θ h)))
    (h2 : Nice (2 * R) (pullAdd (hCap (2 * R)) (e.capMap p s R) (fun _ => 0) (h - M))) :
    oddAcross (2 * R) (hvalue (e.capField p s R 0 θ M) - Word.bare.mean p.q) := by
  obtain ⟨a1, a2, a3⟩ := mean_harmonic hg hR hR' θ hAU hm hM
  have hb : Harmonic (halfDisk (2 * R)) (Word.bare.mean p.q) := fun w hw => (N4_1.mean_spec' p.q Word.bare).1 w hw.1
  refine oddAcross_of_nice (h1.sub h2) (fun w hw => (a1 w hw).sub (hb w hw)) fun φ hφ => ?_
  have hp := points_hCap (2 * R)
  have hli : LocallyIntegrableOn (Word.bare.mean p.q) (points (hCap (2 * R))) := by
    rw [hp]
    exact (HD.cont hb).locallyIntegrableOn (by rw [← hp]; exact (hCap (2 * R)).isOpen.measurableSet)
  have i1 := N27_1Fin.integrable_harm (HD.cont a1) φ hφ
  have i2 := N27_1Fin.integrable_harm (HD.cont hb) φ hφ
  show (e.capField p s R 0 θ h φ - regular (hCap (2 * R)) (Word.bare.mean p.q) φ) - _ = ∫ z, (_ - _) * φ z
  rw [N25_2.regular_apply hli, a3 h φ, a2 φ hφ]
  simp only [sub_mul]
  rw [integral_sub i1 i2]
  have : ∀ a b c : ℝ, a + b - c - a = b - c := fun a b c => by ring
  exact this _ _ _

end IGBlueprint.Lib.N37_2Fin
