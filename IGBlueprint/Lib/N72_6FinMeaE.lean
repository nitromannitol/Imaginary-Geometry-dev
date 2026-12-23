import IGBlueprint.Lib.N72_6FinMeaC
import IGBlueprint.Lib.N72_6FinGraE
import IGBlueprint.Lib.N72_6FinGraH
import IGBlueprint.Lib.N45_1FinBound

/-!
# Node 72.6, `MeanStep`: the angle of the cover at the tip

`eta_tip`: a logarithm of the inclusion in the cover tends to the driver at the tip, if the cover point tends to the lifted tip. `tip_pt`: the chart of the disk takes
the driver of the half path to the lifted tip. `Qv`, `rad_val`: the values of the mean given the past in the disc behind the turned past.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Mea
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverLog radialCoverTip)
open IGBlueprint.Lib.N57_2Fin (wp lc)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N66_2Fin (rho rho_strict driven_drv_of tip_eq_of)
open IGBlueprint.Lib.N66_3Fin (lr drv_det Ed ed_harm cis_norm)
open IGBlueprint.Lib.N29_4Fin (Drv Kf Gf)
open IGBlueprint.Lib.N29_8Fin (Fi)
open IGBlueprint.Lib.N33_1Fin (dh trn)
open IGBlueprint.Lib.N51_1Fin.Krn (ldW)
open IGBlueprint.Lib.N36_2Fin.Rad (rot rt rot_apply bij_turn against_rt)

/-- **The logarithm at the tip.** -/
theorem eta_tip {W : Angle} (hA : AllGen W) (s : ℝ≥0) {l : Filter ℂ} {η : ℂ → ℂ} {ω : ℝ} (h0 : ∀ᶠ y in l, 0 ≤ (η y).im)
    (h1 : Tendsto (fun y => Complex.exp (Complex.I * η y)) l (𝓝 (cis ω))) (h2 : Tendsto (fun y => radialCoverInv W s (η y)) l (𝓝 (radialCoverInv W s ω))) :
    Tendsto η l (𝓝 (ω : ℂ)) := by
  obtain ⟨a1, -, -, -, -, -, a7⟩ := radialCoverInv_spec hA.cont (hA.gen0 s)
  have hne : cis ω ≠ 0 := by rw [← norm_ne_zero_iff, cis_norm]; exact one_ne_zero
  set ζ : ℂ → ℂ := fun y => ω - Complex.I * Complex.log (Complex.exp (Complex.I * η y) / cis ω) with hζ
  have b1 : Tendsto ζ l (𝓝 (ω : ℂ)) := by
    have c1 := h1.div_const (cis ω)
    rw [div_self hne] at c1
    have c2 := ((continuousAt_clog (show (1 : ℂ) ∈ Complex.slitPlane by simp)).tendsto.comp c1).const_mul Complex.I
    have c3 := c2.const_sub (ω : ℂ)
    simpa using c3
  have b2 : ∀ y, ∃ n : ℤ, η y = ζ y + 2 * π * n := fun y => by
    have e : Complex.exp (Complex.I * ζ y) = Complex.exp (Complex.I * η y) := by
      have e1 : Complex.I * ζ y = ω * Complex.I + Complex.log (Complex.exp (Complex.I * η y) / cis ω) := by
        rw [hζ]; linear_combination (-Complex.log (Complex.exp (Complex.I * η y) / cis ω)) * Complex.I_mul_I
      rw [e1, Complex.exp_add, Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) hne)]
      exact mul_div_cancel₀ _ hne
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e.symm
    exact ⟨n, mul_left_cancel₀ Complex.I_ne_zero (by rw [hn]; ring)⟩
  choose n hn using b2
  have b3 : ∀ᶠ y in l, 0 ≤ (ζ y).im := h0.mono fun y hy => by
    have := congrArg Complex.im (hn y)
    simp at this; rwa [← this]
  have b4 : Tendsto (fun y => radialCoverInv W s (ζ y)) l (𝓝 (radialCoverInv W s ω)) :=
    (a1 (ω : ℂ) (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨b1, b3⟩)
  have b5 := h2.sub b4
  rw [sub_self] at b5
  have b6 : ∀ᶠ y in l, n y = 0 := by
    have c1 := (Metric.tendsto_nhds.1 b5) 1 one_pos
    filter_upwards [c1] with y hy
    rw [hn y, a7, add_sub_cancel_left, dist_zero_right] at hy
    by_contra h
    have c2 : (1 : ℝ) ≤ |(n y : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have c3 : ‖(2 * π * n y : ℂ)‖ = 2 * π * |(n y : ℝ)| := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [c3] at hy
    nlinarith [Real.pi_gt_three]
  refine b1.congr' ?_
  filter_upwards [b6] with y hy
  rw [hn y, hy]; simp

/-- **The chart takes the driver to the lifted tip.** -/
theorem tip_pt {r : Radial} {j : Trg} (h : Trw r j) (hF : StripChart j.F j.C.U j.C.enter j.C.leave) {W : ℝ≥0 → ℝ} (hW : Grd r j W) (t : ℝ≥0) :
    j.F (pt (Fi (hatX j) t (W t))) = wp (lc r (globalTime j t)) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, V, -, hV, -⟩ := h.grow
  have hd : ∀ T, ∃ u, Drv (hatX j) u (fun t => V (rho j.raw t)) T := fun T => by
    have hd := driven_drv_of g4 g5 hV (rho j.raw T)
    refine ⟨_, h.hval, hd.c, hd.z, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    all_goals
      have ht' : rho j.raw t ≤ rho j.raw T := (rho_strict g5 g7).monotone ht
      obtain ⟨a1, a2, -, -, a5, -⟩ := N44_2Fin.data_congr (h.track t)
      have eK : Kf (hatX j) t = Kf j.raw (rho j.raw t) := congrArg InteractingSLE.fillH (h.track t)
    · rw [a2]; exact hd.eq _ ht'
    · rw [eK, a2]; exact hd.hullE _ ht'
    · have eG : Gf (hatX j) t = Gf j.raw (rho j.raw t) := by unfold Gf; rw [eK]
      rw [eK, a2, eG]; exact hd.mapE _ ht'
    · rw [a5, a5]; exact hd.mem _ ht'
  have e1 : W t = V (rho j.raw t) := drv_det h.hstrict h.hstrict hW.drv hd hW.loc.driver (N66_2Fin.loc_cont g4 g5 g7 hV)
    (hW.loc.start.1.trans (N66_2Fin.loc_zero g4 g5 hV).symm) fun _ _ => rfl
  have e : Fi (hatX j) t = Fi j.raw (rho j.raw t) := by
    have a1 := (N44_2Fin.data_congr (h.track t)).1
    unfold Fi HalfPath.f HalfPath.data HalfPath.hydro; rw [a1]
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap h.whole h.gen
  rw [e, e1, tip_eq_of g4 g5 hV, h.raw_eq hF, ← h.kap k, h.lift, k.run]; rfl

/-! ### The mean given the past -/

variable {p : ConeProfile} {r : Radial} {s : ℝ≥0}

/-- The derivative logarithm of the turned path. -/
theorem ldW_turn {W : Angle} (hA : AllGen W) (c : ℝ) {P : ℂ} (hP : P ∈ D) : ldW (fun s => c + W s) s P = ldW W s (cis (-c) * P) := by
  have hc := RadSew.contW hA.cont s
  have hc' := RadSew.contW (N68_3Fin.allGen_turn hA c).cont s
  obtain ⟨a1, a2, a3⟩ := N21_1Pair.radialInv_logDeriv_spec (W := W) (T := s) hc
  obtain ⟨b1, b2, b3⟩ := N21_1Pair.radialInv_logDeriv_spec (W := fun s => c + W s) (T := s) hc'
  have hm : MapsTo (fun P => cis (-c) * P) D D := fun P hP => N20_1.mem_D_rotate _ hP
  refine eq_of_exp_eq_on_D b1.continuousOn (a1.continuousOn.comp (f := fun P => cis (-c) * P) (by fun_prop) hm) (fun P hP => ?_) ?_ P hP
  · refine (b3 P hP).trans (Eq.trans ?_ (a3 _ (hm hP)).symm)
    have h1 : radialInv (fun s => c + W s) s =ᶠ[𝓝 P] fun P => cis c * radialInv W s (cis (-c) * P) := by
      filter_upwards [RadGen.isOpen_D.mem_nhds hP] with v hv
      exact N68_3Fin.inv_turn hA.cont (hA.gen0 s) c (subset_closure hv)
    have h2 : HasDerivAt (radialInv W s) (deriv (radialInv W s) (cis (-c) * P)) (cis (-c) * P) :=
      ((radialInv_differentiableOn hc).differentiableAt (RadGen.isOpen_D.mem_nhds (hm hP))).hasDerivAt
    have h3 : HasDerivAt (fun P => cis (-c) * P) (cis (-c)) P := by simpa using (hasDerivAt_id P).const_mul (cis (-c))
    have h5 : deriv (fun P => cis c * radialInv W s (cis (-c) * P)) P = cis c * (deriv (radialInv W s) (cis (-c) * P) * cis (-c)) :=
      HasDerivAt.deriv (HasDerivAt.const_mul (cis c) (h2.comp P h3))
    rw [h1.deriv_eq, h5]
    show _ = deriv (radialInv W s) (cis (-c) * P)
    have h4 := N36_2Fin.Rad.cis_mul_neg c
    linear_combination (deriv (radialInv W s) (cis (-c) * P)) * h4
  · refine b2.trans ?_
    show _ = ldW W s (cis (-c) * 0)
    rw [mul_zero]; exact a2.symm

theorem cis_neg_pi : cis (-π) = -1 := by unfold cis; push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
theorem cis_pi : cis π = -1 := by unfold cis; exact Complex.exp_pi_mul_I

theorem inv_tr (hA : AllGen r.W) {P : ℂ} (hP : P ∈ closure D) : radialInv (tr r).W s P = -radialInv r.W s (-P) := by
  have := N68_3Fin.inv_turn hA.cont (hA.gen0 s) π hP
  rw [cis_pi, cis_neg_pi, neg_one_mul, neg_one_mul] at this
  exact this

/-- The values of the mean given the past, in the disc behind the turned past. -/
def Qv (p : ConeProfile) (r : Radial) (s : ℝ≥0) (P : ℂ) : ℝ :=
  r.survivorMean (markedWord p) p.K (-p.b) p.C s (radialInv r.W s (-P)) + chi p.K * trn (-radialInv r.W s (-P))

/-- A field with a harmonic part, turned by `π`. -/
theorem rot_rep {x : DiskField} {A : Set ℂ} {g : ℂ → ℝ} (hg : Harmonic A g) (hx : Represents x A g) :
    Harmonic ((fun z => -z) ⁻¹' A) (fun z => g (-z)) ∧ Represents (rot π 0 x) ((fun z => -z) ⁻¹' A) fun z => g (-z) := by
  refine ⟨fun z hz => N4_1.harmonicAt_comp (f := fun z => -z) (hg _ hz) (by fun_prop), fun φ hφ => ?_⟩
  have hs : tsupport (rt π φ : ℂ → ℝ) ⊆ A := by
    refine (InteractingSLE.WangWu.tsupport_confPushTest_subset (bij_turn π) φ).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    show cis π * z ∈ A
    rw [cis_pi, neg_one_mul]; exact hφ hz
  rw [rot_apply, zero_mul, add_zero, hx _ hs]
  have h := against_rt π g φ
  unfold against at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show g (cis π * z) * φ z = g (-z) * φ z
  rw [cis_pi, neg_one_mul]

theorem neg_D {z : ℂ} : -z ∈ D ↔ z ∈ D := by simp [D]

/-- **The mean given the past**, in the disc behind the turned past. -/
theorem rad_val (hA : AllGen r.W) (hl : r.life = ⊤) {N : ℝ≥0 → DiskField} (hM : r.sealedMeans (markedWord p) p.K (-p.b) p.C N) {P : ℂ} (hP : P ∈ D) :
    hvalue (Eh p.K (N s)) (dh Complex.I (radialInv (tr r).W s P)) = Qv p r s P := by
  have hs : (s : ℝ≥0∞) < r.life := hl ▸ ENNReal.coe_lt_top
  have hc := RadSew.contW hA.cont s
  have ho : IsOpen (r.dom s) := RadGen.isOpen_radialDomain hc
  have hq : radialInv r.W s (-P) ∈ r.dom s := (RadGen.bijOn_radialInv hc).mapsTo (neg_D.2 hP)
  obtain ⟨h1, h2⟩ := rot_rep (N21_1Pair.survivorMean_harmonic r hA.cont (markedWord p) p.K (-p.b) p.C s) (hM s hs).1
  have ho' : IsOpen ((fun z : ℂ => -z) ⁻¹' r.dom s) := ho.preimage continuous_neg
  have hD : ((fun z : ℂ => -z) ⁻¹' r.dom s) ⊆ D := fun z hz => neg_D.1 (RadSew.radialDomain_subset_D hz)
  rw [inv_tr hA (subset_closure hP)]
  have h3 := (ed_harm (K := p.K) I_H ho' hD ⟨_, h1, h2⟩).2 _ h1 h2 (-radialInv r.W s (-P)) (by rw [mem_preimage, neg_neg]; exact hq)
  refine h3.trans ?_
  unfold Qv
  rw [neg_neg]

/-- The harmonic mean given the past. -/
theorem rad_harm (hl : r.life = ⊤) {N : ℝ≥0 → DiskField} (hM : r.sealedMeans (markedWord p) p.K (-p.b) p.C N) (ho : IsOpen (r.residual s)) :
    HarmonicDist (Eh p.K (N s)) (dh Complex.I '' ((fun z => -z) ⁻¹' r.residual s)) := by
  obtain ⟨g, g1, g2⟩ := (hM s (hl ▸ ENNReal.coe_lt_top)).2.1
  obtain ⟨h1, h2⟩ := rot_rep g1 g2
  exact (ed_harm (K := p.K) I_H (ho.preimage continuous_neg) (fun z hz => neg_D.1 hz.1) ⟨_, h1, h2⟩).1

/-- The values depend on the past only. -/
theorem qv_congr {r' : Radial} (h : ∀ t ≤ s, r.W t = r'.W t) (ha : r.atCut (markedWord p) s = r'.atCut (markedWord p) s) : Qv p r s = Qv p r' s := by
  have e1 := N23_1.radialInv_eq_of_prefix fun t ht => h t ht
  have e2 : r.g s = r'.g s := N23_1.radialMap_eq_of_prefix fun t ht => h t ht
  have e3 : r.dom s = r'.dom s := N23_1.radialDomain_eq_of_prefix fun t ht => h t ht
  funext P
  unfold Qv Radial.survivorMean
  rw [e1, e2, e3, ha]

end IGBlueprint.Lib.N72_6Fin.Mea
