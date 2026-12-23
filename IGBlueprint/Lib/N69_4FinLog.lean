import IGBlueprint.Lib.N69_1FinMap
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N43_1FinTrk
import IGBlueprint.Lib.N65_4FinSts
import IGBlueprint.Lib.N47_4FinTog
import IGBlueprint.Lib.N66_1FinGeo

/-!
# Node 69.4: a bank in the logarithmic plane, up to the exit from a window

`raw_clock`: the clock of a curve which is given by a raw curve. `Lgc`: the curve `X` from the target is, up to a time, the image of a line of the logarithmic
plane. `lgc_of`: this holds if the image of `X` in the outward half-plane starts as the path `β = z + exp L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (ctr lg over_lg mm_lg ctr_mem)
open IGBlueprint.Lib.N43_1Fin (Trk ex ex_coe)
open IGBlueprint.Lib.N43_1Fin.Trk (ti ti_mem ti_pos at_ti at_zero exists_ti ti_lt_iff)

local notation "I" => unitInterval

theorem cov_ctr {u : ℂ} (hu : u ∈ H) : coverOut u (pt 0) = pt (ctr u) := by
  show toOut u (coverDisk u (pt 0)) = _
  rw [N57_2Fin.cov_zero]; exact N47_4Fin.out_zero hu

/-- A point of the closed half-plane over the open half-plane is in the open half-plane. -/
theorem in_half {u : ℂ} (hu : u ∈ H) {x : Sph} (hx : x ∈ closure half) (h0 : x ≠ pt 0) (h : coverOut u x ∈ half) : x ∈ half := by
  have h1 : exchange x ∈ closure half := N17_2Raw.mapsTo_exchange hx
  have e : x = N57_2Fin.wp (N59_2Fin.wc x) := (N57_2Fin.wp_wc h0).symm
  set v := N59_2Fin.wc x with hv
  have e' : exchange x = pt v := by rw [e]; exact N3_2.exchange_exchange _
  rw [e'] at h1
  have h2 : 0 ≤ v.im := by
    have h3 : v ∈ closure H := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image H ▸ h1
    exact closure_minimal (fun z hz => le_of_lt (show (0:ℝ) < z.im from hz)) (isClosed_le continuous_const Complex.continuous_im) h3
  rcases h2.eq_or_lt with h3 | h3
  · have h4 := N57_2Fin.out_front hu (w := v.re)
    rw [show ((v.re : ℝ) : ℂ) = v from Complex.ext rfl (by simpa using h3), ← e, N1_1.isOpen_half.frontier_eq] at h4
    exact absurd h h4.2
  · have h4 : exchange x ∈ half := by rw [e']; exact ⟨v, h3, rfl⟩
    have := N17_2Raw.mapsTo_exchange_half h4
    rwa [N3_2.exchange_exchange] at this

/-- The clock of a raw curve which is not constant. -/
theorem raw_clock (g : RawCurve) (h : ex g 0 ≠ ex g 1) : ∃ ψ : ℝ → ℝ, MonotoneOn ψ I ∧ MapsTo ψ I I ∧ SurjOn ψ I I ∧ ψ 1 = 1 ∧
    ∀ w ∈ I, (Curve.ofRaw g).run (ψ w) = ex g w := by
  have hL : 0 < Curve.clock g 1 := by
    by_contra h0
    have h1 := N43_1Fin.const_of_clock h0 1
    refine h ?_
    rw [show (0:ℝ) = ((0 : I) : ℝ) from rfl, show (1:ℝ) = ((1 : I) : ℝ) from rfl, ex_coe, ex_coe]
    exact h1.symm
  have hp : ∀ {w : ℝ} (hw : w ∈ I), projIcc 0 1 zero_le_one w = ⟨w, hw⟩ := fun hw => projIcc_of_mem zero_le_one hw
  refine ⟨fun w => (N4_3Rep.Phi g (projIcc 0 1 zero_le_one w) : ℝ), fun a _ b _ hab => N4_3Rep.Phi_mono g (monotone_projIcc _ hab),
    fun w _ => (N4_3Rep.Phi g _).2, fun t ht => ?_, ?_, fun w hw => ?_⟩
  · obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj g hL ⟨t, ht⟩
    refine ⟨u, u.2, ?_⟩
    show (N4_3Rep.Phi g (projIcc 0 1 zero_le_one (u:ℝ)) : ℝ) = t
    rw [hp u.2]; exact congrArg Subtype.val hu
  · show (N4_3Rep.Phi g (projIcc 0 1 zero_le_one (1:ℝ)) : ℝ) = 1
    rw [hp ⟨zero_le_one, le_rfl⟩]; exact congrArg Subtype.val (N4_3Rep.Phi_one g hL)
  · show (Curve.ofRaw g).run (N4_3Rep.Phi g (projIcc 0 1 zero_le_one w) : ℝ) = _
    rw [hp hw]
    have h1 := N1_1.rep_ofRaw_Phi hL ⟨w, hw⟩
    rw [show ex g w = g ⟨w, hw⟩ from ex_coe g ⟨w, hw⟩, ← h1]
    exact N1_2.run_eq_rep _ (N4_3Rep.Phi g ⟨w, hw⟩)

/-- **The curve `X` in the logarithmic plane**, up to the time `T`: it runs along the line `L`, moved by `m` turns, up to the parameter `E`. -/
structure Lgc (u : ℂ) (X : Curve) (L : ℝ → ℂ) (E : ℝ) (m : ℤ) (T : ℝ) (κ : ℝ → ℝ) : Prop where
  T0 : 0 < T
  T1 : T ≤ 1
  lt : ∀ t ∈ Ioo 0 T, κ t < E
  half : ∀ t ∈ Ioo 0 T, value (X.run t) ∈ H ∧ X.run t = pt (value (X.run t))
  eq : ∀ t ∈ Ioo 0 T, lg u (value (X.run t)) = deck m (L (κ t))
  mono : StrictMonoOn κ (Ioo 0 T)
  surj : ∀ r < E, ∃ t ∈ Ioo 0 T, κ t = r

theorem exp_eq_deck {a b : ℂ} (h : Complex.exp a = Complex.exp b) : ∃ n : ℤ, a = deck n b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, by rw [hn]; unfold deck fullTurn; push_cast; ring⟩

/-- The exponential of an injective path is constant on no interval. -/
theorem exp_free {L : ℝ → ℂ} (hL : Continuous L) (hi : Function.Injective L) {r r' : ℝ} (h : r < r') : ∃ v ∈ Ioc r r', Complex.exp (L v) ≠ Complex.exp (L r) := by
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (hL.continuousAt (x := r)) 1 one_pos
  refine ⟨min r' (r + δ/2), ⟨lt_min h (by linarith), min_le_left _ _⟩, fun e => ?_⟩
  set v := min r' (r + δ/2)
  have hv : r < v := lt_min h (by linarith)
  have h2 := h1 (x := v) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right r' (r + δ/2)])
  obtain ⟨n, hn⟩ := exp_eq_deck e
  rw [hn, dist_eq_norm] at h2
  have h3 := (Complex.abs_im_le_norm _).trans_lt h2
  have h4 : (deck n (L r) - L r).im = 2 * π * n := by simp [deck, fullTurn]
  rw [h4, abs_lt] at h3
  have h5 : n = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h6 | h6
    · have : (n:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 h6 |>.trans (by norm_num)
      nlinarith [Real.pi_gt_three]
    · have : (1:ℝ) ≤ n := by exact_mod_cast h6
      nlinarith [Real.pi_gt_three]
  rw [h5] at hn
  exact hv.ne' (hi (by simpa [deck] using hn))

/-- **The start of a curve in the logarithmic plane.** -/
theorem lgc_of {u : ℂ} (hu : u ∈ H) {X : Curve} (hX : X.Simple) (h0 : X.run 0 = pt 0) (hcl : X.trace ⊆ closure half) (hc : ContinuousOn (coverOut u) X.trace)
    {β : ℝ → ℂ} {L : ℝ → ℂ} {E : ℝ} (x : Trk β (ctr u) E) (hβ : ∀ r, β r = ctr u + Complex.exp (L r)) (hL : Continuous L) (hi : Function.Injective L)
    (hH : ∀ r < E, β r ∈ H) (hP : x.crv.Prefix (X.map (coverOut u))) :
    ∃ m T κ, Lgc u X L E m T κ ∧ coverOut u (X.run T) = pt (β E) := by
  have hz : ∀ r, β r ≠ ctr u := fun r e => Complex.exp_ne_zero (L r) (by rw [hβ] at e; simp at e)
  have hz0 : coverOut u (pt 0) = pt (ctr u) := cov_ctr hu
  have hF : ContinuousOn (coverOut u ∘ X.run) I := hc.comp (N60_4Fin.run_cont X).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hr : ∀ t ∈ I, (X.map (coverOut u)).run (φ t) = coverOut u (X.run t) := hφ.run
  obtain ⟨a, ha, hP⟩ := hP
  have hQ : ∀ w ∈ I, x.crv.run w = (X.map (coverOut u)).run (a * w) := fun w hw => by rw [← hP, N48_3Fin.part_run _ ha hw]
  have x0 : ex x.raw 0 = pt (ctr u) := x.at_zero
  have x1 : ex x.raw 1 = pt (β E) := by
    have := x.at_ti (t := E) le_rfl
    rwa [show ti E E = 1 by simp [ti]] at this
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := raw_clock x.raw (by rw [x0, x1]; exact fun h => hz E (OnePoint.coe_injective h).symm)
  have p5 : ∀ w ∈ I, x.crv.run (ψ w) = ex x.raw w := p5
  have p6 : ∀ {r r' : ℝ}, r ≤ E → r' ≤ E → ψ (ti E r) ≤ ψ (ti E r') → r ≤ r' := fun {r r'} hrE hrE' h => by
    by_contra hc
    obtain ⟨v, hv, hne⟩ := exp_free hL hi (not_le.1 hc)
    have hvE : v ≤ E := hv.2.trans hrE
    have q1 := p1 (ti_mem hrE') (ti_mem hvE) (ti_lt_iff.2 hv.1).le
    have q2 := p1 (ti_mem hvE) (ti_mem hrE) (N43_1Fin.Trk.ti_le hv.2)
    have q3 : ψ (ti E v) = ψ (ti E r') := le_antisymm (q2.trans h) q1
    have q4 : pt (β v) = pt (β r') := by rw [← x.at_ti hvE, ← x.at_ti hrE', ← p5 _ (ti_mem hvE), ← p5 _ (ti_mem hrE'), q3]
    have q5 := OnePoint.coe_injective q4
    rw [hβ, hβ] at q5
    exact hne (add_left_cancel q5)
  have m0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hQa : (X.map (coverOut u)).run a = pt (β E) := by rw [← x1, ← p5 1 m1, p4, hQ 1 m1, mul_one]
  have hQ0 : (X.map (coverOut u)).run 0 = pt (ctr u) := by rw [← hφ.zero, hr 0 m0, h0, hz0]
  have ha0 : 0 < a := ha.1.lt_of_ne fun e => hz E (OnePoint.coe_injective (show pt (β E) = pt (ctr u) by rw [← hQa, ← e, hQ0]))
  -- the time of the end
  obtain ⟨t₀, ht₀, e₀⟩ : a ∈ φ '' I := intermediate_value_Icc zero_le_one hφ.cont (by rw [hφ.zero, hφ.one]; exact ha)
  set S : Set ℝ := I ∩ φ ⁻¹' {a} with hS
  have hSc : IsClosed S := hφ.cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hT := hSc.csInf_mem ⟨t₀, ht₀, e₀⟩ hSb
  set T := sInf S with hTd
  have hT2 : φ T = a := hT.2
  have hT0 : 0 < T := hT.1.1.lt_of_ne fun e => ha0.ne (by rw [← hT2, ← e, hφ.zero])
  have hlt : ∀ t ∈ Ioo 0 T, φ t < a := fun t ht => by
    have htI : t ∈ I := ⟨ht.1.le, ht.2.le.trans hT.1.2⟩
    refine lt_of_le_of_ne (by rw [← hT2]; exact hφ.mono htI hT.1 ht.2.le) fun e => ?_
    exact absurd (csInf_le hSb ⟨htI, e⟩) (not_le.2 ht.2)
  -- the parameter
  have hk : ∀ t ∈ Ioo 0 T, ∃ r < E, coverOut u (X.run t) = pt (β r) ∧ φ t = a * ψ (ti E r) := fun t ht => by
    have htI : t ∈ I := ⟨ht.1.le, ht.2.le.trans hT.1.2⟩
    have h1 : φ t / a ∈ I := ⟨div_nonneg (hφ.maps htI).1 ha0.le, (div_le_one ha0).2 (hlt t ht).le⟩
    obtain ⟨w, hw, ew⟩ := p3 h1
    have h2 : coverOut u (X.run t) = ex x.raw w := by
      rw [← p5 w hw, hQ _ (p2 hw), ew, mul_div_cancel₀ _ ha0.ne', hr t htI]
    have hw0 : 0 < w := hw.1.lt_of_ne fun e => by
      rw [← e, x0, ← hz0] at h2
      have h3 : X.run t ≠ pt 0 := fun h => ht.1.ne' (hX htI m0 (h.trans h0.symm))
      refine N57_2Fin.cov_ne u h3 ?_
      have h4 : toOut u (coverDisk u (X.run t)) = toOut u (coverDisk u (pt 0)) := h2
      rw [N66_1Fin.out_inj hu h4, N57_2Fin.cov_zero]
    have hw1 : w ≠ 1 := fun e => (hlt t ht).ne (by
      rw [e, p4] at ew
      exact ((div_eq_one_iff_eq ha0.ne').1 ew.symm))
    obtain ⟨r, hrE, rfl⟩ := exists_ti (T := E) hw hw0
    refine ⟨r, hrE.lt_of_ne fun e => hw1 (by rw [e]; simp [ti]), by rw [h2, x.at_ti hrE], ?_⟩
    rw [ew, mul_div_cancel₀ _ ha0.ne']
  choose! κ k1 k2 k3 using hk
  -- points of the half-plane
  have hhalf : ∀ t ∈ Ioo 0 T, X.run t ∈ half := fun t ht => by
    have htI : t ∈ I := ⟨ht.1.le, ht.2.le.trans hT.1.2⟩
    exact in_half hu (hcl ⟨t, htI, rfl⟩) (fun h => ht.1.ne' (hX htI m0 (h.trans h0.symm))) (by rw [k2 t ht]; exact ⟨_, hH _ (k1 t ht), rfl⟩)
  have hval : ∀ t ∈ Ioo 0 T, value (X.run t) ∈ H ∧ X.run t = pt (value (X.run t)) := fun t ht => by
    obtain ⟨v, hv, e⟩ := hhalf t ht
    rw [← e]; exact ⟨hv, rfl⟩
  have hexp : ∀ t ∈ Ioo 0 T, Complex.exp (lg u (value (X.run t))) = Complex.exp (L (κ t)) := fun t ht => by
    obtain ⟨h1, h2⟩ := hval t ht
    have h3 := over_lg hu h1
    rw [← h2, k2 t ht, hβ] at h3
    exact (add_left_cancel (OnePoint.coe_injective h3)).symm
  -- the parameter is increasing
  have hle : ∀ t ∈ Ioo 0 T, ∀ t' ∈ Ioo 0 T, t < t' → κ t ≤ κ t' := fun t ht t' ht' htt => by
    have hI : ∀ {t}, t ∈ Ioo 0 T → t ∈ I := fun ht => ⟨ht.1.le, ht.2.le.trans hT.1.2⟩
    have h1 := hφ.mono (hI ht) (hI ht') htt.le
    rw [k3 t ht, k3 t' ht'] at h1
    exact p6 (k1 t ht).le (k1 t' ht').le (le_of_mul_le_mul_left h1 ha0)
  have hle' : MonotoneOn κ (Ioo 0 T) := fun t ht t' ht' h => h.eq_or_lt.elim (fun e => e ▸ le_rfl) (hle t ht t' ht')
  have hsurj : ∀ r < E, ∃ t ∈ Ioo 0 T, κ t = r := fun r hr' => by
    have h1 : ti E r ∈ I := ti_mem hr'.le
    have h2 : a * ψ (ti E r) ∈ Icc (φ 0) (φ T) := by
      rw [hφ.zero, hT2]; exact ⟨mul_nonneg ha0.le (p2 h1).1, mul_le_of_le_one_right ha0.le (p2 h1).2⟩
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hT0.le (hφ.cont.mono (Icc_subset_Icc_right hT.1.2)) h2
    have htI : t ∈ I := ⟨ht.1, ht.2.trans hT.1.2⟩
    have h3 : coverOut u (X.run t) = pt (β r) := by rw [← hr t htI, e, ← hQ _ (p2 h1), p5 _ h1, x.at_ti hr'.le]
    have h4 : t ∈ Ioo 0 T := by
      refine ⟨ht.1.lt_of_ne fun h => hz r (OnePoint.coe_injective (show pt (β r) = pt (ctr u) by rw [← h3, ← h, h0, hz0])), ht.2.lt_of_ne fun h => ?_⟩
      rw [h, hT2] at e
      have h5 : ψ (ti E r) = 1 := (mul_eq_left₀ ha0.ne').1 e.symm
      have h6 := p6 le_rfl hr'.le (show ψ (ti E E) ≤ ψ (ti E r) by rw [show ti E E = 1 by simp [ti], p4, h5])
      exact absurd h6 (not_le.2 hr')
    have h7 : ψ (ti E (κ t)) = ψ (ti E r) := mul_left_cancel₀ ha0.ne' (by rw [← k3 t h4, e])
    exact ⟨t, h4, le_antisymm (p6 (k1 t h4).le hr'.le h7.le) (p6 hr'.le (k1 t h4).le h7.ge)⟩
  have hκ : ContinuousOn κ (Ioo 0 T) := fun t ht => by
    refine (continuousAt_of_monotoneOn_of_image_mem_nhds hle' (Ioo_mem_nhds ht.1 ht.2) ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds (k1 t ht)] with r hr' using hsurj r hr'
  -- the number of turns is constant
  have hcl' : ContinuousOn (fun t => lg u (value (X.run t))) (Ioo 0 T) := fun t ht => by
    obtain ⟨h1, h2⟩ := hval t ht
    have h3 : ContinuousAt value (X.run t) := N4_5.continuousAt_value (by rw [h2]; exact OnePoint.coe_ne_infty _)
    have h4 : ContinuousAt (lg u) (value (X.run t)) := (N69_1Fin.lg_diff hu).continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds h1)
    exact ((h4.comp h3).comp (N60_4Fin.run_cont X).continuousAt).continuousWithinAt
  have hdc : ContinuousOn (fun t => ((lg u (value (X.run t)) - L (κ t)).im / (2*π))) (Ioo 0 T) :=
    ((Complex.continuous_im.comp_continuousOn (hcl'.sub (hL.comp_continuousOn hκ))).div_const _)
  choose! n hn using fun t ht => exp_eq_deck (hexp t ht)
  have hdn : ∀ t ∈ Ioo 0 T, (lg u (value (X.run t)) - L (κ t)).im / (2*π) = n t := fun t ht => by
    rw [hn t ht]; unfold deck fullTurn
    have := Real.pi_pos.ne'
    simp
  have hconst : ∀ t ∈ Ioo 0 T, ∀ t' ∈ Ioo 0 T, n t = n t' := by
    have h1 : ContinuousOn (fun t => ((n t : ℤ) : ℝ)) (Ioo 0 T) := hdc.congr fun t ht => (hdn t ht).symm
    have h2 : ContinuousOn n (Ioo 0 T) := Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 h1
    exact fun t ht t' ht' => isPreconnected_Ioo.constant_of_mapsTo (T := univ) ⟨inferInstance⟩ h2 (mapsTo_univ _ _) ht ht'
  have hm : ∀ t ∈ Ioo 0 T, lg u (value (X.run t)) = deck (n (T/2)) (L (κ t)) := fun t ht => by
    rw [hn t ht, hconst t ht (T/2) ⟨by linarith, by linarith⟩]
  refine ⟨n (T/2), T, κ, ⟨hT0, hT.1.2, k1, hval, hm, fun t ht t' ht' htt => (hle t ht t' ht' htt).lt_of_ne fun e => ?_, hsurj⟩, ?_⟩
  · have h1 : lg u (value (X.run t)) = lg u (value (X.run t')) := by rw [hm t ht, hm t' ht', e]
    have h2 := N69_1Fin.lg_inj hu (hval t ht).1 (hval t' ht').1 h1
    have h3 : X.run t = X.run t' := by rw [(hval t ht).2, (hval t' ht').2, h2]
    exact htt.ne (hX ⟨ht.1.le, ht.2.le.trans hT.1.2⟩ ⟨ht'.1.le, ht'.2.le.trans hT.1.2⟩ h3)
  · rw [← hr T hT.1, hT2, hQa]

end IGBlueprint.Lib.N69_4Fin
