import IGBlueprint.Lib.N27_3CalibratedPin
import IGBlueprint.Lib.N27_3ArmRays
import IGBlueprint.Lib.N27_3ForceInterior
import IGBlueprint.Lib.N27_3TrackTurns
import IGBlueprint.Lib.N27_3PanelGates

/-! Node 27.3, piece B (`calibrated`): the argument of a slit chart depends only on the datum,
and every ray of the family has calibrated flank data at the cut time. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N25_6 (exteriorPhase)
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
open IGBlueprint.Lib.N27_1.Q025.Items.Versions
open IGBlueprint.Lib.N27_5 (GoodRay ae_rayGood maximal_good_sources)

variable {k : ℝ}

/-! ### A point of the future of a ray off the past trace is outside the past hull -/

theorem fut_exterior {b : PlaneRay} {s t T : ℝ} (hg : b.geometricTo T) (hU : Continuous b.U)
    (hη : Continuous b.η) (hst : s < t) (htT : t ≤ T) (hnt : b.η t ∉ b.trace s) :
    b.η t ∈ b.exterior s := by
  have hsT : s ≤ T := hst.le.trans htT
  have hcl : IsCompact (b.trace s) := isCompact_insert_image_Iic hη hg.1 _
  have hopen : IsOpen (pt '' b.trace s)ᶜ :=
    (hcl.image (show Continuous pt from OnePoint.continuous_coe)).isClosed.isOpen_compl
  have hpt : pt (b.η t) ∈ (pt '' b.trace s)ᶜ := by
    rintro ⟨w, hw, hwt⟩
    exact hnt (OnePoint.coe_injective hwt ▸ hw)
  obtain ⟨-, hat, -, hstep⟩ := hg.2.2.2 s hsT
  have hτt : s + (((t - s).toNNReal : ℝ≥0) : ℝ) = t := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst.le)]
    ring
  have hstep' := hstep (t - s).toNNReal (by rw [hτt]; exact htT)
  have hWc : Continuous (b.inward s).W := by
    unfold PlaneRay.inward
    exact continuous_const.sub
      ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have htip := IGBlueprint.Lib.RadSew.tip_mem_closure hWc hstep'.1
  have hq := hstep'.2.1
  rw [hτt] at hq
  have hcon := hat.1.1.2
  have hmap := hat.1.1.1.2.2.1.mapsTo
  have h1 := image_closure_subset_closure_image (show Continuous pt from
    OnePoint.continuous_coe) (mem_image_of_mem pt htip)
  have h2 : pt (b.η t) ∈ closure (unboundedComp (b.trace s)) := by
    rw [← hq]
    exact closure_mono hmap.image_subset (hcon.image_closure (mem_image_of_mem _ h1))
  exact mem_of_mem_closure_comp hopen h2 hpt

/-! ### The secant quotient of a slit chart -/

/-- The secant quotient of `F`, completed by the derivative on the diagonal. -/
def calSec (F : ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  if x.1 = x.2 then deriv F x.2 else (F x.2 - F x.1) / (x.2 - x.1)

lemma calSec_ne_diag {F : ℂ → ℂ} {ζ z : ℂ} (h : ζ ≠ z) :
    calSec F (ζ, z) = (F z - F ζ) / (z - ζ) := if_neg h

lemma calSec_diag (F : ℂ → ℂ) (z : ℂ) : calSec F (z, z) = deriv F z := if_pos rfl

variable {c : SlitCode} {A : Launch} {a : Passage} {u τ δ : ℝ}

lemma calSec_ne_zero (hA : SlitChartOf c A a u τ) (N : NearTip c A a u τ δ) :
    ∀ x ∈ calK δ ×ˢ calH δ, calSec (localCoord A.embed) x ≠ 0 := by
  rintro ⟨ζ, z⟩ ⟨hζ, hz⟩
  by_cases h : ζ = z
  · subst h
    rw [calSec_diag]
    exact chart_deriv_ne hA ζ hz.1
  · rw [calSec_ne_diag h]
    exact div_ne_zero (sub_ne_zero.2 (N.ne ζ hζ z hz h)) (sub_ne_zero.2 (Ne.symm h))

lemma calSec_continuousOn (hA : SlitChartOf c A a u τ) (N : NearTip c A a u τ δ) :
    ContinuousOn (calSec (localCoord A.embed)) (calK δ ×ˢ calH δ) := by
  set F := localCoord A.embed with hF
  have hq : ContinuousOn (fun x : ℂ × ℂ => (F x.2 - F x.1) / (x.2 - x.1))
      (calK δ ×ˢ calH δ ∩ {x | x.1 ≠ x.2}) := by
    refine ContinuousOn.div (ContinuousOn.sub ?_ ?_) ?_ ?_
    · exact (N.cont.mono (calH_subset_calK δ)).comp continuousOn_snd (fun x hx => hx.1.2)
    · exact N.cont.comp continuousOn_fst (fun x hx => hx.1.1)
    · exact (continuous_snd.sub continuous_fst).continuousOn
    · exact fun x hx => sub_ne_zero.2 (Ne.symm hx.2)
  rintro ⟨ζ, z⟩ hx
  by_cases h : ζ = z
  swap
  · have hop : IsOpen {x : ℂ × ℂ | x.1 ≠ x.2} := isOpen_ne_fun continuous_fst continuous_snd
    have h1 : ContinuousWithinAt (fun x : ℂ × ℂ => (F x.2 - F x.1) / (x.2 - x.1))
        (calK δ ×ˢ calH δ) (ζ, z) :=
      (continuousWithinAt_inter (hop.mem_nhds h)).1 (hq (ζ, z) ⟨hx, h⟩)
    refine h1.congr_of_eventuallyEq ?_ (calSec_ne_diag h)
    filter_upwards [nhdsWithin_le_nhds (hop.mem_nhds h)] with x hx'
    exact calSec_ne_diag hx'
  subst h
  have hz : ζ ∈ H := hx.2.1
  refine ContinuousAt.continuousWithinAt ?_
  have hsd := (chart_analytic hA hz).hasStrictDerivAt.hasStrictFDerivAt.isLittleO
  have hdc : ContinuousAt (deriv F) ζ := (chart_analytic hA hz).deriv.continuousAt
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  rw [calSec_diag]
  have hswap : Tendsto (fun x : ℂ × ℂ => (x.2, x.1)) (𝓝 (ζ, ζ)) (𝓝 (ζ, ζ)) :=
    continuous_swap.tendsto (ζ, ζ)
  have h1 := hswap.eventually (Asymptotics.isLittleO_iff.1 hsd (half_pos hε))
  have h2 : ∀ᶠ x : ℂ × ℂ in 𝓝 (ζ, ζ), dist (deriv F x.2) (deriv F ζ) < ε :=
    (hdc.tendsto.comp (continuous_snd.tendsto (ζ, ζ))).eventually (ball_mem_nhds _ hε)
  filter_upwards [h1, h2] with x hx1 hx2
  by_cases hxd : x.1 = x.2
  · rw [calSec, if_pos hxd]
    exact hx2
  · rw [calSec, if_neg hxd, dist_eq_norm]
    have hne : x.2 - x.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hxd)
    have e : (F x.2 - F x.1) / (x.2 - x.1) - deriv F ζ
        = (F x.2 - F x.1 - (x.2 - x.1) * deriv F ζ) / (x.2 - x.1) := by
      field_simp
    rw [e, norm_div]
    have h3 : ‖F x.2 - F x.1 - (x.2 - x.1) * deriv F ζ‖ ≤ ε / 2 * ‖x.2 - x.1‖ := by
      simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using hx1
    have h4 : 0 < ‖x.2 - x.1‖ := norm_pos_iff.2 hne
    rw [div_lt_iff₀ h4]
    exact lt_of_le_of_lt h3 (mul_lt_mul_of_pos_right (half_lt_self hε) h4)

lemma nhdsWithin_H_le_calK {t : ℝ} (ht : |t| < δ) : 𝓝[H] (t : ℂ) ≤ 𝓝[calK δ] (t : ℂ) := by
  refine nhdsWithin_le_of_mem ?_
  have hb : ball (0 : ℂ) δ ∈ 𝓝 (t : ℂ) := by
    refine isOpen_ball.mem_nhds ?_
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb] with w hw hwb
  exact calH_subset_calK δ ⟨hw, hwb⟩

lemma argOf_self_arg {q : ℂ} (hq : q ≠ 0) : ArgOf q.arg q :=
  ⟨hq, (Complex.norm_mul_exp_arg_mul_I q).symm⟩

lemma argOf_add_mul {x y : ℝ} {p q : ℂ} (hx : ArgOf x p) (hy : ArgOf y q) :
    ArgOf (x + y) (p * q) := by
  refine ⟨mul_ne_zero hx.1 hy.1, ?_⟩
  have h : cis (x + y) = cis x * cis y := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, norm_mul, Complex.ofReal_mul]
  conv_lhs => rw [hx.2, hy.2]
  ring

/-! ### The flank and the pinned lift of one ray -/

theorem flank_pinned (hk : flowing k) {r : ℚ} {σ : ℝ} (hA : SlitChartOf c A a u τ)
    (hC : Cut a c r u τ σ) {zc : ℂ} (hz : zc ∉ closure c.out.disk) {θ : ℝ}
    (hoff : a.offset = -θ * chi k) {b : PlaneRay} {T : ℝ} (hg : b.geometricTo T)
    (had : b.admissibleTo T) (hU : Continuous b.U) (hηc : Continuous b.η) (hσT : σ ≤ T)
    (hXr : b.X r ∈ Ioo 0 fullTurn) (hpos : ∀ t ≤ T, a.pos t = b.η t + zc)
    (harc : a.localArc τ) {v : ℝ → ℂ} {J : Set ℝ} {aL : ℝ → ℝ → ℝ} (hJd : ∀ t ∈ J, Iic t ⊆ J)
    (hdown : ∀ t ∈ a.I, Iic t ⊆ a.I) (hσJ : σ ∈ J) (hvτ : v τ = b.tipLog τ)
    (hexp : ∀ s ≤ T, Complex.exp (v s) = b.η s) (hvc : ContinuousOn v J)
    (hvlim : Tendsto (Complex.re ∘ v) atBot atBot) (haL : liftedSecants J v aL)
    (haLn : ∀ t ∈ J, ∀ᶠ s in atBot, aL s t = (v t - v s).arg)
    (haarg : ∀ s t, a.arg s t = aL s t + expTurn (v s) (v t)) :
    ∃ (g : ℂ → ℝ) (j : ℤ) (ρ : ℝ),
      LaunchFlank b τ k (fun w => localCoord A.embed w - zc) g j ρ ∧
      Pinned k (localCoord A.embed) (datum k a u τ).2 (fun w => g w + j * fullTurn - θ) := by
  obtain ⟨δ, N⟩ := near_tip hA hC
  have hδ := N.pos
  set r₁ : ℝ := (τ + σ) / 2 with hr₁
  have hτr₁ : τ < r₁ := by rw [hr₁]; linarith [hC.τσ]
  have hr₁σ : r₁ < σ := by rw [hr₁]; linarith [hC.τσ]
  obtain ⟨p, hp0, hpc, hpv, hplim⟩ := preimage_curve hA hC hτr₁ hr₁σ
  set F := localCoord A.embed with hF
  set f : ℂ → ℂ := fun w => F w - zc with hf
  have huτ : u < τ := hC.ur.trans hC.rτ
  have hτσ := hC.τσ
  have hr₁T : r₁ ≤ T := hr₁σ.le.trans hσT
  have hτT : τ ≤ T := hτσ.le.trans hσT
  have hrτ : (r : ℝ) < τ := hC.rτ
  have hdf : ∀ w, deriv f w = deriv F w := fun w => by rw [hf]; exact deriv_sub_const zc
  -- positions of the ray relative to the outer disk
  have hD : ∀ t, (r : ℝ) ≤ t → t < σ → a.pos t ∈ c.out.disk := by
    intro t h1 h2
    rcases lt_or_ge t τ with h | h
    · exact hC.sub (subset_closure (hC.inner t ⟨h1, h⟩))
    · exact hC.outer t ⟨h, h2⟩
  have hback : ∀ s s₀, s ≤ s₀ → s₀ < σ → a.pos s ∈ c.out.disk → s ∈ Icc u s₀ := by
    intro s s₀ h1 h2 h3
    refine ⟨not_lt.1 fun hsu => ?_, h1⟩
    exact hC.before s (hdown σ hC.mem (mem_Iic.2 (h1.trans h2.le))) hsu (subset_closure h3)
  have hnot : ∀ t s₀, t < σ → s₀ < σ → a.pos t ∈ c.out.disk → a.pos t ∉ a.pos '' Icc u s₀ →
      b.η t ∉ b.trace s₀ := by
    intro t s₀ htσ hs₀ htD htK hmem
    have htT : t ≤ T := htσ.le.trans hσT
    rcases mem_insert_iff.1 hmem with h | ⟨s, hs, hst⟩
    · refine hz (subset_closure ?_)
      have := hpos t htT
      rw [h, zero_add] at this
      exact this ▸ htD
    · have hsT : s ≤ T := (mem_Iic.1 hs).trans (hs₀.le.trans hσT)
      have hps : a.pos s = a.pos t := by rw [hpos s hsT, hpos t htT, hst]
      exact htK ⟨s, hback s s₀ hs hs₀ (hps ▸ htD), hps⟩
  -- the force is interior at the tip
  have hXτ : b.X τ ∈ Ioo 0 fullTurn := by
    refine force_interior had hrτ hτT ?_ ?_ hXr
    · intro x hx y hy hxy
      have hxI : x ∈ Icc u σ := ⟨hC.ur.le.trans hx.1, hx.2.trans hτσ.le⟩
      have hyI : y ∈ Icc u σ := ⟨hC.ur.le.trans hy.1, hy.2.trans hτσ.le⟩
      refine hC.simple hxI hyI ?_
      rw [hpos x (hx.2.trans hτT), hpos y (hy.2.trans hτT), hxy]
    · intro t ht
      have htσ : t < σ := ht.2.trans_lt hτσ
      refine fut_exterior hg hU hηc ht.1 (ht.2.trans hτT)
        (hnot t r htσ (hrτ.trans hτσ) (hD t ht.1.le htσ) ?_)
      rintro ⟨s, hs, hst⟩
      have hsI : s ∈ Icc u σ := ⟨hs.1, hs.2.trans (hrτ.trans hτσ).le⟩
      have htI : t ∈ Icc u σ := ⟨hC.ur.le.trans ht.1.le, htσ.le⟩
      have h := hC.simple hsI htI hst
      exact absurd (h ▸ hs.2) (not_le.2 ht.1)
  have hdom : ∀ w ∈ H, F w ∈ c.out.disk \ a.pos '' Icc u τ := fun w hw =>
    connectedComponentIn_subset _ _ (hA.bij.mapsTo hw)
  have hafter : ∀ t ∈ Ioo τ σ, b.η t ∈ b.exterior τ := by
    intro t ht
    have h := connectedComponentIn_subset _ _ (hC.after (mem_image_of_mem a.pos ht))
    exact fut_exterior hg hU hηc ht.1 (ht.2.le.trans hσT)
      (hnot t τ ht.2 hτσ h.1 h.2)
  have hfp : ∀ t ∈ Ioc τ r₁, f (p t) = b.η t := by
    intro t ht
    have h := hpos t (ht.2.trans hr₁T)
    show F (p t) - zc = b.η t
    rw [(hpv t ht).2, h, add_sub_cancel_right]
  have hfd : DifferentiableOn ℂ f H := hA.holo.sub_const zc
  have hfi : InjOn f H := fun x hx y hy h => hA.bij.injOn hx hy (sub_left_inj.1 h)
  -- the chart maps into the exterior of the past
  have hfm : MapsTo f H (b.exterior τ) := by
    have hHp : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
    have him : IsPreconnected ((fun w => pt (f w)) '' H) :=
      hHp.image _ ((show Continuous pt from OnePoint.continuous_coe).comp_continuousOn
        hfd.continuousOn)
    have hsub : (fun w => pt (f w)) '' H ⊆ (pt '' b.trace τ)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩ ⟨y, hy, hyw⟩
      have hyf : y = f w := OnePoint.coe_injective hyw
      have hwD := hdom w hw
      rcases mem_insert_iff.1 hy with h | ⟨s, hs, hst⟩
      · refine hz (subset_closure ?_)
        have : F w = zc := by
          have h2 : F w - zc = 0 := by rw [← show f w = F w - zc from rfl, ← hyf, h]
          exact sub_eq_zero.1 h2
        exact this ▸ hwD.1
      · have hsT : s ≤ T := (mem_Iic.1 hs).trans hτT
        have hps : a.pos s = F w := by
          rw [hpos s hsT, hst, hyf]
          exact sub_add_cancel _ _
        exact hwD.2 ⟨s, hback s τ hs hτσ (hps ▸ hwD.1), hps⟩
    have ht0 : r₁ ∈ Ioc τ r₁ := ⟨hτr₁, le_rfl⟩
    have hx0 : pt (f (p r₁)) ∈ connectedComponentIn (pt '' b.trace τ)ᶜ pole := by
      rw [hfp r₁ ht0]
      exact hafter r₁ ⟨hτr₁, hr₁σ⟩
    have h := him.subset_connectedComponentIn
      (mem_image_of_mem (fun w => pt (f w)) (hpv r₁ ht0).1) hsub
    rw [← connectedComponentIn_eq hx0] at h
    exact fun w hw => h (mem_image_of_mem (fun w => pt (f w)) hw)
  have htip : ∀ t : ℝ, |t| < δ → ∃ q ∈ b.trace τ, Tendsto f (𝓝[H] (t : ℂ)) (𝓝 q) := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := N.real t ht.le
    refine ⟨f t, ?_, ?_⟩
    · have hsT : s ≤ T := hs.2.trans hτT
      have : f t = b.η s := by
        show F t - zc = b.η s
        have hst' : a.pos s = F t := hst
        rw [← hst', hpos s hsT, add_sub_cancel_right]
      rw [this]
      exact mem_insert_of_mem _ (mem_image_of_mem _ hs.2)
    · exact ((N.cont _ (real_mem_calK ht.le)).tendsto.mono_left
        (nhdsWithin_H_le_calK ht)).sub_const zc
  have hev : ∀ᶠ t in 𝓝[>] τ, t ∈ Ioc τ r₁ := Ioc_mem_nhdsGT hτr₁
  have hv : Tendsto p (𝓝[>] τ) (𝓝[H] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hplim, hev.mono fun t ht => (hpv t ht).1⟩
  obtain ⟨o, ho1, hov, hou, _, hrd, hjt, δ', Θ, hδc, hδa, hδt, hθt, hlift, htail⟩ :=
    start_flank (b := b) (s := τ) (T := r₁) (k := k) hk
      (N27_1.InitialGeometry hg hr₁T).1 hU hτr₁ hXτ hfd hfi hfm
      (by
        have hb : ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := ball_mem_nhds _ hδ
        filter_upwards [hb] with t ht
        exact htip t (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 ht))
      (fun t ht => hafter t ⟨ht.1, ht.2.trans hr₁σ⟩) hv (hev.mono hfp)
  set E : ℂ → ℝ := fun w => exteriorPhase b τ (f w) - 2 * δ' w + Θ w with hE
  obtain ⟨ρ₀, hρ0, hρ⟩ := Metric.eventually_nhds_iff.1 htail
  set ρ : ℝ := min (min ρ₀ (δ / 2)) (1 / 4) with hρdef
  have hρpos : 0 < ρ := lt_min (lt_min hρ0 (half_pos hδ)) (by norm_num)
  have hρt : ∀ t ∈ Ioo (-ρ) ρ, |t| < ρ₀ ∧ |t| < δ := by
    intro t ht
    have h := abs_lt.2 ⟨ht.1, ht.2⟩
    have h1 : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : ρ ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨h.trans_le h1, h.trans_le (h2.trans (by linarith))⟩
  refine ⟨E, 0, ρ, ⟨hρpos, min_le_right _ _, hfd, hfi, hfm, fun t ht => htip t (hρt t ht).2,
    o, ho1, hov, hou, hrd, hjt, δ', Θ, hδc, hδa, hδt, hθt, hlift,
    fun w _ => by simp [hE], fun t ht ht0 => hρ ?_ ht0⟩, ?_⟩
  · rw [Real.dist_eq, sub_zero]
    exact (hρt t ht).1
  -- the secant argument of the ray
  have huJ : τ ∈ J := hJd σ hσJ (mem_Iic.2 hτσ.le)
  have hr₁J : r₁ ∈ J := hJd σ hσJ (mem_Iic.2 hr₁σ.le)
  have htipη : b.inv τ (cpt (b.w τ)) = pt (b.η τ) := ((hg.2.2.2 τ hτT).2.1).2
  have hpx : Tendsto (fun t => p t - p τ) (𝓝[>] τ) (𝓝 0) := by
    simpa [hp0] using hplim
  have hpxH : ∀ t ∈ Ioc τ r₁, p t - p τ ∈ H := by
    intro t ht
    rw [hp0, sub_zero]
    exact (hpv t ht).1
  have hpxv : ∀ t ∈ Ioc τ r₁, f (p t - p τ) = Complex.exp (v t) := by
    intro t ht
    rw [hp0, sub_zero, hfp t ht, hexp t (ht.2.trans hr₁T)]
  obtain ⟨TL, hTc, hTa, hTd, hTev⟩ := TrackTurns.launch_turns (b := b) (u := τ) (a0 := o.a.w) (v := v)
    (J := J) (aL := aL) (f := f) (g := E) (j := 0) (δ := δ') (θ := Θ) (p := p) (r := r₁)
    hrd htipη hvτ (fun s hs => hexp s (hs.trans hτT)) huJ hJd hvc hvlim haL haLn hfd hfi hfm
    hδc hδa hδt hθt hjt hlift (fun w _ => by simp [hE]) hτr₁ hpc hpx hpxH hr₁J hpxv
  -- the secant lift of the chart on the half disk
  have hHsub : calH δ ⊆ H := fun w hw => hw.1
  set z₀ : ℂ := ((δ / 2 : ℝ) : ℂ) * Complex.I with hz₀def
  have hz₀ : z₀ ∈ calH δ := calH_mem_half hδ
  have hx₀ : (z₀, z₀) ∈ calK δ ×ˢ calH δ := ⟨calH_subset_calK δ hz₀, hz₀⟩
  have hEF : ∀ w ∈ H, ArgOf (E w) (deriv F w) := fun w hw => by
    rw [← hdf]; exact hlift.2 w hw
  have hmc := calSec_continuousOn hA N
  have hmne := calSec_ne_zero hA N
  obtain ⟨T0, hT0c, hT0x, hT0a⟩ := N5_3LiftBase.exists_arg_lift_convex
    ((calK_convex δ).prod (calH_convex δ)) hmc hmne hx₀ (a₀ := E z₀)
    (by rw [← hF, calSec_diag]; exact hEF z₀ hz₀.1)
  have hdiag : ∀ z ∈ calH δ, T0 (z, z) = E z := by
    have hmap : MapsTo (fun z : ℂ => (z, z)) (calH δ) (calK δ ×ˢ calH δ) := fun z hz =>
      ⟨calH_subset_calK δ hz, hz⟩
    refine N5_3LiftBase.arg_lifts_eqOn (f := deriv F) (calH_convex δ).isPreconnected
      (hT0c.comp (continuous_id.prodMk continuous_id).continuousOn hmap)
      (hlift.1.mono hHsub) (fun z hz => ?_) (fun z hz => hEF z hz.1) hz₀ hT0x
    have h := hT0a (z, z) (hmap hz)
    rwa [calSec_diag] at h
  have hTLT0 : EqOn TL T0 (calH δ ×ˢ calH δ) := by
    have hs1 : calH δ ×ˢ calH δ ⊆ (insert 0 H) ×ˢ H :=
      prod_mono (hHsub.trans (subset_insert _ _)) hHsub
    have hs2 : calH δ ×ˢ calH δ ⊆ calK δ ×ˢ calH δ :=
      prod_mono (calH_subset_calK δ) Subset.rfl
    refine N5_3LiftBase.arg_lifts_eqOn (f := calSec F)
      ((calH_convex δ).prod (calH_convex δ)).isPreconnected (hTc.mono hs1) (hT0c.mono hs2) ?_
      (fun x hx => hT0a x (hs2 hx)) (show (z₀, z₀) ∈ calH δ ×ˢ calH δ from ⟨hz₀, hz₀⟩) ?_
    · rintro ⟨ζ, z⟩ ⟨hζ, hz⟩
      by_cases h : ζ = z
      · subst h
        rw [hTd ζ hζ.1, calSec_diag]
        exact hEF ζ hζ.1
      · have h' := hTa ζ hζ.1 z hz.1 h
        have e : (f z - f ζ) / (z - ζ) = calSec F (ζ, z) := by
          rw [calSec_ne_diag h]
          show (F z - zc - (F ζ - zc)) / (z - ζ) = _
          rw [sub_sub_sub_cancel_right]
        rwa [e] at h'
    · rw [hTd z₀ hz₀.1, hdiag z₀ hz₀]
  have h0cl : (𝓝[calH δ] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have hm : 0 < min ε δ := lt_min hε hδ
    refine ⟨((min ε δ / 2 : ℝ) : ℂ) * Complex.I, calH_mono (min_le_right _ _)
      (calH_mem_half hm), ?_⟩
    rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [min_le_left ε δ]
  have hTL0 : ∀ q ∈ calH δ, TL (0, q) = T0 (0, q) := by
    intro q hq
    have h0K : (0 : ℂ) ∈ calK δ := by simpa using real_mem_calK (δ := δ) (t := 0) (by simpa using hδ.le)
    have hmap : Tendsto (fun ζ : ℂ => (ζ, q)) (𝓝[calH δ] (0 : ℂ)) (𝓝 (0, q)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun ζ => TL (ζ, q)) (𝓝[calH δ] (0 : ℂ)) (𝓝 (TL (0, q))) := by
      refine (hTc (0, q) ⟨mem_insert _ _, hq.1⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hmap, eventually_nhdsWithin_of_forall fun ζ hζ => ⟨mem_insert_of_mem _ hζ.1, hq.1⟩⟩)
    have h2 : Tendsto (fun ζ => T0 (ζ, q)) (𝓝[calH δ] (0 : ℂ)) (𝓝 (T0 (0, q))) := by
      refine (hT0c (0, q) ⟨h0K, hq⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hmap, eventually_nhdsWithin_of_forall fun ζ hζ => ⟨calH_subset_calK δ hζ, hq⟩⟩)
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    exact eventually_nhdsWithin_of_forall fun ζ hζ => (hTLT0 ⟨hζ, hq⟩).symm
  have hpcal : ∀ᶠ t in 𝓝[>] τ, p t ∈ calH δ := by
    filter_upwards [hev, hplim.eventually (ball_mem_nhds (0 : ℂ) hδ)] with t ht hb
    exact ⟨(hpv t ht).1, hb⟩
  have hident : ∀ᶠ t in 𝓝[>] τ, a.arg τ t = (p t).arg + T0 (0, p t) := by
    filter_upwards [hpcal, hTev] with t h1 h2
    have h3 : aL τ t + expTurn (v τ) (v t) - (p t - p τ).arg - TL (0, p t - p τ)
        = fullTurn * ((0 : ℤ) : ℝ) := h2
    rw [hp0, sub_zero, hTL0 _ h1, Int.cast_zero, mul_zero] at h3
    rw [haarg]
    linarith
  -- the local arc at the tip and the times of the two sides of the slit
  obtain ⟨d, hd, hsubI, hacont, hainj, halift⟩ := harc
  set v' : ℝ → ℝ := fun t => Function.invFunOn a.pos (Icc u τ) (F t) with hv'
  have hv'1 : ∀ t : ℝ, |t| ≤ δ → v' t ∈ Icc u τ ∧ a.pos (v' t) = F t := by
    intro t ht
    have h := Function.invFunOn_pos (N.real t ht)
    exact h
  have huσ : Icc u τ ⊆ Icc u σ := Icc_subset_Icc_right hτσ.le
  have hv'0 : v' 0 = τ := by
    have h := hv'1 0 (by simpa using hδ.le)
    refine hC.simple (huσ h.1) ⟨huτ.le, hτσ.le⟩ ?_
    rw [h.2]
    exact_mod_cast N.zero
  have hv'c : ContinuousOn v' (Icc (-δ) δ) := by
    haveI : CompactSpace (Icc u τ) := isCompact_iff_compactSpace.1 isCompact_Icc
    set e : Icc u τ → ℂ := fun x => a.pos x with he
    have hec : Continuous e := (hC.cont.mono huσ).restrict
    have hei : Function.Injective e := fun x y h =>
      Subtype.ext (hC.simple (huσ x.2) (huσ y.2) h)
    have hemb := hec.isClosedEmbedding hei
    have habs : ∀ t : Icc (-δ) δ, |(t : ℝ)| ≤ δ := fun t => abs_le.2 ⟨t.2.1, t.2.2⟩
    set w : Icc (-δ) δ → Icc u τ := fun t => ⟨v' t, (hv'1 t (habs t)).1⟩ with hw
    have hew : e ∘ w = fun t : Icc (-δ) δ => F ((t : ℝ) : ℂ) := by
      funext t
      exact (hv'1 t (habs t)).2
    have hFc : Continuous fun t : Icc (-δ) δ => F ((t : ℝ) : ℂ) :=
      N.cont.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val)
        (fun t => real_mem_calK (habs t))
    have hwc : Continuous w := hemb.isInducing.continuous_iff.2 (by rw [hew]; exact hFc)
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_subtype_val.comp hwc
  obtain ⟨δ₂, hδ₂, hδ₂δ, hv'd⟩ : ∃ δ₂ > 0, δ₂ ≤ δ ∧ ∀ t : ℝ, |t| < δ₂ → τ - d ≤ v' t := by
    have h0 : ContinuousAt v' 0 :=
      hv'c.continuousAt (Icc_mem_nhds (neg_lt_zero.2 hδ) hδ)
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), τ - d < v' t :=
      h0.tendsto.eventually (lt_mem_nhds (by rw [hv'0]; linarith))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min ε δ, lt_min hε hδ, min_le_right _ _, fun t ht => (h2 ?_).le⟩
    rw [Real.dist_eq, sub_zero]
    exact ht.trans_le (min_le_left _ _)
  refine ⟨θ, ?_, δ₂, hδ₂, fun x => T0 x - θ, ?_, ?_, ?_, ?_⟩
  · have e : (fun w => (E w + ((0 : ℤ) : ℝ) * fullTurn - θ) + θ) = E := by
      funext w
      simp
    rw [e]
    exact ⟨hlift.1, hEF⟩
  · exact (hT0c.mono (prod_mono (calK_mono hδ₂δ) (calH_mono hδ₂δ))).sub continuousOn_const
  · intro ζ hζ z hz' hne
    have h := hT0a (ζ, z) ⟨calK_mono hδ₂δ hζ, calH_mono hδ₂δ hz'⟩
    rw [calSec_ne_diag hne] at h
    rwa [sub_add_cancel]
  · intro z hz'
    show T0 (z, z) - θ = E z + ((0 : ℤ) : ℝ) * fullTurn - θ
    rw [hdiag z (calH_mono hδ₂δ hz'), Int.cast_zero, zero_mul, add_zero]
  intro t ht
  have ht0 : 0 < t := ht.1
  have htδ : t < δ := ht.2.trans_le hδ₂δ
  have htabs : |t| ≤ δ := by rw [abs_of_pos ht0]; exact htδ.le
  set s : ℝ := v' t with hs
  have hst := hv'1 t htabs
  have hsτ : s < τ := by
    refine lt_of_le_of_ne hst.1.2 fun h => ?_
    refine N.tip t htabs ht0.ne' ?_
    have e : F (t : ℂ) = a.pos τ := by rw [← hst.2, ← hs, h]
    have e0 : F 0 = a.pos τ := N.zero
    exact e.trans e0.symm
  refine ⟨⟨a.offset + chi k * a.arg s τ, s, τ, hst.1.1, hsτ, le_rfl, ?_⟩, ?_⟩
  · rw [show F (0 : ℂ) = a.pos τ from N.zero, ← hst.2]
  rintro cc ⟨p₁, q₁, hp₁, hpq, hq₁, heq⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj heq
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2
  have hq : q₁ = τ := by
    refine hC.simple ⟨hp₁.trans hpq.le, hq₁.trans hτσ.le⟩ ⟨huτ.le, hτσ.le⟩ ?_
    rw [← e2]
    exact N.zero
  have hp : p₁ = s := by
    refine hC.simple ⟨hp₁, (hpq.le.trans hq₁).trans hτσ.le⟩ (huσ hst.1) ?_
    rw [← e1, ← hs] at *
    exact hst.2.symm
  have hchi : chi k ≠ 0 := by
    have h1 : 0 < chi k := by
      unfold chi
      have h0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
      have h2 : Real.sqrt k < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
        exact Real.sqrt_lt_sqrt hk.1.le hk.2
      unfold QuantumZipper.chiC
      rw [sub_pos, div_lt_div_iff₀ two_pos h0]
      nlinarith
    exact h1.ne'
  have hcc : cc / chi k = a.arg s τ - θ := by
    rw [e3, hp, hq, hoff]
    field_simp
    ring
  rw [hcc]
  refine Tendsto.congr' (f₁ := fun z : ℂ => (T0 ((t : ℂ), z) + (z - t).arg) - θ)
    (Eventually.of_forall fun z => by ring) (Tendsto.sub_const ?_ θ)
  -- both sides of the identity are arguments of the same secant
  have htcal : (t : ℂ) ∈ calK δ := real_mem_calK htabs
  obtain ⟨r₂, hr₂τ, hr₂⟩ : ∃ r₂ > τ, Ioc τ r₂ ⊆
      {w | p w ∈ calH δ ∧ a.arg τ w = (p w).arg + T0 (0, p w) ∧ w ∈ Ioc τ r₁ ∧ w < τ + d} := by
    have h : ∀ᶠ w in 𝓝[>] τ, p w ∈ calH δ ∧ a.arg τ w = (p w).arg + T0 (0, p w) ∧
        w ∈ Ioc τ r₁ ∧ w < τ + d := by
      have h4 : ∀ᶠ w in 𝓝[>] τ, w < τ + d :=
        nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
      filter_upwards [hpcal, hident, hev, h4] with w h1 h2 h3 h5
      exact ⟨h1, h2, h3, h5⟩
    obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
    exact ⟨w, hw, hsub⟩
  have hv't : ∀ t' ∈ Icc 0 t, v' t' ∈ Icc (τ - d) τ := by
    intro t' ht'
    have habs : |t'| < δ₂ := by
      rw [abs_of_nonneg ht'.1]; exact ht'.2.trans_lt ht.2
    exact ⟨hv'd t' habs, (hv'1 t' (habs.le.trans hδ₂δ)).1.2⟩
  have htδI : Icc 0 t ⊆ Icc (-δ) δ := Icc_subset_Icc (neg_nonpos.2 hδ.le) htδ.le
  set S : Set (ℝ × ℝ) := Icc 0 t ×ˢ Ioc τ r₂ with hS
  set GA : ℝ × ℝ → ℝ := fun x => a.arg (v' x.1) x.2 with hGA
  set GT : ℝ × ℝ → ℝ := fun x => T0 ((x.1 : ℂ), p x.2) + (p x.2 - x.1).arg with hGT
  have hsec : ∀ x ∈ S, (v' x.1, x.2) ∈ secantDomain (Icc (τ - d) (τ + d)) := by
    intro x hx
    have h1 := hv't x.1 hx.1
    have h2 := hr₂ hx.2
    exact ⟨⟨h1.1, h1.2.trans (by linarith)⟩,
      ⟨by linarith [hx.2.1], h2.2.2.2.le⟩, h1.2.trans_lt hx.2.1⟩
  have hGAc : ContinuousOn GA S := by
    have hpair : ContinuousOn (fun x : ℝ × ℝ => (v' x.1, x.2)) S :=
      ((hv'c.mono htδI).comp continuousOn_fst (fun x hx => hx.1)).prodMk continuousOn_snd
    exact halift.1.comp hpair hsec
  have himp : ∀ x ∈ S, 0 < (p x.2 - x.1).im := by
    intro x hx
    have h : 0 < (p x.2).im := (hr₂ hx.2).1.1
    simpa using h
  have hGTc : ContinuousOn GT S := by
    have hpS : ContinuousOn (fun x : ℝ × ℝ => p x.2) S :=
      hpc.comp continuousOn_snd (fun x hx => Ioc_subset_Icc_self (hr₂ hx.2).2.2.1)
    have hfst : ContinuousOn (fun x : ℝ × ℝ => ((x.1 : ℝ) : ℂ)) S :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    refine ContinuousOn.add (hT0c.comp (hfst.prodMk hpS) (fun x hx => ⟨?_, (hr₂ hx.2).1⟩)) ?_
    · have h1 := htδI hx.1
      exact real_mem_calK (abs_le.2 ⟨h1.1, h1.2⟩)
    · intro x hx
      have h1 : ContinuousAt Complex.arg (p x.2 - x.1) :=
        Complex.continuousAt_arg (Or.inr (himp x hx).ne')
      have h2 : ContinuousWithinAt (fun y : ℝ × ℝ => p y.2 - (y.1 : ℂ)) S x :=
        ContinuousWithinAt.sub (hpS x hx) (hfst x hx)
      exact ContinuousAt.comp_continuousWithinAt
        (f := fun y : ℝ × ℝ => p y.2 - (y.1 : ℂ)) h1 h2
  have hsame : ∀ x ∈ S, a.pos x.2 - a.pos (v' x.1) = F (p x.2) - F x.1 := by
    intro x hx
    have h1 := htδI hx.1
    rw [(hpv x.2 (hr₂ hx.2).2.2.1).2, (hv'1 x.1 (abs_le.2 ⟨h1.1, h1.2⟩)).2]
  have hGAa : ∀ x ∈ S, ArgOf (GA x) (F (p x.2) - F x.1) := by
    intro x hx
    rw [← hsame x hx]
    exact halift.2 _ (hsec x hx)
  have hGTa : ∀ x ∈ S, ArgOf (GT x) (F (p x.2) - F x.1) := by
    intro x hx
    have h1 := htδI hx.1
    have hne : ((x.1 : ℝ) : ℂ) ≠ p x.2 := by
      intro h
      have := himp x hx
      rw [← h, sub_self] at this
      simp at this
    have hsne : p x.2 - x.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have h2 := hT0a ((x.1 : ℂ), p x.2) ⟨real_mem_calK (abs_le.2 ⟨h1.1, h1.2⟩), (hr₂ hx.2).1⟩
    rw [calSec_ne_diag hne] at h2
    have h3 := argOf_add_mul h2 (argOf_self_arg hsne)
    rwa [div_mul_cancel₀ _ hsne] at h3
  have hbase : ((0 : ℝ), r₂) ∈ S := ⟨⟨le_rfl, ht0.le⟩, hr₂τ, le_rfl⟩
  have hEq : EqOn GT GA S := by
    refine N5_3LiftBase.arg_lifts_eqOn (f := fun x : ℝ × ℝ => F (p x.2) - F x.1)
      ((convex_Icc 0 t).prod (convex_Ioc τ r₂)).isPreconnected hGTc hGAc hGTa hGAa hbase ?_
    have h := (hr₂ (show r₂ ∈ Ioc τ r₂ from ⟨hr₂τ, le_rfl⟩)).2.1
    show T0 (((0 : ℝ) : ℂ), p r₂) + (p r₂ - ((0 : ℝ) : ℂ)).arg = a.arg (v' 0) r₂
    rw [hv'0, Complex.ofReal_zero, sub_zero, h, add_comm]
  -- the limit along the preimage curve
  have hlimA : Tendsto (fun w => a.arg s w) (𝓝[>] τ) (𝓝 (a.arg s τ)) := by
    have hsI : s ∈ Icc (τ - d) τ := hv't t ⟨ht0.le, le_rfl⟩
    have hmem : (s, τ) ∈ secantDomain (Icc (τ - d) (τ + d)) :=
      ⟨⟨hsI.1, hsI.2.trans (by linarith)⟩, ⟨by linarith, by linarith⟩, hsτ⟩
    have h1 := (halift.1 (s, τ) hmem).tendsto
    have h2 : Tendsto (fun w : ℝ => (s, w)) (𝓝[>] τ)
        (𝓝[secantDomain (Icc (τ - d) (τ + d))] (s, τ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
      have h4 : ∀ᶠ w in 𝓝[>] τ, w < τ + d := nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
      filter_upwards [h4, self_mem_nhdsWithin] with w h5 h6
      have h7 : τ < w := h6
      exact ⟨⟨hsI.1, hsI.2.trans (by linarith)⟩, ⟨by linarith, h5.le⟩, hsτ.trans h7⟩
    exact h1.comp h2
  -- the limit of the chart side
  set S0 : Set ℂ := insert 0 (calH δ) with hS0
  have hS0c : Convex ℝ S0 := by
    refine convex_iff_forall_pos.2 fun x hx y hy α β hα hβ hαβ => ?_
    have hb : ∀ w ∈ S0, w ∈ ball (0 : ℂ) δ := by
      rintro w (rfl | hw)
      · exact mem_ball_self hδ
      · exact hw.2
    have him : ∀ w ∈ S0, w = 0 ∨ 0 < w.im := by
      rintro w (rfl | hw)
      · exact Or.inl rfl
      · exact Or.inr hw.1
    have hsum : (α • x + β • y).im = α * x.im + β * y.im := by
      simp [Complex.add_im]
    have hball := (convex_ball (0 : ℂ) δ) (hb x hx) (hb y hy) hα.le hβ.le hαβ
    rcases him x hx with h1 | h1
    · rcases him y hy with h2 | h2
      · exact Or.inl (by rw [h1, h2, smul_zero, smul_zero, add_zero])
      · refine Or.inr ⟨?_, hball⟩
        show 0 < (α • x + β • y).im
        rw [hsum, h1, Complex.zero_im, mul_zero, zero_add]
        exact mul_pos hβ h2
    · refine Or.inr ⟨?_, hball⟩
      show 0 < (α • x + β • y).im
      rw [hsum]
      have h3 : 0 ≤ y.im := by
        rcases him y hy with h2 | h2
        · rw [h2, Complex.zero_im]
        · exact h2.le
      exact add_pos_of_pos_of_nonneg (mul_pos hα h1) (mul_nonneg hβ.le h3)
  have hS0K : S0 ⊆ calK δ := by
    rintro w (rfl | hw)
    · simpa using real_mem_calK (δ := δ) (t := 0) (by simpa using hδ.le)
    · exact calH_subset_calK δ hw
  have htne : ∀ w ∈ S0, (t : ℂ) ≠ w := by
    rintro w (rfl | hw) h
    · exact ht0.ne' (by exact_mod_cast h)
    · have h1 : 0 < w.im := hw.1
      rw [← h] at h1
      simp at h1
  have hmtc : ContinuousOn (fun z => calSec F ((t : ℂ), z)) S0 := by
    have h1 : ContinuousOn (fun z => (F z - F t) / (z - t)) S0 := by
      refine ContinuousOn.div ((N.cont.mono hS0K).sub continuousOn_const)
        (continuousOn_id.sub continuousOn_const) fun w hw => ?_
      exact sub_ne_zero.2 (Ne.symm (htne w hw))
    exact h1.congr fun w hw => calSec_ne_diag (htne w hw)
  have hmtne : ∀ z ∈ S0, calSec F ((t : ℂ), z) ≠ 0 := by
    intro w hw
    rw [calSec_ne_diag (htne w hw)]
    refine div_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 (Ne.symm (htne w hw)))
    rcases hw with rfl | hw
    · exact (N.tip t htabs ht0.ne').symm
    · exact N.ne t htcal w hw (htne w (mem_insert_of_mem _ hw))
  have hz₀S : z₀ ∈ S0 := mem_insert_of_mem _ hz₀
  obtain ⟨β, hβc, hβx, hβa⟩ := N5_3LiftBase.exists_arg_lift_convex hS0c hmtc hmtne hz₀S
    (a₀ := T0 ((t : ℂ), z₀)) (hT0a _ ⟨htcal, hz₀⟩)
  have hTβ : EqOn (fun z => T0 ((t : ℂ), z)) β (calH δ) := by
    have hmap : MapsTo (fun z : ℂ => ((t : ℂ), z)) (calH δ) (calK δ ×ˢ calH δ) := fun z hz' =>
      ⟨htcal, hz'⟩
    refine N5_3LiftBase.arg_lifts_eqOn (f := fun z => calSec F ((t : ℂ), z))
      (calH_convex δ).isPreconnected
      (hT0c.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
      (hβc.mono (subset_insert _ _)) (fun z hz' => hT0a _ (hmap hz'))
      (fun z hz' => hβa z (mem_insert_of_mem _ hz')) hz₀ hβx.symm
  have h0H : ∀ᶠ z in 𝓝[H] (0 : ℂ), z ∈ calH δ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hδ)]
      with z h1 h2
    exact ⟨h1, h2⟩
  have hlimB : Tendsto (fun z => T0 ((t : ℂ), z)) (𝓝[H] (0 : ℂ)) (𝓝 (β 0)) := by
    have h1 : Tendsto β (𝓝[H] (0 : ℂ)) (𝓝 (β 0)) :=
      (hβc 0 (mem_insert _ _)).tendsto.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset h0H (subset_insert _ _)))
    exact h1.congr' (h0H.mono fun z hz' => (hTβ hz').symm)
  have hlimarg : Tendsto (fun z : ℂ => (z - t).arg) (𝓝[H] (0 : ℂ)) (𝓝 π) := by
    have h1 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := -(t : ℂ)) (by simpa using ht0) (by simp)
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h2 : Tendsto (fun z : ℂ => z - t) (𝓝 0) (𝓝 (0 - t)) := tendsto_id.sub_const _
      rw [zero_sub] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun z hz' => ?_
      have h3 : 0 < z.im := hz'
      show 0 ≤ (z - t).im
      simpa using h3.le
  have hlim := hlimB.add hlimarg
  have hpH0 : Tendsto p (𝓝[>] τ) (𝓝[H] (0 : ℂ)) := hv
  have h1 : Tendsto (fun w => a.arg s w) (𝓝[>] τ) (𝓝 (β 0 + π)) := by
    refine (hlim.comp hpH0).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hr₂τ] with w hw
    exact hEq (show (t, w) ∈ S from ⟨⟨ht0.le, le_rfl⟩, hw⟩)
  rw [tendsto_nhds_unique hlimA h1]
  exact hlim

/-! ### The rays of the family -/

lemma adm_of_source {e : PlaneRay} (h : GoodRay e) (j : ℤ) (W : Window) :
    ((e.addIndex j).exitRay W).admissibleTo (((e.addIndex j).exitRay W).exitTime W) := by
  have hη : Continuous (e.addIndex j).η := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (h.generated (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))
  have hT : ((e.addIndex j).exitRay W).exitTime W = (e.addIndex j).exitTime W :=
    N30_2Cpl.exitTime_absolute_self hη _
  rw [hT]
  exact N22_1.admissibleTo_absolute (N26_1.addIndex_admissibleTo (h.adm.2 _) j) le_rfl

theorem arm_adm {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ i m,
      (γ x i m).admissibleTo (Ray.endTime (around d.U (z i)) (γ x i) m) := by
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨hk, hfits, _, _, hSam, _⟩ := hF
  set p : Seed := .flow k 0 0 with hpd
  have hp : p.good := ⟨hk.1, by simp [p, Seed.flow]; linarith [hk.2]⟩
  have hq4 : p.q < 4 := hk.2
  by_cases htop : d.U = ⊤
  · have hS := hSam i
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨_, _, e, heLaw, hseq⟩ := hS
    have hfst : HasLawOn P e p.rayLaw := by
      refine ⟨heLaw.1.fst, ?_⟩
      have h := congrArg (fun m => m.map Prod.fst) heLaw.2
      rw [N24_5.map_fst_entrance hp,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable heLaw.1] at h
      exact h
    have har : around d.U (z i) = ⊤ := by simp [around, htop]
    rw [har]
    have h3 : ∀ᵐ x ∂P, (e x).generated ∧ e x ∈ N20_0.planeCont :=
      ae_of_ae_map (p := fun a : PlaneRay => a.generated ∧ a ∈ N20_0.planeCont) hfst.1
        (hfst.2.symm ▸ (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => by
          have hl : Continuous a.U := by
            refine continuous_iff_continuousAt.2 fun t => ?_
            exact (ha.1 (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
          exact ⟨ha.1, ⟨hl, by
            exact continuous_iff_continuousAt.2 fun t =>
              (ha.1 (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))⟩, ha.2.1⟩)
    have h4 : ∀ᵐ x ∂P, GoodRay (e x) :=
      ae_of_ae_map hfst.1 (hfst.2.symm ▸ ae_rayGood hp hq4)
    filter_upwards [h3, h4, hseq] with x hx hg hs m
    obtain ⟨j, _, hγx⟩ := hs
    change γ x i = _ at hγx
    have hc := hx.2
    have he : γ x i = turnedRay j (e x) := by
      rw [hγx]
      funext m
      show ((e x).addIndex j).exitRay (exhauster ⊤ m)
        = (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ m)
      rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
    have hb : turnedRay j (e x) m = ((e x).addIndex j).exitRay (exhauster ⊤ m) := by
      show (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ m) = _
      rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
    show (γ x i m).admissibleTo ((γ x i m).exitTime (exhauster ⊤ m))
    rw [he, hb]
    exact adm_of_source hg j _
  · have hsample := hSam i
    obtain ⟨hzU, -, hs⟩ := hsample
    dsimp only at hs
    rw [if_neg htop] at hs
    set V := around d.U (z i) with hVdef
    set mV : ℂ → ℝ := fun w => d.m (w + z i) + θ i * p.σ with hmV
    have hlaw : HasLawOn P (fun x => (γ x i, moveField V (z i) (θ i * p.σ) (h x)))
        (maximal p V mV) := hs
    obtain ⟨hprop, hEx, hMax, -⟩ := N26_3.proper_sample hk hfits htop (hSam i)
    have hsrc := maximal_good_sources hp hq4 hprop hEx hMax
    rw [← hlaw.2] at hsrc
    filter_upwards [ae_of_ae_map hlaw.1 hsrc] with x hx m
    obtain ⟨e, hg, j, he⟩ := hx m
    change γ x i m = _ at he
    show (γ x i m).admissibleTo ((γ x i m).exitTime (exhauster V m))
    rw [he]
    exact adm_of_source hg j _

/-! ### The calibration -/

theorem calibrated (hk : flowing k) : Calibrated k := by
  intro Φ hΦ
  set α : SlitCode → Datum → ℂ → ℝ := fun c D =>
    if h : ∃ β, Pinned k (localCoord (Φ c D.1)) D.2 β then Classical.choose h
    else Classical.epsilon fun β => ∃ b : ℝ, Lift H (localCoord (Φ c D.1)) fun w => β w + b
    with hα
  refine ⟨α, ?_, ?_⟩
  · intro c a r u τ σ hC
    have h1 : (datum k a u τ).1 = a.piece u τ := rfl
    simp only [hα]
    split_ifs with h
    · obtain ⟨b, hb, -⟩ := Classical.choose_spec h
      exact ⟨b, h1 ▸ hb⟩
    · have hex : ∃ β : ℂ → ℝ, ∃ b : ℝ,
          Lift H (localCoord (Φ c (datum k a u τ).1)) fun w => β w + b := by
        obtain ⟨γ, hγ⟩ := hΦ c a r u τ σ hC
        obtain ⟨b, hb⟩ := hγ.lift
        exact ⟨γ, b, h1 ▸ hb⟩
      exact h1 ▸ Classical.epsilon_spec hex
  intro Ω _ d P z θ h γ hF c hc
  haveI : IsProbabilityMeasure P := hF.2.2.1
  filter_upwards [ae_regular_rays hF, arm_rays d P z θ h γ hF, arm_adm d P z θ h γ hF]
    with x hreg hrays hadm i r u τ σ a hC
  have hreg' := hreg i
  obtain ⟨hex, hcons, hcont, hatip, hlog⟩ := hreg'
  set W := around d.U (z i) with hW
  obtain ⟨hJo, hJne, hJd, hvc, hvi, hvlim, hvexp⟩ := hlog
  set J : Set ℝ := {t | Ray.live W (γ x i) t} with hJ
  set v := Ray.logPath W (γ x i) with hv
  have hV : ∀ n, points (exhauster W n) ⊆ points (exhauster W (n + 1)) := fun n =>
    subset_closure.trans (hex.1 n).2.2
  have hmono : Monotone (Ray.endTime W (γ x i)) :=
    monotone_nat_of_le_succ fun n => N27_1.exitTime_mono_of_consistent hcons hV n
  have hsample : liveSample a (z i) ∧ ∀ t ∈ a.I, a.pos t = Ray.atPoint d.U (z i) (γ x i) t :=
    ArcSample (hreg i).2.2.2.2 k (θ i)
  obtain ⟨n, hn⟩ : σ ∈ a.I := hC.mem
  have hτσ := hC.τσ
  have hτn : τ < Ray.endTime W (γ x i) n := hτσ.trans_le hn
  refine ⟨n, hτn, ?_⟩
  set b := γ x i n with hb
  set T := Ray.endTime W (γ x i) n with hT
  have hgT : b.geometricTo T := (hrays i n).1
  have hUc : Continuous b.U := (hcont n).1.1.1
  have hηc : Continuous b.η := (hcont n).1.1.2
  have hXr : b.X r ∈ Ioo 0 fullTurn :=
    (hrays i n).2 r ((hC.rτ.trans hτn).le)
  have hpos : ∀ t ≤ T, a.pos t = b.η t + z i := by
    intro t ht
    have htI : t ∈ a.I := ⟨n, ht⟩
    rw [hsample.2 t htI]
    exact Transfer.atPoint_stage (hreg i) ht
  have hτI : τ ∈ a.I := ⟨n, hτn.le⟩
  have harc : a.localArc τ := (hsample.1.2.2.2.2.2 τ hτI).2
  have hvtip : ∀ t ≤ τ, v t = b.tipLog t := by
    intro t ht
    exact N27_1.RayLog.logPath_eq hmono
      (fun m r' hr' => N27_1.RayLog.stepU_of_consistent hcons m hr')
      (fun m r' hr' => N27_1.Q025.Half.eta_of_consistent hcons hV (Nat.le_succ m) hr')
      (ht.trans hτn.le)
  have hexp : ∀ s ≤ T, Complex.exp (v s) = b.η s := by
    intro s hs
    have hsJ : s ∈ J := ⟨n, hs⟩
    have hne : {m | s ≤ Ray.endTime W (γ x i) m}.Nonempty := ⟨n, hs⟩
    have h1 : sInf {m | s ≤ Ray.endTime W (γ x i) m} ≤ n := Nat.sInf_le hs
    have h2 : s ≤ Ray.endTime W (γ x i) (sInf {m | s ≤ Ray.endTime W (γ x i) m}) :=
      Nat.sInf_mem hne
    have hclock : Ray.atClock W (γ x i) s = b.absolute s :=
      (N27_1.Q025.Half.absolute_of_consistent hcons hV h1 h2).symm
    rw [hvexp s hsJ, hclock]
    show b.η (min s s) = b.η s
    rw [min_self]
  have haarg : ∀ s t, a.arg s t = logSecants J v s t + expTurn (v s) (v t) := by
    intro s t
    have h0 : deck (0 : ℤ) = id := by
      funext w
      simp [deck]
    show logSecants J (deck 0 ∘ v) s t + expTurn (deck 0 (v s)) (deck 0 (v t)) = _
    rw [h0]
    rfl
  have haoff : a.offset = -(θ i) * chi k := by
    show -(θ i) * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = -(θ i) * chi k
    simp [Seed.σ, Seed.flow]
  obtain ⟨haL, haLn⟩ := N27_1.LiveSecants.logSecants_spec_of hJo hJne hJd hvc hvi hvlim
  obtain ⟨A, hA⟩ : ∃ A : Launch, A = ⟨Word.bare, Φ c (a.piece u τ), Classical.choose
    (hΦ c a r u τ σ hC)⟩ := ⟨_, rfl⟩
  have hchart : SlitChartOf c A a u τ := hA ▸ Classical.choose_spec (hΦ c a r u τ σ hC)
  have hemb : A.embed = Φ c (a.piece u τ) := by rw [hA]
  obtain ⟨g, j, ρ, hfl, hpin⟩ := flank_pinned hk hchart hC (hc.2 i) haoff hgT (hadm i n) hUc
    hηc hn hXr hpos harc (v := v) (J := J) (aL := logSecants J v) hJd hsample.1.2.2.1
    (⟨n, hn⟩ : σ ∈ J) (hvtip τ le_rfl) hexp hvc hvlim haL haLn haarg
  rw [hemb] at hfl hpin
  have hex' : ∃ β, Pinned k (localCoord (Φ c (datum k a u τ).1)) (datum k a u τ).2 β :=
    ⟨_, hpin⟩
  have hαe : α c (datum k a u τ) = Classical.choose hex' := by
    simp only [hα]
    exact dif_pos hex'
  have huniq := pinned_unique hpin (Classical.choose_spec hex')
  refine ⟨g, j, ρ, hfl, fun w hw => ?_⟩
  rw [hαe, ← huniq hw]
  ring

end IGBlueprint.Lib.N27_3
