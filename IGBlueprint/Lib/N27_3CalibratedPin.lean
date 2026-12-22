import IGBlueprint.Lib.N27_3SlitChartDefs
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N27_1LiftComp
import IGBlueprint.Lib.N27_3_SlitRead

/-! Node 27.3, `calibrated`: the lift of a slit chart is determined by the datum, and the
boundary behaviour of a slit chart near its tip. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- The closed upper half disc. -/
def calK (δ : ℝ) : Set ℂ := closedBall (0 : ℂ) δ ∩ {w | 0 ≤ w.im}

/-- The open upper half disc. -/
def calH (δ : ℝ) : Set ℂ := H ∩ ball (0 : ℂ) δ

lemma calH_subset_calK (δ : ℝ) : calH δ ⊆ calK δ := by
  rintro w ⟨h1, h2⟩
  have h : 0 < w.im := h1
  exact ⟨ball_subset_closedBall h2, show 0 ≤ w.im from h.le⟩

lemma calH_isOpen (δ : ℝ) : IsOpen (calH δ) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

lemma calH_convex (δ : ℝ) : Convex ℝ (calH δ) :=
  (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

lemma calK_convex (δ : ℝ) : Convex ℝ (calK δ) :=
  (convex_closedBall _ _).inter (convex_halfSpace_im_ge 0)

lemma calH_mem_half {δ : ℝ} (hδ : 0 < δ) : ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ calH δ := by
  constructor
  · show 0 < (((δ / 2 : ℝ) : ℂ) * Complex.I).im
    simp [hδ]
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith

lemma real_mem_calK {δ t : ℝ} (ht : |t| ≤ δ) : (t : ℂ) ∈ calK δ :=
  ⟨by rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs], by simp⟩

lemma calH_mono {δ δ' : ℝ} (h : δ ≤ δ') : calH δ ⊆ calH δ' :=
  inter_subset_inter_right _ (ball_subset_ball h)

lemma calK_mono {δ δ' : ℝ} (h : δ ≤ δ') : calK δ ⊆ calK δ' :=
  inter_subset_inter_left _ (closedBall_subset_closedBall h)

lemma cis_of_argOf {x : ℝ} {q : ℂ} (h : ArgOf x q) : cis x = q / (‖q‖ : ℂ) := by
  have hn : (‖q‖ : ℂ) ≠ 0 := by simpa using h.1
  rw [eq_div_iff hn, mul_comm]
  exact h.2.symm

lemma argOf_one_iff {x : ℝ} : ArgOf x 1 ↔ cis x = 1 := by
  simp [ArgOf, eq_comm]

lemma argOf_sub_one {x y : ℝ} {q : ℂ} (hx : ArgOf x q) (hy : ArgOf y q) : ArgOf (x - y) 1 := by
  rw [argOf_one_iff]
  have h : cis (x - y) * cis y = cis x := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : cis x = cis y := by rw [cis_of_argOf hx, cis_of_argOf hy]
  have h0 : cis y ≠ 0 := Complex.exp_ne_zero _
  rw [h2] at h
  exact mul_right_cancel₀ h0 (h.trans (one_mul _).symm)

/-- The datum determines the lift `β` of the chart: a continuous secant argument on the half
disc whose diagonal is `β` and whose boundary values at real points are those of the datum. -/
def Pinned (k : ℝ) (F : ℂ → ℂ) (Δ : Set (ℂ × ℂ × ℝ)) (β : ℂ → ℝ) : Prop :=
  ∃ b : ℝ, Lift H F (fun w => β w + b) ∧ ∃ δ > (0 : ℝ), ∃ T : ℂ × ℂ → ℝ,
    ContinuousOn T (calK δ ×ˢ calH δ) ∧
    (∀ ζ ∈ calK δ, ∀ z ∈ calH δ, ζ ≠ z → ArgOf (T (ζ, z) + b) ((F z - F ζ) / (z - ζ))) ∧
    (∀ z ∈ calH δ, T (z, z) = β z) ∧
    ∀ t ∈ Ioo (0 : ℝ) δ, (∃ c, (F t, F 0, c) ∈ Δ) ∧ ∀ c, (F t, F 0, c) ∈ Δ →
      Tendsto (fun z : ℂ => T ((t : ℂ), z) + (z - t).arg) (𝓝[H] (0 : ℂ)) (𝓝 (c / chi k))

lemma pin_neBot_nhdsWithin_H {t : ℝ} : (𝓝[H] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h : closure H = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOf_lt_im 0
  rw [h]
  simp

theorem pinned_unique {k : ℝ} {F : ℂ → ℂ} {Δ : Set (ℂ × ℂ × ℝ)} {β₁ β₂ : ℂ → ℝ}
    (h₁ : Pinned k F Δ β₁) (h₂ : Pinned k F Δ β₂) : EqOn β₁ β₂ H := by
  obtain ⟨b₁, hl₁, δ₁, hδ₁, T₁, hc₁, ha₁, hd₁, ht₁⟩ := h₁
  obtain ⟨b₂, hl₂, δ₂, hδ₂, T₂, hc₂, ha₂, hd₂, ht₂⟩ := h₂
  have hHp : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  set κ : ℝ := β₁ Complex.I - β₂ Complex.I with hκ
  have hdiff : ∀ z ∈ H, β₁ z - β₂ z = κ := by
    intro z hz
    have h := N27_1.LiftComp.lift_sub_const hHp hl₁ hl₂ hI hz
    rw [hκ]
    linarith
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hs₁ : calK δ ×ˢ calH δ ⊆ calK δ₁ ×ˢ calH δ₁ :=
    prod_mono (calK_mono (min_le_left _ _)) (calH_mono (min_le_left _ _))
  have hs₂ : calK δ ×ˢ calH δ ⊆ calK δ₂ ×ˢ calH δ₂ :=
    prod_mono (calK_mono (min_le_right _ _)) (calH_mono (min_le_right _ _))
  set D : ℂ × ℂ → ℝ := fun x => (T₁ x + b₁) - (T₂ x + b₂) with hD
  have hDc : ContinuousOn D (calK δ ×ˢ calH δ) :=
    ((hc₁.mono hs₁).add continuousOn_const).sub ((hc₂.mono hs₂).add continuousOn_const)
  have hDarg : ∀ x ∈ calK δ ×ˢ calH δ, ArgOf (D x) 1 := by
    have hoff : ∀ x ∈ calK δ ×ˢ calH δ, x.1 ≠ x.2 → ArgOf (D x) 1 := by
      rintro ⟨ζ, z⟩ hx hne
      exact argOf_sub_one (ha₁ ζ (hs₁ hx).1 z (hs₁ hx).2 hne) (ha₂ ζ (hs₂ hx).1 z (hs₂ hx).2 hne)
    rintro ⟨ζ, z⟩ hx
    by_cases hne : ζ = z
    · subst hne
      have hz : ζ ∈ calH δ := hx.2
      have hnb : (𝓝[calH δ ∩ {ζ}ᶜ] ζ).NeBot := by
        rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds ((calH_isOpen δ).mem_nhds hz))]
        infer_instance
      have hmap : Tendsto (fun w : ℂ => (w, ζ)) (𝓝[calH δ ∩ {ζ}ᶜ] ζ)
          (𝓝[calK δ ×ˢ calH δ] (ζ, ζ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          exact ⟨calH_subset_calK δ hw.1, hz⟩
      have hcis : Continuous fun x : ℝ => cis x := by
        unfold cis
        fun_prop
      have h1 : Tendsto (fun w => cis (D (w, ζ))) (𝓝[calH δ ∩ {ζ}ᶜ] ζ) (𝓝 (cis (D (ζ, ζ)))) :=
        (hcis.tendsto _).comp ((hDc (ζ, ζ) hx).tendsto.comp hmap)
      have h2 : Tendsto (fun w => cis (D (w, ζ))) (𝓝[calH δ ∩ {ζ}ᶜ] ζ) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (argOf_one_iff.1 (hoff (w, ζ) ⟨calH_subset_calK δ hw.1, hz⟩ hw.2)).symm
      exact argOf_one_iff.2 (tendsto_nhds_unique h1 h2)
    · exact hoff _ hx hne
  have hDdiag : ∀ z ∈ calH δ, D (z, z) = κ + b₁ - b₂ := by
    intro z hz
    have h1 := hd₁ z (calH_mono (min_le_left _ _) hz)
    have h2 := hd₂ z (calH_mono (min_le_right _ _) hz)
    have h3 := hdiff z hz.1
    show (T₁ (z, z) + b₁) - (T₂ (z, z) + b₂) = _
    rw [h1, h2]
    linarith
  set z₀ : ℂ := ((δ / 2 : ℝ) : ℂ) * Complex.I with hz₀def
  have hz₀ : z₀ ∈ calH δ := calH_mem_half hδ
  have hx₀ : (z₀, z₀) ∈ calK δ ×ˢ calH δ := ⟨calH_subset_calK δ hz₀, hz₀⟩
  have hconst : EqOn D (fun _ => κ + b₁ - b₂) (calK δ ×ˢ calH δ) := by
    refine N5_3LiftBase.arg_lifts_eqOn (f := fun _ => (1 : ℂ))
      (((calK_convex δ).prod (calH_convex δ)).isPreconnected) hDc continuousOn_const hDarg
      (fun _ _ => ?_) hx₀ (hDdiag z₀ hz₀)
    have h := hDarg _ hx₀
    rwa [hDdiag z₀ hz₀] at h
  set t : ℝ := δ / 2 with htdef
  have ht0 : 0 < t := by positivity
  have htδ : t < δ := half_lt_self hδ
  have htI₁ : t ∈ Ioo (0 : ℝ) δ₁ := ⟨ht0, htδ.trans_le (min_le_left _ _)⟩
  have htI₂ : t ∈ Ioo (0 : ℝ) δ₂ := ⟨ht0, htδ.trans_le (min_le_right _ _)⟩
  obtain ⟨c, hc⟩ := (ht₁ t htI₁).1
  have hl1 := (ht₁ t htI₁).2 c hc
  have hl2 := (ht₂ t htI₂).2 c hc
  have hsub := hl1.sub hl2
  rw [sub_self] at hsub
  have hev : ∀ᶠ z in 𝓝[H] (0 : ℂ), (T₁ ((t : ℂ), z) + (z - t).arg)
      - (T₂ ((t : ℂ), z) + (z - t).arg) = κ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hδ)]
      with z hz hzb
    have hx : ((t : ℂ), z) ∈ calK δ ×ˢ calH δ :=
      ⟨real_mem_calK (by rw [abs_of_pos ht0]; exact htδ.le), hz, hzb⟩
    have h : (T₁ ((t : ℂ), z) + b₁) - (T₂ ((t : ℂ), z) + b₂) = κ + b₁ - b₂ := hconst hx
    linarith
  have h0 : (𝓝[H] (0 : ℂ)).NeBot := by
    simpa using pin_neBot_nhdsWithin_H (t := 0)
  have hκ0 : κ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun z hz => hz.symm)) hsub
  intro z hz
  have h := hdiff z hz
  rw [hκ0] at h
  linarith

/-! ### The boundary behaviour of a slit chart near its tip -/

lemma mem_of_mem_closure_comp {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {F : Set X} (hF : IsOpen F) {x y : X} (hx : x ∈ closure (connectedComponentIn F y))
    (hxF : x ∈ F) : x ∈ connectedComponentIn F y := by
  have ho : IsOpen (connectedComponentIn F x) := hF.connectedComponentIn
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hx _ ho (mem_connectedComponentIn hxF)
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
  exact mem_connectedComponentIn hxF

variable {c : SlitCode} {A : Launch} {a : Passage} {r : ℚ} {u τ σ : ℝ}

/-- What the boundary analysis of a slit chart gives near the tip. -/
structure NearTip (c : SlitCode) (A : Launch) (a : Passage) (u τ δ : ℝ) : Prop where
  pos : 0 < δ
  cont : ContinuousOn (localCoord A.embed) (calK δ)
  out : ∀ x ∈ calK δ, localCoord A.embed x ∈ c.out.disk
  real : ∀ t : ℝ, |t| ≤ δ → localCoord A.embed t ∈ a.pos '' Icc u τ
  zero : localCoord A.embed 0 = a.pos τ
  ne : ∀ ζ ∈ calK δ, ∀ z ∈ calH δ, ζ ≠ z → localCoord A.embed z ≠ localCoord A.embed ζ
  tip : ∀ t : ℝ, |t| ≤ δ → t ≠ 0 → localCoord A.embed t ≠ localCoord A.embed 0

lemma chart_deriv_ne (hA : SlitChartOf c A a u τ) :
    ∀ w ∈ H, deriv (localCoord A.embed) w ≠ 0 := by
  obtain ⟨b, hb⟩ := hA.lift
  exact fun w hw => (hb.2 w hw).1

lemma chart_analytic (hA : SlitChartOf c A a u τ) {w : ℂ} (hw : w ∈ H) :
    AnalyticAt ℂ (localCoord A.embed) w :=
  hA.holo.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw)

lemma chart_map_nhds (hA : SlitChartOf c A a u τ) {w : ℂ} (hw : w ∈ H) :
    Filter.map (localCoord A.embed) (𝓝 w) = 𝓝 (localCoord A.embed w) :=
  (chart_analytic hA hw).hasStrictDerivAt.map_nhds_eq (chart_deriv_ne hA w hw)

lemma chart_value (hA : SlitChartOf c A a u τ) : localCoord A.embed 0 = a.pos τ := by
  show value (A.embed (pt 0)) = a.pos τ
  rw [hA.zero]
  rfl

theorem near_tip (hA : SlitChartOf c A a u τ) (hC : Cut a c r u τ σ) :
    ∃ δ, NearTip c A a u τ δ := by
  set F := localCoord A.embed with hF
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hτD : a.pos τ ∈ c.out.disk := hC.outer τ ⟨le_rfl, hC.τσ⟩
  have hF0 : F 0 = a.pos τ := chart_value hA
  have huτ : u ≤ τ := (hC.ur.trans hC.rτ).le
  -- a half disc mapped into the outer disk
  have hopen : IsOpen (pt '' c.out.disk) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hev : ∀ᶠ x in 𝓝 (0 : ℂ), 0 ≤ x.im → A.embed (pt x) ∈ pt '' c.out.disk := by
    have hcw : ContinuousWithinAt (fun x => A.embed (pt x)) {w : ℂ | 0 ≤ w.im} 0 :=
      (hA.cont (pt 0) (pt_mem_closure_half le_rfl)).comp hpt.continuousWithinAt
        (fun w hw => pt_mem_closure_half hw)
    have h0 : A.embed (pt 0) ∈ pt '' c.out.disk := by
      rw [hA.zero]; exact mem_image_of_mem _ hτD
    have := hcw.preimage_mem_nhdsWithin (hopen.mem_nhds h0)
    exact eventually_nhdsWithin_iff.1 this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hin : ∀ x ∈ calK δ, A.embed (pt x) = pt (F x) ∧ F x ∈ c.out.disk := by
    intro x hx
    have hxn : ‖x‖ ≤ δ := by simpa using hx.1
    have hd : dist x 0 < ε := by rw [dist_zero_right]; linarith [half_lt_self hε]
    obtain ⟨y, hy, hxy⟩ := hball hd hx.2
    have hFx : F x = y := by
      show value (A.embed (pt x)) = y
      rw [← hxy]; rfl
    exact ⟨by rw [hFx, hxy], hFx ▸ hy⟩
  have hcont : ContinuousOn F (calK δ) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    refine ContinuousOn.congr (f := fun x => A.embed (pt x)) ?_ (fun x hx => (hin x hx).1.symm)
    exact hA.cont.comp hpt.continuousOn (fun x hx => pt_mem_closure_half hx.2)
  set K := a.pos '' Icc u τ with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn
    (hC.cont.mono (Icc_subset_Icc_right hC.τσ.le))
  have hDK : IsOpen (c.out.disk \ K) := isOpen_ball.sdiff hKc.isClosed
  have hFH : ∀ w ∈ H, F w ∈ c.dom K := fun w hw => hA.bij.mapsTo hw
  have hFHK : ∀ w ∈ H, F w ∈ c.out.disk \ K := fun w hw =>
    connectedComponentIn_subset _ _ (hFH w hw)
  -- real points go to the slit
  have hreal : ∀ t : ℝ, |t| < δ → F t ∈ K := by
    intro t ht
    have htK : (t : ℂ) ∈ calK δ := real_mem_calK ht.le
    by_contra hnot
    have hD : F t ∈ c.out.disk \ K := ⟨(hin _ htK).2, hnot⟩
    have hle : 𝓝[H] (t : ℂ) ≤ 𝓝[calK δ] (t : ℂ) := by
      refine nhdsWithin_le_of_mem ?_
      have hb : ball (0 : ℂ) δ ∈ 𝓝 (t : ℂ) := by
        refine isOpen_ball.mem_nhds ?_
        rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb] with w hw hwb
      exact calH_subset_calK δ ⟨hw, hwb⟩
    have htend : Tendsto F (𝓝[H] (t : ℂ)) (𝓝 (F t)) := (hcont _ htK).tendsto.mono_left hle
    haveI := pin_neBot_nhdsWithin_H (t := t)
    have hcl : F t ∈ closure (c.dom K) :=
      mem_closure_of_tendsto htend (eventually_nhdsWithin_of_forall hFH)
    have hdom : F t ∈ c.dom K := mem_of_mem_closure_comp hDK hcl hD
    obtain ⟨w₀, hw₀, hFw₀⟩ := hA.bij.surjOn hdom
    have hw₀t : w₀ ≠ (t : ℂ) := by
      intro h
      have h' : 0 < w₀.im := hw₀
      rw [h] at h'
      simp at h'
    have hr : 0 < dist w₀ (t : ℂ) / 2 := by
      have := dist_pos.2 hw₀t
      positivity
    have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    have hV : F '' (ball w₀ (dist w₀ (t : ℂ) / 2) ∩ H) ∈ 𝓝 (F t) := by
      rw [← hFw₀, ← chart_map_nhds hA hw₀]
      exact image_mem_map (inter_mem (ball_mem_nhds _ hr) (hHo.mem_nhds hw₀))
    have h1 : ∀ᶠ z in 𝓝[H] (t : ℂ), F z ∈ F '' (ball w₀ (dist w₀ (t : ℂ) / 2) ∩ H) :=
      htend.eventually hV
    have h2 : ∀ᶠ z in 𝓝[H] (t : ℂ), z ∈ ball (t : ℂ) (dist w₀ (t : ℂ) / 2) :=
      nhdsWithin_le_nhds (ball_mem_nhds _ hr)
    obtain ⟨z, ⟨⟨v, hv, hvz⟩, hzb⟩, hzH⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hvz' : v = z := hA.bij.injOn hv.2 hzH hvz
    subst hvz'
    have h3 := dist_triangle w₀ v (t : ℂ)
    have h4 : dist v w₀ < dist w₀ (t : ℂ) / 2 := hv.1
    have h5 : dist v (t : ℂ) < dist w₀ (t : ℂ) / 2 := hzb
    rw [dist_comm w₀ v] at h3
    linarith
  set δ' := δ / 2 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'δ : δ' < δ := half_lt_self hδ
  have hsub : calK δ' ⊆ calK δ := calK_mono hδ'δ.le
  refine ⟨δ', hδ'0, hcont.mono hsub, fun x hx => (hin x (hsub hx)).2,
    fun t ht => hreal t (ht.trans_lt hδ'δ), hF0, ?_, ?_⟩
  · intro ζ hζ z hz hne heq
    by_cases hζH : ζ ∈ H
    · exact hne (hA.bij.injOn hζH hz.1 heq.symm)
    · have hζ0 : ζ.im = 0 := le_antisymm (not_lt.1 hζH) hζ.2
      have hζr : ((ζ.re : ℝ) : ℂ) = ζ := Complex.ext (by simp) (by simp [hζ0])
      have hζn : |ζ.re| < δ := by
        have h1 : ‖ζ‖ ≤ δ' := by simpa using hζ.1
        exact (Complex.abs_re_le_norm ζ).trans_lt (h1.trans_lt hδ'δ)
      have h := hreal ζ.re hζn
      rw [hζr] at h
      change F z = F ζ at heq
      exact (hFHK z hz.1).2 (heq ▸ h)
  · intro t ht ht0 heq
    have htK : (t : ℂ) ∈ calK δ := real_mem_calK (ht.trans hδ'δ.le)
    have h1 : A.embed (pt t) = pt (a.pos τ) := by
      rw [(hin _ htK).1]
      change F t = F 0 at heq
      rw [heq, hF0]
    have h2 := hA.tipOnly (pt t) (pt_mem_closure_half (by simp)) h1
    exact ht0 (by exact_mod_cast OnePoint.coe_injective h2)

/-- The preimage in the chart of the passage just after the tip. -/
theorem preimage_curve (hA : SlitChartOf c A a u τ) (hC : Cut a c r u τ σ) {r₁ : ℝ}
    (hτr : τ < r₁) (hr : r₁ < σ) :
    ∃ p : ℝ → ℂ, p τ = 0 ∧ ContinuousOn p (Icc τ r₁) ∧
      (∀ t ∈ Ioc τ r₁, p t ∈ H ∧ localCoord A.embed (p t) = a.pos t) ∧
      Tendsto p (𝓝[>] τ) (𝓝 0) := by
  set F := localCoord A.embed with hF
  have hpt : Continuous pt := OnePoint.continuous_coe
  have huτ : u < τ := hC.ur.trans hC.rτ
  have hex : ∀ t ∈ Ioo τ σ, ∃ w ∈ H, F w = a.pos t := fun t ht =>
    hA.bij.surjOn (hC.after (mem_image_of_mem _ ht))
  set p : ℝ → ℂ := fun t => if t = τ then 0 else Function.invFunOn F H (a.pos t) with hp
  have hpτ : p τ = 0 := by simp [hp]
  have hpv : ∀ t ∈ Ioo τ σ, p t ∈ H ∧ F (p t) = a.pos t := by
    intro t ht
    have h : p t = Function.invFunOn F H (a.pos t) := by simp [hp, ht.1.ne']
    rw [h]
    exact Function.invFunOn_pos (hex t ht)
  have hposc : ∀ t ∈ Ioo u σ, ContinuousAt a.pos t := fun t ht =>
    hC.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  -- the limit at the tip
  have hlim : Tendsto p (𝓝[>] τ) (𝓝 0) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
    show Tendsto (fun t => pt (p t)) (𝓝[>] τ) (𝓝 (pt 0))
    have hIoo : ∀ᶠ t in 𝓝[>] τ, t ∈ Ioo τ σ := Ioo_mem_nhdsGT hC.τσ
    refine (isClosed_closure (s := half)).isCompact.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
    · exact hIoo.mono fun t ht => pt_mem_closure_half (le_of_lt (hpv t ht).1)
    · intro x hx hcl
      refine hA.tipOnly x hx ?_
      have h1 : MapClusterPt (A.embed x) (𝓝[>] τ) (A.embed ∘ fun t => pt (p t)) := by
        have hxc : Tendsto A.embed (𝓝[closure half] x) (𝓝 (A.embed x)) := hA.cont x hx
        have h2 : ClusterPt x (Filter.map (fun t => pt (p t)) (𝓝[>] τ)) := hcl
        have h3 : ClusterPt x (𝓝[closure half] x ⊓ Filter.map (fun t => pt (p t)) (𝓝[>] τ)) := by
          have hmem : closure half ∈ Filter.map (fun t => pt (p t)) (𝓝[>] τ) :=
            hIoo.mono fun t ht => pt_mem_closure_half (le_of_lt (hpv t ht).1)
          unfold ClusterPt at h2 ⊢
          rw [nhdsWithin, inf_assoc, inf_of_le_right (le_principal_iff.2 hmem), ← inf_assoc,
            inf_idem]
          exact h2
        have h4 : NeBot (𝓝[closure half] x ⊓ Filter.map (fun t => pt (p t)) (𝓝[>] τ)) :=
          h3.neBot.mono inf_le_right
        have h5 : NeBot (𝓝 (A.embed x) ⊓ Filter.map A.embed
            (Filter.map (fun t => pt (p t)) (𝓝[>] τ))) := by
          refine (h4.map A.embed).mono (le_inf ?_ (map_mono inf_le_right))
          exact (map_mono inf_le_left).trans hxc
        exact h5
      have h6 : Tendsto (A.embed ∘ fun t => pt (p t)) (𝓝[>] τ) (𝓝 (pt (a.pos τ))) := by
        have h7 : Tendsto (fun t => pt (a.pos t)) (𝓝[>] τ) (𝓝 (pt (a.pos τ))) :=
          (hpt.tendsto _).comp ((hposc τ ⟨huτ, hC.τσ⟩).tendsto.mono_left nhdsWithin_le_nhds)
        refine h7.congr' (hIoo.mono fun t ht => ?_)
        show pt (a.pos t) = A.embed (pt (p t))
        rw [hA.fin _ (hpv t ht).1, ← hF, (hpv t ht).2]
      exact eq_of_nhds_neBot (h1.clusterPt.neBot.mono (inf_le_inf_left _ h6))
  -- continuity
  have hcont : ∀ t ∈ Ioo τ σ, ContinuousAt p t := by
    intro t ht
    have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    refine (nhds_basis_opens (p t)).tendsto_right_iff.2 fun V hV => ?_
    have hVH : F '' (V ∩ H) ∈ 𝓝 (a.pos t) := by
      rw [← (hpv t ht).2, ← chart_map_nhds hA (hpv t ht).1]
      exact image_mem_map (inter_mem (hV.2.mem_nhds hV.1) (hHo.mem_nhds (hpv t ht).1))
    have h1 : ∀ᶠ s in 𝓝 t, a.pos s ∈ F '' (V ∩ H) :=
      (hposc t ⟨huτ.trans ht.1, ht.2⟩).tendsto.eventually hVH
    filter_upwards [h1, Ioo_mem_nhds ht.1 ht.2] with s hs hsI
    obtain ⟨w, hw, hws⟩ := hs
    have : p s = w := hA.bij.injOn (hpv s hsI).1 hw.2 ((hpv s hsI).2.trans hws.symm)
    exact this ▸ hw.1
  refine ⟨p, hpτ, ?_, fun t ht => hpv t ⟨ht.1, ht.2.trans_lt hr⟩, hlim⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    have h1 : ContinuousWithinAt p (Ioi τ) τ := by
      show Tendsto p (𝓝[>] τ) (𝓝 (p τ))
      rw [hpτ]; exact hlim
    exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
  · exact (hcont t ⟨h, ht.2.trans_lt hr⟩).continuousWithinAt

end IGBlueprint.Lib.N27_3
