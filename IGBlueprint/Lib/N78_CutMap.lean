import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.N78_RingMap
import IGBlueprint.Lib.N17_2Window

/-! Node 78.1, the map of an annular cut: if the stub lies in the outer region and the disc minus
    its
chart image is a round ring, then `AnnularCut.map` is the outer disk chart composed with the ring
map which fixes `1`, and `fits` holds. -/

noncomputable section

namespace IGBlueprint.Lib.N78_CutMap
open IGBlueprint Set Metric Complex Filter Topology
open IGBlueprint.Lib.GrownRing IGBlueprint.Lib.N78_RingMap
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-- The stub with its holes, seen from the pole. -/
def stubFill (S : Curve) : Set Sph := (connectedComponentIn S.traceᶜ pole)ᶜ

/-- The stub with its holes, in the outer disk coordinate. -/
def chartSet (M : OuterObservation) (S : Curve) : Set ℂ :=
  {u | u ∈ ball (0 : ℂ) 1 ∧ M.diskChart (pt u) ∈ stubFill S}

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

theorem isClosed_stubFill (S : Curve) : IsClosed (stubFill S) := by
  have h : IsClosed S.trace := (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run
      S)).isClosed
  exact (h.isOpen_compl.connectedComponentIn).isClosed_compl

variable {M : OuterObservation} {S : Curve}

theorem chart_extended (hM : M.good) : Extended M.diskChart disc M.region := hM.2.2.2.1

theorem pole_notMem_region (hM : M.good) : pole ∉ M.region := by
  intro h
  refine (connectedComponentIn_subset _ _ h) (Or.inl ?_)
  exact ⟨1, unitInterval.one_mem, hM.1⟩

theorem chart_mem (hM : M.good) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : M.diskChart (pt u) ∈ M.region :=
  (chart_extended hM).1.2.2.1.mapsTo (mem_image_of_mem _ hu)

theorem chart_ne (hM : M.good) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : M.diskChart (pt u) ≠ pole :=
  fun h => pole_notMem_region hM (h ▸ chart_mem hM hu)

theorem chart_inj (hM : M.good) : InjOn (fun u => M.diskChart (pt u)) (ball 0 1) :=
    fun x hx y hy h =>
  OnePoint.coe_injective ((chart_extended hM).1.2.2.1.injOn (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy) h)

theorem chart_inverse (hM : M.good) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    InverseOn M.diskChart disc (M.diskChart (pt u)) = pt u := by
  have h : ∃ x, x ∈ disc ∧ M.diskChart x = M.diskChart (pt u) := ⟨pt u, mem_image_of_mem _ hu, rfl⟩
  have := Classical.epsilon_spec h
  exact (chart_extended hM).1.2.2.1.injOn this.1 (mem_image_of_mem _ hu) this.2

theorem image_chart (hM : M.good) (hF : stubFill S ⊆ M.region) :
    (fun u => M.diskChart (pt u)) '' (ball 0 1 \ chartSet M S) = M.region \ stubFill S := by
  apply Subset.antisymm
  · rintro _ ⟨u, ⟨hu, huK⟩, rfl⟩
    exact ⟨chart_mem hM hu, fun h => huK ⟨hu, h⟩⟩
  · rintro x ⟨hx, hxF⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := (chart_extended hM).1.2.2.1.surjOn hx
    exact ⟨u, ⟨hu, fun h => hxF h.2⟩, rfl⟩

theorem closure_ring {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : closure (pt '' Ann r 1) = pt '' cAnn r :=
    by
  have hc : IsCompact (cAnn r) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) ?_
    exact fun z hz => mem_closedBall_zero_iff.2 hz.2
  refine Subset.antisymm (closure_minimal (image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
    (hc.image OnePoint.continuous_coe).isClosed) ?_
  exact (image_mono (subset_closure_ann hr0 hr1)).trans
    (image_closure_subset_closure_image OnePoint.continuous_coe)

/-- The properties of the ring map used below. -/
structure RingData (K : Set ℂ) (L : ℝ) (f : ℂ → ℂ) : Prop where
  pos : 0 < L
  diff : DifferentiableOn ℂ f (Ann (Real.exp (-L)) 1)
  bij : BijOn f (Ann (Real.exp (-L)) 1) (ball 0 1 \ K)
  cont : ContinuousOn f (cAnn (Real.exp (-L)))
  circle : BijOn f (sphere 0 1) (sphere 0 1)
  one : f 1 = 1
  inner : MapsTo f (sphere 0 (Real.exp (-L))) K

variable {L : ℝ} {f : ℂ → ℂ}

theorem RingData.lt_one {K : Set ℂ} (h : RingData K L f) : Real.exp (-L) < 1 := by
  rw [Real.exp_lt_one_iff]; linarith [h.pos]

/-- The candidate for the map of the cut. -/
def cutMap (M : OuterObservation) (L : ℝ) (f : ℂ → ℂ) : SphereMap := fun x =>
  open Classical in
  if x ∈ closure (pt '' AnnularCut.ring L) then M.diskChart (pt (f (value x))) else pole

theorem cutMap_pt {z : ℂ} (hz : z ∈ Ann (Real.exp (-L)) 1) : cutMap M L f (pt z) = M.diskChart
    (pt (f z)) :=
  if_pos (subset_closure (mem_image_of_mem _ hz))

theorem cutMap_extended (hM : M.good) (hF : stubFill S ⊆ M.region) (h : RingData (chartSet M S) L f)
    :
    Extended (cutMap M L f) (pt '' Ann (Real.exp (-L)) 1) (M.region \ stubFill S) := by
  set r := Real.exp (-L) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := h.lt_one
  have hfc : closure (pt '' AnnularCut.ring L) = pt '' cAnn r := closure_ring hr0 hr1
  have hball : ∀ z ∈ cAnn r, f z ∈ closedBall (0 : ℂ) 1 := by
    intro z hz
    have hsub : Ann r 1 ⊆ cAnn r := fun y hy => ⟨hy.1.le, hy.2.le⟩
    have : f z ∈ closure (f '' Ann r 1) :=
      ((h.cont z hz).mono hsub).mem_closure_image (subset_closure_ann hr0 hr1 hz)
    exact closure_minimal (by rw [h.bij.image_eq]; exact sdiff_subset.trans ball_subset_closedBall)
      isClosed_closedBall this
  have hcd : closure disc = pt '' closedBall (0 : ℂ) 1 := by
    have hD : D = ball (0 : ℂ) 1 := rfl
    refine Subset.antisymm (closure_minimal (image_mono (hD ▸ ball_subset_closedBall))
      ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed) ?_
    rw [disc, hD, ← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hcont : ContinuousOn (cutMap M L f) (closure (pt '' Ann r 1)) := by
    have hfc' : closure (pt '' Ann r 1) = pt '' cAnn r := closure_ring hr0 hr1
    have h1 : ContinuousOn (fun z => cutMap M L f (pt z)) (cAnn r) := by
      have h2 : ContinuousOn (fun z => M.diskChart (pt (f z))) (cAnn r) :=
        (chart_extended hM).2.comp (OnePoint.continuous_coe.comp_continuousOn h.cont) fun z hz =>
          hcd ▸ mem_image_of_mem _ (hball z hz)
      refine h2.congr fun z hz => if_pos ?_
      rw [hfc]; exact mem_image_of_mem _ hz
    rw [hfc']
    have hc : IsCompact (cAnn r) := by
      refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)) ?_
      exact fun z hz => mem_closedBall_zero_iff.2 hz.2
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hval : ContinuousOn (fun y : Sph => value y) (pt '' cAnn r) := by
      rintro _ ⟨w, -, rfl⟩
      exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff.1
        (show ContinuousAt ((fun y : Sph => value y) ∘ pt) w from
            continuousAt_id)).continuousWithinAt
    have h3 : ContinuousOn ((fun z => cutMap M L f (pt z)) ∘ fun y : Sph =>
        value y) (pt '' cAnn r) :=
      h1.comp hval fun y hy => by obtain ⟨w, hw, rfl⟩ := hy; exact hw
    refine (h3.congr fun y hy => ?_) _ (mem_image_of_mem _ hz)
    obtain ⟨w, -, rfl⟩ := hy
    rfl
  have himg : cutMap M L f '' (pt '' Ann r 1) = M.region \ stubFill S := by
    rw [image_image, ← image_chart hM hF, ← h.bij.image_eq, image_image]
    exact image_congr fun z hz => cutMap_pt hz
  have hconn : IsConnected (pt '' Ann r 1) := by
    refine IsConnected.image ⟨?_, IGBlueprint.Lib.RingGrowth.isPreconnected_ann hr0.le⟩ _
      OnePoint.continuous_coe.continuousOn
    have hm : ‖((((r + 1) / 2 : ℝ)) : ℂ)‖ = (r + 1) / 2 := by
      rw [norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨(((r + 1) / 2 : ℝ) : ℂ), hm.symm ▸ by linarith, hm.symm ▸ by linarith⟩
  refine ⟨⟨⟨isOpen_pt (isOpen_ring r), hconn⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, hcont.mono subset_closure,
      ?_⟩, hcont⟩
  · exact (chart_extended hM).1.2.1.1.sdiff (isClosed_stubFill S)
  · exact himg ▸ hconn.image _ (hcont.mono subset_closure)
  · rw [mapsTo_iff_image_subset, himg]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [cutMap_pt hx, cutMap_pt hy] at e
    rw [h.bij.injOn hx hy (chart_inj hM (h.bij.mapsTo hx).1 (h.bij.mapsTo hy).1 e)]
  · rw [SurjOn, himg]
  · intro z hz _
    obtain ⟨w, hw, e⟩ := hz
    obtain rfl := OnePoint.coe_injective e
    have h1 : localCoord (cutMap M L f) =ᶠ[𝓝 w] fun z => localCoord M.diskChart (f z) := by
      filter_upwards [(isOpen_ring r).mem_nhds hw] with z hz
      show value (cutMap M L f (pt z)) = value (M.diskChart (pt (f z)))
      rw [cutMap_pt hz]
    have hfw := h.bij.mapsTo hw
    have h2 : DifferentiableAt ℂ (localCoord M.diskChart) (f w) :=
      (chart_extended hM).1.2.2.2.2 (f w) (mem_image_of_mem _ hfw.1) (chart_ne hM hfw.1)
    exact (h2.comp w (h.diff.differentiableAt ((isOpen_ring r).mem_nhds hw))).congr_of_eventuallyEq
        h1

/-- A point of the strip goes into the ring. -/
theorem exp_mem {w : ℂ} (hw : w.re ∈ Ioo 0 L) : Complex.exp (w - (L : ℂ)) ∈ Ann (Real.exp (-L)) 1 :=
    by
  have h : ‖Complex.exp (w - (L : ℂ))‖ = Real.exp (w.re - L) := by
    rw [Complex.norm_exp]; simp
  refine ⟨h.symm ▸ Real.exp_lt_exp.2 (by linarith [hw.1]), h.symm ▸ ?_⟩
  rw [Real.exp_lt_one_iff]; linarith [hw.2]

theorem strip_neBot (hL : 0 < L) (y : ℝ) : NeBot (𝓝[{w : ℂ | w.re ∈ Ioo 0 L}] ((L : ℂ) + y * I)) :=
    by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h : L ∈ closure (Ioo 0 L) := by
    rw [closure_Ioo hL.ne]; exact right_mem_Icc.2 hL.le
  have := map_mem_closure (f := fun t : ℝ => (t : ℂ) + y * I) (t := {w : ℂ | w.re ∈ Ioo 0 L})
    (by fun_prop) h fun t ht => by simpa using ht
  exact this

/-- The ring map read along the strip, at a point of the outer edge. -/
theorem edge_tendsto {K : Set ℂ} (h : RingData K L f) (y : ℝ) :
    Tendsto (fun w => f (Complex.exp (w - (L : ℂ)))) (𝓝[{w : ℂ | w.re ∈ Ioo 0 L}] ((L : ℂ) + y * I))
      (𝓝 (f (cis y))) := by
  have hc : cis y ∈ cAnn (Real.exp (-L)) := by
    have : ‖cis y‖ = 1 := norm_exp_ofReal_mul_I y
    exact ⟨this.symm ▸ h.lt_one.le, this.le⟩
  have h1 : Tendsto (fun w => Complex.exp (w - (L : ℂ)))
      (𝓝[{w : ℂ | w.re ∈ Ioo 0 L}] ((L : ℂ) + y * I))
      (𝓝[cAnn (Real.exp (-L))] (cis y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw =>
      ⟨(exp_mem hw).1.le, (exp_mem hw).2.le⟩⟩
    have : cis y = Complex.exp ((L : ℂ) + y * I - L) := by
      rw [add_sub_cancel_left]; rfl
    rw [this]
    exact ((by fun_prop : Continuous fun w : ℂ => Complex.exp (w - (L : ℂ))).tendsto _).mono_left
      nhdsWithin_le_nhds
  exact (h.cont _ hc).tendsto.comp h1

theorem value_inverse (g : SphereMap) (x : Sph) (hx : x ≠ pole) :
    localCoord g (value x) = value (g x) := by
  show value (g (pt (value x))) = value (g x)
  rw [pt_value hx]

/-- Two maps with the three properties by which `map` is chosen are equal. -/
theorem cutMap_unique (hM : M.good) (hF : stubFill S ⊆ M.region) (h : RingData (chartSet M S) L f)
    {Φ : SphereMap} (h1 : Extended Φ (pt '' Ann (Real.exp (-L)) 1) (M.region \ stubFill S))
    (h2 : Tendsto (fun w : ℂ => localCoord (InverseOn M.diskChart disc)
        (value (Φ (pt (Complex.exp (w - (L : ℂ)))))))
      (𝓝[{w : ℂ | w.re ∈ Ioo 0 L}] (L : ℂ)) (𝓝 1))
    (h3 : ∀ z ∉ closure (pt '' Ann (Real.exp (-L)) 1), Φ z = pole) : Φ = cutMap M L f := by
  set r := Real.exp (-L) with hr
  set A := Ann r 1 with hA
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := h.lt_one
  have hAo : IsOpen A := isOpen_ring r
  set f' : ℂ → ℂ := fun z => value (InverseOn M.diskChart disc (Φ (pt z))) with hf'
  have hspec : ∀ z ∈ A, f' z ∈ ball 0 1 \ chartSet M S ∧ M.diskChart (pt (f' z)) = Φ (pt z) := by
    intro z hz
    have hmem : Φ (pt z) ∈ M.region \ stubFill S := h1.1.2.2.1.mapsTo (mem_image_of_mem _ hz)
    rw [← image_chart hM hF] at hmem
    obtain ⟨u, hu, e⟩ := hmem
    have : f' z = u := by
      show value (InverseOn M.diskChart disc (Φ (pt z))) = u
      rw [← e, chart_inverse hM hu.1, value_pt]
    exact this ▸ ⟨hu, e⟩
  have hinj : InjOn f' A := by
    intro x hx y hy e
    refine OnePoint.coe_injective (h1.1.2.2.1.injOn (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
        ?_)
    have := congrArg (fun u => M.diskChart (pt u)) e
    exact (hspec x hx).2.symm.trans (this.trans (hspec y hy).2)
  have hsurj : SurjOn f' A (ball 0 1 \ chartSet M S) := by
    intro u hu
    have : M.diskChart (pt u) ∈ M.region \ stubFill S := image_chart hM hF ▸ mem_image_of_mem _ hu
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h1.1.2.2.1.surjOn this
    exact ⟨z, hz, chart_inj hM (hspec z hz).1.1 hu.1 ((hspec z hz).2.trans e)⟩
  -- the same map is holomorphic
  set k : ℂ → ℂ := fun u => value (M.diskChart (pt u)) with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := fun u hu =>
    ((chart_extended hM).1.2.2.2.2 u (mem_image_of_mem _ hu)
        (chart_ne hM hu)).differentiableWithinAt
  have hki : InjOn k (ball 0 1) := fun x hx y hy e => by
    refine chart_inj hM hx hy ?_
    have := congrArg pt e
    simpa only [hk, pt_value (chart_ne hM hx), pt_value (chart_ne hM hy)] using this
  have hfd : DifferentiableOn ℂ f' A := by
    intro z hz
    have hkz : k (f' z) = localCoord Φ z := congrArg value (hspec z hz).2
    have hne : Φ (pt z) ≠ pole := (hspec z hz).2 ▸ chart_ne hM (hspec z hz).1.1
    have hd : DifferentiableAt ℂ (localCoord Φ) z := h1.1.2.2.2.2 z (mem_image_of_mem _ hz) hne
    have hinv : DifferentiableAt ℂ (Function.invFunOn k (ball 0 1)) (localCoord Φ z) := by
      refine (differentiableOn_invFunOn isOpen_ball hkd hki).differentiableAt
        ((isOpen_image isOpen_ball hkd hki isOpen_ball Subset.rfl).mem_nhds ?_)
      exact hkz ▸ mem_image_of_mem _ (hspec z hz).1.1
    refine ((hinv.comp z hd).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hAo.mem_nhds hz] with y hy
    have hky : k (f' y) = localCoord Φ y := congrArg value (hspec y hy).2
    show f' y = Function.invFunOn k (ball 0 1) (localCoord Φ y)
    rw [← hky, hki.leftInvOn_invFunOn (hspec y hy).1.1]
  have hfb : BijOn f' A (ball 0 1 \ chartSet M S) := ⟨fun z hz => (hspec z hz).1, hinj, hsurj⟩
  -- the change of coordinate of the ring
  set g : ℂ → ℂ := fun z => Function.invFunOn f A (f' z) with hg
  have hfA : f '' A = ball 0 1 \ chartSet M S := h.bij.image_eq
  have hgspec : ∀ z ∈ A, g z ∈ A ∧ f (g z) = f' z := by
    intro z hz
    have : f' z ∈ f '' A := hfA ▸ hfb.mapsTo hz
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hgd : DifferentiableOn ℂ g A :=
    (differentiableOn_invFunOn hAo h.diff h.bij.injOn).comp hfd fun z hz => hfA ▸ hfb.mapsTo hz
  have hgi : InjOn g A := fun x hx y hy e => hinj hx hy (by
    rw [← (hgspec x hx).2, ← (hgspec y hy).2, e])
  have hgs : SurjOn g A A := by
    intro y hy
    obtain ⟨z, hz, e⟩ := hfb.surjOn (h.bij.mapsTo hy)
    exact ⟨z, hz, h.bij.injOn (hgspec z hz).1 hy ((hgspec z hz).2.trans e)⟩
  -- the limit at `1`
  have hlim : Tendsto f' (𝓝[A] 1) (𝓝 1) := by
    have hw : Tendsto (fun z : ℂ => (L : ℂ) + Complex.log z) (𝓝[A] 1)
        (𝓝[{w : ℂ | w.re ∈ Ioo 0 L}] (L : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
      · have : ContinuousAt (fun z : ℂ => (L : ℂ) + Complex.log z) 1 :=
          continuousAt_const.add (continuousAt_clog one_mem_slitPlane)
        have h0 := this.tendsto
        rw [Complex.log_one, add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · have hz0 : 0 < ‖z‖ := hr0.trans hz.1
        have h4 : -L < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hz0).2 hz.1
        have h5 : Real.log ‖z‖ < 0 := Real.log_neg hz0 hz.2
        show ((L : ℂ) + Complex.log z).re ∈ Ioo 0 L
        rw [add_re, ofReal_re, log_re]
        exact ⟨by linarith, by linarith⟩
    refine (h2.comp hw).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hr0.trans hz.1)
    have he : Complex.exp ((L : ℂ) + Complex.log z - L) = z := by
      rw [add_sub_cancel_left, Complex.exp_log hz0]
    have hne : Φ (pt z) ≠ pole := (hspec z hz).2 ▸ chart_ne hM (hspec z hz).1.1
    show localCoord (InverseOn M.diskChart disc) (value
        (Φ (pt (Complex.exp ((L : ℂ) + Complex.log z - L)))))
      = f' z
    rw [he, value_inverse _ _ hne]
  have h1A : (1 : ℂ) ∈ closure A := subset_closure_ann hr0 hr1 ⟨by rw [norm_one]; exact hr1.le,
      norm_one.le⟩
  have hNe : NeBot (𝓝[A] (1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 h1A
  -- the outer edge is kept
  have hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ A, ρ < ‖z‖ → 1 - ε < ‖g z‖ := by
    intro ε hε
    set b : ℝ := max ((1 + r) / 2) (1 - ε) with hb
    have hb1 : b < 1 := max_lt (by linarith) (by linarith)
    have hrb : r < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hbA : sphere (0 : ℂ) b ⊆ A := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨hz.symm ▸ hrb, hz.symm ▸ hb1⟩
    set C : Set ℂ := Function.invFunOn g A '' sphere 0 b with hC
    have hgA : g '' A = A := Subset.antisymm (image_subset_iff.2 fun z hz => (hgspec z hz).1) hgs
    have hCc : IsCompact C := (isCompact_sphere 0 b).image_of_continuousOn
      ((continuousOn_invFunOn hAo hgd hgi).mono (hgA.symm ▸ hbA))
    have hCA : C ⊆ ball 0 1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_ball_zero_iff.2 (Function.invFunOn_mem (s := A) (f := g) (hgs (hbA hy))).2
    obtain ⟨ρ0, hρ00, hρ01, hρ0⟩ := IGBlueprint.Lib.RingGrowth.exists_radius hCc hCA
    set ρ : ℝ := max ρ0 r with hρ
    have hρ1 : ρ < 1 := max_lt hρ01 hr1
    have hsub : Ann ρ 1 ⊆ A := fun z hz => ⟨lt_of_le_of_lt (le_max_right _ _) hz.1, hz.2⟩
    have hne : ∀ z ∈ Ann ρ 1, ‖g z‖ ≠ b := by
      intro z hz e
      have hgz : g z ∈ sphere (0 : ℂ) b := mem_sphere_zero_iff_norm.2 e
      have : z ∈ C := ⟨g z, hgz, hgi.leftInvOn_invFunOn (hsub hz)⟩
      exact absurd (mem_closedBall_zero_iff.1 (hρ0 this))
          (not_le.2 (lt_of_le_of_lt (le_max_left _ _) hz.1))
    -- some points of the collar go far out
    have hfar : ∃ z ∈ Ann ρ 1, b < ‖g z‖ := by
      set B : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ b} with hB
      have hBc : IsCompact B := by
        refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
              (isClosed_le continuous_norm continuous_const)) ?_
        exact fun z hz => mem_closedBall_zero_iff.2 (hz.2.trans hb1.le)
      have hfB : IsClosed (f '' B) :=
        (hBc.image_of_continuousOn (h.cont.mono fun z hz => ⟨hz.1, hz.2.trans hb1.le⟩)).isClosed
      have h1B : (1 : ℂ) ∉ f '' B := by
        rintro ⟨z, hz, e⟩
        have : f z ∈ ball (0 : ℂ) 1 := by
          rcases hz.1.lt_or_eq with hlt | heq
          · exact (h.bij.mapsTo (show z ∈ A from ⟨hlt, lt_of_le_of_lt hz.2 hb1⟩)).1
          · have := h.inner (mem_sphere_zero_iff_norm.2 heq.symm)
            exact this.1
        rw [e, mem_ball_zero_iff, norm_one] at this
        exact lt_irrefl _ this
      have hev : ∀ᶠ z in 𝓝[A] (1 : ℂ), f' z ∉ f '' B :=
          hlim.eventually (hfB.isOpen_compl.mem_nhds h1B)
      have hnorm : ∀ᶠ z in 𝓝[A] (1 : ℂ), ρ < ‖z‖ := nhdsWithin_le_nhds
        (continuous_norm.continuousAt.eventually (lt_mem_nhds (show ρ < ‖(1 : ℂ)‖ by
            rw [norm_one]; exact hρ1)))
      obtain ⟨z, ⟨hz1, hz2⟩, hzA⟩ := ((hev.and hnorm).and self_mem_nhdsWithin).exists
      refine ⟨z, ⟨hz2, hzA.2⟩, lt_of_not_ge fun hle => hz1 ?_⟩
      exact ⟨g z, ⟨(hgspec z hzA).1.1.le, hle⟩, (hgspec z hzA).2⟩
    refine ⟨ρ, hρ1, fun z hz hzρ => lt_of_le_of_lt (le_max_right ((1 + r) / 2) _) ?_⟩
    rw [← hb]
    by_contra hcon
    obtain ⟨z1, hz1, hz1b⟩ := hfar
    have hlt : ‖g z‖ < b := lt_of_le_of_ne (not_lt.1 hcon) (hne z ⟨hzρ, hz.2⟩)
    have hρ0' : 0 ≤ ρ := hρ00.trans (le_max_left _ _)
    obtain ⟨c, hc, hcb⟩ := (IGBlueprint.Lib.RingGrowth.isPreconnected_ann hρ0').intermediate_value
      (show z ∈ Ann ρ 1 from ⟨hzρ, hz.2⟩) hz1
      (continuous_norm.comp_continuousOn (hgd.continuousOn.mono hsub)) ⟨hlt.le, hz1b.le⟩
    exact hne c hc hcb
  obtain ⟨c, hc, hgc⟩ := (IGBlueprint.Lib.RingGrowth.goalGrow r r g hr0 hr1 hr0 hgd
    (fun z hz => (hgspec z hz).1) hout).2 rfl
  have hfc : ∀ z ∈ A, f' z = f (c * z) := fun z hz => by
    rw [← (hgspec z hz).2, hgc hz]
  have hcn : c ∈ cAnn r := ⟨hc.symm ▸ hr1.le, hc.le⟩
  have hfc1 : f c = 1 := by
    have hm : Tendsto (fun z => c * z) (𝓝[A] 1) (𝓝[cAnn r] c) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
      · have : Tendsto (fun z : ℂ => c * z) (𝓝 1) (𝓝 c) := by
          have h := (continuous_const_mul c).tendsto (1 : ℂ)
          rwa [mul_one] at h
        exact this.mono_left nhdsWithin_le_nhds
      · have : ‖c * z‖ = ‖z‖ := by rw [norm_mul, hc, one_mul]
        exact ⟨this.symm ▸ hz.1.le, this.symm ▸ hz.2.le⟩
    have h4 : Tendsto f' (𝓝[A] 1) (𝓝 (f c)) :=
      ((h.cont c hcn).tendsto.comp hm).congr' (eventually_nhdsWithin_of_forall fun z hz =>
          (hfc z hz).symm)
    exact tendsto_nhds_unique h4 hlim
  have hc1 : c = 1 := h.circle.injOn (mem_sphere_zero_iff_norm.2 hc) (by simp)
      (hfc1.trans h.one.symm)
  have heq : EqOn Φ (cutMap M L f) (pt '' A) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [cutMap_pt hz, ← (hspec z hz).2, hfc z hz, hc1, one_mul]
  have hext := cutMap_extended hM hF h
  have hclosed : EqOn Φ (cutMap M L f) (closure (pt '' A)) :=
    heq.of_subset_closure h1.2 hext.2 subset_closure Subset.rfl
  funext x
  by_cases hx : x ∈ closure (pt '' A)
  · exact hclosed hx
  · rw [h3 x hx]
    exact (if_neg hx).symm

/-- The logarithmic disk coordinate of a map with the three properties. -/
theorem diskLog_cutMap (hM : M.good) (h : RingData (chartSet M S) L f) {w : ℂ} (hw : w.re ∈ Ioo 0 L)
    :
    localCoord (InverseOn M.diskChart disc) (value (cutMap M L f (pt (Complex.exp (w - (L : ℂ))))))
      = f (Complex.exp (w - (L : ℂ))) := by
  have hz := exp_mem hw
  have hu := (h.bij.mapsTo hz).1
  rw [cutMap_pt hz, value_inverse _ _ (chart_ne hM hu), chart_inverse hM hu, value_pt]

/-- The map of the cut, its values along the strip, and `fits`. -/
theorem cut_map (hM : M.good) (hF : stubFill S ⊆ M.region) (h : RingData (chartSet M S) L f)
    (I : AnnularCut) (hIo : I.outer = M) (hIs : I.stub = S) (hIm : I.modulus = L) :
    I.map = cutMap M L f ∧ Extended I.map (pt '' AnnularCut.ring I.modulus) I.region ∧
      (∀ w ∈ I.openStrip, I.diskLog w = f (Complex.exp (w - (L : ℂ)))) ∧ I.fits := by
  obtain ⟨M', S', t, L', d, φ⟩ := I
  obtain rfl : M' = M := hIo
  obtain rfl : S' = S := hIs
  obtain rfl : L' = L := hIm
  set I : AnnularCut := ⟨M', S', t, L', d, φ⟩ with hI
  have hext : Extended (cutMap M' L' f) (pt '' AnnularCut.ring L') I.region :=
      cutMap_extended hM hF h
  have htend : Tendsto (fun w : ℂ => localCoord (InverseOn M'.diskChart disc)
      (value (cutMap M' L' f (pt (Complex.exp (w - (L' : ℂ)))))))
      (𝓝[{w : ℂ | w.re ∈ Ioo 0 L'}] (L' : ℂ)) (𝓝 1) := by
    have h0 := edge_tendsto h 0
    have e : cis 0 = 1 := by simp [cis]
    rw [e, h.one, ofReal_zero, zero_mul, add_zero] at h0
    exact h0.congr' (eventually_nhdsWithin_of_forall fun w hw => (diskLog_cutMap hM h hw).symm)
  have hpole : ∀ z ∉ closure (pt '' AnnularCut.ring L'), cutMap M' L' f z = pole := fun z hz =>
      if_neg hz
  have hspec := Classical.epsilon_spec (p := fun g : SphereMap =>
    Extended g (pt '' AnnularCut.ring I.modulus) I.region ∧
      Tendsto (fun w : ℂ => localCoord (InverseOn I.outer.diskChart disc)
          (value (g (pt (Complex.exp (w - (I.modulus : ℂ)))))))
        (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1) ∧
      ∀ z ∉ closure (pt '' AnnularCut.ring I.modulus), g z = pole) ⟨cutMap M' L' f, hext, htend,
          hpole⟩
  have hmap : I.map = cutMap M' L' f := cutMap_unique hM hF h hspec.1 hspec.2.1 hspec.2.2
  have hlog : ∀ w ∈ I.openStrip, I.diskLog w = f (Complex.exp (w - (L' : ℂ))) := by
    intro w hw
    show localCoord (InverseOn M'.diskChart disc) (value (I.map (pt (Complex.exp (w - (L' : ℂ))))))
        = _
    rw [hmap]
    exact diskLog_cutMap hM h hw
  have hedge : ∀ y : ℝ, Tendsto I.diskLog (𝓝[I.openStrip] ((L' : ℂ) + y * Complex.I))
      (𝓝 (f (cis y))) :=
    fun y => (edge_tendsto h y).congr' (eventually_nhdsWithin_of_forall fun w hw =>
        (hlog w hw).symm)
  refine ⟨hmap, hmap ▸ hext, hlog, ?_, hmap ▸ hpole, fun y hy => ?_⟩
  · have h0 := hedge 0
    have e : cis 0 = 1 := by simp [cis]
    rwa [e, h.one, ofReal_zero, zero_mul, add_zero] at h0
  -- the outer edge reads an angle in the open turn
  have hcy : cis y ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (norm_exp_ofReal_mul_I y)
  set s := f (cis y) with hs
  have hsn : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 (h.circle.mapsTo hcy)
  have hy1 : cis y ≠ 1 := by
    intro h4
    unfold cis at h4
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4
    have h7 : y = n * (2 * Real.pi) := by simpa using congrArg Complex.im hn
    have h8 : (0 : ℝ) < n := by
      have := hy.1
      rw [h7] at this
      exact (mul_pos_iff_of_pos_right (by positivity)).1 this
    have h9 : (n : ℝ) < 1 := by
      have h10 := hy.2
      unfold fullTurn at h10
      rw [h7] at h10
      exact (mul_lt_iff_lt_one_left (by positivity)).1 h10
    have h11 : (0 : ℤ) < n := by exact_mod_cast h8
    have h12 : n < (1 : ℤ) := by exact_mod_cast h9
    omega
  have hs1 : s ≠ 1 := fun e => hy1 (h.circle.injOn hcy (by simp) (e.trans h.one.symm))
  have hscis : cis (Complex.arg s) = s := by
    have := Complex.norm_mul_exp_arg_mul_I s
    rwa [hsn, ofReal_one, one_mul] at this
  have harg : Complex.arg s ≠ 0 := fun e => hs1 (by rw [← hscis, e]; simp [cis])
  have ha1 := Complex.neg_pi_lt_arg s
  have ha2 := Complex.arg_le_pi s
  have hπ := Real.pi_pos
  rcases harg.lt_or_gt with hlt | hgt
  · refine ⟨Complex.arg s + 2 * Real.pi, ⟨by linarith, by unfold fullTurn; linarith⟩, ?_⟩
    have : cis (Complex.arg s + 2 * Real.pi) = s := by
      conv_rhs => rw [← hscis]
      unfold cis
      rw [ofReal_add, add_mul, Complex.exp_add]
      have e2 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast; exact Complex.exp_two_pi_mul_I
      rw [e2, mul_one]
    rw [this]
    exact hedge y
  · refine ⟨Complex.arg s, ⟨hgt, by unfold fullTurn; linarith⟩, ?_⟩
    rw [hscis]
    exact hedge y

end IGBlueprint.Lib.N78_CutMap
