import IGBlueprint.Lib.N80_1ZClkA

/-! Taken over from the other group (`80.1/Root80C, second part.lean`, commit 2e96c945), texts and names unchanged. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QClock

open IGBlueprint IGBlueprint.QGrow IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-! ### The exterior map of a generated ray -/

def V (e : PlaneRay) (t : ℝ) : Set ℂ := {z | pt z ∈ unboundedComp (e.trace t)}

def Jm (e : PlaneRay) (t : ℝ) (z : ℂ) : ℂ := value (e.j t (pt z))

theorem pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h
  rw [← hw]
  rfl

theorem zero_trace (e : PlaneRay) (t : ℝ) : (0 : ℂ) ∈ e.trace t := mem_insert _ _

theorem trace_mono (e : PlaneRay) {s t : ℝ} (h : s ≤ t) : e.trace s ⊆ e.trace t :=
  insert_subset_insert (image_mono (Iic_subset_Iic.2 h))

theorem rd {e : PlaneRay} (hg : e.generated) (t : ℝ) : reciprocalDisk (e.trace t) t (e.inv t) :=
  ((hg t).2.2.2 t le_rfl).2.1.1

theorem trace_nontriv {e : PlaneRay} (hg : e.generated) (t : ℝ) : ∃ z ∈ e.trace t, z ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : ∀ s ≤ t, e.trace s = {0} := fun s hs =>
    Subset.antisymm (fun z hz => h z (trace_mono e hs hz)) (singleton_subset_iff.2 (zero_trace e s))
  have d1 := rd hg (t - 1)
  have d2 := rd hg t
  have e1 : e.trace (t - 1) = e.trace t := by rw [h1 _ (by linarith), h1 _ le_rfl]
  rw [e1] at d1
  have := IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (zero_trace e t) d1 d2
  linarith

theorem prefix_trace {e : PlaneRay} (hg : e.generated) (t : ℝ) : (e.prefixTo t).trace = pt '' e.trace t := by
  have hgeo := hg t
  rw [IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
    IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
  rfl

theorem pole_mem_comp (e : PlaneRay) (t : ℝ) : pole ∈ unboundedComp (e.trace t) := by
  refine mem_connectedComponentIn ?_
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem V_inj (e e' : PlaneRay) {s t : ℝ} (h : V e s = V e' t) : unboundedComp (e.trace s) = unboundedComp (e'.trace t) := by
  ext p
  by_cases hp : p = pole
  · subst hp
    exact iff_of_true (pole_mem_comp e s) (pole_mem_comp e' t)
  · rw [← pt_value hp]
    exact Set.ext_iff.1 h (value p)

theorem time_of_V {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {s t : ℝ} (h : V e s = V e' t) : s = t := by
  have d1 : reciprocalDisk (e'.trace t) s (e.inv s) := by
    have d := rd hg s
    unfold reciprocalDisk at d ⊢
    rwa [V_inj e e' h] at d
  exact IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (zero_trace e' t) d1 (rd hg' t)

/-- The exterior map and its reciprocal in coordinates. -/
structure Ext (e : PlaneRay) (t : ℝ) (k : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ k (ball 0 1)
  inj : InjOn k (ball 0 1)
  zero : k 0 = 0
  der : deriv k 0 = (Real.exp (-t) : ℂ)
  mem : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → k ζ ≠ 0 ∧ (k ζ)⁻¹ ∈ V e t ∧ Jm e t (k ζ)⁻¹ = ζ
  surj : ∀ z ∈ V e t, ∃ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 ∧ k ζ = z⁻¹ ∧ Jm e t z = ζ

theorem pt_mem_disc {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : pt ζ ∈ disc := ⟨ζ, hζ, rfl⟩

theorem inv_data {e : PlaneRay} (hg : e.generated) (t : ℝ) :
    (∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → e.inv t (pt ζ) = pt (value (e.inv t (pt ζ))) ∧
      value (e.inv t (pt ζ)) ∈ V e t ∧ value (e.inv t (pt ζ)) ≠ 0) ∧
    (∀ z ∈ V e t, ∃ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 ∧ e.inv t (pt ζ) = pt z ∧ Jm e t z = ζ) ∧
    (∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → Jm e t (value (e.inv t (pt ζ))) = ζ) := by
  have d := rd hg t
  have hu := d.1.1
  have hbij := hu.2.2.1
  have h0 := d.2.1
  have hne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → e.inv t (pt ζ) ≠ pole := by
    intro ζ hζ hζ0 h
    have := hbij.injOn (pt_mem_disc hζ) (pt_mem_disc (mem_ball_self one_pos)) (h.trans h0.symm)
    exact hζ0 (OnePoint.coe_injective this)
  have hJ : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ z, e.inv t (pt ζ) = pt z → Jm e t z = ζ := by
    intro ζ hζ z hz
    have h1 : ∃ x, x ∈ disc ∧ e.inv t x = pt z := ⟨pt ζ, pt_mem_disc hζ, hz⟩
    have h2 := Classical.epsilon_spec h1
    have h3 : e.j t (pt z) = pt ζ := hbij.injOn h2.1 (pt_mem_disc hζ) (h2.2.trans hz.symm)
    show value (e.j t (pt z)) = ζ
    rw [h3]
    rfl
  refine ⟨fun ζ hζ hζ0 => ?_, fun z hz => ?_, fun ζ hζ hζ0 => hJ ζ hζ _ (pt_value (hne ζ hζ hζ0)).symm⟩
  · have h1 := pt_value (hne ζ hζ hζ0)
    have h2 := hbij.mapsTo (pt_mem_disc hζ)
    refine ⟨h1.symm, ?_, fun h => ?_⟩
    · show pt _ ∈ unboundedComp (e.trace t)
      rwa [h1]
    · have h3 : e.inv t (pt ζ) = pt 0 := by rw [← h1, h]
      rw [h3] at h2
      exact connectedComponentIn_subset _ _ h2 (mem_image_of_mem _ (zero_trace e t))
  · obtain ⟨x, ⟨ζ, hζ, rfl⟩, hx⟩ := hbij.surjOn (show pt z ∈ unboundedComp (e.trace t) from hz)
    have hx' : e.inv t (pt ζ) = pt z := hx
    refine ⟨ζ, hζ, fun h => ?_, hx', hJ ζ hζ z hx'⟩
    rw [h, h0] at hx'
    exact OnePoint.coe_ne_infty z hx'.symm

theorem ext_data {e : PlaneRay} (hg : e.generated) (t : ℝ) : Ext e t (localCoord (invert ∘ e.inv t)) := by
  have d := rd hg t
  have hu := d.1.1
  have h0 := d.2.1
  have hder := d.2.2
  obtain ⟨h1, h2, h3⟩ := inv_data hg t
  set k := localCoord (invert ∘ e.inv t) with hk
  have hk0 : k 0 = 0 := by
    show value (invert (e.inv t (pt 0))) = 0
    rw [h0]
    rfl
  have hkz : ∀ ζ z, e.inv t (pt ζ) = pt z → z ≠ 0 → k ζ = z⁻¹ := by
    intro ζ z h hz
    show value (invert (e.inv t (pt ζ))) = z⁻¹
    rw [h]
    show value (if z = 0 then pole else pt z⁻¹) = z⁻¹
    rw [if_neg hz]
    rfl
  have hkv : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → k ζ = (value (e.inv t (pt ζ)))⁻¹ := fun ζ hζ hζ0 =>
    hkz ζ _ (h1 ζ hζ hζ0).1 (h1 ζ hζ hζ0).2.2
  have hkne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → k ζ ≠ 0 := fun ζ hζ hζ0 => by
    rw [hkv ζ hζ hζ0]
    exact inv_ne_zero (h1 ζ hζ hζ0).2.2
  have hdiff : DifferentiableOn ℂ k (ball 0 1) := by
    intro ζ hζ
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hζ0 : ζ = 0
    · subst hζ0
      refine differentiableAt_of_deriv_ne_zero ?_
      rw [hder]
      exact_mod_cast (Real.exp_pos _).ne'
    · have hne : e.inv t (pt ζ) ≠ pole := by
        rw [(h1 ζ hζ hζ0).1]
        exact OnePoint.coe_ne_infty _
      have hd := hu.2.2.2.2 ζ (pt_mem_disc hζ) hne
      refine (hd.inv (h1 ζ hζ hζ0).2.2).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hζ, isOpen_compl_singleton.mem_nhds hζ0] with x hx hx0
      exact hkv x hx hx0
  refine ⟨hdiff, ?_, hk0, hder, ?_, ?_⟩
  · intro a ha b hb hab
    by_cases ha0 : a = 0
    · by_contra hne
      have hb0 : b ≠ 0 := fun h => hne (ha0.trans h.symm)
      exact hkne b hb hb0 (by rw [← hab, ha0, hk0])
    · by_cases hb0 : b = 0
      · exact (hkne a ha ha0 (by rw [hab, hb0, hk0])).elim
      · rw [hkv a ha ha0, hkv b hb hb0] at hab
        have := inv_injective hab
        rw [← h3 a ha ha0, ← h3 b hb hb0, this]
  · intro ζ hζ hζ0
    refine ⟨hkne ζ hζ hζ0, ?_⟩
    rw [hkv ζ hζ hζ0, inv_inv]
    exact ⟨(h1 ζ hζ hζ0).2.1, h3 ζ hζ hζ0⟩
  · intro z hz
    obtain ⟨ζ, hζ, hζ0, hi, hJ⟩ := h2 z hz
    have hz0 : z ≠ 0 := fun h => by
      rw [h] at hz
      exact connectedComponentIn_subset _ _ hz (mem_image_of_mem _ (zero_trace e t))
    exact ⟨ζ, hζ, hζ0, hkz ζ z hi hz0, hJ⟩

theorem open_image {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k (ball 0 1)) (hi : InjOn k (ball 0 1)) {s : Set ℂ}
    (hs : s ⊆ ball 0 1) (ho : IsOpen s) : IsOpen (k '' s) := by
  have han : AnalyticOnNhd ℂ k (ball 0 1) := hd.analyticOnNhd isOpen_ball
  rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
  · exfalso
    have a : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have b : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    exact absurd (hi a b ((hc 0 a).trans (hc _ b).symm)) (by norm_num)
  · exact h s hs ho

theorem J_facts {e : PlaneRay} (hg : e.generated) (t : ℝ) :
    DifferentiableOn ℂ (Jm e t) (V e t) ∧ (∀ z ∈ V e t, ‖Jm e t z‖ < 1 ∧ Jm e t z ≠ 0) := by
  have E := ext_data hg t
  set k := localCoord (invert ∘ e.inv t) with hk
  have hdi : DifferentiableOn ℂ (Function.invFunOn k (ball 0 1)) (k '' ball 0 1) :=
    differentiableOn_inv isOpen_ball E.diff E.inj.bijOn_image
  have hko : IsOpen (k '' ball 0 1) := open_image E.diff E.inj subset_rfl isOpen_ball
  have hJ : ∀ z ∈ V e t, z⁻¹ ∈ k '' ball 0 1 ∧ Jm e t z = Function.invFunOn k (ball 0 1) z⁻¹ := by
    intro z hz
    obtain ⟨ζ, hζ, -, hkζ, hJ⟩ := E.surj z hz
    refine ⟨⟨ζ, hζ, hkζ⟩, ?_⟩
    rw [hJ, ← hkζ]
    exact (E.inj.leftInvOn_invFunOn hζ).symm
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hz0 : z ≠ 0 := fun h => by
      rw [h] at hz
      exact connectedComponentIn_subset _ _ hz (mem_image_of_mem _ (zero_trace e t))
    have h1 : DifferentiableAt ℂ (fun w => Function.invFunOn k (ball 0 1) w⁻¹) z :=
      (hdi.differentiableAt (hko.mem_nhds (hJ z hz).1)).comp z (differentiableAt_inv hz0)
    exact h1.differentiableWithinAt.congr (fun w hw => (hJ w hw).2) (hJ z hz).2
  · obtain ⟨ζ, hζ, hζ0, -, hJ'⟩ := E.surj z hz
    rw [hJ']
    exact ⟨mem_ball_zero_iff.1 hζ, hζ0⟩

theorem isOpen_V {e : PlaneRay} (hg : e.generated) (t : ℝ) : IsOpen (V e t) := by
  have E := ext_data hg t
  set k := localCoord (invert ∘ e.inv t) with hk
  have hko : IsOpen (k '' (ball 0 1 \ {0})) :=
    open_image E.diff E.inj sdiff_subset (isOpen_ball.sdiff isClosed_singleton)
  have h1 : V e t = {0}ᶜ ∩ (fun z => z⁻¹) ⁻¹' (k '' (ball 0 1 \ {0})) := by
    ext z
    constructor
    · intro hz
      obtain ⟨ζ, hζ, hζ0, hkζ, -⟩ := E.surj z hz
      refine ⟨fun h => ?_, ζ, ⟨hζ, hζ0⟩, hkζ⟩
      have h0 : z = 0 := h
      rw [h0] at hz
      exact connectedComponentIn_subset _ _ hz (mem_image_of_mem _ (zero_trace e t))
    · rintro ⟨-, ζ, ⟨hζ, hζ0⟩, hkζ⟩
      have h2 := (E.mem ζ hζ hζ0).2.1
      have e2 : (k ζ)⁻¹ = z := by rw [hkζ]; exact inv_inv z
      rwa [e2] at h2
  rw [h1]
  exact (continuousOn_inv₀.isOpen_inter_preimage isOpen_compl_singleton hko)

theorem J_closed {e : PlaneRay} (hg : e.generated) (t : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    IsClosed {w | w ∈ V e t ∧ ‖Jm e t w‖ ≤ ρ} := by
  have d := rd hg t
  obtain ⟨h1, h2, h3⟩ := inv_data hg t
  set S : Set Sph := pt '' closedBall 0 ρ with hS
  have hSd : S ⊆ disc := image_mono (closedBall_subset_ball hρ)
  have hSc : IsCompact S := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have hC : IsCompact (e.inv t '' S) := hSc.image_of_continuousOn (d.1.1.2.2.2.1.mono hSd)
  have e1 : {w | w ∈ V e t ∧ ‖Jm e t w‖ ≤ ρ} = pt ⁻¹' (e.inv t '' S) := by
    ext w
    constructor
    · rintro ⟨hw, hJ⟩
      obtain ⟨ζ, -, -, hi, hJζ⟩ := h2 w hw
      exact ⟨pt ζ, mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hJζ ▸ hJ)), hi⟩
    · rintro ⟨x, ⟨ζ, hζ, rfl⟩, hx⟩
      have hζ1 : ζ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hρ hζ
      have hζ0 : ζ ≠ 0 := fun h => by
        rw [h, d.2.1] at hx
        exact OnePoint.coe_ne_infty w hx.symm
      have hw : value (e.inv t (pt ζ)) = w := by rw [hx]; rfl
      rw [← hw]
      refine ⟨(h1 ζ hζ1 hζ0).2.1, ?_⟩
      rw [h3 ζ hζ1 hζ0]
      exact mem_closedBall_zero_iff.1 hζ
  rw [e1]
  exact hC.isClosed.preimage OnePoint.continuous_coe

/-- The two exterior maps of a ray: the earlier one is the later one followed by a map of the disc fixing the centre. -/
theorem J_pair {e : PlaneRay} (hg : e.generated) {t u : ℝ} (htu : t ≤ u) :
    V e u ⊆ V e t ∧ ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧ L 0 = ((-(u - t) : ℝ) : ℂ) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, (L ζ).re ≤ 0) ∧ ∀ z ∈ V e u, Jm e t z = Jm e u z * exp (L (Jm e u z)) := by
  have hV : V e u ⊆ V e t := fun z hz =>
    connectedComponentIn_mono pole (compl_subset_compl.2 (image_mono (trace_mono e htu))) hz
  refine ⟨hV, ?_⟩
  have Et := ext_data hg t
  have Eu := ext_data hg u
  set kt := localCoord (invert ∘ e.inv t) with hkt
  set ku := localCoord (invert ∘ e.inv u) with hku
  set ψ : ℂ → ℂ := Function.invFunOn kt (ball 0 1) ∘ ku with hψ
  have hsub : MapsTo ku (ball 0 1) (kt '' ball 0 1) := by
    intro ζ hζ
    by_cases hζ0 : ζ = 0
    · exact ⟨0, mem_ball_self one_pos, by rw [Et.zero, hζ0, Eu.zero]⟩
    · obtain ⟨hne, hm, -⟩ := Eu.mem ζ hζ hζ0
      obtain ⟨ξ, hξ, -, hk, -⟩ := Et.surj _ (hV hm)
      exact ⟨ξ, hξ, by rw [hk, inv_inv]⟩
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) :=
    (differentiableOn_inv isOpen_ball Et.diff Et.inj.bijOn_image).comp Eu.diff hsub
  have hψm : MapsTo ψ (ball 0 1) (ball 0 1) := fun ζ hζ => Et.inj.bijOn_image.surjOn.mapsTo_invFunOn (hsub hζ)
  have hkψ : ∀ ζ ∈ ball (0 : ℂ) 1, kt (ψ ζ) = ku ζ := fun ζ hζ =>
    Et.inj.bijOn_image.surjOn.rightInvOn_invFunOn (hsub hζ)
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ0 : ψ 0 = 0 := by
    have h1 := hkψ 0 h0b
    rw [Eu.zero] at h1
    exact Et.inj (hψm h0b) h0b (h1.trans Et.zero.symm)
  have hψne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → ψ ζ ≠ 0 := by
    intro ζ hζ hζ0 h
    have h1 := hkψ ζ hζ
    rw [h, Et.zero] at h1
    exact (Eu.mem ζ hζ hζ0).1 h1.symm
  have hd0 : deriv ψ 0 = (Real.exp (t - u) : ℂ) := by
    have h1 : HasDerivAt ψ (deriv ψ 0) 0 := (hψd.differentiableAt (isOpen_ball.mem_nhds h0b)).hasDerivAt
    have h2 : HasDerivAt kt (deriv kt 0) (ψ 0) := by
      rw [hψ0]
      exact (Et.diff.differentiableAt (isOpen_ball.mem_nhds h0b)).hasDerivAt
    have h3 := h2.comp (0 : ℂ) h1
    have h4 : HasDerivAt ku (deriv kt 0 * deriv ψ 0) 0 := by
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h0b] with ζ hζ
      exact (hkψ ζ hζ).symm
    have h5 := h4.deriv
    rw [Eu.der, Et.der] at h5
    have h6 : (Real.exp (-t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    refine mul_left_cancel₀ h6 (h5.symm.trans ?_)
    rw [← ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  set Ψ : ℂ → ℂ := dslope ψ 0 with hΨ
  have hΨd : DifferentiableOn ℂ Ψ (ball 0 1) := (differentiableOn_dslope (isOpen_ball.mem_nhds h0b)).2 hψd
  have hΨ0 : Ψ 0 = (Real.exp (t - u) : ℂ) := by rw [hΨ, dslope_same, hd0]
  have hΨv : ∀ ζ, ψ ζ = ζ * Ψ ζ := by
    intro ζ
    have := sub_smul_dslope ψ 0 ζ
    rw [sub_zero, hψ0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hΨne : ∀ ζ ∈ ball (0 : ℂ) 1, Ψ ζ ≠ 0 := by
    intro ζ hζ h
    by_cases hζ0 : ζ = 0
    · rw [hζ0, hΨ0] at h
      exact (Real.exp_pos _).ne' (by exact_mod_cast h)
    · exact hψne ζ hζ hζ0 (by rw [hΨv, h, mul_zero])
  have hΨ1 : ∀ ζ ∈ ball (0 : ℂ) 1, ‖Ψ ζ‖ ≤ 1 := by
    intro ζ hζ
    have h1 : MapsTo ψ (ball 0 1) (closedBall (ψ 0) 1) := by
      rw [hψ0]
      exact fun x hx => ball_subset_closedBall (hψm hx)
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hψd h1 hζ
    simpa using this
  have hΨ' : DifferentiableOn ℂ (fun ζ => deriv Ψ ζ / Ψ ζ) (ball 0 1) :=
    (hΨd.deriv isOpen_ball).div hΨd hΨne
  obtain ⟨Λ, hΛ⟩ := hΨ'.isExactOn_ball
  set L : ℂ → ℂ := fun ζ => Λ ζ - Λ 0 + ((-(u - t) : ℝ) : ℂ) with hL
  have hLd : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv Ψ ζ / Ψ ζ) ζ := fun ζ hζ =>
    ((hΛ ζ hζ).sub_const _).add_const _
  have hL0 : L 0 = ((-(u - t) : ℝ) : ℂ) := by simp [hL]
  have hexp : ∀ ζ ∈ ball (0 : ℂ) 1, exp (L ζ) = Ψ ζ := by
    set P : ℂ → ℂ := fun ζ => Ψ ζ * exp (-L ζ) with hP
    have hPd : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt P 0 ζ := by
      intro ζ hζ
      have h1 := (hΨd.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
      have h2 := h1.mul (hLd ζ hζ).neg.cexp
      refine h2.congr_deriv ?_
      have := hΨne ζ hζ
      simp only [Pi.neg_apply]
      field_simp
      ring
    intro ζ hζ
    have h1 : P ζ = P 0 :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (fun x hx => (hPd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hPd x hx).deriv) hζ h0b
    have h2 : P 0 = 1 := by
      simp only [hP, hL0, hΨ0]
      rw [ofReal_exp, ← exp_add]
      have : ((t - u : ℝ) : ℂ) + -((-(u - t) : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [this, exp_zero]
    rw [h2] at h1
    simp only [hP] at h1
    rw [exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (exp_ne_zero _)] at h1
    exact h1.symm
  refine ⟨L, fun ζ hζ => (hLd ζ hζ).differentiableAt.differentiableWithinAt, hL0, fun ζ hζ => ?_, fun z hz => ?_⟩
  · have h1 := hΨ1 ζ hζ
    rw [← hexp ζ hζ, norm_exp] at h1
    exact Real.exp_le_one_iff.1 h1
  · obtain ⟨ζ, hζ, hζ0, hk, hJu⟩ := Eu.surj z hz
    obtain ⟨ξ, hξ, -, hk', hJt⟩ := Et.surj z (hV hz)
    have hψζ : ψ ζ = ξ := Et.inj (hψm hζ) hξ (by rw [hkψ ζ hζ, hk, hk'])
    rw [hJu, hJt, ← hψζ, hexp ζ hζ, ← hΨv]

/-! ### The cuts -/

/-- A strict initial part of a prefix of a generated ray is an earlier prefix. -/
theorem part_prefix {e : PlaneRay} (hg : e.generated) (t : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ s ≤ t, (e.prefixTo t).part 0 x = e.prefixTo s ∧ (x < 1 → s < t) := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log x)) with hFdef
  have hF : ContinuousOn F unitInterval := IGBlueprint.Lib.N27_1.PrefixState.continuousOn_prefixFun hg t
  have hc : e.prefixTo t = Curve.ofFun F := rfl
  set p : RawCurve := IGBlueprint.Lib.N5_2.rawOf F with hpdef
  have hp : ∀ u : unitInterval, p u = F u := fun u => IGBlueprint.Lib.N1_2.ofFun_spec hF u
  have hFnonpos : ∀ x : ℝ, x ≤ 0 → F x = pt 0 := fun x hx => if_pos hx
  have hFpos : ∀ x : ℝ, 0 < x → F x = pt (e.η (t + Real.log x)) := fun x hx => if_neg (not_le.2 hx)
  have hL : 0 < Curve.clock p 1 := by
    obtain ⟨z, hz, hz0⟩ := trace_nontriv hg t
    rcases hz with rfl | ⟨σ, hσ, rfl⟩
    · exact absurd rfl hz0
    · have hσ' : σ ≤ t := hσ
      have hv : Real.exp (σ - t) ∈ unitInterval :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
      refine IGBlueprint.Lib.N5_2.clock_pos_of_ne p (a := ⟨_, hv⟩) (b := 0) ?_
      rw [hp, hp]
      show F (Real.exp (σ - t)) ≠ F 0
      rw [hFnonpos 0 le_rfl, hFpos _ (Real.exp_pos _), Real.log_exp, add_sub_cancel]
      exact fun h => hz0 (OnePoint.coe_injective h)
  obtain ⟨U, hU⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj p hL ⟨x, hx0.le, hx1⟩
  have hUx : (IGBlueprint.Lib.N4_3Rep.Phi p U : ℝ) = x := congrArg Subtype.val hU
  have hU0 : 0 < (U : ℝ) := by
    rcases U.2.1.lt_or_eq with h | h
    · exact h
    · have h0 : U = 0 := Subtype.ext h.symm
      rw [h0, IGBlueprint.Lib.N4_3Rep.Phi_zero p hL] at hUx
      exact absurd hUx (ne_of_lt hx0)
  refine ⟨t + Real.log U, by linarith [Real.log_nonpos U.2.1 U.2.2], ?_, fun hx => ?_⟩
  · rw [hc, ← hUx, IGBlueprint.Lib.N1_1J.part0_Phi hF hL U (hUx ▸ hx0)]
    show Curve.ofFun (fun y => F (U * y)) =
      Curve.ofFun fun y => if y ≤ 0 then pt 0 else pt (e.η (t + Real.log U + Real.log y))
    congr 1
    funext y
    by_cases hy : y ≤ 0
    · rw [if_pos hy]
      exact hFnonpos _ (mul_nonpos_of_nonneg_of_nonpos hU0.le hy)
    · have hy' : 0 < y := lt_of_not_ge hy
      rw [if_neg hy, hFpos ((U : ℝ) * y) (mul_pos hU0 hy'), Real.log_mul hU0.ne' hy'.ne', add_assoc]
  · have hU1 : (U : ℝ) < 1 := by
      rcases U.2.2.lt_or_eq with h | h
      · exact h
      · have h1 : U = 1 := Subtype.ext h
        rw [h1, IGBlueprint.Lib.N4_3Rep.Phi_one p hL] at hUx
        exact absurd hUx (ne_of_gt hx)
    linarith [Real.log_neg hU0 hU1]

theorem cut_ray (I : AnnularCut) (hI : I.marked) : ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time := by
  obtain ⟨e, hg, he⟩ := hI.2.2.2.2.2.2.2.1
  exact ⟨e, hg, he.1⟩

/-- A cut with a strictly shorter stub has a smaller time, and its stub is a prefix of the same ray. -/
theorem earlier (I J : AnnularCut) (hI : I.marked) {e : PlaneRay} (hg : e.generated) {u : ℝ}
    (hJ : J.stub = e.prefixTo u) (hp : I.stub.StrictPrefix J.stub) : I.time < u ∧ I.stub = e.prefixTo I.time := by
  obtain ⟨⟨x, hx, hxs⟩, hne⟩ := hp
  obtain ⟨e', hg', hIs⟩ := cut_ray I hI
  rcases hx.1.lt_or_eq with hx0 | hx0
  · obtain ⟨s, -, hpart, hlt⟩ := part_prefix hg u hx0 hx.2
    have hx1 : x < 1 := by
      refine lt_of_le_of_ne hx.2 fun h => hne ?_
      rw [← hxs, h, IGBlueprint.Lib.StrongMarkov.part_zero_one']
    have h1 : I.stub = e.prefixTo s := by rw [← hxs, hJ, hpart]
    have h2 : I.time = s := by
      exact time_det e' e I.time s hg' hg (hIs.symm.trans h1)
    rw [h2]
    exact ⟨hlt hx1, h1⟩
  · exfalso
    have h1 : I.stub.trace = J.stub.run '' Icc 0 0 := by
      rw [← hxs, ← hx0]
      exact IGBlueprint.Lib.N15_1.trace_part J.stub le_rfl le_rfl zero_le_one
    have h2 : J.stub.run 0 = pt 0 := by
      show J.stub.start = pt 0
      rw [hJ]
      exact IGBlueprint.Lib.N27_1.PrefixState.start_prefixTo hg u
    rw [Icc_self, image_singleton, h2, hIs, prefix_trace hg'] at h1
    obtain ⟨z, hz, hz0⟩ := trace_nontriv hg' I.time
    have h3 : pt z ∈ ({pt 0} : Set Sph) := h1 ▸ mem_image_of_mem _ hz
    exact hz0 (OnePoint.coe_injective h3)

/-- The hull of a marked cut in the disc coordinates, with its ring map. -/
theorem cut_data (M : OuterObservation) (I : AnnularCut) (hI : I.marked) (ho : I.outer = M) {e : PlaneRay}
    (hg : e.generated) {t : ℝ} (hs : I.stub = e.prefixTo t) : ∃ (K : Set ℂ) (F : ℂ → ℂ),
      RingMap K I.modulus F ∧ IsCompact K ∧ K ⊆ ball 0 1 ∧
      (∀ x ∈ ball (0 : ℂ) 1, (x ∈ K ↔ localCoord M.diskChart x ∉ V e t)) ∧
      (∀ w ∉ V e t, w ∈ localCoord M.diskChart '' K) := by
  obtain ⟨F, hF, hsub⟩ := cut_ringMap I hI
  obtain ⟨hDd, hDi, -, -, -, -⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, -, -⟩ := hole_facts I hI
  subst ho
  set D := localCoord I.outer.diskChart with hD
  set E := Function.invFunOn D (ball 0 1) with hE
  have hDb : BijOn D (ball 0 1) (D '' ball 0 1) := hDi.bijOn_image
  have hDE : ∀ y ∈ D '' ball 0 1, D (E y) = y := fun y hy => hDb.surjOn.rightInvOn_invFunOn hy
  have hEd : DifferentiableOn ℂ E (D '' ball 0 1) := differentiableOn_inv isOpen_ball hDd hDb
  have hX : pt ⁻¹' I.fill = (V e t)ᶜ := by
    have h1 : I.fill = (unboundedComp (e.trace t))ᶜ := by
      show (connectedComponentIn I.stub.traceᶜ pole)ᶜ = _
      rw [hs, prefix_trace hg]
      rfl
    rw [h1]
    rfl
  refine ⟨_, F, hF, hKc.image_of_continuousOn (hEd.continuousOn.mono hKs), hsub, fun x hx => ?_, fun w hw => ?_⟩
  · constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hDE y (hKs hy)]
      rwa [hX] at hy
    · intro h
      refine ⟨D x, ?_, hDb.injOn.leftInvOn_invFunOn hx⟩
      rwa [hX]
  · have hw' : w ∈ pt ⁻¹' I.fill := by rwa [hX]
    exact ⟨E w, mem_image_of_mem _ hw', hDE w (hKs hw')⟩

theorem mono (M : OuterObservation) : Mono M := by
  intro I J hI hJ hIo hJo hp
  obtain ⟨e, hg, hJs⟩ := cut_ray J hJ
  obtain ⟨htu, hIs⟩ := earlier I J hI hg hJs hp
  obtain ⟨K, F, hF, -, hK1, hKm, -⟩ := cut_data M I hI hIo hg hIs
  obtain ⟨K', F', hF', -, hK'1, hK'm, hK'i⟩ := cut_data M J hJ hJo hg hJs
  have hV := (J_pair hg htu.le).1
  have hKK : K ⊆ K' := fun x hx =>
    (hK'm x (hK1 hx)).2 fun h => (hKm x (hK1 hx)).1 hx (hV h)
  refine IGBlueprint.Lib.N79_1RingEdge.smaller_modulus hF hF' hKK (fun h => ?_) hK'1
  have h1 : V e I.time ⊆ V e J.time := by
    intro w hw
    by_contra hw'
    obtain ⟨x, hx, hxw⟩ := hK'i w hw'
    exact (hKm x (hK'1 hx)).1 (h hx) (hxw ▸ hw)
  exact htu.ne (time_of_V hg hg (Subset.antisymm h1 hV))

/-- Near the outer boundary of the chart the exterior map stays inside a smaller disc. -/
theorem far {D : ℂ → ℂ} (hDi : InjOn D (ball 0 1)) (hDo : ∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (D '' s))
    {e : PlaneRay} (hg : e.generated) {b : ℝ} {K : Set ℂ} (hK : IsCompact K) (hK1 : K ⊆ ball 0 1)
    (hmem : ∀ x ∈ ball (0 : ℂ) 1, (x ∈ K ↔ D x ∉ V e b)) (hsurj : ∀ w ∉ V e b, w ∈ D '' K) :
    ∃ σ ρ0 : ℝ, σ < 1 ∧ 0 < ρ0 ∧ ρ0 < 1 ∧ ∀ x ∈ ball (0 : ℂ) 1, σ ≤ ‖x‖ → D x ∈ V e b ∧ ‖Jm e b (D x)‖ ≤ ρ0 := by
  obtain ⟨σ, hσ1, hσ⟩ : ∃ σ < 1, ∀ x ∈ K, ‖x‖ < σ := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by rw [he]; exact fun _ h => h.elim⟩
    · obtain ⟨x, hx, hmx⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      have h1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hK1 hx)
      exact ⟨(‖x‖ + 1) / 2, by linarith, fun y hy => lt_of_le_of_lt (hmx hy) (by linarith)⟩
  have hV : ∀ x ∈ ball (0 : ℂ) 1, σ ≤ ‖x‖ → D x ∈ V e b := fun x hx hxσ => by
    by_contra h
    exact absurd (hσ x ((hmem x hx).2 h)) (not_lt.2 hxσ)
  by_contra hcon
  have h1 : ∀ n : ℕ, ∃ x ∈ ball (0 : ℂ) 1, σ ≤ ‖x‖ ∧ 1 - 1 / (n + 2) < ‖Jm e b (D x)‖ := by
    intro n
    by_contra h
    push Not at h
    have h2 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have h3 : (1 : ℝ) / (n + 2) < 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_lt_one (by positivity)]
      linarith
    exact hcon ⟨σ, 1 - 1 / (n + 2), hσ1, by linarith, by linarith,
      fun x hx hxσ => ⟨hV x hx hxσ, h x hx hxσ⟩⟩
  choose x hx hxσ hxJ using h1
  have E := ext_data hg b
  obtain ⟨-, h2, -⟩ := inv_data hg b
  set k := localCoord (invert ∘ e.inv b) with hk
  have h3 : ∀ n, ∃ ζ ∈ ball (0 : ℂ) 1, k ζ = (D (x n))⁻¹ ∧ e.inv b (pt ζ) = pt (D (x n)) ∧ Jm e b (D (x n)) = ζ := by
    intro n
    have hn := hV _ (hx n) (hxσ n)
    obtain ⟨ζ, hζ, -, hkζ, hJ⟩ := E.surj _ hn
    obtain ⟨ξ, -, -, hi, hJ'⟩ := h2 _ hn
    have : ξ = ζ := hJ'.symm.trans hJ
    exact ⟨ζ, hζ, hkζ, this ▸ hi, hJ⟩
  choose ζ hζ hkζ hiζ hJζ using h3
  obtain ⟨z, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := ζ)
    fun n => ball_subset_closedBall (hζ n)
  have hnorm : Tendsto (fun n => ‖ζ n‖) atTop (𝓝 1) := by
    have h4 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h5 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa using h5.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := hxJ n
      rw [hJζ n] at this
      exact this.le
    · exact (mem_ball_zero_iff.1 (hζ n)).le
  have hz1 : ‖z‖ = 1 := tendsto_nhds_unique hlim.norm (hnorm.comp hφ.tendsto_atTop)
  have hcl : ∀ w ∈ closedBall (0 : ℂ) 1, pt w ∈ closure disc := by
    intro w hw
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hw
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hw)
  have hf : Tendsto (fun n => pt (D (x (φ n)))) atTop (𝓝 (e.inv b (pt z))) := by
    have d := rd hg b
    have hzc : pt z ∈ closure disc := hcl z (mem_closedBall_zero_iff.2 hz1.le)
    have h4 : Tendsto (fun n => pt (ζ (φ n))) atTop (𝓝[closure disc] (pt z)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto z).comp hlim,
        Eventually.of_forall fun n => subset_closure (pt_mem_disc (hζ _))⟩
    have h5 := (d.1.2 _ hzc).tendsto.comp h4
    refine h5.congr fun n => ?_
    exact hiζ (φ n)
  rcases eq_or_ne (e.inv b (pt z)) pole with hp | hp
  · rw [hp] at hf
    have h4 : Tendsto (fun n => D (x (φ n))) atTop (cocompact ℂ) := by
      rw [hasBasis_cocompact.tendsto_right_iff]
      intro C hC
      have h5 : (pt '' C)ᶜ ∈ 𝓝 pole :=
        (hC.image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
          (fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h)
      filter_upwards [hf h5] with n hn h6
      exact hn (mem_image_of_mem _ h6)
    have h5 : Tendsto (fun n => k (ζ (φ n))) atTop (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact] at h4
      exact (tendsto_inv₀_cobounded.comp h4).congr fun n => (hkζ _).symm
    have hh : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
    have h6 : k '' ball 0 (1 / 2) ∈ 𝓝 (0 : ℂ) :=
      (open_image E.diff E.inj hh isOpen_ball).mem_nhds ⟨0, mem_ball_self (by norm_num), E.zero⟩
    have h7 : ∀ᶠ n in atTop, ‖ζ (φ n)‖ ≤ 1 / 2 := by
      filter_upwards [h5 h6] with n hn
      obtain ⟨ξ, hξ, e1⟩ := hn
      have := E.inj (hh hξ) (hζ _) e1
      exact this ▸ (mem_ball_zero_iff.1 hξ).le
    have h8 := le_of_tendsto (hnorm.comp hφ.tendsto_atTop) h7
    norm_num at h8
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hp
    rw [← hw] at hf
    have h4 : Tendsto (fun n => D (x (φ n))) atTop (𝓝 w) :=
      OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hf
    by_cases hwV : w ∈ V e b
    · have h5 := ((J_facts hg b).1.continuousOn.continuousAt ((isOpen_V hg b).mem_nhds hwV)).tendsto.comp h4
      have h6 : Tendsto (fun n => ζ (φ n)) atTop (𝓝 (Jm e b w)) := h5.congr fun n => hJζ _
      have h7 := tendsto_nhds_unique hlim h6
      have h8 := ((J_facts hg b).2 w hwV).1
      rw [← h7, hz1] at h8
      exact lt_irrefl _ h8
    · obtain ⟨y, hy, hyw⟩ := hsurj w hwV
      have hσb : ball (0 : ℂ) (min σ 1) ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
      have h5 : D '' ball 0 (min σ 1) ∈ 𝓝 w :=
        (hDo _ hσb isOpen_ball).mem_nhds
          ⟨y, mem_ball_zero_iff.2 (lt_min (hσ y hy) (mem_ball_zero_iff.1 (hK1 hy))), hyw⟩
      obtain ⟨n, v, hv, e1⟩ := (h4.eventually_mem h5).exists
      have := hDi (hσb hv) (hx _) e1
      rw [this] at hv
      exact absurd ((mem_ball_zero_iff.1 hv).trans_le (min_le_left _ _)) (not_lt.2 (hxσ _))

/-- The Lipschitz bound over any set of times with a least and a greatest element. -/
theorem lipOn (M : OuterObservation) (C : ℝ → AnnularCut) (K : Set ℝ) (a b : ℝ) (haI : a ∈ K)
    (hbI : b ∈ K) (hK : K ⊆ Icc a b)
    (hC : ∀ t ∈ K, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M)
    (hpre : ∀ t u : ℝ, t ∈ K → u ∈ K → t < u → (C t).stub.StrictPrefix (C u).stub) :
    ∃ A : ℝ, 0 < A ∧ ∀ t u : ℝ, t ∈ K → u ∈ K → t < u →
      (C t).modulus - (C u).modulus ≤ A * (u - t) := by
  obtain ⟨hbm, hbt, hbo⟩ := hC b hbI
  obtain ⟨e, hg, hbs⟩ := cut_ray (C b) hbm
  rw [hbt] at hbs
  have hs : ∀ t ∈ K, (C t).stub = e.prefixTo t := by
    intro t ht
    rcases (hK ht).2.lt_or_eq with h | h
    · obtain ⟨htm, htt, -⟩ := hC t ht
      have := (earlier (C t) (C b) htm hg hbs (hpre t b ht hbI h)).2
      rwa [htt] at this
    · exact h ▸ hbs
  have hmle : ∀ t ∈ K, (C t).modulus ≤ (C a).modulus := by
    intro t ht
    rcases (hK ht).1.lt_or_eq with h | h
    · exact (mono M (C a) (C t) (hC a haI).1 (hC t ht).1 (hC a haI).2.2 (hC t ht).2.2 (hpre a t haI ht h)).le
    · rw [h]
  obtain ⟨hDd, hDi, -, -, -, hDo⟩ := chart_facts (C b) hbm
  rw [hbo] at hDd hDi hDo
  obtain ⟨Kb, -, -, hKbc, hKb1, hKbm, hKbi⟩ := cut_data M (C b) hbm hbo hg hbs
  obtain ⟨σ, ρ0, hσ, hρ0, hρ1, hfar⟩ := far hDi hDo hg hKbc hKb1 hKbm hKbi
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-(C a).modulus)) hρ1
  set κ := (1 + ρ0) / (1 - ρ0) with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  refine ⟨N * κ + 1, by positivity, fun t u ht hu htu => ?_⟩
  obtain ⟨Kt, Ft, hFt, -, hKt1, hKtm, -⟩ := cut_data M (C t) (hC t ht).1 (hC t ht).2.2 hg (hs t ht)
  obtain ⟨Ku, Fu, hFu, hKuc, hKu1, hKum, -⟩ := cut_data M (C u) (hC u hu).1 (hC u hu).2.2 hg (hs u hu)
  obtain ⟨hVut, L, hL, hL0, hLre, hJ⟩ := J_pair hg htu.le
  have hsub : Kt ⊆ Ku := fun x hx =>
    (hKum x (hKt1 hx)).2 fun h => (hKtm x (hKt1 hx)).1 hx (hVut h)
  have hfarw : ∀ w ∈ K, ∀ x ∈ ball (0 : ℂ) 1, σ ≤ ‖x‖ → ‖Jm e w (localCoord M.diskChart x)‖ ≤ ρ0 := by
    intro w hw x hx hxσ
    obtain ⟨-, L', -, -, hL're, hJ'⟩ := J_pair hg (hK hw).2
    obtain ⟨hxV, hxJ⟩ := hfar x hx hxσ
    have h1 := (J_facts hg b).2 _ hxV
    rw [hJ' _ hxV, norm_mul, norm_exp]
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) hxJ
    exact Real.exp_le_one_iff.2 (hL're _ (mem_ball_zero_iff.2 h1.1))
  have h := drop hDd hFt hFu hsub hKuc hKu1 (Vt := V e t) (Vu := V e u) (Jt := Jm e t) (Ju := Jm e u)
    (fun x hx h => not_not.1 fun h' => h ((hKtm x hx).2 h'))
    (fun x hx h => not_not.1 fun h' => h ((hKum x hx).2 h'))
    (fun x hx h h' => (hKum x hx).1 h' h)
    (J_facts hg t).1 (J_facts hg u).1 (fun w hw => ((J_facts hg t).2 w hw).1.le)
    (fun w hw => ((J_facts hg u).2 w hw).1) (fun w hw => ((J_facts hg u).2 w hw).2)
    (fun ρ hρ => J_closed hg u hρ) hL (d := u - t) (sub_pos.2 htu) hL0 hLre hJ hσ hρ0.le hρ1
    (fun x hx hxσ _ => hfarw t ht x hx hxσ) (fun x hx hxσ _ => hfarw u hu x hx hxσ)
    (N := N) (hN.le.trans (Real.exp_le_exp.2 (neg_le_neg (hmle t ht))))
  refine h.trans ?_
  have : 0 ≤ u - t := (sub_pos.2 htu).le
  nlinarith

theorem lip (M : OuterObservation) : Lip M := by
  intro C a b hC hpre
  by_cases hab : a < b
  swap
  · exact ⟨1, one_pos, fun t u ht hu htu => absurd (ht.1.trans_lt (htu.trans_le hu.2)) hab⟩
  exact lipOn M C (Icc a b) a b (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) Subset.rfl hC hpre

end IGBlueprint.QClock
