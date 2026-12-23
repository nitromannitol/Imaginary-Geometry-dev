import IGBlueprint.Lib.N72_5FinJou
import IGBlueprint.Lib.N72_3FinDen
import IGBlueprint.Lib.N72_2FinFrs
import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.S72ConeData

/-!
# Node 72.5, the walks: the chart of the slit domain in the cover

`Slt R ℓ`: `ℓ` is the logarithm, zero at zero, of a univalent map of a disc of radius more than one into the punctured disc, on the upper half.
`Lc ℓ` is the map of the closed half-plane into the closed half-plane which covers it: `coneProjection ∘ Lc ℓ = exp ∘ ℓ ∘ mE`.
`band_up`: a conformal embedding of the closed half-plane carries bands to bands.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical ComplexConjugate

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest

attribute [-instance] curveTopology

/-- The logarithm of the chart. -/
structure Slt (R : ℝ) (ℓ : ℂ → ℂ) : Prop where
  one : 1 < R
  diff : DifferentiableOn ℂ ℓ (ball 0 R)
  inj : InjOn (fun z => Complex.exp (ℓ z)) (ball 0 R)
  zero : ℓ 0 = 0
  real : ∀ x : ℝ, |x| < R → (ℓ x).re = 0
  up : ∀ z ∈ ball (0 : ℂ) R, 0 < z.im → (ℓ z).re < 0

/-- The point of the cover with a given logarithm. -/
def cv (v : ℂ) : Sph := exchange (pt (-Complex.I * v))

theorem cv_zero : cv 0 = pole := by unfold cv; rw [mul_zero, N59_2Fin.exchange_zero]

theorem cv_ne {v : ℂ} (h : v ≠ 0) : cv v = pt (-Complex.I / v) := by
  unfold cv
  rw [N59_2Fin.exchange_of_ne (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) h)]
  congr 1
  rw [mul_inv, inv_neg, Complex.inv_I, neg_neg]; field_simp

theorem cv_cont : Continuous cv := N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id))

theorem cv_inj : Function.Injective cv := fun a b h => by
  have h1 := OnePoint.coe_injective (N7_1C.exchange_injective h)
  exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h1

theorem cv_nz (v : ℂ) : cv v ≠ pt 0 := fun h => by
  by_cases h0 : v = 0
  · rw [h0, cv_zero] at h; exact OnePoint.coe_ne_infty _ h.symm
  · rw [cv_ne h0] at h
    have := OnePoint.coe_injective h
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact neg_ne_zero.2 Complex.I_ne_zero h
    · exact h0 h

theorem cone_cv (v : ℂ) : coneProjection (cv v) = pt (Complex.exp v) := by
  rw [N72_3Fin.cone_ng]
  unfold coverDisk
  rw [ite_eq_right (cv_nz v), N72_3Fin.arg_I, N72_3Fin.cis_pi, N72_3Fin.ng_pt]
  congr 1
  have h : coverTurn (value (cv v)) = v := by
    unfold coverTurn
    by_cases h0 : v = 0
    · rw [h0, cv_zero]; show -Complex.I / 0 = 0; rw [div_zero]
    · rw [cv_ne h0]; show -Complex.I / (-Complex.I / v) = v
      field_simp [Complex.I_ne_zero]
  rw [h]; ring

theorem cv_half {v : ℂ} (h : v.re ≤ 0) : cv v ∈ closure half := by
  by_cases h0 : v = 0
  · rw [h0, cv_zero]; exact N17_2Chart.pole_mem
  · rw [cv_ne h0]
    refine N4_5.pt_mem_closure_half ?_
    rw [Complex.div_im]; simp
    exact mul_nonpos_of_nonpos_of_nonneg h (inv_nonneg.2 (Complex.normSq_nonneg v)) |> fun h => by simpa [div_eq_mul_inv] using h

theorem cv_open {v : ℂ} (h : v.re < 0) : cv v ∈ half := by
  have h0 : v ≠ 0 := fun e => by rw [e] at h; exact lt_irrefl _ h
  rw [cv_ne h0]
  refine N59_2Fin.mem_half.2 ?_
  rw [Complex.div_im]; simp
  exact div_pos (neg_pos.2 h) (Complex.normSq_pos.2 h0)

/-- The chart. -/
def Lc (ℓ : ℂ → ℂ) (x : Sph) : Sph := cv (ℓ (mE x))

namespace Slt

variable {R : ℝ} {ℓ : ℂ → ℂ} (h : Slt R ℓ)
include h

theorem mem {ζ : ℂ} (hζ : ζ ∈ cdisk 1) : ζ ∈ ball (0 : ℂ) R := cdisk_sub_ball h.one hζ

theorem re_le {ζ : ℂ} (hζ : ζ ∈ cdisk 1) : (ℓ ζ).re ≤ 0 := by
  rcases hζ.1.eq_or_lt with h1 | h1
  · have e : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h1])
    rw [e]
    refine (h.real _ ?_).le
    exact (Complex.abs_re_le_norm ζ).trans_lt (hζ.2.trans_lt h.one)
  · exact (h.up ζ (h.mem hζ) h1).le

theorem cont : ContinuousOn (Lc ℓ) (closure half) :=
  cv_cont.comp_continuousOn (h.diff.continuousOn.comp mE_cont fun _ hx => h.mem (mE_mem hx))

theorem injO : InjOn (Lc ℓ) (closure half) := fun _ ha _ hb e =>
  mE_inj ha hb (h.inj (h.mem (mE_mem ha)) (h.mem (mE_mem hb)) (congrArg Complex.exp (cv_inj e)))

theorem maps : MapsTo (Lc ℓ) (closure half) (closure half) := fun _ hx => cv_half (h.re_le (mE_mem hx))

theorem mapsO : MapsTo (Lc ℓ) half half := by
  rintro _ ⟨z, hz, rfl⟩
  exact cv_open (h.up _ (h.mem (mE_mem (N4_5.pt_mem_closure_half (le_of_lt hz)))) (mE_open hz).1)

omit h in
theorem nz (x : Sph) : Lc ℓ x ≠ pt 0 := cv_nz _

omit h in
theorem cone (x : Sph) : coneProjection (Lc ℓ x) = pt (Complex.exp (ℓ (mE x))) := cone_cv _

theorem cone_inj : InjOn coneProjection (Lc ℓ '' closure half) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  rw [cone, cone] at e
  exact congrArg _ (mE_inj hx hy (h.inj (h.mem (mE_mem hx)) (h.mem (mE_mem hy)) (OnePoint.coe_injective e)))

omit h in
theorem mE_zero : mE (pt 0) = 0 := by
  have h1 : kE 0 = pt 0 := by unfold kE; rw [ite_eq_right Complex.I_ne_zero.symm, sE_eq, zero_div]
  rw [← h1]; exact mE_kE ⟨le_rfl, by simp⟩

theorem root : Lc ℓ (pt 0) = pole := by unfold Lc; rw [mE_zero, h.zero, cv_zero]

theorem holo {z : ℂ} (hz : 0 < z.im) : Lc ℓ (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord (Lc ℓ)) z := by
  have h1 : ∀ v : ℂ, 0 < v.im → ℓ (mE (pt v)) ≠ 0 := fun v hv e => by
    have := h.up _ (h.mem (mE_mem (N4_5.pt_mem_closure_half hv.le))) (mE_open hv).1
    rw [e] at this; exact lt_irrefl _ this
  constructor
  · unfold Lc; rw [cv_ne (h1 z hz)]; exact OnePoint.coe_ne_infty _
  · have h2 : DifferentiableAt ℂ (fun v : ℂ => -Complex.I / ℓ (mE (pt v))) z := by
      refine (differentiableAt_const _).div ?_ (h1 z hz)
      exact (h.diff.differentiableAt (isOpen_ball.mem_nhds (h.mem (mE_mem (N4_5.pt_mem_closure_half hz.le))))).comp (f := fun v : ℂ => mE (pt v)) z (mE_diff hz)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with v hv
    show value (cv _) = _
    rw [cv_ne (h1 v hv)]; rfl

end Slt

/-! ### Bands -/

theorem model_disc {x : Sph} (hx : x ∈ closure half) : N60_4Fin.model x ∈ closure disc := N60_4Fin.toModel_cdisc hx

/-- **A conformal embedding of the closed half-plane is the restriction of a homeomorphism.** -/
theorem homeo_of_emb {L : SphereMap} (hc : ContinuousOn L (closure half)) (hi : InjOn L (closure half)) (hs : MapsTo L (closure half) (closure half))
    (ho : IsOpen (L '' half)) : ∃ K : Sph ≃ₜ Sph, ∀ x ∈ closure half, K x = L x := by
  set u : ℂ → Sph := fun z => N60_4Fin.model (L (N72_2Fin.round.symm (pt z))) with hu
  have hm : ∀ z ∈ closedBall (0 : ℂ) 1, N72_2Fin.round.symm (pt z) ∈ closure half := fun z hz => N72_3Fin.round_half (N47_2Fin.mem_cdisc.2 (mem_closedBall_zero_iff.1 hz))
  have hud : ∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ closure disc := fun z hz => model_disc (hs (hm z hz))
  have hval : ∀ z ∈ closedBall (0 : ℂ) 1, pt (value (u z)) = u z := fun z hz => N17_2Chart.pt_value fun e => N47_2Fin.pole_cdisc (e ▸ hud z hz)
  have huc : ContinuousOn u (closedBall 0 1) :=
    N60_4Fin.model.continuous.comp_continuousOn (hc.comp (N72_2Fin.round.symm.continuous.comp OnePoint.continuous_coe).continuousOn hm)
  have hui : InjOn u (closedBall 0 1) := fun a ha b hb e =>
    OnePoint.coe_injective (N72_2Fin.round.symm.injective (hi (hm a ha) (hm b hb) (N60_4Fin.model.injective e)))
  have hsym : ∀ w : ℂ, ‖w‖ < 1 → N72_2Fin.round.symm (pt w) ∈ half := fun w hw => by
    have h1 : 1 - w ≠ 0 := fun h => by rw [← sub_eq_zero.1 h, norm_one] at hw; exact lt_irrefl _ hw
    rw [N72_2Fin.round_symm_pt h1]
    refine N59_2Fin.mem_half.2 ?_
    have h2 : (Complex.I * (1 + w) / (1 - w)).im = (1 - (w.re ^ 2 + w.im ^ 2)) / Complex.normSq (1 - w) := by
      rw [Complex.div_im]; simp; ring
    rw [h2]
    refine div_pos ?_ (Complex.normSq_pos.2 h1)
    have h3 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h3]; nlinarith [norm_nonneg w]
  have hbs : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hopen : IsOpen ((fun z => value (u z)) '' ball 0 1) := by
    have e : (fun z => value (u z)) '' ball 0 1 = pt ⁻¹' (N60_4Fin.model '' (L '' half)) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        show pt (value (u z)) ∈ N60_4Fin.model '' (L '' half)
        rw [hval z (hbs hz)]
        exact ⟨_, ⟨_, hsym z (mem_ball_zero_iff.1 hz), rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, ⟨w, hw, rfl⟩, rfl⟩, hy⟩
        have hw' : 0 < w.im := hw
        have h1 : w + Complex.I ≠ 0 := fun h => by
          have := congrArg Complex.im h; simp at this; linarith
        have h2 : ‖(w - Complex.I) / (w + Complex.I)‖ < 1 := by
          rw [norm_div, div_lt_one (norm_pos_iff.2 h1), Complex.norm_def, Complex.norm_def]
          refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
          simp [Complex.normSq_apply]; nlinarith
        refine ⟨_, mem_ball_zero_iff.2 h2, ?_⟩
        have h3 : N72_2Fin.round.symm (pt ((w - Complex.I) / (w + Complex.I))) = pt w := by
          rw [← N72_2Fin.round_pt h1, Homeomorph.symm_apply_apply]
        show value (N60_4Fin.model (L (N72_2Fin.round.symm _))) = y
        rw [h3, hy]; rfl
    rw [e]
    exact (N60_4Fin.model.isOpenMap _ ho).preimage OnePoint.continuous_coe
  have hvc : ContinuousOn (fun z => value (u z)) (closedBall 0 1) := fun z hz =>
    (N4_5.continuousAt_value (p := u z) fun e => N47_2Fin.pole_cdisc (e ▸ hud z hz)).comp_continuousWithinAt (huc z hz)
  have hvi : InjOn (fun z => value (u z)) (closedBall 0 1) := fun a ha b hb e => by
    refine hui ha hb ?_
    rw [← hval a ha, ← hval b hb]; exact congrArg pt e
  obtain ⟨W, hW⟩ := N30_1DiskEmbedding.exists_homeo_extending_disk hvc hvi hopen
  refine ⟨N72_2Fin.round.trans (W.onePointCongr.trans N60_4Fin.model.symm), fun x hx => ?_⟩
  show N60_4Fin.model.symm (W.onePointCongr (N72_2Fin.round x)) = L x
  rw [Homeomorph.symm_apply_eq]
  obtain ⟨z, hz⟩ : ∃ z, N72_2Fin.round x = pt z :=
    (OnePoint.ne_infty_iff_exists.1 fun e : N72_2Fin.round x = pole => N47_2Fin.pole_cdisc (e ▸ N72_2Fin.round_cdisc hx)).imp fun _ h => h.symm
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := by
    have h1 := N72_2Fin.round_cdisc hx
    rw [hz] at h1
    exact mem_closedBall_zero_iff.2 (N47_2Fin.mem_cdisc.1 h1)
  rw [hz]
  show pt (W z) = _
  rw [hW hz1]
  show pt (value (u z)) = _
  rw [hval z hz1, hu]
  show N60_4Fin.model (L (N72_2Fin.round.symm (pt z))) = _
  rw [← hz, Homeomorph.symm_apply_apply]

/-- **A band in the half-plane goes over to a band.** -/
theorem band_up {L : SphereMap} (hc : ContinuousOn L (closure half)) (hi : InjOn L (closure half)) (hs : MapsTo L (closure half) (closure half))
    (hso : MapsTo L half half) (hh : ∀ z : ℂ, 0 < z.im → L (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord L) z) (ho : IsOpen (L '' half))
    {Z : BankPair} {X : Curve} (hZ : Z.ordered X) (hZc : Z.closed ⊆ closure half) (hZd : ∀ C ∈ Z.disks, C.U ⊆ half) :
    (Z.projected L).encloses (X.map L) ∧ (Z.projected L).closed = L '' Z.closed := by
  obtain ⟨K, hK⟩ := homeo_of_emb hc hi hs ho
  have hE : N47_2Fin.Emb K Z Z.disks := by
    refine ⟨K.continuous.continuousOn, K.injective.injOn, fun C hC hp => ?_, fun C hC z hz => ?_⟩
    · obtain ⟨z, -, e⟩ := hZd C hC hp; exact OnePoint.coe_ne_infty z e
    · have hz1 : 0 < z.im := N59_2Fin.mem_half.1 (hZd C hC hz)
      obtain ⟨a1, a2⟩ := hh z hz1
      refine ⟨by rw [hK _ (N4_5.pt_mem_closure_half hz1.le)]; exact a1, a2.congr_of_eventuallyEq ?_⟩
      filter_upwards [N1_1.isOpen_H.mem_nhds hz1] with v hv
      show value (K (pt v)) = value (L (pt v))
      rw [hK _ (N4_5.pt_mem_closure_half (le_of_lt hv))]
  obtain ⟨b1, b2, b3⟩ := N60_4Fin.ordered_homeo K hZ hE
  have hXc : X.trace ⊆ closure half := (N47_2Fin.trace_closed (N47_2Fin.pre_of_ordered hZ)).trans hZc
  have e1 : Z.projected K = Z.projected L := funext fun s =>
    N17_2Chart.map_congr subset_rfl fun x hx => hK x (hZc (N47_2Fin.walk_closed s hx))
  have e2 : X.map K = X.map L := N17_2Chart.map_congr subset_rfl fun x hx => hK x (hXc hx)
  have e3 : K '' Z.closed = L '' Z.closed := image_congr fun x hx => hK x (hZc hx)
  rw [e1, e2] at b1
  rw [e1, e3] at b2
  rw [e1] at b3
  have hWc : (Z.projected L).closed ⊆ closure half := by rw [b2]; rintro _ ⟨x, hx, rfl⟩; exact hs (hZc hx)
  refine ⟨⟨b1, N60_4Fin.cover_fill b1 hWc, hWc, ?_⟩, b2⟩
  rw [b3]
  rintro _ ⟨C, hC, rfl⟩
  show K '' C.U ⊆ half
  rintro _ ⟨x, hx, rfl⟩
  have hx1 := hZd C hC hx
  rw [hK x (subset_closure hx1)]; exact hso hx1

end IGBlueprint.Lib.N72_5Fin
