import IGBlueprint.Lib.N60_4FinDefs
import IGBlueprint.Lib.N60_4FinFil
import IGBlueprint.Lib.N47_2FinCovCls
import IGBlueprint.Lib.N60_1FinPlc

/-!
# Node 60.4: `ModelStep`, from the cover to the disc and back

`model` is the homeomorphism `v ↦ v/(v+i)` of the sphere. It sends the closed half-plane into the open unit disc and the point one, and `-i` to
infinity. A band goes over in both directions (`pre_map` of 47.2).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Pre Emb pre_of_ordered pre_map closed_map ordered_of fill_of trace_closed disk_closed compl_fill disks_eq)

local notation "I" => unitInterval

variable {X : Curve} {Z : BankPair} {K : ℝ}

theorem turnBy_cont (a : ℂ) (ha : a ≠ 0) : Continuous (turnBy a) := (Homeomorph.mulLeft₀ a ha).onePointCongr.continuous
theorem turnBy_pt (a z : ℂ) : turnBy a (pt z) = pt (a * z) := rfl
theorem turnBy_pole (a : ℂ) : turnBy a pole = pole := rfl
theorem trans_pt (a z : ℂ) : translate a (pt z) = pt (z + a) := rfl
theorem trans_pole (a : ℂ) : translate a pole = pole := rfl

theorem turnBy_inv {a b : ℂ} (h : a * b = 1) (x : Sph) : turnBy a (turnBy b x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (a * (b * z)) = pt z; rw [← mul_assoc, h, one_mul]

theorem trans_inv {a b : ℂ} (h : a + b = 0) (x : Sph) : translate a (translate b x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + b + a) = pt z; congr 1; linear_combination h

theorem toModel_cont : Continuous toModel :=
  (turnBy_cont _ (by norm_num)).comp (N17_2Rev.continuous_exchange.comp ((N5_2.continuous_translate _).comp
    ((turnBy_cont _ (by simp)).comp N17_2Rev.continuous_exchange)))

theorem ofModel_cont : Continuous ofModel :=
  N17_2Rev.continuous_exchange.comp ((turnBy_cont _ (by simp)).comp ((N5_2.continuous_translate _).comp
    (N17_2Rev.continuous_exchange.comp (turnBy_cont _ (by norm_num)))))

theorem of_to (x : Sph) : ofModel (toModel x) = x := by
  show exchange (turnBy Complex.I (translate (-1) (exchange (turnBy (-1) (turnBy (-1) (exchange (translate 1 (turnBy (-Complex.I) (exchange x))))))))) = x
  rw [turnBy_inv (by norm_num), N3_2.exchange_exchange, trans_inv (by norm_num), turnBy_inv (by simp), N3_2.exchange_exchange]

theorem to_of (x : Sph) : toModel (ofModel x) = x := by
  show turnBy (-1) (exchange (translate 1 (turnBy (-Complex.I) (exchange (exchange (turnBy Complex.I (translate (-1) (exchange (turnBy (-1) x))))))))) = x
  rw [N3_2.exchange_exchange, turnBy_inv (by simp), trans_inv (by norm_num), N3_2.exchange_exchange, turnBy_inv (by norm_num)]

/-- The map `v ↦ v/(v+i)` of the sphere. -/
def model : Sph ≃ₜ Sph where
  toFun := toModel
  invFun := ofModel
  left_inv := of_to
  right_inv := to_of
  continuous_toFun := toModel_cont
  continuous_invFun := ofModel_cont

theorem toModel_inj : Function.Injective toModel := model.injective
theorem ofModel_inj : Function.Injective ofModel := model.symm.injective

theorem toModel_pt {z : ℂ} (h : z + Complex.I ≠ 0) : toModel (pt z) = pt (z / (z + Complex.I)) := by
  by_cases hz : z = 0
  · subst hz
    show turnBy (-1) (exchange (translate 1 (turnBy (-Complex.I) (exchange (pt 0))))) = _
    rw [N59_2Fin.exchange_zero, turnBy_pole, trans_pole, N33_1Fin.exchange_pole, turnBy_pt, mul_zero, zero_div]
  · show turnBy (-1) (exchange (translate 1 (turnBy (-Complex.I) (exchange (pt z))))) = _
    have e : -Complex.I * -z⁻¹ + 1 = (z + Complex.I) / z := by field_simp; ring
    rw [N59_2Fin.exchange_of_ne hz, turnBy_pt, trans_pt, e, N59_2Fin.exchange_of_ne (div_ne_zero h hz), turnBy_pt, inv_div]
    congr 1; ring

theorem ofModel_pt {w : ℂ} (h : 1 - w ≠ 0) : ofModel (pt w) = pt (Complex.I * w / (1 - w)) := by
  have hI := Complex.I_ne_zero
  have h1 : Complex.I * w / (1 - w) + Complex.I = Complex.I / (1 - w) := by field_simp; ring
  have h2 := toModel_pt (z := Complex.I * w / (1 - w)) (by rw [h1]; exact div_ne_zero hI h)
  rw [← of_to (pt (Complex.I * w / (1 - w))), h2, h1]
  congr 2; field_simp

theorem toModel_pole : toModel pole = pt 1 := by
  show turnBy (-1) (exchange (translate 1 (turnBy (-Complex.I) (exchange pole)))) = _
  rw [N33_1Fin.exchange_pole, turnBy_pt, trans_pt, N59_2Fin.exchange_of_ne (by norm_num), turnBy_pt]
  congr 1; norm_num

theorem ofModel_pole : ofModel pole = north (-1) := by
  show exchange (turnBy Complex.I (translate (-1) (exchange (turnBy (-1) pole)))) = _
  rw [turnBy_pole, N33_1Fin.exchange_pole, trans_pt, turnBy_pt, N59_2Fin.exchange_of_ne (by simp)]
  show pt _ = pt _
  congr 1; simp

theorem add_I_ne {z : ℂ} (h : 0 ≤ z.im) : z + Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.im e; simp at this; linarith

/-- The closed half-plane goes into the open disc and the point one. -/
theorem toModel_half {x : Sph} (hx : x ∈ closure half) (hp : x ≠ pole) : toModel x ∈ disc := by
  obtain ⟨z, hz, rfl⟩ := (N5_3Fin.closed_half_cases hx).resolve_left hp
  rw [toModel_pt (add_I_ne hz)]
  refine ⟨_, ?_, rfl⟩
  rw [show D = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 (add_I_ne hz))]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp; nlinarith

theorem one_cdisc : pt 1 ∈ closure disc := by
  have : closure disc = pt '' closedBall (0 : ℂ) 1 := by
    show closure (pt '' ball (0 : ℂ) 1) = _
    rw [N29_5Fin.closure_pt_image isBounded_ball, closure_ball _ one_ne_zero]
  rw [this]; exact ⟨1, by simp, rfl⟩

theorem one_disc : pt 1 ∉ disc := by
  rintro ⟨z, hz, e⟩
  rw [OnePoint.coe_injective e, show D = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff, norm_one] at hz
  exact lt_irrefl _ hz

theorem toModel_cdisc {x : Sph} (hx : x ∈ closure half) : toModel x ∈ closure disc := by
  by_cases h : x = pole
  · rw [h, toModel_pole]; exact one_cdisc
  · exact subset_closure (toModel_half hx h)

theorem half_im {z : ℂ} (h : pt z ∈ half) : 0 < z.im := N17_2Chart.mem_half.1 h

/-- An open part of the closed half-plane is in the open half-plane. -/
theorem open_half {A : Set Sph} (hA : IsOpen A) (h : A ⊆ closure half) (hp : pole ∉ A) : A ⊆ half := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (N5_3Fin.closed_half_cases (h hx)).resolve_left fun e => hp (e ▸ hx)
  refine N17_2Chart.mem_half.2 (hz.lt_of_ne fun h0 => ?_)
  have ho : IsOpen (pt ⁻¹' A) := hA.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho z hx
  have h1 : pt (z - (ε / 2 : ℝ) * Complex.I) ∈ A := hb (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; linarith)
  obtain ⟨w, hw, e⟩ := (N5_3Fin.closed_half_cases (h h1)).resolve_left (OnePoint.coe_ne_infty _)
  rw [← OnePoint.coe_injective e] at hw
  simp at hw; linarith

/-- An open part of the closed disc is in the open disc. -/
theorem open_disc {A : Set Sph} (hA : IsOpen A) (h : A ⊆ closure disc) : A ⊆ disc := by
  intro x hx
  have e1 : closure disc = pt '' closedBall (0 : ℂ) 1 := by
    show closure (pt '' ball (0 : ℂ) 1) = _
    rw [N29_5Fin.closure_pt_image isBounded_ball, closure_ball _ one_ne_zero]
  obtain ⟨z, -, rfl⟩ := e1 ▸ h hx
  have ho : IsOpen (pt ⁻¹' A) := hA.preimage OnePoint.continuous_coe
  have h1 : pt ⁻¹' A ⊆ closedBall 0 1 := fun w hw => by
    obtain ⟨v, hv, e⟩ := e1 ▸ h hw
    rwa [← OnePoint.coe_injective e]
  have h2 := interior_maximal h1 ho hx
  rw [interior_closedBall _ one_ne_zero] at h2
  exact ⟨z, h2, rfl⟩

theorem image_compl (h : Sph ≃ₜ Sph) (A : Set Sph) : (h '' A)ᶜ = h '' Aᶜ := (image_compl_eq h.bijective).symm

theorem fill_image {A : Set Sph} : ofModel '' planarFill (toModel '' A) = coverFill A := by
  show model.symm '' planarFill (model '' A) = _
  unfold planarFill coverFill
  rw [image_compl_eq model.symm.bijective]
  congr 1
  by_cases h : pole ∈ (model '' A)ᶜ
  · rw [model.symm.image_connectedComponentIn h, image_compl_eq model.symm.bijective, image_image]
    simp only [Homeomorph.symm_apply_apply, image_id']
    rw [show model.symm pole = north (-1) from ofModel_pole]
  · have h2 : north (-1) ∉ Aᶜ := fun h3 => h (by
      rintro ⟨a, ha, e⟩
      refine h3 ?_
      rw [← ofModel_pole, ← e]
      show ofModel (toModel a) ∈ A
      rwa [of_to])
    rw [connectedComponentIn_eq_empty h, connectedComponentIn_eq_empty h2, image_empty]

theorem closed_facts (h : Z.ordered X) : IsClosed Z.closed ∧ IsConnected Z.closedᶜ :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- The band goes over under a homeomorphism which is conformal in the disks. -/
theorem ordered_homeo (h : Sph ≃ₜ Sph) (hZ : Z.ordered X) (hE : Emb h Z Z.disks) :
    (Z.projected h).ordered (X.map h) ∧ (Z.projected h).closed = h '' Z.closed ∧
      (Z.projected h).disks = (fun C => C.image h) '' Z.disks := by
  have hp := pre_of_ordered hZ
  have hm := pre_map hp hE
  have hc := closed_map hp hE
  refine ⟨ordered_of hm ?_ ?_, hc, disks_eq hm⟩
  · rw [hc]; exact h.isClosedMap _ (closed_facts hZ).1
  · rw [hc, image_compl]; exact (closed_facts hZ).2.image _ h.continuous.continuousOn

theorem half_fill (hX : X.trace ⊆ closure half) : coverFill X.trace ⊆ closure half := by
  unfold coverFill
  rw [compl_subset_comm]
  have hc : (closure half)ᶜ = pt '' {z : ℂ | z.im < 0} := by
    ext x
    constructor
    · intro hx
      induction x using OnePoint.rec with
      | infty => exact absurd N1_1.pole_mem_closure_half hx
      | coe z => exact ⟨z, not_le.1 fun h => hx (N4_5.pt_mem_closure_half h), rfl⟩
    · rintro ⟨z, hz, rfl⟩ h
      obtain ⟨w, hw, e⟩ := (N5_3Fin.closed_half_cases h).resolve_left (OnePoint.coe_ne_infty _)
      rw [← OnePoint.coe_injective e] at hw
      exact not_le.2 hz hw
  have hconn : IsPreconnected (closure half)ᶜ := by
    rw [hc]; exact (convex_halfSpace_im_lt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  refine hconn.subset_connectedComponentIn ?_ (compl_subset_compl.2 hX)
  rw [hc]; exact ⟨_, by simp, rfl⟩

/-- **`ModelStep`.** -/
theorem modelStep : ModelStep := by
  intro K X hK hX h0
  constructor
  · rintro Z ⟨hZ, hcl, hsub, hdisk⟩
    have hE : Emb model Z Z.disks := by
      refine ⟨toModel_cont.continuousOn, toModel_inj.injOn, fun C hC h => ?_, fun C hC z hz => ?_⟩
      · obtain ⟨z, -, e⟩ := hdisk C hC h; exact OnePoint.coe_ne_infty z e
      · have hi := half_im (hdisk C hC hz)
        have h1 : toModel (pt z) = pt (z / (z + Complex.I)) := toModel_pt (add_I_ne hi.le)
        refine ⟨by show toModel (pt z) ≠ pole; rw [h1]; exact OnePoint.coe_ne_infty _, ?_⟩
        have h2 : DifferentiableAt ℂ (fun v : ℂ => v / (v + Complex.I)) z :=
          differentiableAt_id.div (differentiableAt_id.add_const _) (add_I_ne hi.le)
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi] with v hv
        show value (toModel (pt v)) = _
        rw [toModel_pt (add_I_ne (le_of_lt hv))]; rfl
    obtain ⟨h1, h2, -⟩ := ordered_homeo model hZ hE
    have hp : pole ∉ (Z.projected toModel).closed := by
      show pole ∉ (Z.projected model).closed
      rw [h2]
      rintro ⟨x, hx, e⟩
      have := toModel_cdisc (hsub hx)
      rw [show toModel x = pole from e] at this
      exact N47_2Fin.pole_cdisc this
    refine ⟨h1, (fill_of (pre_of_ordered h1) (closed_facts h1).1 (closed_facts h1).2 hp).symm, ?_, fun h => absurd hK.2 (not_lt.2 h)⟩
    show (Z.projected model).closed ⊆ _
    rw [h2]
    rintro _ ⟨x, hx, rfl⟩
    exact toModel_cdisc (hsub hx)
  · rintro Z ⟨hZ, hcl, hsub, -⟩
    have hop : ∀ C ∈ Z.disks, IsOpen C.U := fun C hC => by obtain ⟨m, hm, -⟩ := hC.2.2.2; exact hm.1.1.1.2.1.1
    have hdisk : ∀ C ∈ Z.disks, C.U ⊆ disc := fun C hC => open_disc (hop C hC) ((subset_closure.trans (disk_closed hC)).trans hsub)
    have hne : ∀ C ∈ Z.disks, ∀ z, pt z ∈ C.U → 1 - z ≠ 0 := fun C hC z hz h => by
      have := hdisk C hC hz
      rw [show z = 1 by linear_combination -h] at this
      exact one_disc this
    have hE : Emb model.symm Z Z.disks := by
      refine ⟨ofModel_cont.continuousOn, ofModel_inj.injOn, fun C hC h => ?_, fun C hC z hz => ?_⟩
      · obtain ⟨z, -, e⟩ := hdisk C hC h; exact OnePoint.coe_ne_infty z e
      · have h1 := ofModel_pt (hne C hC z hz)
        refine ⟨by show ofModel (pt z) ≠ pole; rw [h1]; exact OnePoint.coe_ne_infty _, ?_⟩
        have h2 : DifferentiableAt ℂ (fun v : ℂ => Complex.I * v / (1 - v)) z :=
          (differentiableAt_id.const_mul _).div (differentiableAt_id.const_sub _) (hne C hC z hz)
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_ne_fun (f := fun v : ℂ => 1 - v) (by fun_prop) continuous_const).mem_nhds (hne C hC z hz)] with v hv
        show value (ofModel (pt v)) = _
        rw [ofModel_pt hv]; rfl
    obtain ⟨h1, h2, h3⟩ := ordered_homeo model.symm hZ hE
    have hmm : (X.map toModel).map ofModel = X := by
      refine (N17_2Chart.map_map (h := toModel) isCompact_univ isCompact_univ (subset_univ _) toModel_cont.continuousOn (mapsTo_univ _ _)
        ofModel_cont.continuousOn).trans ?_
      rw [show ofModel ∘ toModel = id from funext of_to]
      show Curve.ofFun (id ∘ X.run) = X
      exact N62_7Fin.ofFun_run X
    have hcl' : (Z.projected ofModel).closed = coverFill X.trace := by
      refine h2.trans ?_
      rw [hcl]
      obtain ⟨τ, hτ⟩ := N47_2Fin.exists_seen (c := X) toModel_cont.continuousOn toModel_inj.injOn
      rw [hτ.trace]; exact fill_image
    have hsub' : (Z.projected ofModel).closed ⊆ closure half := hcl' ▸ half_fill hX
    refine ⟨?_, hcl', hsub', fun C hC => ?_⟩
    · have := h1; rwa [show (X.map toModel).map model.symm = X from hmm] at this
    · refine open_half (by obtain ⟨m, hm, -⟩ := hC.2.2.2; exact hm.1.1.1.2.1.1) ((subset_closure.trans (disk_closed hC)).trans hsub') fun h => ?_
      rw [show (Z.projected ofModel).disks = _ from h3] at hC
      obtain ⟨B, hB, rfl⟩ := hC
      obtain ⟨x, hx, e⟩ := h
      have : x = pt 1 := ofModel_inj ((show ofModel x = pole from e).trans (by rw [← toModel_pole, of_to]))
      exact one_disc (this ▸ hdisk B hB hx)

end IGBlueprint.Lib.N60_4Fin
