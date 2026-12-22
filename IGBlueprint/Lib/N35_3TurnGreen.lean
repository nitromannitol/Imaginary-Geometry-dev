import IGBlueprint.Lib.N35_3TurnRadial
import IGBlueprint.Lib.N35_3TurnPath
import IGBlueprint.Lib.N20_1Rotate
import IGBlueprint.Lib.N24_3Green
import IGBlueprint.Lib.N21_1DiskSewResidual
import IGBlueprint.Lib.N35_2ExpandedRecord
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N4_7
/-!
# Node 35.3: what a rotation does to the data of the disk kernel
The Poisson kernel, the innovation, the remaining domain and the record of a turned radial path,
and the Gaussian law of a turned field.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N35_3
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RMk SupercriticalConformalCovariance ZBConformal

variable {a a' : CircleWord} {c : ℝ} {σ : a.Idx → a'.Idx}

theorem cis_neg_mul (c : ℝ) (z : ℂ) : cis (-c)*(cis c*z) = z := by
  have h := cis_mul_neg (-c) z
  rwa [neg_neg] at h

/-! ### The turned radial path -/

theorem turnCore_W (r : Radial) (t : ℝ≥0) : (turnCore a a' c σ r).W t = r.W t + c := rfl

theorem turn_poisson (r : Radial) (t : ℝ≥0) (z : ℂ) :
    (turnCore a a' c σ r).poisson t z = r.poisson t (cis (-c)*z) := by
  have hW : (turnCore a a' c σ r).W = fun s => c + r.W s := funext fun s => add_comm _ _
  have hiff : z ∈ (turnCore a a' c σ r).dom t ↔ cis (-c)*z ∈ r.dom t := by
    change z ∈ radialDomain (turnCore a a' c σ r).W t ↔ cis (-c)*z ∈ radialDomain r.W t
    rw [hW, N20_1.radialDomain_rotate]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change cis (-c)*(cis c*w) ∈ _
      rwa [cis_neg_mul]
    · exact fun h => ⟨_, h, cis_mul_neg c z⟩
  unfold Radial.poisson
  by_cases h : cis (-c)*z ∈ r.dom t
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
    obtain ⟨y, hy⟩ := h
    have h2 := N20_1.DiskSol.rotate hy c
    rw [cis_mul_neg] at h2
    have e1 : (turnCore a a' c σ r).g t z = cis c*y t := by
      change radialMap (turnCore a a' c σ r).W t z = _
      rw [hW]
      exact radialMap_eq h2
    have e2 : r.g t (cis (-c)*z) = y t := radialMap_eq hy
    rw [e1, e2, turnCore_W, neg_add, N21_1.cis_add,
      show cis c*y t*(cis (-r.W t)*cis (-c)) = cis c*(cis (-c)*(y t*cis (-r.W t))) by ring,
      cis_mul_neg]
  · rw [ite_eq_right h, ite_eq_right fun h2 => h (hiff.1 h2)]

theorem turn_innovation (hs : Splits a a' c σ) (r : Radial) (q b : ℝ) (t : ℝ≥0) :
    (turnCore a a' c σ r).innovation a q b t = r.innovation a' q b t := by
  unfold Radial.innovation
  simp only [turnCore_gap]
  rw [← hs.sum fun j => cotInt (r.gap a' j) t, turnCore_W, hs.start,
    show r.W t + c - (a'.w + c) = r.W t - a'.w by ring]

theorem turn_residual {r : Radial} (hW : Continuous r.W) (hl : r.life = ⊤) (hv : r.valid)
    (t : ℝ≥0) :
    (fun z => cis (-c)*z) '' (turnCore a a' c σ r).residual t = r.residual t := by
  have htip (s : ℝ≥0) : (turnCore a a' c σ r).tip s = cis c*r.tip s :=
    tip_turn hW (hv.2 s (by rw [hl]; exact ENNReal.coe_lt_top)) _
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hwt⟩, rfl⟩
    refine ⟨rot_mem hw, ?_⟩
    rintro ⟨s, hst, hsw⟩
    refine hwt ⟨s, hst, ?_⟩
    rw [htip, hsw]
    exact cis_mul_neg c w
  · rintro ⟨hz, hzt⟩
    refine ⟨cis c*z, ⟨rot_mem hz, ?_⟩, cis_neg_mul c z⟩
    rintro ⟨s, hst, hsw⟩
    refine hzt ⟨s, hst, ?_⟩
    rw [htip] at hsw
    have h := congrArg (fun x => cis (-c)*x) hsw
    simpa only [cis_neg_mul] using h

theorem turn_valid {r : Radial} (hW : Continuous r.W) (hl : r.life = ⊤) (hv : r.valid) :
    (turnCore a a' c σ r).valid → ∀ t, IsOpen (r.residual t) ∧
      IsOpen ((turnCore a a' c σ r).residual t) ∧
      (turnCore a a' c σ r).residual t ⊆ points dWin ∧
      (fun z => cis (-c)*z) '' (turnCore a a' c σ r).residual t = r.residual t := by
  intro hv2 t
  refine ⟨(N21_1Pair.radial_residual_open hv (by rw [hl]; exact ENNReal.coe_lt_top)).1,
    (N21_1Pair.radial_residual_open hv2 ?_).1, fun z hz => mem_dWin.2 hz.1,
    turn_residual hW hl hv t⟩
  change (t : ℝ≥0∞) < r.life
  rw [hl]
  exact ENNReal.coe_lt_top

/-! ### The record -/

/-- The marks of the turned path, read from a record of the original path. -/
def turnV (a a' : CircleWord) (c : ℝ) (σ : a.Idx → a'.Idx) (p : Rec) (i : ℕ) (u : ℝ≥0) : ℝ :=
  if h : i < a.data.length then
    p.2.1.2.1 (σ ⟨i,h⟩).val u + (c + a'.offset (σ ⟨i,h⟩) - a.offset ⟨i,h⟩) else 0

/-- The record of the turned path at time `t`, read from the record of the original path. -/
def turnRecord (a a' : CircleWord) (c : ℝ) (σ : a.Idx → a'.Idx) (t : ℝ≥0) (p : Rec) : Rec :=
  (t, (fun s => p.2.1.1 s + c, turnV a a' c σ p, p.2.1.2.2),
    ⟨p.2.1.1 t + c, List.ofFn fun i : a.Idx => (turnV a a' c σ p i.val t, a.ρ i, a.turns i)⟩)

theorem measurable_turnV (i : ℕ) (u : ℝ≥0) : Measurable fun p : Rec => turnV a a' c σ p i u := by
  by_cases h : i < a.data.length
  · simp only [turnV, dite_eq_left h]
    exact ((measurable_pi_apply u).comp
      ((measurable_pi_apply _).comp measurable_snd.fst.snd.fst)).add_const _
  · simp only [turnV, dite_eq_right h]
    exact measurable_const

theorem measurable_turnRecord (t : ℝ≥0) : Measurable (turnRecord a a' c σ t) := by
  have hw (u : ℝ≥0) : Measurable fun p : Rec => p.2.1.1 u + c :=
    ((measurable_pi_apply u).comp measurable_snd.fst.fst).add_const _
  have hword : Measurable (fun p : Rec => CircleWord.mk (p.2.1.1 t + c)
      (List.ofFn fun i : a.Idx => (turnV a a' c σ p i.val t, a.ρ i, a.turns i))) := by
    apply measurable_comap_iff.2
    refine (hw t).prodMk ?_
    apply measurable_comap_iff.2
    apply Measurable.of_eval
    intro n
    change Measurable (fun p : Rec =>
      (List.ofFn fun i : a.Idx => (turnV a a' c σ p i.val t, a.ρ i, a.turns i))[n]?)
    by_cases hn : n < a.data.length
    · simp only [List.getElem?_ofFn, hn, dif_pos]
      exact measurable_some' ((measurable_turnV n t).prodMk
        (measurable_const (a := (a.ρ ⟨n,hn⟩,a.turns ⟨n,hn⟩))))
    · simp only [List.getElem?_ofFn, hn]
      exact measurable_const
  exact measurable_const.prodMk (((Measurable.of_eval fun u => hw u).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun u => measurable_turnV i u).prodMk
      measurable_snd.fst.snd.snd)).prodMk hword)

theorem record_turn (r : Radial) (t : ℝ≥0) :
    (turnCore a a' c σ r).record a t = turnRecord a a' c σ t (r.record a' t) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [turnRecord, turnV, Radial.record, Radial.past, Radial.atCut, turnCore, min_self]

/-! ### The turned field -/

theorem rot_conf (c : ℝ) :
    IsConformalBijection (fun z => cis (-c)*z) (points dWin) (points dWin) := by
  refine ⟨(differentiable_id.const_mul _).differentiableOn,
    fun z hz => mem_dWin.2 (rot_mem (mem_dWin.1 hz)), ?_, ?_⟩
  · intro x _ y _ h
    have h2 := congrArg (fun z => cis c*z) h
    simpa only [cis_mul_neg] using h2
  · exact fun z hz => ⟨cis c*z, mem_dWin.2 (rot_mem (mem_dWin.1 hz)), cis_neg_mul c z⟩

theorem rotField_apply (c κ : ℝ) (h : DiskField) (φ : Test dWin) :
    rotField c κ h φ = h (confPushTest (rot_conf c) φ) + ∫ z, κ*φ z := by
  have hg := rot_conf c
  let g := fun z : ℂ => cis (-c)*z
  obtain ⟨Q,hQs,hQe,hQi,hQj⟩ := N4_6FieldCompose.pullAdd_rule hg.1 hg.2.injOn hg.2.mapsTo
    (continuousOn_const (c := κ))
  have hi (z : ℂ) (hz : z ∈ points dWin) : deriv g z ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn dWin.isOpen hg.1 hg.2.injOn hz
  have hj (z : ℂ) (hz : z ∈ points dWin) :
      confPushTest hg φ (g z)*‖deriv g z‖^2 = φ z := by
    let inv := Function.invFunOn g (points dWin)
    have hI : ∀ w ∈ points dWin, inv (g w) = w := fun w hw => hg.2.injOn.leftInvOn_invFunOn hw
    have hderiv : deriv inv (g z) = (deriv g z)⁻¹ := by
      have hh := SmallGammaGeodesics.CC.hasDerivAt_leftInv dWin.isOpen hg.1 hg.2.injOn hI
        ⟨z,hz,rfl⟩
      rw [hI z hz] at hh
      exact hh.deriv
    change (points dWin).indicator (fun w => ‖deriv inv w‖^2*φ (inv w)) (g z)*‖deriv g z‖^2 = φ z
    rw [indicator_of_mem (hg.2.mapsTo hz),hderiv,hI z hz,norm_inv]
    field_simp [norm_ne_zero_iff.2 (hi z hz)]
  have hs : tsupport (confPushTest hg φ) ⊆ g '' points dWin := by
    rw [hg.2.image_eq]
    exact (confPushTest hg φ).tsupport_subset
  have he := N9_5.push_unique hi φ (hQs φ) hs (hQj φ) hj
  change pullAdd dWin g (fun _ => κ) h φ = _
  rw [hQe,he]

theorem rot_greenGiven {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {𝒢 : MeasurableSpace Ω} (c κ : ℝ) {h M : Ω → DiskField}
    {A A' : Ω → Set ℂ} (hG : @GreenGiven dWin Ω mΩ P 𝒢 h M A)
    (hA : ∀ᵐ ω ∂P, IsOpen (A ω) ∧ IsOpen (A' ω) ∧ A' ω ⊆ points dWin ∧
      (fun z => cis (-c)*z) '' A' ω = A ω) :
    @GreenGiven dWin Ω mΩ P 𝒢 (fun ω => rotField c κ (h ω)) (fun ω => rotField c κ (M ω)) A' := by
  let F := rotField c κ
  have hF : Measurable F := measurable_rotField c κ
  have hg := rot_conf c
  refine ⟨hF.comp_aemeasurable hG.1,?_,?_⟩
  · intro B hB
    exact hG.2.1 (F ⁻¹' B) (hF hB)
  · intro φ
    let ψ := confPushTest hg φ
    let d := ∫ z, κ*φ z
    let b := cis d
    have he (f : DiskField) : F f φ = f ψ+d := rotField_apply c κ f φ
    have hEq : (fun ω => cis (F (h ω) φ)) = b • (fun ω => cis (h ω ψ)) := by
      funext ω
      rw [he]
      change cis (h ω ψ+d) = cis d*cis (h ω ψ)
      unfold cis
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    change condExp 𝒢 P (fun ω => cis (F (h ω) φ)) =ᵐ[P] _
    rw [hEq]
    refine (condExp_smul b (fun ω => cis (h ω ψ)) 𝒢).trans ?_
    filter_upwards [hG.2.2 ψ,hA] with ω hω ⟨hAo,hA'o,hsub,himg⟩
    change b*condExp 𝒢 P (fun ω => cis (h ω ψ)) ω = charGaussian (F (M ω) φ) (greenCov (A' ω) φ φ)
    rw [hω,he]
    have hcov := N4_1.greenCov_subdomain_transport hg hsub hA'o hAo himg φ φ
    change greenCov (A ω) ψ ψ = greenCov (A' ω) φ φ at hcov
    rw [hcov]
    unfold b cis charGaussian
    rw [←Complex.exp_add,Complex.ofReal_add]
    congr 1
    ring

theorem rotField_back (c κ : ℝ) (h : DiskField) : rotField c κ (rotField (-c) (-κ) h) = h := by
  have h1 := rot_conf c
  have h2 := rot_conf (-c)
  unfold rotField
  rw [N4_6FieldCompose.pullAdd_comp h2.1 h2.2.injOn h2.2.mapsTo continuousOn_const
    h1.1 h1.2.injOn h1.2.mapsTo continuousOn_const]
  have e : (fun z : ℂ => cis (- -c)*z) ∘ (fun z => cis (-c)*z) = id := by
    funext z
    change cis (- -c)*(cis (-c)*z) = z
    rw [neg_neg, cis_mul_neg]
  rw [e]
  simp only [neg_add_cancel]
  ext φ
  rw [N27_1.Q025.Items.Transfer.pullAdd_id_apply le_rfl continuousOn_const]
  simp only [zero_mul, integral_zero, add_zero]
  exact congrArg h (DFunLike.ext _ _ fun z => N4_7.asTest_apply le_rfl φ z)

end IGBlueprint.Lib.N35_3
