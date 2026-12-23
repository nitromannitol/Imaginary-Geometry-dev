import IGBlueprint.Lib.N80_3FinFolDefs
import IGBlueprint.Lib.N80_3FinCfdCov
import IGBlueprint.Lib.N80_3FinGrwTop

/-!
# Node 80.3, `FollowStep`: the two readings of the disk are one

The other group reads the disk through `refRay I`, we through the ray `e`. The charts and the drivers are the same (`ref_end`), so the words
are the same (`word_eq`). `shift_eq`: the shift `diskShift` and the shift `corr` cancel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Fol

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.QLines (TipRead refRay stubMap refArg refTurn refForce)
open IGBlueprint.Lib.N79_2 (strip)
open Clk Edg Cfd

variable {I : AnnularCut} {e : PlaneRay} {p : PairParameters} {x : ℝ}

theorem tipRead (hI : I.marked) : TipRead I := hI.2.2.2.2.2.2.2.1

/-- The chosen ray and `e` have one chart and one driver at the end of the stub. -/
theorem ref_end (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) :
    (refRay I).j I.time = e.j I.time ∧ (refRay I).w I.time = e.w I.time := by
  have hr : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ QLines.ReadsTip I (refRay I) :=
    Classical.epsilon_spec (tipRead hI)
  exact (Grw.same_end hr.1 he (hr.2.1.symm.trans hst)).2

theorem stub_read (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (w : ℂ) :
    stubMap I w = value (e.j I.time (I.logPoint w)) := by
  unfold QLines.stubMap; rw [(ref_end hI he hst).1]

theorem stub_arm (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) {w : ℂ} (hw : w ∈ strip I.modulus) :
    stubMap I w = armDisk I e w := by
  rw [stub_read hI he hst]
  show _ = value (e.j I.time (pt (Pl I w)))
  rw [(pt_Pl hI hw).1]

/-- The force of the other group is at the distance `x` below the driver. -/
theorem force_eq (hI : I.marked) (hs : I.separated) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hx : x ∈ Ioo 0 fullTurn)
    (hf : readsForce I e x) : refForce I = e.w I.time - x := by
  obtain ⟨α, -, -, -, -, hF, hlim, -⟩ := QLines.ref_data hI (tipRead hI)
  have := N79_2.neBot_left hI.2.2.2.1 I.force
  have h1 : Tendsto (stubMap I) (𝓝[strip I.modulus] ((I.force : ℂ) * Complex.I)) (𝓝 (cis (e.w I.time - x))) :=
    Tendsto.congr (fun w => (stub_read hI he hst w).symm) hf
  obtain ⟨k, hk⟩ := N79_2.cis_eq_cis (tendsto_nhds_unique (hlim I.force) h1)
  have h2 := (QLines.ref_force_mem hI (tipRead hI)).2 hs
  rw [(ref_end hI he hst).2, hF, hk] at h2
  have hx2 : x < 2 * π := hx.2
  have hπ := Real.two_pi_pos
  have h3 : k = 0 := by
    have h4 : (k : ℝ) < 1 := by
      by_contra h; rw [not_lt] at h; nlinarith [h2.2, hx.1]
    have h5 : (-1 : ℝ) < k := by
      by_contra h; rw [not_lt] at h; nlinarith [h2.1, hx.1]
    have h4' : k < 1 := by exact_mod_cast h4
    have h5' : -1 < k := by exact_mod_cast h5
    omega
  rw [hF, hk, h3]; simp

/-- **The two words are one.** -/
theorem word_eq (hI : I.marked) (hs : I.separated) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hx : x ∈ Ioo 0 fullTurn)
    (hf : readsForce I e x) : QLines.refWord p I = Col.refWord p.ρ (e.w I.time) x := by
  unfold QLines.refWord Col.refWord
  rw [force_eq hI hs he hst hx hf, (ref_end hI he hst).2]

theorem const_eq (p : PairParameters) : QLines.refC p = Col.refC p.q p.ρ := by
  unfold QLines.refC Col.refC Seed.C Seed.σ lam InteractingSLE.sleLambda
  ring

/-- Two continuous arguments of one function with one limit at a point of the inner edge are equal. -/
theorem arg_unique {m y l : ℝ} (hm : 0 < m) {f : ℂ → ℂ} {a b : ℂ → ℝ} (ha : ContinuousOn a (strip m)) (hb : ContinuousOn b (strip m))
    (ha' : ∀ w ∈ strip m, ArgOf (a w) (f w)) (hb' : ∀ w ∈ strip m, ArgOf (b w) (f w))
    (la : Tendsto a (𝓝[strip m] ((y : ℂ) * Complex.I)) (𝓝 l)) (lb : Tendsto b (𝓝[strip m] ((y : ℂ) * Complex.I)) (𝓝 l)) :
    ∀ w ∈ strip m, a w = b w := by
  intro w hw
  have := N79_2.neBot_left hm y
  have h1 := N79_2.const_of_two_pi (N79_2.convex_strip m).isPreconnected (ha.sub hb) fun v hv => N79_2.argOf_sub (ha' v hv) (hb' v hv)
  have h2 : Tendsto (fun v => a v - b v) (𝓝[strip m] ((y : ℂ) * Complex.I)) (𝓝 (a w - b w)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv => h1 w hw v hv)
  have h3 := tendsto_nhds_unique h2 (la.sub lb)
  rw [sub_self] at h3
  exact sub_eq_zero.1 h3

theorem argOf_div {a b : ℝ} {z u : ℂ} (h : ArgOf b (z * u)) (h' : ArgOf a z) : ArgOf (b - a) u := by
  have hu : u ≠ 0 := right_ne_zero_of_mul h.1
  refine ⟨hu, ?_⟩
  have h1 : z * u = (‖z‖ : ℂ) * cis a * ((‖u‖ : ℂ) * cis (b - a)) := by
    rw [h.2, norm_mul]
    have : cis b = cis a * cis (b - a) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; push_cast; ring
  rw [← h'.2] at h1
  exact mul_left_cancel₀ h'.1 h1

/-- The lift of the disk coordinate has the argument of the other group, and so has its derivative. -/
theorem arm_ref (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) :
    (∀ w ∈ strip I.modulus, (Col.armLift I e w).im = refArg I w) ∧ ∀ w ∈ strip I.modulus, Col.armTurn I e w = refTurn I w - refArg I w := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hFd, h0, -, -, -, -, -, hmod, -⟩ := QLines.ref_strip hI (tipRead hI)
  obtain ⟨α, -, -, -, hαd, -, -, ⟨hac, haa, -, -, hal⟩, hbl, -, -, hbe⟩ := QLines.ref_data hI (tipRead hI)
  have hd : Tendsto (refArg I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I)) (𝓝 (e.w I.time)) := by
    have := hal I.driver
    rwa [hαd, (ref_end hI he hst).2] at this
  obtain ⟨L₀, hL₀, hLe⟩ := N79_2.exists_strip_log hm hFd h0
  have hex : ∃ L : ℂ → ℂ, DifferentiableOn ℂ L I.openStrip ∧ (∀ w ∈ I.openStrip, Complex.exp (L w) = value (e.j I.time (I.logPoint w))) ∧
      Tendsto L (𝓝[I.openStrip] (I.driver*Complex.I)) (𝓝 (e.w I.time*Complex.I)) := by
    have hne := N79_2.neBot_left hm I.driver
    obtain ⟨w₀, hw₀⟩ : (strip I.modulus).Nonempty := (hne.nonempty_of_mem self_mem_nhdsWithin)
    have ha0 : ∀ w ∈ strip I.modulus, ArgOf (L₀ w).im (stubMap I w) := fun w hw =>
      N79_2.argOf_of_exp (k := 0) (hLe w hw) (by simp)
    obtain ⟨k, hk⟩ := N79_2.argOf_sub (ha0 w₀ hw₀) (haa w₀ hw₀)
    have h1 : ∀ w ∈ strip I.modulus, (L₀ w).im - refArg I w = k * (2 * π) := fun w hw => by
      rw [← hk]
      exact N79_2.const_of_two_pi (h := fun w => (L₀ w).im - refArg I w) (N79_2.convex_strip _).isPreconnected
        ((Complex.continuous_im.comp_continuousOn hL₀.continuousOn).sub hac) (fun v hv => N79_2.argOf_sub (ha0 v hv) (haa v hv)) w hw w₀ hw₀
    refine ⟨fun w => L₀ w - k * (2 * π * Complex.I), hL₀.sub_const _, fun w hw => ?_, ?_⟩
    · rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hLe w hw, stub_read hI he hst]
    · have h2 : Tendsto (fun w => ((Real.log ‖stubMap I w‖ : ℝ) : ℂ) + (refArg I w : ℂ) * Complex.I)
          (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I)) (𝓝 (((Real.log 1 : ℝ) : ℂ) + (e.w I.time : ℂ) * Complex.I)) :=
        ((Complex.continuous_ofReal.tendsto _).comp ((Real.continuousAt_log one_ne_zero).tendsto.comp (hmod I.driver))).add
          (((Complex.continuous_ofReal.tendsto _).comp hd).mul_const _)
      rw [Real.log_one, Complex.ofReal_zero, zero_add] at h2
      refine h2.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
      have h3 : Real.log ‖stubMap I w‖ = (L₀ w).re := by rw [← hLe w hw, Complex.norm_exp, Real.log_exp]
      have h4 : refArg I w = (L₀ w).im - k * (2 * π) := by linarith [h1 w hw]
      rw [h3, h4]
      apply Complex.ext <;> simp
  have hsp := Classical.epsilon_spec hex
  change DifferentiableOn ℂ (Col.armLift I e) (strip I.modulus) ∧
    (∀ w ∈ strip I.modulus, Complex.exp (Col.armLift I e w) = value (e.j I.time (I.logPoint w))) ∧ _ at hsp
  obtain ⟨s1, s2, s3⟩ := hsp
  have hexp : ∀ w ∈ strip I.modulus, Complex.exp (Col.armLift I e w) = stubMap I w := fun w hw => by rw [s2 w hw, stub_read hI he hst]
  have him : ∀ w ∈ strip I.modulus, (Col.armLift I e w).im = refArg I w := by
    refine arg_unique hm (f := stubMap I) (y := I.driver) (Complex.continuous_im.comp_continuousOn s1.continuousOn) hac
      (fun w hw => N79_2.argOf_of_exp (k := 0) (hexp w hw) (by simp)) haa ?_ hd
    have h5 := (Complex.continuous_im.tendsto _).comp s3
    rw [show ((e.w I.time : ℂ) * Complex.I).im = e.w I.time by simp] at h5
    exact h5
  refine ⟨him, ?_⟩
  have hder : ∀ w ∈ strip I.modulus, ArgOf (refTurn I w - refArg I w) (deriv (Col.armLift I e) w) := fun w hw => by
    have hn := (N79_2.isOpen_strip I.modulus).mem_nhds hw
    have h1 : stubMap I =ᶠ[𝓝 w] fun v => Complex.exp (Col.armLift I e v) := by filter_upwards [hn] with v hv using (hexp v hv).symm
    have h2 : deriv (stubMap I) w = stubMap I w * deriv (Col.armLift I e) w := by
      rw [h1.deriv_eq, ((s1.differentiableAt hn).hasDerivAt.cexp).deriv, hexp w hw]
    exact argOf_div (h2 ▸ hbl.2 w hw) (haa w hw)
  have hsp' := Classical.epsilon_spec (p := fun a : ℂ → ℝ => Lift I.openStrip (Col.armLift I e) a ∧
    Tendsto a (𝓝[I.openStrip] (I.driver*Complex.I)) (𝓝 π)) ⟨fun w => refTurn I w - refArg I w, ⟨hbl.1.sub hac, hder⟩, hbe I.driver⟩
  exact arg_unique hm hsp'.1.1 (hbl.1.sub hac) hsp'.1.2 hder hsp'.2 (hbe I.driver)

theorem strength_eq (hp : p.good) : (QLines.refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
  have htot : (QLines.refWord p I).total = p.ρ := by
    change ∑ _i : Fin 1, p.ρ = p.ρ
    exact Fin.sum_univ_one _
  have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  unfold CircleWord.strength AnnularCut.γ fullTurn
  rw [htot]
  congr 1
  unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
  field_simp
  ring

/-- **The two shifts cancel** at a point of the plane under the strip, and the disk coordinate is the same. -/
theorem shift_eq (hp : p.good) (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) {w : ℂ} (hw : w ∈ strip I.modulus) :
    QLines.diskShift p I (Pl I w) + Col.corr p I e w = 0 ∧ QLines.diskPoint I (Pl I w) = armDisk I e w := by
  have hc := N79_1PosSta.cover hI
  have hE : N79_1PosSta.E I w = Pl I w := rfl
  have h1 : QLines.stripPoint I (Pl I w) ∈ strip I.modulus := hc.mem _ ⟨w, hw, hE⟩
  have h2 : N79_1PosSta.E I (QLines.stripPoint I (Pl I w)) = Pl I w := hc.right _ ⟨w, hw, hE⟩
  obtain ⟨j, hj⟩ := hc.inj w hw _ h1 (hE.trans h2.symm)
  obtain ⟨ha, ht⟩ := arm_ref hI he hst
  constructor
  · have h3 := QLines.shift_periodic p I hp hI (tipRead hI) w hw j
    simp only at h3
    rw [← hj] at h3
    unfold QLines.diskShift Col.corr
    rw [h3, strength_eq hp, ha w hw, ht w hw]
    ring
  · unfold QLines.diskPoint
    rw [stub_arm hI he hst h1]
    show gq e I.time (Pl I _) = gq e I.time (Pl I w)
    exact congrArg _ h2

end IGBlueprint.Lib.N80_3Fin.Fol
