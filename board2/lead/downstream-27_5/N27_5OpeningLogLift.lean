import IGBlueprint.Lib.N27_5OpeningComposition
import IGBlueprint.Lib.N27_5ConicSheetLift

/-! The actual logarithm of a reciprocal opening carries the normalized
right-half-plane argument. On its real base the divided-difference
lift has the literal value -π/2 in both orientations. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5OpeningLogLift
open N5_3LiftDivide N27_5GateLift N27_5LogExterior N27_5ConicSheetLift N21_3 N4_2

abbrev openingLog (o : Opening) (z : ℂ) := -o.lift z

def openingPhase (o : Opening) (z : ℂ) := (o.dlift z).im-(o.lift z).im-π

/-- The argument of `(-log f)'` uses the actual two normalized
opening logarithms, with the negative multiplier's -π branch. -/
theorem opening_phase_lift (o : Opening) {U : Set ℂ} (hU : IsOpen U)
    (hL : DifferentiableOn ℂ o.lift U) (hD : DifferentiableOn ℂ o.dlift U)
    (hLe : ∀ z∈U,Complex.exp (o.lift z)=o.f z)
    (hDe : ∀ z∈U,Complex.exp (o.dlift z)=deriv o.f z) :
    Lift U (openingLog o) (openingPhase o) := by
  refine ⟨((Complex.continuous_im.comp_continuousOn hD.continuousOn).sub
    (Complex.continuous_im.comp_continuousOn hL.continuousOn)).sub_const _,?_⟩
  intro z hz
  have hd := (hL.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hd' := hd.cexp.congr_of_eventuallyEq ((hU.mem_nhds hz).mono (fun v hv=>(hLe v hv).symm))
  have hder : deriv o.f z=o.f z*deriv o.lift z := by simpa [hLe z hz] using hd'.deriv
  have hFne : o.f z≠0 := hLe z hz ▸ Complex.exp_ne_zero _
  have hW : deriv (openingLog o) z= -(deriv o.f z/o.f z) := by
    unfold openingLog
    rw [hd.neg.deriv,hder,mul_comm (o.f z),mul_div_cancel_right₀ _ hFne]
  have hβ := N4_5X.argOf_exp (o.dlift z)
  have hδ := N4_5X.argOf_exp (o.lift z)
  rw [hDe z hz] at hβ
  rw [hLe z hz] at hδ
  have hneg : ArgOf (-π) (-1:ℂ) := by
    refine ⟨by norm_num,?_⟩
    simp [cis,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
  have h := N4_5X.argOf_mul (argOf_quotient hβ hδ) hneg
  rw [hW]
  convert h using 1
  · unfold openingPhase;ring
  · ring

/-- A valid opening maps into the right log half-plane whenever its
actual disk coordinate has modulus less than one. -/
theorem openingLog_mem {o : Opening} {z : ℂ} (hL : Complex.exp (o.lift z)=o.f z)
    (hf : o.f z∈D) : openingLog o z∈RightHalf := by
  change o.f z∈ball (0:ℂ) 1 at hf
  rw [←hL,mem_ball,dist_zero_right,Complex.norm_exp,Real.exp_lt_one_iff] at hf
  change 0<(-o.lift z).re
  rw [Complex.neg_re]
  exact neg_pos.2 hf

/-- Injectivity of the actual reciprocal opening gives injectivity of
its chosen logarithm on the same domain. -/
theorem openingLog_inj (o : Opening) {U : Set ℂ} (hi : InjOn o.f U)
    (hL : ∀ z∈U,Complex.exp (o.lift z)=o.f z) : InjOn (openingLog o) U := by
  intro u hu v hv he
  have h := congrArg (fun a : ℂ=>Complex.exp (-a)) he
  change Complex.exp (-(-o.lift u))=Complex.exp (-(-o.lift v)) at h
  simp only [neg_neg,hL u hu,hL v hv] at h
  exact hi hu hv h

/-- The actual normalized log opening has a continuous symmetric pair
lift, including its real derivative normalization on the diagonal. -/
theorem exists_openingLog_pair (o : Opening) {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hUne : U.Nonempty) (hL : DifferentiableOn ℂ o.lift U) (hD : DifferentiableOn ℂ o.dlift U)
    (hLe : ∀ z∈U,Complex.exp (o.lift z)=o.f z)
    (hDe : ∀ z∈U,Complex.exp (o.dlift z)=deriv o.f z) (hi : InjOn o.f U) :
    ∃ A : ℂ→ℂ→ℝ,ContinuousOn (Function.uncurry A) (U×ˢ U) ∧
      (∀ u∈U,∀ v∈U,ArgOf (A u v) (dd (openingLog o) u v)) ∧
      (∀ u∈U,∀ v∈U,A u v=A v u) ∧ ∀ u∈U,A u u=openingPhase o u := by
  obtain ⟨u,hu⟩ := hUne
  have hW : DifferentiableOn ℂ (openingLog o) U := hL.neg
  have hWi := openingLog_inj o hi hLe
  have hA := opening_phase_lift o hU hL hD hLe hDe
  have hn : ∀ z∈U,deriv (openingLog o) z≠0 := fun z hz=>QuantumZipper.CA.deriv_ne_zero_of_injOn hU hW hWi hz
  obtain ⟨B,hBc,hB,hDiag⟩ := exists_dd_lift hconv hU hu hW hWi hn hA
  let A (u v : ℂ) := B (u,v)
  have hSwap : ContinuousOn (fun p : ℂ×ℂ=>B (p.2,p.1)) (U×ˢ U) :=
    hBc.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun p hp=>⟨hp.2,hp.1⟩)
  have hArgSwap (p : ℂ×ℂ) (hp : p∈U×ˢ U) : ArgOf (B (p.2,p.1)) (dd (openingLog o) p.1 p.2) := by
    rw [dd_eq_dslope,dslope_pair_symm,←dd_eq_dslope]
    exact hB (p.2,p.1) ⟨hp.2,hp.1⟩
  have he := N5_3LiftBase.arg_lifts_eqOn (hconv.prod hconv).isPreconnected hBc hSwap hB hArgSwap
    (show (u,u)∈U×ˢ U from ⟨hu,hu⟩) rfl
  exact ⟨A,hBc,fun u hu v hv=>hB (u,v) ⟨hu,hv⟩,
    fun u hu v hv=>he (show (u,v)∈U×ˢ U from ⟨hu,hv⟩),hDiag⟩

/-- On the real bank the log opening reverses the imaginary
coordinate. Its normalized quotient argument remains -π/2 even when
the order of the two real coordinates is reversed. -/
theorem openingLog_real_pair (o : Opening) {U : Set ℂ} {I : Set ℝ}
    (hI : IsPreconnected I) (hne : I.Nonempty) (hIU : MapsTo Complex.ofReal I U)
    (hRe : ∀ t∈I,(o.lift (t:ℂ)).re=0)
    (hIm : StrictMonoOn (fun t : ℝ=>(o.lift (t:ℂ)).im) I)
    (hPhase : ∀ t∈I,(o.dlift (t:ℂ)).im=(o.lift (t:ℂ)).im+π/2)
    {A : ℂ→ℂ→ℝ} (hAc : ContinuousOn (Function.uncurry A) (U×ˢ U))
    (hA : ∀ u∈U,∀ v∈U,ArgOf (A u v) (dd (openingLog o) u v))
    (hDiag : ∀ u∈U,A u u=openingPhase o u) :
    ∀ u∈I,∀ v∈I,A (u:ℂ) (v:ℂ)= -(π/2) := by
  let C (p : ℝ×ℝ) := A (p.1:ℂ) (p.2:ℂ)
  let f (p : ℝ×ℝ) := dd (openingLog o) (p.1:ℂ) (p.2:ℂ)
  have hCc : ContinuousOn C (I×ˢ I) := hAc.comp
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
    (fun p hp=>⟨hIU hp.1,hIU hp.2⟩)
  have hdiag (u : ℝ) (hu : u∈I) : A (u:ℂ) (u:ℂ)= -(π/2) := by
    rw [hDiag _ (hIU hu),openingPhase,hPhase u hu]
    ring
  have hArg (p : ℝ×ℝ) (hp : p∈I×ˢ I) : ArgOf (-(π/2)) (f p) := by
    rcases p with ⟨u,v⟩
    by_cases he : u=v
    · subst v
      rw [←hdiag u hp.1]
      exact hA _ (hIU hp.1) _ (hIU hp.1)
    · have hc : (u:ℂ)≠(v:ℂ) := by exact_mod_cast he
      have hf : f (u,v)=(openingLog o (u:ℂ)-openingLog o (v:ℂ))/((u-v:ℝ):ℂ) := by
        unfold f dd
        rw [if_neg hc,Complex.ofReal_sub]
      have hre : (f (u,v)).re=0 := by
        rw [hf,Complex.div_ofReal_re,Complex.sub_re]
        simp [openingLog,hRe u hp.1,hRe v hp.2]
      have him : (f (u,v)).im<0 := by
        rw [hf,Complex.div_ofReal_im,Complex.sub_im]
        simp only [openingLog,Complex.neg_im]
        rcases lt_or_gt_of_ne he with huv|hvu
        · exact div_neg_of_pos_of_neg (by linarith [hIm hp.1 hp.2 huv]) (sub_neg.2 huv)
        · exact div_neg_of_neg_of_pos (by linarith [hIm hp.2 hp.1 hvu]) (sub_pos.2 hvu)
      have ha := N4_2.argOf_arg (fun h=>by rw [h,Complex.zero_im] at him;exact lt_irrefl _ him)
      rw [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨hre,him⟩] at ha
      exact ha
  obtain ⟨u,hu⟩ := hne
  have he := N5_3LiftBase.arg_lifts_eqOn (hI.prod hI) hCc continuousOn_const
    (fun p hp=>hA _ (hIU hp.1) _ (hIU hp.2)) hArg (show (u,u)∈I×ˢ I from ⟨hu,hu⟩) (hdiag u hu)
  exact fun u hu v hv=>he (show (u,v)∈I×ˢ I from ⟨hu,hv⟩)

/-- The diagonal of the physical composite lift is exactly the real
calibration argument appearing in the conic mean formula. -/
theorem physical_phase_eq {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (o : Opening) {z : ℂ} (hw : openingLog o z∈RightHalf)
    (j : ℤ) :
    let q := Complex.exp (Psi e s (openingLog o z))
    let Q := e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) q
    let L := e.extLog s (fun x=>-x^2*deriv (e.jCoord s) x/Real.exp s) q
    openingPhase o z+phase e s (openingLog o z)+(Psi e s (openingLog o z)).im+(j:ℝ)*fullTurn=
      2*Q.im-L.im-π-2*(o.lift z).im+(o.dlift z).im+(j:ℝ)*fullTurn := by
  dsimp only
  have he := exteriorQ_eq_logTipDisk hf (exp_Psi_mem hf hw)
  rw [jCoord_exp_Psi hf hw] at he
  have hIm : (Psi e s (openingLog o z)).im=
      (e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) (Complex.exp (Psi e s (openingLog o z)))).im-(o.lift z).im := by
    conv_lhs => unfold Psi
    rw [←he]
    simp only [Complex.add_im,Complex.ofReal_im,zero_add,openingLog,Complex.neg_im]
    ring
  rw [hIm]
  unfold openingPhase phase
  simp only [Complex.sub_im]
  ring

end IGBlueprint.Lib.N27_5OpeningLogLift

#print axioms IGBlueprint.Lib.N27_5OpeningLogLift.opening_phase_lift
#print axioms IGBlueprint.Lib.N27_5OpeningLogLift.openingLog_mem
#print axioms IGBlueprint.Lib.N27_5OpeningLogLift.exists_openingLog_pair
#print axioms IGBlueprint.Lib.N27_5OpeningLogLift.openingLog_real_pair
#print axioms IGBlueprint.Lib.N27_5OpeningLogLift.physical_phase_eq
