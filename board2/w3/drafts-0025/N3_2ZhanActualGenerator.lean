import IGBlueprint.Lib.N3_2ZhanGeneratorIdentify
import IGBlueprint.Lib.N3_2ZhanDensityLogEq
import IGBlueprint.Lib.N3_2ZhanCorrectionAxis

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE.ZhanGT4
open QuantumZipper (fwdMap IsForwardSol)
namespace IGBlueprint.Lib.N3_2

/-- On the protected physical own-time box the actual four-factor
logarithmic density has zero drifted generator. The original force
ODE, native chart derivatives, and actual Euler equation give the
first, second and frozen-coordinate time derivatives. -/
theorem intermediate_actual_log_generator {W W' a V Q J : ℝ→ℝ} {K : Set ℂ}
    {φ : ℂ→ℂ} {T : ℝ} (h : OwnData W K φ T a W') {b c y r : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (ball (y:ℂ) (2*r)) ((fun z=>fwdMap W t z+W t) '' K))
    (hWm : ∀ t∈Icc b c,(W t:ℂ)∈ball (y:ℂ) r)
    (hq0 : ∀ t∈Icc b c,∀ z∈ball (y:ℂ) r,dslope (ownExt W W' a φ t) (W t) z≠0)
    {t : ℝ} (ht : t∈Icc b c)
    (hV : HasDerivWithinAt V (2/(V t-W t)) (Icc 0 T) t)
    (hQ : HasDerivWithinAt Q (2/(Q t-W t)) (Icc 0 T) t)
    (hJd : HasDerivWithinAt J (-2*J t/(Q t-W t)^2) (Icc 0 T) t)
    {ρ η : ℝ} (hρ : 0<ρ) (hη : 0<η)
    (hclear : ∀ s∈Icc (max 0 (t-η)) (min T (t+η)),
      Disjoint (ball (V t:ℂ) ρ) ((fun z=>fwdMap W s z+W s) '' K))
    (hVW : V t≠W t) (hQW : Q t≠W t) (hVQ : V t≠Q t) (hJ0 : J t≠0)
    (hVF : (ownExt W W' a φ t (V t)).re≠W' (a t))
    {ζ ζ₀ : ℝ} {z z₀ : ℝ→ℂ} (hz : IsForwardSol W' ζ (a T) z)
    (hz₀ : IsForwardSol W' ζ₀ (a T) z₀) (hζ : ζ₀≠ζ)
    (hOB : frzImg W' a ζ₀ t≠(ownExt W W' a φ t (V t)).re)
    (hBC : (ownExt W W' a φ t (V t)).re≠frzImg W' a ζ t)
    (hDet : (deriv (ownExt W W' a φ t) (V t)).re*frzImgD W' a ζ t≠0)
    {k weight : ℝ} (hk : 0<k) (hk4 : k<4) (hw : 0≤weight)
    (hR : intermediateCross (frzA W W' a φ 0 t) (ownExt W W' a φ t (V t)).re
      (frzImg W' a ζ t) (frzImg W' a ζ₀ t)∈Ioo (0:ℝ) 1) :
    let A (s x : ℝ) := (ownExt W W' a φ s x).re
    let A1 (s x : ℝ) := (deriv (ownExt W W' a φ s) x).re
    let O := frzImg W' a ζ₀
    let O1 := frzImgD W' a ζ₀
    let B := fun s=>(ownExt W W' a φ s (V s)).re
    let C := frzImg W' a ζ
    let D := fun s=>(deriv (ownExt W W' a φ s) (V s)).re*frzImgD W' a ζ s/(B s-C s)^2
    let F := frzLogF W W' a φ
    let R (s x : ℝ) := oneTimeLog k weight V Q J s x
    let E (s x : ℝ) := Real.log (intermediateV k weight (intermediateCross (A s x) (B s) (C s) (O s)))
    let N (s x : ℝ) := intermediateNFLog k (A s x) (A1 s x) (O s) (O1 s) (F s)
    let d := fun s (_ : ℝ)=> -weight*(k-4-weight)/(4*k)*Real.log (D s)
    let ℓ := fun s x=>R s x+d s x+E s x+N s x
    let drift := weight/(W t-V t)+(k-6-weight)/(W t-Q t)
    (∀ᶠ x in 𝓝 (W t),DifferentiableAt ℝ (R t) x ∧ DifferentiableAt ℝ (E t) x ∧ DifferentiableAt ℝ (N t) x)→
    ∃ lx lxx lt : ℝ,HasDerivAt (ℓ t) lx (W t) ∧
      HasDerivAt (deriv (ℓ t)) lxx (W t) ∧ HasDerivWithinAt (fun s=>ℓ s (W t)) lt (Icc b c) t ∧
      lt+drift*lx+k/2*(lxx+lx^2)=0 ∧
      k*lx=intermediateCorrection k weight (intermediateCross (A t (W t)) (B t) (C t) (O t))
        (frzA W W' a φ 1 t) (frzA W W' a φ 2 t) (A t (W t)-O t)
        (A t (W t)-B t) (A t (W t)-C t) (W t-V t) (W t-Q t) := by
  intro A A1 O O1 B C D F R E N d ℓ drift hLocal
  obtain ⟨rx,rxx,rt,hRx,hRxx,hRt,hrx,hr⟩ := oneTimeLog_actual_jets hk.ne' hVW.symm hQW.symm hVQ hJ0 hV hQ hJd
  obtain ⟨nx,nxx,nt,hNx,hNxx,hNt,hnx,hn⟩ := intermediateNF_actual_jets h hJ hdisj hWm hq0 ht hz₀ hk.ne'
  obtain ⟨vx,vxx,vt,hVx,hVxx,hVt,hvx,hv⟩ := intermediateV_actual_jets h hJ hdisj hWm hq0 ht hV hρ hη hclear hVW hVF
    hz hz₀ hζ hOB hBC hk hk4 hw hR
  have hDet0 : D t≠0 := div_ne_zero hDet (pow_ne_zero 2 (sub_ne_zero.mpr hBC))
  let p := frzA W W' a φ 1 t/(A t (W t)-B t)
  let q := frzA W W' a φ 1 t/(A t (W t)-C t)
  let u := frzA W W' a φ 2 t/frzA W W' a φ 1 t
  let v := frzA W W' a φ 1 t/(A t (W t)-O t)
  let G := intermediateG k weight (intermediateCross (A t (W t)) (B t) (C t) (O t))
  let dt := -weight*(k-4-weight)/(4*k)*(-2*(p-q)^2+2/(V t-W t)^2)
  have hDt : HasDerivWithinAt (fun s=>d s (W t)) dt (Icc b c) t := by
    have hd := intermediate_determinant_deriv h (hJ ht) hV hρ hη hclear hVW hVF hz hBC
    have hd' := ((Real.hasDerivAt_log hDet0).comp_hasDerivWithinAt t hd).const_mul (-weight*(k-4-weight)/(4*k))
    apply (hd'.mono hJ).congr_deriv
    change _=dt
    dsimp only [dt,p,q]
    field_simp [hDet0] <;> ring
  have hDx : HasDerivAt (d t) 0 (W t) := hasDerivAt_const _ _
  have hDxx : HasDerivAt (deriv (d t)) 0 (W t) := by
    have he : deriv (d t)=fun _=>0 := funext fun x=>(hasDerivAt_const x (d t x)).deriv
    rw [he];exact hasDerivAt_const _ _
  have hLoc : ∀ᶠ x in 𝓝 (W t),DifferentiableAt ℝ (R t) x ∧ DifferentiableAt ℝ (d t) x ∧
      DifferentiableAt ℝ (E t) x ∧ DifferentiableAt ℝ (N t) x :=
    hLocal.mono fun _ h=>⟨h.1,differentiableAt_const _,h.2.1,h.2.2⟩
  have hdEq : dt= -weight*(k-4-weight)/(4*k)*(-2*(p-q)^2+2/(W t-V t)^2) := by
    dsimp [dt];rw [show (V t-W t)^2=(W t-V t)^2 by ring]
  obtain ⟨lx,lxx,lt,hx,hxx,htime,hgen⟩ := intermediate_log_field_at_driver (R:=R) (D:=d) (V:=E) (N:=N)
    (l:=drift) (g:=G) (u:=u) (z:=v) (p:=p) (q:=q) (s:=W t-V t)
    hk.ne' (sub_ne_zero.mpr hVW.symm) hRx hDx hVx hNx hRxx hDxx hVxx hNxx (hRt.mono hJ) hDt hVt hNt
    hLoc hrx rfl rfl hvx hnx hr hdEq hv hn
  refine ⟨lx,lxx,lt,hx,hxx,htime,hgen,?_⟩
  have hEq : lx=rx+0+vx+nx := hx.unique (((hRx.add hDx).add hVx).add hNx)
  rw [hEq,hrx,hvx,hnx]
  change k*(-drift/k+0+G*(p-q)/k+(3-k/2)*(u-2*v)/k)=_
  unfold intermediateCorrection
  dsimp only [drift,G,p,q,u,v]
  field_simp [hk.ne'] <;> ring

end IGBlueprint.Lib.N3_2
