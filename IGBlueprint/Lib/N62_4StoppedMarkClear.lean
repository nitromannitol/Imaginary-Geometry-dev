import IGBlueprint.Lib.N62_4ForwardAccess
import IGBlueprint.Lib.N62_4ForwardCarrier

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (Hbar fwdMap)
open N4_6ForwardValue

/-- Every real point in the reflected image of the buffered retained
piece is either the centered opening or the forward image of an
unmarked physical point on the same live bank of the second stage. -/
theorem stopped_image_marks_clear {a b : Stage} {w : Word}
    (hb : b.generated) (hbW : Continuous b.W) (hb0 : b.W 0=0)
    (hbTop : b.life=⊤) (hForce : (w,b)∈forceCarrier)
    {t u : ℝ≥0} (hu0 : 0<u) {s : Side} (hRec : N2_8.NewRecord b s u)
    (hWord : (b.reword w u).ordered)
    {K U : Set ℂ} (hKU : K⊆U) (hUs : MapsTo conj U U)
    {T P : ℂ→ℂ} (hPi : InjOn P U) (hP0 : P 0=0)
    (hPs : ∀ z∈U,P (conj z)=conj (P z))
    (hEq : EqOn (zipComplex b u ∘ P) (T ∘ zipComplex a t) (U∩Hbar))
    (hBank : ∀ v : ℝ,(v:ℂ)∈K → v≠0 →
      ∃ y : ℝ,T (zipComplex a t v)=(y:ℂ) ∧
        s.sign*(b.η u).re<s.sign*y ∧ y∉w.marks) :
    ∀ y∈(b.reword w u).marks,(y:ℂ)∈P '' K → y=0 := by
  have hu : (u:ℝ≥0∞)<b.life := by rw [hbTop]; exact ENNReal.coe_lt_top
  intro y hy hyK
  obtain ⟨z,hz,he⟩ := hyK
  have hsym := hPs z (hKU hz)
  rw [he,conj_ofReal] at hsym
  have hzR : conj z=z := hPi (hUs (hKU hz)) (hKU hz) (hsym.trans he.symm)
  have hzr : z=(z.re:ℂ) := Complex.ext rfl (by simp [conj_eq_iff_im.mp hzR])
  by_contra hy0
  have hz0 : z.re≠0 := by
    intro h
    rw [hzr,h,ofReal_zero,hP0] at he
    exact hy0 (by exact_mod_cast he.symm)
  obtain ⟨v,hv,hvside,hvmark⟩ := hBank z.re (hzr ▸ hz) hz0
  have hzbar : z∈Hbar := by rw [hzr]; simp [Hbar]
  have h := hEq ⟨hKU hz,hzbar⟩
  change zipComplex b u (P z)=T (zipComplex a t z) at h
  rw [he,hzr,hv] at h
  have hZpt := (zipComplex_geom hb hbW hb0 hu0 hu).2.1 (y:ℂ) (by simp [Hbar])
  have hZip : b.zipChart u (realPt y)=realPt v := hZpt.symm.trans (congrArg pt h)
  obtain ⟨p,hplim,hp⟩ := forward_access hb hbW hb0 hu0 hu hRec
  obtain ⟨hps,hpzip,hplive,hpfwd⟩ := hp v hvside
  have hyEq : y=p v := Complex.ofReal_injective ((forward_eq_of_zip_live hb hbW hb0 hu0 hu hZip hplive).symm.trans hpfwd)
  rw [hyEq] at hy
  have hvRealSide : v∈s.ray := (hRec.2.1 : 0<s.sign*(b.η u).re).trans hvside
  obtain ⟨f,hf⟩ := hplive
  exact carrier_forward_not_reword_mark hbW hb0 hForce hbTop hu hvRealSide hvmark hps hf hpfwd hWord hy

end IGBlueprint.Lib.N62_4
