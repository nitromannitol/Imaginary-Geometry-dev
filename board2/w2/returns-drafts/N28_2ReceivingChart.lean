import IGBlueprint.Lib.N28_2LocalBankGraph
import IGBlueprint.Lib.N4_6

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N6_3Nest

/-- A collision's normalized one-force reference has no other
mark on the receiving ray, and all genuine points on that ray have
the entire original charge. -/
theorem genuine_one_bank {s : Side} {v y : ℝ} (hy : y∈s.ray) :
    y∉(Word.one s 0 v).marks ∧ (Word.one s 0 v).cum s |y|=v := by
  have hy0 : y≠0 := by
    intro he
    simpa [Side.ray,he] using hy
  constructor
  · cases s <;> simp [Word.marks,Word.one,Side.select,Word.xL,Word.xR,
      InteractingSLE.forceJumpSet,hy0]
  · cases s
    · show (∑ i : Fin 1, if |([((0:ℝ),v)].get i).1|≤|y| then
        ([((0:ℝ),v)].get i).2 else 0)=v
      simp
    · show (∑ i : Fin 1, if |([((0:ℝ),v)].get i).1|≤|y| then
        ([((0:ℝ),v)].get i).2 else 0)=v
      simp

/-- An actual reflected comparison chart around a genuine one-force
receiving interval supplies the precise frozen BankView hypotheses.
Its retained-field support stays in the middle reference cap. -/
theorem one_bank_view {r v : ℝ} (hr : 0<r) (hv : -2<v) {s : Side}
    {T : ℂ→ℂ} {a : ℂ→ℝ}
    (hTc : ContinuousOn T (cdisk r)) (hTi : InjOn T (cdisk r))
    (hTd : DifferentiableOn ℂ T (halfDisk r))
    (hTm : MapsTo T (halfDisk r) (halfDisk 2))
    (hA : Lift (halfDisk r) T a)
    (hreal : ∀ x∈Icc (-r) r,T (x:ℂ)=((T x).re:ℂ))
    (hmono : StrictMonoOn (fun x : ℝ=>(T x).re) (Icc (-r) r))
    (hside : ∀ x∈Ioo (-r) r,(T x).re∈s.ray) :
    let C := semiCap r
    let A : BankView := ⟨Word.one s 0 v,fun z=>pt (T (value z)),a⟩
    A.good C v s ∧ MapsTo (localCoord A.f) (points C.inside) (points (hCap 2)) := by
  intro C A
  have hcl : closure (onSphere C.inside)=pt '' cdisk r := by
    change closure (onSphere (hCap r))=_
    rw [onSphere_hCap,closure_semi hr]
  have hp : points C.inside=halfDisk r := (N26_2.isOpen_halfDisk r).interior_eq
  have hp2 : points (hCap 2)=halfDisk 2 := (N26_2.isOpen_halfDisk 2).interior_eq
  have hf : localCoord A.f=T := rfl
  refine ⟨⟨N4_6.ready_one s hv,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [hcl]
    have hvC : ContinuousOn value (pt '' cdisk r) :=
      fun z hz=>(N4_5.continuousAt_value (by obtain ⟨w,hw,rfl⟩ := hz; exact OnePoint.coe_ne_infty w)).continuousWithinAt
    exact OnePoint.continuous_coe.continuousOn.comp (hTc.comp hvC (by rintro _ ⟨z,hz,rfl⟩;exact hz))
      (mapsTo_univ _ _)
  · rw [hcl]
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    exact congrArg pt (hTi hz hw (OnePoint.coe_injective he))
  · change MapsTo A.f (onSphere (hCap r)) half
    rw [onSphere_hCap]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨T z,(hTm hz).1,rfl⟩
  · rintro ⟨z,hz,he⟩
    exact OnePoint.coe_ne_infty (T (value z)) he
  · rwa [hf,hp]
  · rwa [hf,hp]
  · exact hmono
  · intro x hx
    have hx' : x∈Ioo (-r) r := hx
    obtain ⟨hm,hcum⟩ := genuine_one_bank (v:=v) (hside x hx')
    exact ⟨(T x).re,hside x hx',congrArg pt (hreal x (Ioo_subset_Icc_self hx')),hm,hcum⟩
  · rwa [hf,hp,hp2]

end IGBlueprint.Lib.N28_2
