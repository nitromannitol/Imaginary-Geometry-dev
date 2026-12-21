import IGBlueprint.Lib.N28_2ClosureSectorArms

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior N27_5AccessSecantLimit

/-- The late incident arm is read in the same sector as the early
one by translating its angular coordinate by the charged full
turn. The normalized log gains exactly the corresponding integer
deck; the pair phase is unchanged. -/
theorem closure_real_coordinates {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) (e : Side)
    {X : ℝ→ℝ} {ell : ℝ→ℂ} {n : ℤ}
    (hE : ∀ v∈Icc u s,
      ell v=(s:ℂ)+bdLog s (a.inv s) (cis (a.w s+e.sign*X v))-
        ((a.w s+e.sign*X v):ℂ)*Complex.I+(n:ℂ)*(2*Real.pi*Complex.I)) :
    let k : ℤ := if e=Side.left then 1 else -1
    let G := extendFrom RightHalf (Psi a s)
    let W := fun z : ℂ=>-((a.w s:ℂ)+z)*Complex.I
    let P := fun t : ℝ=>G (W t)
    let x := fun v=>e.sign*X v
    let y := fun v=>e.sign*(X v-fullTurn)
    (k:ℝ) = -e.sign ∧
      (∀ v∈Icc u s,ell v=deck n (P (x v))) ∧
      (∀ v∈Icc u s,ell v=deck (k+n) (P (y v))) ∧
      ∀ v,W (x v)=W (y v)+(k:ℂ)*(2*Real.pi*Complex.I) := by
  let k : ℤ := if e=Side.left then 1 else -1
  let G := extendFrom RightHalf (Psi a s)
  let W := fun z : ℂ=>-((a.w s:ℂ)+z)*Complex.I
  let P := fun t : ℝ=>G (W t)
  let x := fun v=>e.sign*X v
  let y := fun v=>e.sign*(X v-fullTurn)
  have hk : (k:ℝ) = -e.sign := by cases e <;> norm_num [k,Side.sign]
  obtain ⟨_,_,hG,_⟩ := closure_exterior_extended hg hc
  have hShift (v : ℝ) : W (x v)=W (y v)+(k:ℂ)*(2*Real.pi*Complex.I) := by
    have hk' : (k:ℂ) = ((-e.sign:ℝ):ℂ) := by exact_mod_cast hk
    simp only [W,x,y,hk',fullTurn]
    push_cast
    ring
  have hA (v : ℝ) (hv : v∈Icc u s) : ell v=deck n (P (x v)) := by
    rw [hE v hv]
    have he : W (x v)=-((a.w s+e.sign*X v):ℂ)*Complex.I := by
      simp [W,x]
    rw [P,he,hG]
    simp only [deck,fullTurn]
    push_cast
    ring
  refine ⟨hk,hA,?_,hShift⟩
  intro v hv
  have hz : W (y v)∈closure RightHalf := right_boundary_mem_closure (by simp [W,Complex.mul_re])
  have hPeriod := closure_extended_log_period hg hc k _ hz
  rw [hA v hv,P,hShift v,hPeriod]
  simp only [deck,fullTurn,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat,Int.cast_add]
  ring

end IGBlueprint.Lib.N28_2
