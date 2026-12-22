import IGBlueprint.Lib.N24_3CircleOrientation
import IGBlueprint.Lib.N24_3ReverseChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The actual positive oriented stretch of the circle chart gives
the derivative of its continuous absolute lift. -/
theorem circle_lift_derivative {F : ℂ→ℂ} {ell : ℝ→ℝ} (hc : Continuous ell)
    (hphase : ∀ x,F (cis x)=cis (ell x)) {x d : ℝ}
    (hF : DifferentiableAt ℂ F (cis x))
    (hd : deriv F (cis x)=(d:ℂ)*(F (cis x)/cis x)) : HasDerivAt ell d x := by
  have hcis : HasDerivAt cis (cis x*Complex.I) x := by
    have h := ((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).cexp
    simp only [id_eq,Complex.ofReal_one,one_mul] at h
    exact h
  have hder := hF.hasDerivAt.comp x hcis
  have hder' : HasDerivAt (fun u=>cis (ell u)) (deriv F (cis x)*(cis x*Complex.I)) x := by
    exact hder.congr_of_eventuallyEq (Eventually.of_forall fun u=>(hphase u).symm)
  have h := continuous_angle_derivative (J:=univ) (mem_univ x) hc.continuousAt.continuousWithinAt
    hder'.hasDerivWithinAt
  rw [hasDerivWithinAt_univ] at h
  have hq : cis x≠0 := Complex.exp_ne_zero _
  have hv : cis (ell x)≠0 := Complex.exp_ne_zero _
  apply h.congr_deriv
  rw [hd,hphase x]
  have he : (d:ℂ)*(cis (ell x)/cis x)*(cis x*Complex.I)/cis (ell x)=(d:ℂ)*Complex.I := by
    field_simp [hq,hv] <;> ring
  rw [he]
  simp [Complex.mul_im]

/-- A continuous lift of degree one whose derivative is strictly
positive is an order isomorphism of the complete real angle line. -/
theorem circle_lift_orderIso {ell : ℝ→ℝ} (hc : Continuous ell)
    (hder : ∀ x,0< deriv ell x)
    (hturn : ∀ x,ell (x+fullTurn)=ell x+fullTurn) :
    ∃ E : ℝ ≃o ℝ,∀ x,E x=ell x := by
  have hm := strictMono_of_deriv_pos hder
  have hp : 0< fullTurn := by unfold fullTurn;positivity
  have hplus (n : ℕ) : ell ((n:ℝ)*fullTurn)=ell 0+n*fullTurn := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hturn,ih];ring
  have hminus (n : ℕ) : ell (-(n:ℝ)*fullTurn)=ell 0-n*fullTurn := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hturn (-(n.succ:ℝ)*fullTurn)
      rw [show -(n.succ:ℝ)*fullTurn+fullTurn=-(n:ℝ)*fullTurn by push_cast;ring,ih] at h
      push_cast at h ⊢
      linarith
  have htop : Tendsto ell atTop atTop := hm.monotone.tendsto_atTop_atTop fun b=>by
    obtain ⟨n,hn⟩ := exists_nat_ge ((b-ell 0)/fullTurn)
    refine ⟨n*fullTurn,?_⟩
    rw [hplus]
    have h := (div_le_iff₀ hp).1 hn
    linarith
  have hbot : Tendsto ell atBot atBot := tendsto_atBot_atBot_of_monotone hm.monotone fun b=>by
    obtain ⟨n,hn⟩ := exists_nat_ge ((ell 0-b)/fullTurn)
    refine ⟨-(n:ℝ)*fullTurn,?_⟩
    rw [hminus]
    have h := (div_le_iff₀ hp).1 hn
    linarith
  let E := hm.orderIsoOfSurjective ell (hc.surjective htop hbot)
  exact ⟨E,fun _=>rfl⟩

/-- Opening the real circle at the actual driver gives the order
isomorphism of the bank labels that carries the separator exactly. -/
theorem circle_cut_order {ell : ℝ→ℝ} {U X : ℝ} (E : ℝ ≃o ℝ)
    (hE : ∀ x,E x=ell x) (hturn : ∀ x,ell (x+fullTurn)=ell x+fullTurn) :
    ∃ φ : ℝ ≃o ℝ,φ 0=0 ∧ φ fullTurn=fullTurn ∧
      φ (fullTurn-X)=fullTurn-(imageMark ell U X).2 ∧
      ∀ x,φ x=ell (x-U)-ell (-U) := by
  let f := fun x : ℝ=>ell (x-U)-ell (-U)
  have hfm : StrictMono f := fun a b hab=>sub_lt_sub_right
    (by rw [←hE,←hE];exact E.strictMono (sub_lt_sub_right hab U)) _
  have hfs : Function.Surjective f := by
    intro y
    refine ⟨E.symm (y+ell (-U))+U,?_⟩
    dsimp [f]
    rw [add_sub_cancel_right,←hE,E.apply_symm_apply,add_sub_cancel_right]
  let φ := hfm.orderIsoOfSurjective f hfs
  refine ⟨φ,?_,?_,?_,fun _=>rfl⟩
  · change ell (0-U)-ell (-U)=0; simp
  · change ell (fullTurn-U)-ell (-U)=fullTurn
    rw [show fullTurn-U= -U+fullTurn by ring,hturn];ring
  · change ell (fullTurn-X-U)-ell (-U)=fullTurn-(ell (-U)-ell (-U-X))
    rw [show fullTurn-X-U= -U-X+fullTurn by ring,hturn];ring

end IGBlueprint.Lib.N24_3
