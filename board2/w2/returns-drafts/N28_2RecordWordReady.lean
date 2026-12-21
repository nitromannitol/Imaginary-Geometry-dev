import IGBlueprint.Lib.N28_2RationalRecordWord
import IGBlueprint.Lib.SchrammWilson
import IGBlueprint.Lib.N5_2Ready

set_option autoImplicit false
noncomputable section

open Set Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn

/-- Clearing the pole in a reciprocal opening gives the usual real
Cayley coordinate multiplied by the positive imaginary part of the
selected target. The initial driver maps to zero. -/
theorem opening_cayley_coordinate (o : Opening) (u : ℂ) (hne : u≠o.poleImage) :
    o.inv u=(o.z.re:ℂ)-(o.z.im:ℂ)*SW.cay u o.poleImage := by
  unfold Opening.inv SW.cay
  have hden := sub_ne_zero.2 hne
  apply (div_eq_iff hden).2
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hden]
  rw [show star o.z=(o.z.re:ℂ)-(o.z.im:ℂ)*Complex.I by apply Complex.ext <;> simp,
    show o.z=(o.z.re:ℂ)+(o.z.im:ℂ)*Complex.I by exact (Complex.re_add_im o.z).symm]
  ring

/-- The sign of every actual reference force location agrees with its
side in the original cyclic ordering, including a force at the tip.
This uses the globally defined Cayley coordinate, not a local branch
of the opening's analytic logarithm. -/
theorem opening_location_side {w v ρ : ℝ} {z : ℂ} {R x : ℝ}
    (hz : 0<z.im) (hgap : v+fullTurn-w∈Icc 0 fullTurn)
    (hne : cis v≠(before w v ρ z R x).poleImage) :
    let o := before w v ρ z R x
    let d := v+fullTurn-w
    (d<o.pivot → 0≤o.location (0:Fin 1)) ∧
      (o.pivot<d → o.location (0:Fin 1)≤0) := by
  intro o d
  obtain ⟨hθ,hP⟩ := N29_1.opening_pivot_spec w v ρ z R x hz
  let α := -o.pivot/2
  let β := (d-o.pivot)/2
  have ha : -π<α ∧ α<0 := by dsimp [α];unfold fullTurn at hθ;constructor <;> linarith [hθ.1,hθ.2]
  have hsa : Real.sin α<0 := Real.sin_neg_of_neg_of_neg_pi_lt ha.2 ha.1
  have hβ : -π<β ∧ β<π := by dsimp [β,d];unfold fullTurn at hgap hθ;constructor <;> linarith [hθ.1,hθ.2,hgap.1,hgap.2]
  have hdne : d≠o.pivot := by
    intro he
    apply hne
    rw [←hP,←he]
    change cis v=cis (w+(v+fullTurn-w))
    rw [show w+(v+fullTurn-w)=v+2*π by unfold fullTurn;ring]
    simpa using (cis_sub_two_pi (v+2*π)).symm
  have hbs : Real.sin β≠0 := by
    intro h
    have hb := (Real.sin_eq_zero_iff_of_lt_of_lt hβ.1 hβ.2).1 h
    exact hdne (by dsimp [β] at hb;linarith)
  have hz0 : z≠0 := by intro h;rw [h,Complex.zero_im] at hz;exact (lt_irrefl 0 hz)
  have hf : o.f 0=cis w := by
    change cis w*star z/z*(0-z)/(0-star z)=cis w
    field_simp [hz0,star_ne_zero.2 hz0]
    ring
  obtain ⟨hstart,hInv⟩ := N29_1.opening_inv_f_real o hz 0
  rw [show o.f (0:ℂ)=cis w from hf] at hstart hInv
  have hcal := opening_cayley_coordinate o (cis w) hstart
  rw [←hP,SW.cay_cis (θ:=w) (a:=w+o.pivot)
    (by rw [show (w-(w+o.pivot))/2=α by dsimp [α];ring];exact hsa.ne)] at hcal
  rw [show (w-(w+o.pivot))/2=α by dsimp [α];ring] at hcal
  rw [hInv] at hcal
  have hcal' := congrArg Complex.re hcal
  change (0:ℝ)=_ at hcal'
  simp [Complex.sub_re,Complex.mul_re] at hcal'
  have hcal'' : z.re=z.im*Real.cot α := by simpa [o,PlaneTurn.before] using sub_eq_zero.1 hcal'.symm
  have hvd : cis v=cis (w+d) := by
    dsimp [d];rw [show w+(v+fullTurn-w)=v+2*π by unfold fullTurn;ring]
    simpa using (cis_sub_two_pi (v+2*π)).symm
  have hloc := opening_cayley_coordinate o (cis v) hne
  rw [hvd,←hP,SW.cay_cis (θ:=w+d) (a:=w+o.pivot)
    (by rw [show (w+d-(w+o.pivot))/2=β by dsimp [β];ring];exact hbs)] at hloc
  rw [show (w+d-(w+o.pivot))/2=β by dsimp [β];ring] at hloc
  have hloc' := congrArg Complex.re hloc
  change o.location (0:Fin 1)=_ at hloc'
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at hloc'
  change o.location (0:Fin 1)=z.re-z.im*Real.cot β at hloc'
  have hdiff : Real.cot α-Real.cot β=Real.sin (β-α)/(Real.sin α*Real.sin β) := by
    rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin,Real.sin_sub]
    field_simp [hsa.ne,hbs]
    ring
  have hFormula : o.location (0:Fin 1)=z.im*Real.sin (d/2)/(Real.sin α*Real.sin β) := by
    rw [hloc',hcal'',←mul_sub,hdiff,show β-α=d/2 by dsimp [α,β];ring]
    ring
  have hsin : 0≤Real.sin (d/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp [d];linarith [hgap.1]) (by dsimp [d];unfold fullTurn at hgap;linarith [hgap.2])
  constructor
  · intro hd
    rw [hFormula]
    apply div_nonneg (mul_nonneg hz.le hsin)
    exact mul_nonneg_of_nonpos_of_nonpos hsa.le (Real.sin_neg_of_neg_of_neg_pi_lt (by dsimp [β];linarith) hβ.1).le
  · intro hd
    rw [hFormula]
    apply div_nonpos_of_nonneg_of_nonpos (mul_nonneg hz.le hsin)
    exact mul_nonpos_of_nonpos_of_nonneg hsa.le (Real.sin_pos_of_pos_of_lt_pi (by dsimp [β];linarith) hβ.2).le

/-- Any singleton word on the correct closed side is ready when its
weight exceeds the ordinary continuation threshold −2. -/
theorem ready_one_signed (s : Side) {u ρ : ℝ} (hρ : -2<ρ)
    (hu : s.select (u≤0) (0≤u)) : (Word.one s u ρ).ready := by
  apply N5_2.ready_of_legal
  constructor
  · cases s
    · change (⟨[(u,ρ)],[]⟩ : Word).ordered
      have hx : ∀ i,(⟨[(u,ρ)],[]⟩ : Word).xL i=u := by
        intro i
        have hi : i=⟨0,by simp⟩ := Fin.ext (by simpa using i.2)
        subst i
        rfl
      exact ⟨fun i j _=>by rw [hx,hx],fun i=>by rw [hx];exact hu,
        fun i=>i.elim0,fun i=>i.elim0⟩
    · change (⟨[],[(u,ρ)]⟩ : Word).ordered
      have hx : ∀ i,(⟨[],[(u,ρ)]⟩ : Word).xR i=u := by
        intro i
        have hi : i=⟨0,by simp⟩ := Fin.ext (by simpa using i.2)
        subst i
        rfl
      exact ⟨fun i=>i.elim0,fun i=>i.elim0,fun i j _=>by rw [hx,hx],fun i=>by rw [hx];exact hu⟩
  · intro e r hr
    cases s <;> cases e <;> simp [Word.one,Word.cum,Word.atSide,Side.select,Fin.sum_univ_one]
    all_goals split_ifs <;> linarith

end IGBlueprint.Lib.N28_2
