import IGBlueprint.Lib.N27_5Deck
import IGBlueprint.CommonGate
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N9_5M
import IGBlueprint.Lib.N21_3Mode

/-! The conic sheet correction and the carried directed mark change
by exactly the same additive constant under an integer change of sheet.
This uses the actual passage definitions and the seed's own period r. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped Classical Real

namespace IGBlueprint.Lib.N27_5Sheet

open N29_1

/-- Translate an existing logarithm sheet by its exact deck shift. -/
def shifted (l : Sheet) (j : ℤ) : Sheet := ⟨l.z,deck j ∘ l.log⟩

theorem shifted_over {O : Window} {l : Sheet} (h : l.«over» O) (j : ℤ) : (shifted l j).«over» O := by
  refine ⟨?_,fun w hw=>?_⟩
  · change DifferentiableOn ℂ (fun w=>l.log w+fullTurn*j*Complex.I) (points O)
    exact h.1.add_const _
  · change Complex.exp (deck j (l.log w))=w-l.z
    rw [exp_deck,h.2 w hw]

/-- Its harmonic regular-field correction, pointwise. -/
theorem shifted_insertion (l : Sheet) (p : Seed) (j : ℤ) (w : ℂ) :
    (shifted l j).insertion p w=l.insertion p w-p.A*fullTurn*j := by
  unfold shifted Sheet.insertion deck
  simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring

/-- The sheet is a genuine harmonic insertion on the comparison window. -/
theorem insertion_continuous {O : Window} {l : Sheet} (hl : l.«over» O) (p : Seed) :
    ContinuousOn (l.insertion p) (points O) := by
  unfold Sheet.insertion
  exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hl.1.continuousOn)).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hl.1.continuousOn))

/-- The actual single-valued logarithmic insertion is harmonic on the
whole comparison window. -/
theorem insertion_harmonic {O : Window} {l : Sheet} (hl : l.«over» O) (p : Seed) :
    Harmonic (points O) (l.insertion p) := by
  have he : l.insertion p=(fun z=>(((p.A:ℂ)*Complex.I-(p.b:ℂ))*l.log z).re) := by
    funext z
    unfold Sheet.insertion
    simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [he]
  exact N21_3.harmonicOnNhd_re_of_differentiableOn O.isOpen (differentiableOn_const.mul hl.1)

/-- A different representative changes the same field by the exact
constant; the statement is an equality of actual distributions. -/
theorem shifted_field {U O : Window} {l : Sheet} (hl : l.«over» O) (p : Seed) (j : ℤ) (h : Fld U) :
    (shifted l j).field O p h=l.field O p h+regular O (fun _=>-p.A*fullTurn*j) := by
  have hc := insertion_continuous hl p
  have hs := insertion_continuous (shifted_over hl j) p
  have he : (shifted l j).insertion p=fun w=>l.insertion p w+(-p.A*fullTurn*j) := by
    funext w;rw [shifted_insertion];ring
  unfold Sheet.field
  rw [he]
  have hreg := N4_1.regular_add_sub (V:=O) hs hc
  rw [he] at hreg
  have hconst : (fun z=>l.insertion p z+(-p.A*fullTurn*j)-l.insertion p z)=(fun _ : ℂ=>-p.A*fullTurn*j) := by funext w;ring
  rw [hconst] at hreg
  rw [←hreg]
  abel

/-- Changing the prescribed sheet index preserves the physical path. -/
theorem fromRay_pos_deck (U : Window) (z : ℂ) (γ : Ray) (p : Seed) (θ : ℝ) (j n : ℤ) :
    (Passage.fromRay U z γ p θ (j+n)).pos=(Passage.fromRay U z γ p θ j).pos := by
  funext t
  change Complex.exp (deck (j+n) (Ray.logPath (around U z) γ t))+z=
    Complex.exp (deck j (Ray.logPath (around U z) γ t))+z
  rw [exp_deck,exp_deck]

/-- The secant lift changes by exactly one full turn per deck. -/
theorem fromRay_arg_deck (U : Window) (z : ℂ) (γ : Ray) (p : Seed) (θ : ℝ) (j n : ℤ) (s t : ℝ) :
    (Passage.fromRay U z γ p θ (j+n)).arg s t=(Passage.fromRay U z γ p θ j).arg s t+n*fullTurn := by
  change logSecants _ (deck (j+n) ∘ Ray.logPath (around U z) γ) s t+
    expTurn (deck (j+n) (Ray.logPath (around U z) γ s)) (deck (j+n) (Ray.logPath (around U z) γ t))=
    logSecants _ (deck j ∘ Ray.logPath (around U z) γ) s t+
    expTurn (deck j (Ray.logPath (around U z) γ s)) (deck j (Ray.logPath (around U z) γ t))+n*fullTurn
  rw [logSecants_deck,logSecants_deck,expTurn_deck,expTurn_deck]
  push_cast
  ring

/-- The output constant is identical to the conic harmonic correction
on the actual marked chart. In particular an ordinary seed with A=0
has unchanged physical directed height under a deck shift. -/
theorem fromRay_height_deck (U : Window) (z : ℂ) (γ : Ray) (p : Seed) (θ : ℝ) (j n : ℤ) (s t : ℝ) :
    let a := Passage.fromRay U z γ p θ j
    let b := Passage.fromRay U z γ p θ (j+n)
    b.offset+chi p.q*b.arg s t=a.offset+chi p.q*a.arg s t-p.A*fullTurn*n := by
  dsimp only
  rw [fromRay_arg_deck]
  have hturn : fullTurn≠0 := by unfold fullTurn;positivity
  change -θ*p.σ-((j+n:ℤ):ℝ)*p.r+chi p.q*((Passage.fromRay U z γ p θ j).arg s t+n*fullTurn)=
    -θ*p.σ-(j:ℝ)*p.r+chi p.q*(Passage.fromRay U z γ p θ j).arg s t-p.A*fullTurn*n
  unfold Seed.A Seed.σ
  push_cast
  field_simp [hturn]
  <;> ring

/-- The physical sheet observation is Borel for a fixed legitimate
restriction window, even for a nonsmooth input sample. -/
theorem measurable_sheet_field {U O : Window} (hO : O ≤ U) (l : Sheet) (p : Seed) :
    Measurable (fun h : Fld U=>l.field O p h) :=
  (N25_2.measurable_add_fld (regular O (l.insertion p))).comp (N25_2.measurable_restrictField hO)

/-- A law of the regular field yields the exact local distribution law
of the physical sheet, without conditioning on a visit or on the other
prescribed ray. -/
theorem sheet_field_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U O : Window}
    (hO : O ≤ U) (l : Sheet) (p : Seed) {h : Ω→Fld U} {Q : Measure (Fld U)}
    (hh : HasLawOn P h Q) : HasLawOn P (fun ω=>l.field O p (h ω)) (Q.map (fun g=>l.field O p g)) := by
  have hm := measurable_sheet_field hO l p
  refine ⟨hm.comp_aemeasurable hh.1,?_⟩
  rw [show (fun ω=>l.field O p (h ω))=(fun g:Fld U=>l.field O p g)∘h from rfl,
    ←AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hh.1,hh.2]

/-- A specified marked equality at a visit extends to its local
continuous traversal on the same sheet. Integer ambiguity cannot
change across that neighborhood. -/
theorem sheet_mark_near {O : Window} {l : Sheet} (hl : l.«over» O)
    {v ξ : ℝ→ℂ} {s : ℝ} {j : ℤ} (hξ : ContinuousAt ξ s) (hv : ContinuousAt v s)
    (hs : ξ s∈points O) (hmark : l.log (ξ s)=deck j (v s))
    (hExp : ∀ᶠ t in 𝓝 s,Complex.exp (v t)=ξ t-l.z) :
    ∀ᶠ t in 𝓝 s,l.log (ξ t)=deck j (v t) := by
  have hturn : 0<fullTurn := by unfold fullTurn;positivity
  have hd : ContinuousAt (fun t=>(l.log (ξ t)-deck j (v t)).im) s :=
    Complex.continuous_im.continuousAt.comp (((hl.1.continuousOn (ξ s) hs).continuousAt (O.isOpen.mem_nhds hs)).comp s hξ |>.sub (hv.add_const _))
  have hd0 : (l.log (ξ s)-deck j (v s)).im=0 := by rw [hmark,sub_self,Complex.zero_im]
  have hsmall : ∀ᶠ t in 𝓝 s,(l.log (ξ t)-deck j (v t)).im∈Ioo (-fullTurn) fullTurn :=
    hd (by rw [hd0];exact Ioo_mem_nhds (by linarith) hturn)
  filter_upwards [hsmall,hExp,hξ (O.isOpen.mem_nhds hs)] with t ht hE hξt
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (by rw [hl.2 _ hξt,hE])
  have hD : (l.log (ξ t)-deck j (v t)).im=((n-j:ℤ):ℝ)*fullTurn := by
    rw [hn,deck]
    simp [fullTurn,Complex.mul_im,Complex.mul_re,Complex.sub_im,Complex.add_im]
    ring
  rw [hD] at ht
  have hLo : (-1:ℝ)<((n-j:ℤ):ℝ) := by
    apply lt_of_mul_lt_mul_right _ hturn.le
    simpa using ht.1
  have hHi : ((n-j:ℤ):ℝ)<1 := by
    apply lt_of_mul_lt_mul_right _ hturn.le
    simpa using ht.2
  have hnj : n=j := by
    have hL : -1<n-j := by exact_mod_cast hLo
    have hH : n-j<1 := by exact_mod_cast hHi
    omega
  rw [hn,hnj,deck,fullTurn]
  push_cast;ring

end IGBlueprint.Lib.N27_5Sheet

#print axioms IGBlueprint.Lib.N27_5Sheet.shifted_over
#print axioms IGBlueprint.Lib.N27_5Sheet.shifted_insertion
#print axioms IGBlueprint.Lib.N27_5Sheet.insertion_continuous
#print axioms IGBlueprint.Lib.N27_5Sheet.shifted_field
#print axioms IGBlueprint.Lib.N27_5Sheet.fromRay_pos_deck
#print axioms IGBlueprint.Lib.N27_5Sheet.fromRay_arg_deck
#print axioms IGBlueprint.Lib.N27_5Sheet.fromRay_height_deck

#print axioms IGBlueprint.Lib.N27_5Sheet.measurable_sheet_field
#print axioms IGBlueprint.Lib.N27_5Sheet.sheet_field_law
#print axioms IGBlueprint.Lib.N27_5Sheet.sheet_mark_near

#print axioms IGBlueprint.Lib.N27_5Sheet.insertion_harmonic
