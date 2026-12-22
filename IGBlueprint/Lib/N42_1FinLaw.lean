import IGBlueprint.Lib.N42_1FinObs
import IGBlueprint.Lib.N42_1FinWMean
import IGBlueprint.Lib.N42_1FinTower
import IGBlueprint.Lib.N42_1FinFibLaw

/-!
# Node 42.1: the conditional laws along the walk

`Inv P k b u c n ĉ Φ γ`: the random state `c` is a function `Φ` of a standard Borel observation `ĉ`, which
is read from the log by `γ`; given `ĉ`, the field has the Gaussian characters of the domain off the past and
the current field has those of the word field. `Inv.fibers`: hence almost every conditional law satisfies
`FibOK` for the fixed state. `Inv.launch`: the launched strand is almost surely good.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L

structure Inv (P : Measure HField) (k : ℝ) (b : Steps) (u : BoundaryPlan) (c : HField → Outward) (n : ℕ)
    {C : Type} [MeasurableSpace C] (d : HField → C) (Φ : C → Skel) (γ : WordLog → C) : Prop where
  md : Measurable d
  mγ : Measurable γ
  int : ∀ φ : HTest, Integrable (fun h : HField => h φ) P
  same : ∀ᵐ ω ∂P, Same (c ω) ((Φ (d ω)).out ω)
  sst : ∀ᵐ ω ∂P, SSt k b u (Φ (d ω))
  read : ∀ᵐ ω ∂P, d ω = γ (c ω).log
  len : ∀ᵐ ω ∂P, (c ω).log.length ≤ n ∧ (¬ (c ω).ended u → (c ω).log.length = n)
  gauss : ∀ φ : HTest, P[fun h : HField => cis (h φ) | observed d] =ᵐ[P]
    fun ω => charGaussian (P[fun h : HField => h φ | observed d] ω) (gc (offC (c ω).state.past) φ φ)
  field : ∀ φ : HTest, ∀ᵐ ω ∂P, (c ω).state.done = false →
    P[fun ω => cis (shift (gfld (c ω)) ((c ω).state.last * chi k) φ) | observed d] ω =
      charGaussian (∫ z, (c ω).state.w.mean k z * φ z) (gc IGBlueprint.H φ φ)
  mo : MO c P

variable {P : Measure HField} [IsProbabilityMeasure P] {k : ℝ} {b : Steps} {u : BoundaryPlan}
  {c : HField → Outward} {n : ℕ} {C : Type} [MeasurableSpace C] {d : HField → C}
  {Φ : C → Skel} {γ : WordLog → C}

theorem measurable_shiftU : Measurable fun p : HField × ℝ => shift p.1 p.2 := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [N25_2Pin.shift_apply]
  exact (((N25_2.measurable_eval φ).comp measurable_fst).add (measurable_snd.mul_const _))

/-- The current field with the height of the current angle. -/
def Yf (k : ℝ) (c : HField → Outward) (ω : HField) : HField := shift (gfld (c ω)) ((c ω).state.last * chi k)

theorem aem_Yf {Q : Measure HField} (h : MO c Q) : AEMeasurable (Yf k c) Q := by
  have h1 := measurable_shiftU.comp_aemeasurable (h.fld.prodMk (h.last.mul_const (chi k)))
  exact h1

theorem gfld_live {c : Outward} (hd : c.state.done = false) : gfld c = c.state.h := by
  unfold gfld
  rw [hd]
  exact ite_eq_right Bool.false_ne_true

theorem Same.gfld {c c' : Outward} (e : Same c c') : gfld c = gfld c' := by
  by_cases h : c.state.done = false
  · rw [gfld_live h, gfld_live (e.done ▸ h), e.h h]
  · have h1 : c.state.done = true := by simpa using h
    unfold N42_1Fin.gfld
    rw [← e.done, h1]
    rfl

theorem SSt.st' {S : Skel} (h : SSt k b u S) (g : HField) : St k b u (S.out g) :=
  ⟨h.st.tame, h.st.live, h.st.dead⟩

theorem ownT_of_valid {i : BoundaryTurn} (hi : i.valid) (l : WordLog) : OwnT (i.test l) :=
  ⟨hi.1.comp (measurable_const.prodMk measurable_id), fun a b t h => hi.2.2 l a b t h⟩

variable [StandardBorelSpace C]

/-- **Almost every conditional law is good for the fixed state.** -/
theorem Inv.fibers (h : Inv P k b u c n d Φ γ) : ∀ᵐ ω₀ ∂P,
    (∀ᵐ ω ∂fib P d ω₀, d ω = d ω₀) ∧ (∀ᵐ ω ∂fib P d ω₀, Same (c ω) ((Φ (d ω₀)).out ω)) ∧
      FibOK (fib P d ω₀) k b u (Φ (d ω₀)) := by
  have hY := aem_Yf (k := k) h.mo
  have h4 := fib_field (P := P) (c := d) h.md hY.measurable_mk (E := {ω | (c ω).state.done = false})
    (k := k) (w := fun ω => (c ω).state.w) fun φ => by
      have h5 : P[fun ω => cis (hY.mk _ ω φ) | observed d] =ᵐ[P] P[fun ω => cis (Yf k c ω φ) | observed d] :=
        condExp_congr_ae (hY.ae_eq_mk.mono fun ω e => by
          show cis (hY.mk _ ω φ) = cis (Yf k c ω φ)
          rw [e])
      filter_upwards [h5, h.field φ] with ω a1 a2 a3
      exact a1.trans (a2 a3)
  have h3 := fib_gauss (P := P) (c := d) h.md measurable_id (A := fun ω => offC (c ω).state.past)
    (Eventually.of_forall fun ω => ⟨offC_open _, offC_sub _⟩) h.int h.gauss
  filter_upwards [InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := P) h.md,
    CondKernelAe.ae_ae_condExpKernel (m := observed d) h.same, h.same, h.sst, h3, h4,
    CondKernelAe.ae_ae_condExpKernel (m := observed d) hY.ae_eq_mk] with ω₀ a1 a2 a3 a4 a5 a6 a7
  have a8 : ∀ᵐ ω ∂fib P d ω₀, Same (c ω) ((Φ (d ω₀)).out ω) := by
    filter_upwards [a1, a2] with ω e1 e2
    rw [← e1]
    exact e2
  refine ⟨a1, a8, a4, ?_, fun hd => ?_⟩
  · have e : (c ω₀).state.past = (Φ (d ω₀)).q := a3.q
    rw [← e]
    exact a5
  · have e : (c ω₀).state.done = false := a3.done.trans hd
    have e' : (c ω₀).state.w = (Φ (d ω₀)).w := a3.w
    rw [← e', ← a6 e]
    refine Measure.map_congr ?_
    filter_upwards [a7, a8] with ω e1 e2
    rw [← e1]
    unfold Yf
    rw [gfld_live (e2.done.trans hd), e2.h (e2.done.trans hd), e2.l]
    rfl

/-- **The strand launched by the walk is almost surely good.** -/
theorem Inv.launch (hk : flowing k) (hu : u.valid) (ha : b.permits k u) (h : Inv P k b u c n d Φ γ) :
    ∀ᵐ ω ∂P, Launch k u (c ω) := by
  have hs : ∀ᵐ ω ∂P, St k b u (c ω) := by
    filter_upwards [h.same, h.sst] with ω a1 a2
    exact a1.symm.st (a2.st' ω)
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_launch h.mo hs).compl ?_
  filter_upwards [h.fibers] with ω₀ a1
  have h1 := step_ok hk hu.2.2 ha (fun i hi => ownT_of_valid (hu.2.1 i hi) _) a1.2.2
  filter_upwards [a1.2.1, h1.launch] with ω e1 e2
  exact e1.launch e2

end IGBlueprint.Lib.N42_1Fin
