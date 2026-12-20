import IGBlueprint.Lib.N4_1SlabStop

/-! Reading one regularized drift term at an arbitrary time. At a
contact the value uses the second derivative. This identity holds at
stopping times even when the probability of contact is positive. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem read_contact (i : ι) {u : ℝ} (hu : u ∈ Icc 0 (T : ℝ)) :
    driverCorrection (p.f u) (p.w u) (p.v u i) =
      if p.w u = p.v u i then deriv (deriv (p.f u)) (p.w u) / (2 * (p.a u : ℂ))
      else (p.a u : ℂ) / ((p.W (p.s u) : ℂ) - p.V (p.s u) i) -
        1 / ((p.w u : ℂ) - p.v u i) := by
  split
  · rename_i h
    obtain ⟨r,hr,hb⟩ := isOpen_iff.mp p.opened _ (p.driver_mem _ hu)
    rw [← h,correction_diag ((p.hol u hu).mono hb) hr,p.slope u hu]
  · rename_i h
    have hn : (p.w u : ℂ) ≠ p.v u i := fun he => h (Complex.ofReal_injective he)
    have hi : p.f u (p.w u) ≠ p.f u (p.v u i) :=
      fun he => hn (p.inj u hu (p.driver_mem _ hu) (p.interior _ (p.forces i hu)) he)
    rw [correction_off hn hi,p.slope _ hu,p.mapped _ hu,p.marks _ hu i]

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {σ : Ω → ℝ≥0}
    {a : ∀ ω, SharedSlab ι (σ ω)} {t : Ω → ℝ}

theorem measurable_contact (i : ι) (ht : ∀ ω, t ω ∈ Icc 0 (σ ω : ℝ))
    (hw : Measurable fun ω => (a ω).w (t ω))
    (hv : Measurable fun ω => (a ω).v (t ω) i)
    (hW : Measurable fun ω => (a ω).W ((a ω).s (t ω)))
    (hV : Measurable fun ω => (a ω).V ((a ω).s (t ω)) i)
    (ha : Measurable fun ω => (a ω).a (t ω))
    (hh : Measurable fun ω => deriv (deriv ((a ω).f (t ω))) ((a ω).w (t ω))) :
    Measurable fun ω => driverCorrection ((a ω).f (t ω)) ((a ω).w (t ω)) ((a ω).v (t ω) i) := by
  have h := Complex.continuous_ofReal.measurable
  simp_rw [fun ω => (a ω).read_contact i (ht ω)]
  refine Measurable.ite (measurableSet_eq_fun hw hv) (hh.div (measurable_const.mul (h.comp ha))) ?_
  exact ((h.comp ha).div ((h.comp hW).sub (h.comp hV))).sub
    (measurable_const.div ((h.comp hw).sub (h.comp hv)))

end IGBlueprint.Lib.N4_1.SharedSlab
