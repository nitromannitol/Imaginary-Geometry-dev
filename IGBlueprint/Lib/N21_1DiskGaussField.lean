import IGBlueprint.Lib.N21_1DiskGaussLaw
import LQGMetric.Field.RandomDistVersion

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- Extend a sequence of generating evaluations to the existing
integer-combination coordinates of distributions. -/
def diskGenLift (v : ℕ → ℝ) (c : CoordJ) : ℝ := c.sum fun j k => (k:ℝ)*v (Nat.pair j.1 j.2)

theorem measurable_diskGenLift : Measurable diskGenLift := by
  apply measurable_pi_iff.2
  intro c
  unfold diskGenLift Finsupp.sum
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply _)

theorem diskGenLift_eval (h : DiskField) : diskGenLift (diskGenValues h)=pairJ dWin h := by
  funext c
  unfold diskGenLift diskGenValues diskGen pairJ comb
  rw [Finsupp.liftAddHom_apply]
  simp only [Finsupp.sum,map_sum,zmultiplesHom_apply,map_zsmul,smul_eq_mul,Nat.unpair_pair]
  exact Finset.sum_congr rfl fun j _ => by rw [← Int.cast_smul_eq_zsmul ℝ];rfl

/-- The Borel reconstruction from the countable sequence of tested
Gaussian mixture values. -/
def diskGaussField (N : ℕ) (X : Ω → Radial) (τ : Ω → ℝ≥0∞) (J : DiskTest → Ω → ℝ)
    (p : Ω × (ℕ → ℝ)) : DiskField := pairJInv dWin (diskGenLift (diskGaussValues N X τ J p))

theorem measurable_diskGaussField (hX : Measurable X) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    (N : ℕ) {J : DiskTest → Ω → ℝ} (hJ : ∀ φ,Measurable (J φ)) : Measurable (diskGaussField N X τ J) :=
  (measurable_pairJInv dWin).comp (measurable_diskGenLift.comp (measurable_diskGaussValues hX hτ N hJ))

/-- Equality of generating-test laws gives the full field law by the
standard Borel distribution reconstruction. -/
theorem diskGaussField_map (hX : Measurable X) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    (N : ℕ) {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hLaw : (P.prod gam).map (diskGaussValues N X τ J)=(gffLaw dWin fun _ => 0).map diskGenValues) :
    (P.prod gam).map (diskGaussField N X τ J)=gffLaw dWin fun _ => 0 := by
  have hm := (measurable_pairJInv dWin).comp measurable_diskGenLift
  change (P.prod gam).map ((pairJInv dWin ∘ diskGenLift) ∘ diskGaussValues N X τ J)=_
  rw [← Measure.map_map hm (measurable_diskGaussValues hX hτ N hJm),hLaw,Measure.map_map hm measurable_diskGenValues]
  have he : (pairJInv dWin ∘ diskGenLift) ∘ diskGenValues=id := by
    funext h
    change pairJInv dWin (diskGenLift (diskGenValues h))=h
    rw [diskGenLift_eval,pairJInv_pairJ]
  rw [he,Measure.map_id]

/-- Almost surely every generating evaluation of the reconstructed field
is the original mixture value, simultaneously for all indices. -/
theorem ae_diskGaussField_eval (hX : Measurable X) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    (N : ℕ) {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hLaw : (P.prod gam).map (diskGaussValues N X τ J)=(gffLaw dWin fun _ => 0).map diskGenValues) :
    ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField N X τ J p (diskGen n)=diskGaussValues N X τ J p n := by
  have ha : ∀ᵐ p ∂(P.prod gam),diskGenLift (diskGaussValues N X τ J p)∈range (pairJ dWin) := by
    have hm : MeasurableSet (diskGenLift ⁻¹' range (pairJ dWin)) := measurable_diskGenLift (measurableSet_range_pairJ dWin)
    apply (ae_map_iff (measurable_diskGaussValues hX hτ N hJm).aemeasurable hm).1
    rw [hLaw]
    exact (ae_map_iff measurable_diskGenValues.aemeasurable hm).2 (ae_of_all _ fun h => ⟨h,(diskGenLift_eval h).symm⟩)
  filter_upwards [ha] with p hp n
  obtain ⟨h,hh⟩ := hp
  have he : diskGaussField N X τ J p=h := by
    unfold diskGaussField
    rw [← hh,pairJInv_pairJ]
  have hcoord := congrArg (fun v : CoordJ → ℝ => v (Finsupp.single (Nat.unpair n) 1)) hh
  simpa [he,pairJ,comb_single,diskGenLift,diskGen,Nat.pair_unpair] using hcoord

/-- In every radial experiment the field reconstructed from the terminal
stochastic integrals and remaining Gaussian noise is a genuine GFF with
the correct law. -/
theorem exists_diskGaussField (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ) :
    ∃ J : DiskTest → Ω → ℝ,
      (∀ φ,Measurable (J φ) ∧ MemLp (J φ) 2 P ∧
        TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop (J φ)) ∧
      (P.prod gam).map (diskGaussField a.data.length X τ J)=gffLaw dWin (fun _ => 0) ∧
      ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X τ J p (diskGen n)=diskGaussValues a.data.length X τ J p n := by
  obtain ⟨J,hJ⟩ := exists_diskIlim hq ha hs hLaw hc hBc hτ
  have hG := map_diskGaussValues_eq hq ha hs hLaw hc hBc hτ (fun φ => (hJ φ).1) (fun φ => (hJ φ).2.2)
  exact ⟨J,hJ,diskGaussField_map hs.2.1 hτ.measurable' _ (fun φ => (hJ φ).1) hG,
    ae_diskGaussField_eval hs.2.1 hτ.measurable' _ (fun φ => (hJ φ).1) hG⟩

end IGBlueprint.Lib.N21_1Pair
