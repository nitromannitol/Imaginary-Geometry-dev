import IGBlueprint.Lib.N21_1DiskIlim
import IGBlueprint.Lib.N21_1PairCodeIntegrals

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- Read the exact frozen innovation at a finite time from the
continuous radial path code. -/
def diskInnovationRead (a : CircleWord) (q b : ℝ) (p : RadialCode × ℝ≥0) : ℝ :=
  (decodeRadial p.1).innovation a q b p.2

theorem measurable_diskInnovationRead (a : CircleWord) (q b : ℝ) : Measurable (diskInnovationRead a q b) := by
  have h (i : a.Idx) : Measurable fun p : RadialCode × ℝ≥0 => cotInt ((decodeRadial p.1).gap a i) p.2 :=
    measurable_cotInt_at (g := fun p : RadialCode × ℝ≥0 => (decodeRadial p.1).gap a i)
      ((measurable_decodeRadial_gap a i).comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd
  unfold diskInnovationRead Radial.innovation
  exact (((measurable_decodeRadial_W.sub_const a.w).add ((Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (h i)).div_const 2)).div_const _).sub (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_snd))

/-- The actual frozen sum read from the radial path code and a supplied
extended stopping time, on the whole standard Borel code space. -/
def diskPredReadAt (a : CircleWord) (q b : ℝ) (φ : DiskTest) (n : ℕ) (p : RadialCode × ℝ≥0∞) : ℝ :=
  predictableSum (fun p t => diskTestPoissonRead φ (p.1.1,t))
    (fun t p => diskInnovationRead a q b (p.1,t)) Prod.snd n p

theorem measurable_diskPredReadAt (a : CircleWord) (q b : ℝ) (φ : DiskTest) (n : ℕ) : Measurable (diskPredReadAt a q b φ n) := by
  let δ := ((n:ℝ)+1)⁻¹
  let Δ (i : ℕ) := (i:ℝ)*δ
  let V (i : ℕ) (p : RadialCode × ℝ≥0∞) := diskInnovationRead a q b (p.1,(min p.2 (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal)
  have hV (i : ℕ) : Measurable (V i) :=
    (measurable_diskInnovationRead a q b).comp (measurable_fst.prodMk
      (ENNReal.measurable_toNNReal.comp (measurable_snd.min measurable_const)))
  let K (p : (RadialCode × ℝ≥0∞) × ℝ) := diskTestPoissonRead φ (p.1.1.1,p.2.toNNReal)
  have hK : Measurable K := (measurable_diskTestPoissonRead φ).comp (measurable_fst.fst.fst.prodMk
    (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hA (i : ℕ) : Measurable fun p : RadialCode × ℝ≥0∞ => ∫ u in Δ (i-1)..Δ i,K (p,u) := by
    have hle : Δ (i-1)≤Δ i := grid_mono n (Nat.sub_le i 1)
    let I := Ioc (Δ (i-1)) (Δ i)
    have he : (fun p : RadialCode × ℝ≥0∞ => ∫ u in Δ (i-1)..Δ i,K (p,u))=
      fun p : RadialCode × ℝ≥0∞ => ∫ u,(univ ×ˢ I).indicator K (p,u) := by
      funext p
      rw [intervalIntegral.integral_of_le hle,← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun u => by simp [Set.indicator_apply,I])
    rw [he]
    exact ((hK.indicator (MeasurableSet.univ.prod measurableSet_Ioc)).stronglyMeasurable.integral_prod_right').measurable
  change Measurable fun p : RadialCode × ℝ≥0∞ => ∑ i∈Finset.range ((n+1)^2),
    (∫ u in Δ (i-1)..Δ i,K (p,u))/δ*(V (i+1) p-V i p)
  exact Finset.measurable_sum _ fun i _ => ((hA i).div_const δ).mul ((hV (i+1)).sub (hV i))

def diskPredRead (a : CircleWord) (q b : ℝ) (τ : Radial → ℝ≥0∞) (φ : DiskTest) (n : ℕ) (c : RadialCode) : ℝ :=
  diskPredReadAt a q b φ n (c,τ (decodeRadial c))

theorem measurable_diskPredRead (a : CircleWord) (q b : ℝ) {τ : Radial → ℝ≥0∞}
    (hτ : Measurable τ) (φ : DiskTest) (n : ℕ) : Measurable (diskPredRead a q b τ φ n) :=
  (measurable_diskPredReadAt a q b φ n).comp (measurable_id.prodMk (hτ.comp measurable_decodeRadial))

/-- The coded sum agrees at every continuous radial sample, with the
original frozen innovation and the original Poisson test. -/
theorem diskPredRead_encode (a : CircleWord) (q b : ℝ) (τ : Radial → ℝ≥0∞) (φ : DiskTest)
    (n : ℕ) {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) :
    diskPredRead a q b τ φ n (encodeRadial r)=predictableSum (fun r t => against (r.poisson t) φ)
      (fun t r => r.innovation a q b t) τ n r := by
  unfold diskPredRead diskPredReadAt predictableSum diskInnovationRead
  have he : decodeRadial (InteractingSLE.Sec2.Assembly.enc r.W,(fun i => InteractingSLE.Sec2.Assembly.enc (r.V i)),r.life)=r := decodeRadial_encode hc
  simp only [encodeRadial,Prod.fst,Prod.snd,he,diskTestPoissonRead_eq hc.1]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Radial}
  {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- A stochastic integral at a radial-record time through the lifetime
has a Borel version on the radial sample itself. -/
theorem exists_diskPredRead_limit (hq : 0<q) {φ : DiskTest}
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hs : ∀ᵐ ω ∂P,(X ω).solves q (b/Real.sqrt q) a (B · ω))
    (hg : ∀ᵐ ω ∂P,radialValidityEvent a.data.length (X ω))
    {τ : Radial → ℝ≥0∞} (hτ : Measurable τ) (hT : ∀ᵐ ω ∂P,τ (X ω)≤(X ω).life)
    {J : Ω → ℝ} (hJ : TendstoInMeasure P (predSum (stoppedProcess B (τ ∘ X)) (diskIntegrand a.data.length X φ)) atTop J) :
    ∃ j : Radial → ℝ,Measurable j ∧ (j ∘ X)=ᵐ[P] J := by
  have hE (n : ℕ) : predSum (stoppedProcess B (τ ∘ X)) (diskIntegrand a.data.length X φ) n=ᵐ[P]
      fun ω => diskPredRead a q b τ φ n (encodeRadial (X ω)) := by
    filter_upwards [hs,hg,hT] with ω hsol hg ht
    have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hg hq hsol (τ ∘ X) ht φ n
    have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
    rw [he] at h
    rw [diskPredRead_encode a q b τ φ n (hc ω)]
    exact h.symm
  have hL := hJ.congr_left hE
  obtain ⟨ns,hns,hlim⟩ := hL.exists_seq_tendsto_ae
  let j (r : Radial) := limUnder atTop fun n => diskPredRead a q b τ φ (ns n) (encodeRadial r)
  have hj : Measurable j := (StronglyMeasurable.limUnder (l := atTop) fun n =>
    ((measurable_diskPredRead a q b hτ φ (ns n)).comp measurable_encodeRadial).stronglyMeasurable).measurable
  refine ⟨j,hj,?_⟩
  filter_upwards [hlim] with ω hω
  exact hω.limUnder_eq

end IGBlueprint.Lib.N21_1Pair
