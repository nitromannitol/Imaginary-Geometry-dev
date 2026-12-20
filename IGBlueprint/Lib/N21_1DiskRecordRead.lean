import IGBlueprint.Lib.N21_1DiskPredRead
import IGBlueprint.Lib.N21_1PairRecordCode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.RMk (Rec)

/-- The innovation up to a time depends only on the driver and the
finite labelled force paths through that time. -/
theorem radial_innovation_congr_past (a : CircleWord) (q b : ℝ) {r r' : Radial} {t : ℝ≥0}
    (hW : EqOn r.W r'.W (Iic t)) (hV : ∀ i,EqOn (r.V i) (r'.V i) (Iic t)) {s : ℝ≥0} (hs : s≤t) :
    r.innovation a q b s=r'.innovation a q b s := by
  unfold Radial.innovation
  rw [hW hs]
  have he : (∑ i,a.ρ i*cotInt (r.gap a i) s)=(∑ i,a.ρ i*cotInt (r'.gap a i) s) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    unfold cotInt
    apply intervalIntegral.integral_congr
    intro u hu
    change u∈uIcc (0:ℝ) (s:ℝ) at hu
    rw [uIcc_of_le (show (0:ℝ)≤(s:ℝ) from s.2)] at hu
    have hut : u.toNNReal≤t := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans hs
    simp only [Radial.gap,hV i.val hut,hW hut]
  rw [he]

/-- Every frozen predictable sum evaluated at a finite stop is already
a function of the stopped angular record. -/
theorem radial_predictableSum_congr_past (a : CircleWord) (q b : ℝ) {r r' : Radial} {t : ℝ≥0}
    (hW : EqOn r.W r'.W (Iic t)) (hV : ∀ i,EqOn (r.V i) (r'.V i) (Iic t)) (φ : DiskTest) (n : ℕ) :
    predictableSum (fun r s => against (r.poisson s) φ) (fun s r => r.innovation a q b s) (fun _ => (t:ℝ≥0∞)) n r=
      predictableSum (fun r s => against (r.poisson s) φ) (fun s r => r.innovation a q b s) (fun _ => (t:ℝ≥0∞)) n r' := by
  unfold predictableSum
  refine Finset.sum_congr rfl fun i _ => ?_
  let δ := ((n:ℝ)+1)⁻¹
  let Δ (i : ℕ) := (i:ℝ)*δ
  have htime (j : ℕ) : (min (t:ℝ≥0∞) (↑(Δ j).toNNReal:ℝ≥0∞)).toNNReal=min t (Δ j).toNNReal := by
    rw [← ENNReal.coe_min,ENNReal.toNNReal_coe]
  dsimp only [Δ,δ] at htime
  dsimp only
  rw [htime,htime]
  rw [radial_innovation_congr_past a q b hW hV (min_le_left _ _),radial_innovation_congr_past a q b hW hV (min_le_left _ _)]
  by_cases hi : t≤(Δ i).toNNReal
  · have hi' : t≤(Δ (i+1)).toNNReal := hi.trans (Real.toNNReal_le_toNNReal (grid_mono n (Nat.le_succ i)))
    dsimp only [Δ,δ] at hi hi'
    simp only [min_eq_left hi,min_eq_left hi',sub_self,mul_zero]
  · congr 1
    congr 1
    apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ fun u hu => ?_
    have hle : Δ (i-1)≤Δ i := grid_mono n (Nat.sub_le i 1)
    rw [uIoc_of_le hle] at hu
    have hut : u.toNNReal≤t := (Real.toNNReal_le_toNNReal hu.2).trans (not_le.1 hi).le
    have h := radial_poisson_congr_driver (r := r) (r' := r') (t := u.toNNReal) (hW.mono (Iic_subset_Iic.2 hut))
    rw [h]

/-- A measurable stopped-record reader of the exact frozen sum. -/
def diskPredRecordRead (a : CircleWord) (q b : ℝ) (φ : DiskTest) (n : ℕ) (R : Rec) : ℝ :=
    diskPredReadAt a q b φ n ((recordCode R).2,(R.1:ℝ≥0∞))

theorem measurable_diskPredRecordRead (a : CircleWord) (q b : ℝ) (φ : DiskTest) (n : ℕ) : Measurable (diskPredRecordRead a q b φ n) :=
  (measurable_diskPredReadAt a q b φ n).comp (measurable_recordCode.snd.prodMk (measurable_coe_nnreal_ennreal.comp measurable_fst))

theorem diskPredRecordRead_eq (a : CircleWord) (q b : ℝ) (φ : DiskTest) (n : ℕ) {r : Radial}
    (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) (t : ℝ≥0) :
    diskPredRecordRead a q b φ n (r.record a t)=predictableSum (fun r s => against (r.poisson s) φ)
      (fun s r => r.innovation a q b s) (fun _ => (t:ℝ≥0∞)) n r := by
  let R : Radial := ⟨(r.past t).1,(r.past t).2.1,(r.past t).2.2⟩
  have hR : Continuous R.W ∧ ∀ i,Continuous (R.V i) :=
    ⟨hc.1.comp (continuous_const.min continuous_id),fun i => (hc.2 i).comp (continuous_const.min continuous_id)⟩
  change diskPredReadAt a q b φ n (encodeRadial R,(t:ℝ≥0∞))=_
  change diskPredRead a q b (fun _ => (t:ℝ≥0∞)) φ n (encodeRadial R)=_
  rw [diskPredRead_encode a q b _ φ n hR]
  exact (radial_predictableSum_congr_past a q b (r := r) (r' := R)
    (fun s hs => by change r.W s=r.W (min t s);rw [min_eq_right (show s≤t from hs)])
    (fun i s hs => by change r.V i s=r.V i (min t s);rw [min_eq_right (show s≤t from hs)]) φ n).symm


/-- At a finite stop through the lifetime, every stochastic integral
limit has a measurable reading from the stopped radial record. -/
theorem exists_diskPredRecord_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Radial} {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ} (hq : 0<q) {φ : DiskTest}
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hs : ∀ᵐ ω ∂P,(X ω).solves q (b/Real.sqrt q) a (B · ω))
    (hg : ∀ᵐ ω ∂P,radialValidityEvent a.data.length (X ω))
    {T : Ω → ℝ≥0} (hT : ∀ᵐ ω ∂P,(T ω:ℝ≥0∞)≤(X ω).life)
    {J : Ω → ℝ} (hJ : TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (T ω:ℝ≥0∞)))
      (diskIntegrand a.data.length X φ)) atTop J) :
    ∃ j : Rec → ℝ,Measurable j ∧ (fun ω => j ((X ω).record a (T ω)))=ᵐ[P] J := by
  have hE (n : ℕ) : predSum (stoppedProcess B (fun ω => (T ω:ℝ≥0∞))) (diskIntegrand a.data.length X φ) n=ᵐ[P]
      fun ω => diskPredRecordRead a q b φ n ((X ω).record a (T ω)) := by
    filter_upwards [hs,hg,hT] with ω hsol hg ht
    have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hg hq hsol (fun ω => (T ω:ℝ≥0∞)) ht φ n
    have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
    rw [he] at h
    rw [diskPredRecordRead_eq a q b φ n (hc ω) (T ω)]
    exact h.symm
  have hL := hJ.congr_left hE
  obtain ⟨ns,hns,hlim⟩ := hL.exists_seq_tendsto_ae
  let j (R : Rec) := limUnder atTop fun n => diskPredRecordRead a q b φ (ns n) R
  have hj : Measurable j := (StronglyMeasurable.limUnder (l := atTop) fun n =>
    (measurable_diskPredRecordRead a q b φ (ns n)).stronglyMeasurable).measurable
  refine ⟨j,hj,?_⟩
  filter_upwards [hlim] with ω hω
  exact hω.limUnder_eq

end IGBlueprint.Lib.N21_1Pair
