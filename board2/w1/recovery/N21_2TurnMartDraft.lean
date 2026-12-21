import IGBlueprint.Lib.N21_2TurnRead
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2MeasureLimit
import IGBlueprint.Lib.N21_1DiskCommonStop

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair LQGMetric

theorem disk_predSum_aemeasurable {P : Measure DiskPair} (a : CircleWord) (q b : ℝ)
    (hc : ∀ᵐ r∂P.map Prod.fst,r∈IGBlueprint.Lib.RadTransfer.Cont) (t : ℝ≥0)
    (φ : DiskTest) (n : ℕ) :
    AEMeasurable (predictableSum (fun x : DiskPair=>fun u=>against (x.1.poisson u) φ)
      (fun u x=>x.1.innovation a q b u) (fun _=>(t:ℝ≥0∞)) n) P := by
  have he := ae_of_ae_map measurable_fst.aemeasurable (ae_disk_raw_sum_eq_read (a:=a) (q:=q) (b:=b) hc (fun _=>t) φ n)
  have hm : Measurable (fun x : DiskPair=>diskPredRead a q b (fun _=>(t:ℝ≥0∞)) φ n (encodeRadial x.1)) :=
    (measurable_diskPredRead a q b measurable_const φ n).comp (measurable_encodeRadial.comp measurable_fst)
  exact hm.aemeasurable.congr (Filter.EventuallyEq.symm he)

/-- The martingale law is invariant under simultaneous full angular
turns and the corresponding deterministic field height shift. -/
theorem fieldMart_turn {P : Measure DiskPair} (p : Seed) (hp : p.good)
    (w v : ℝ) (k : ℤ) (t : ℝ≥0) {M : Radial→DiskField}
    (hM : AEMeasurable (M ∘ Prod.fst) P)
    (h : FieldMartAt P (fun u x=>x.1.innovation (CircleWord.reciprocal w v p.ρ) p.q p.b u)
      (fun _=>(t:ℝ≥0∞)) (fun x u=>x.1.poisson u) ((CircleWord.reciprocal w v p.ρ).harmonic p.q p.C)
      (fun x=>x.1.residual t) (M ∘ Prod.fst))
    (hc : ∀ᵐ r∂(P.map (turnPair (2*π*k) (-(k:ℝ)*p.r))).map Prod.fst,r∈IGBlueprint.Lib.RadTransfer.Cont) :
    let T := turnPair (2*π*k) (-(k:ℝ)*p.r)
    let Q := P.map T
    let a := CircleWord.reciprocal (w+2*π*k) (v+2*π*k) p.ρ
    let N (r : Radial) := shift (M (turnRadial (-(2*π*k)) r)) (-(k:ℝ)*p.r)
    FieldMartAt Q (fun u x=>x.1.innovation a p.q p.b u) (fun _=>(t:ℝ≥0∞))
      (fun x u=>x.1.poisson u) (a.harmonic p.q p.C) (fun x=>x.1.residual t) (N ∘ Prod.fst) := by
  intro T Q a N
  let S := turnPair (-(2*π*k)) (-(-(k:ℝ)*p.r))
  have hT : Measurable T := measurable_turnPair _ _
  have hS : Measurable S := measurable_turnPair _ _
  have hST (x : DiskPair) : S (T x)=x := turnPair_inverse _ _ x
  have hQ : Q.map S=P := by
    change (P.map T).map S=P
    rw [Measure.map_map hS hT,show S ∘ T=id from funext hST,Measure.map_id]
  have hMP : MeasurePreserving S Q P := ⟨hS,hQ⟩
  have hN : AEMeasurable (N ∘ Prod.fst) Q := by
    have hshift : Measurable (fun g : DiskField=>shift g (-(k:ℝ)*p.r)) := IGBlueprint.Lib.N25_2.measurable_add_fld _
    exact hshift.comp_aemeasurable (hM.comp_quasiMeasurePreserving hMP.quasiMeasurePreserving)
  have hEval (φ : DiskTest) (x : DiskPair) :
      against (a.harmonic p.q p.C) φ-N (T x).1 φ=
      against ((CircleWord.reciprocal w v p.ρ).harmonic p.q p.C) φ-M x.1 φ := by
    have hh : a.harmonic p.q p.C=fun z=>(CircleWord.reciprocal w v p.ρ).harmonic p.q p.C z+(-(k:ℝ)*p.r) := by
      funext z
      dsimp [a]
      rw [reciprocal_harmonic_turn p hp]
      ring
    have hInt : Integrable (fun z : ℂ=>(CircleWord.reciprocal w v p.ρ).harmonic p.q p.C z*φ z) :=
      IGBlueprint.Lib.N4_6FieldCompose.integrable_mul_test (points_diskWin.symm ▸ (IGBlueprint.Lib.N21_1.harmonic_harmonic (CircleWord.reciprocal w v p.ρ) p.q p.C).continuousOn) φ
    have hφ : Integrable (fun z : ℂ=>φ z) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have he : N (T x).1=shift (M x.1) (-(k:ℝ)*p.r) := by
      dsimp [N,T,turnPair]
      rw [turnRadial_inverse]
    rw [he,shift_apply_window,hh]
    unfold against
    simp only [add_mul]
    rw [integral_add hInt (hφ.const_mul _),integral_const_mul]
    unfold mass
    ring
  have hPred (φ : DiskTest) (n : ℕ) (x : DiskPair) :
      predictableSum (fun y : DiskPair=>fun u=>against (y.1.poisson u) φ)
        (fun u y=>y.1.innovation a p.q p.b u) (fun _=>(t:ℝ≥0∞)) n (T x)=
      predictableSum (fun y : DiskPair=>fun u=>against (y.1.poisson u) φ)
        (fun u y=>y.1.innovation (CircleWord.reciprocal w v p.ρ) p.q p.b u) (fun _=>(t:ℝ≥0∞)) n x := by
    unfold predictableSum
    simp only [T,turnPair,a,turnRadial_poisson,turnRadial_innovation]
  refine ⟨fun φ=>?_,fun φ ψ=>?_⟩
  · let f (n : ℕ) (x : DiskPair) := predictableSum (fun y : DiskPair=>fun u=>against (y.1.poisson u) φ)
        (fun u y=>y.1.innovation a p.q p.b u) (fun _=>(t:ℝ≥0∞)) n x
    let g (x : DiskPair) := against (a.harmonic p.q p.C) φ-N x.1 φ
    have hf (n : ℕ) : AEMeasurable (f n) Q := disk_predSum_aemeasurable a p.q p.b hc t φ n
    have hg : AEMeasurable g Q := aemeasurable_const.sub ((measurable_distOn_apply φ).comp_aemeasurable hN)
    apply (tendstoInMeasure_map_iff_ae (P:=P) hT hf hg).2
    exact (h.1 φ).congr (fun n=>ae_of_all _ fun x=>(hPred φ n x).symm) (ae_of_all _ fun x=>(hEval φ x).symm)
  · have hbr := h.2 φ ψ
    have hh : ∀ᵐ x∂Q.map S, (∫ u in (0:ℝ)..(t:ℝ),against (x.1.poisson u.toNNReal) φ*against (x.1.poisson u.toNNReal) ψ)=greenCov (points dWin) φ ψ-greenCov (x.1.residual t) φ ψ := by rw [hQ];simpa using hbr
    have hae := ae_of_ae_map hS.aemeasurable hh
    filter_upwards [hae] with y hy
    have hTS : T (S y)=y := by simpa only [T,S,neg_neg] using turnPair_inverse (-(2*π*k)) (-(-(k:ℝ)*p.r)) y
    have heP (u : ℝ≥0) : y.1.poisson u=(S y).1.poisson u := by
      calc y.1.poisson u=(T (S y)).1.poisson u := (congrArg (fun x : DiskPair=>x.1.poisson u) hTS).symm
        _=(S y).1.poisson u := turnRadial_poisson (S y).1 k u
    have heR : y.1.residual t=(S y).1.residual t := by
      calc y.1.residual t=(T (S y)).1.residual t := (congrArg (fun x : DiskPair=>x.1.residual t) hTS).symm
        _=(S y).1.residual t := turnRadial_residual (S y).1 k t
    simpa only [heP,heR,ENNReal.coe_toReal] using hy

end IGBlueprint.Lib.N21_2
