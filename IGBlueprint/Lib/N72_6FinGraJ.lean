import IGBlueprint.Lib.N72_6FinGraI
import IGBlueprint.Lib.N72_6FinPtB
import IGBlueprint.Lib.N72_4FinMiu

/-!
# Node 72.6, `GraphStep`: the fibres of the banks, and the assembly

`fib_of`: almost every fibre of the banks has the properties `CFib`, from the parts on the law of the cone. `graphStep_of`: `GraphStep` from the parts.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N43_5Fin (Grows)
open IGBlueprint.Lib.N24_2Fin (cod pc pd measurable_pc measurable_pd)
open IGBlueprint.Lib.N57_2Fin (liftC)

variable {p : ConeProfile}

open Classical in
theorem meas_tr : Measurable tr := by
  have hc : ∀ f : ℝ≥0 → ℝ, Continuous (fun t => π + f t) ↔ Continuous f := fun f =>
    ⟨fun h => (((continuous_const (y := -π)).add h).congr fun t => by simp), fun h => continuous_const.add h⟩
  let Φ : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool := fun z => (fun t => π + z.1 t, fun i t => π + z.2.1 i t, z.2.2.1, z.2.2.2)
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
    · exact Measurable.of_eval fun t => measurable_const.add ((measurable_pi_apply t).comp measurable_fst)
    · exact Measurable.of_eval fun i => Measurable.of_eval fun t =>
        measurable_const.add ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  refine measurable_comap_iff.2 ?_
  have e : (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) ∘ tr =
      Φ ∘ fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) := by
    funext r
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    exact decide_eq_decide.2 (and_congr (hc r.W) (forall_congr' fun i => hc (r.V i)))
  rw [e]
  exact hΦ.comp RadTransfer.measurable_obs

theorem eh_meas (K : ℝ) : Measurable fun y : Cp => Eh K y.2 :=
  (N66_3Fin.ed_meas I_H).comp ((N36_2Fin.Rad.meas_rot π 0).comp measurable_snd)

/-- The code of a pair determines the pair. -/
theorem code_ae (hp : Fit p) : ∀ᵐ x ∂markedLaw p, pd (pc x) = x := by
  obtain ⟨ε, -, -, hg⟩ := N72_4Fin.ae_goodW hp
  rw [← N72_3Fin.marginal hp] at hg
  filter_upwards [ae_of_ae_map (N72_3Fin.ae_fst hp) hg] with x hx
  exact N24_2Fin.pd_pc ⟨hx.contW, hx.contV⟩

theorem pc_law (hp : Fit p) : (Pc p).map pd = markedLaw p := dec_map measurable_pc measurable_pd (code_ae hp)

theorem pc_prob (hp : Fit p) : IsProbabilityMeasure (Pc p) := by
  have := N72_4Fin.prob_marked hp
  exact (Measure.isProbabilityMeasure_map_iff measurable_pc.aemeasurable).2 inferInstance

theorem pc_ae (hp : Fit p) {A : DiskPair → Prop} (h : ∀ᵐ x ∂markedLaw p, A x) : ∀ᵐ y ∂Pc p, A (pd y) := by
  rw [← pc_law hp] at h
  exact ae_of_ae_map measurable_pd.aemeasurable h

/-- The traversals of the disks. -/
theorem trav_ae (hR : RoughStep) (hp : Fit p) (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) :
    ∀ᵐ y ∂Pc p, ∀ C ∈ (bc p y).disks, ∀ F, StripChart F C.U C.enter C.leave → Trw (tr (rc y)) (trv (rc y) C F) := by
  have h1 := N72_3Fin.ae_pth hp
  have h2 := N72_3Fin.ae_sol hp (h1.mono fun r h => h.whole.life)
  rw [← N72_3Fin.marginal hp] at h1 h2
  refine pc_ae hp (A := fun x => ∀ C ∈ (banks p x).disks, ∀ F, StripChart F C.U C.enter C.leave → Trw (tr x.1) (trv x.1 C F)) ?_
  filter_upwards [hS, hR p hp, ae_of_ae_map (N72_3Fin.ae_fst hp) h1, ae_of_ae_map (N72_3Fin.ae_fst hp) h2] with x a1 a2 a3 a4 C hC F hF
  have hf := frame_of a1 a3.whole a3.gen a4.init.1 a2
  have hg := trg_growth hf hC hF
  rw [lift_tr a3.whole a3.gen a4.init.1] at hg
  exact ⟨rfl, hf.whole, hf.gen, hf.start, rfl, hg⟩

/-- **Almost every fibre of the banks has the properties `CFib`.** -/
theorem fib_of (hR : RoughStep) (hP : PastStep) (hB : BankStep) (hJ : JoinStep) (hp : Fit p) (h728 : N72_8Fin.KnownClause p)
    (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (hT : ∃ T, Around p T) {κ : BankPair → Measure Cp} (hκ : Given (Pc p) (bc p) id κ) :
    ∃ (T₀ : Cp → HField) (N : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0) (M : ℕ → Cp → HField), Function.Injective s ∧ DenseRange s ∧
      ∀ᵐ y ∂Pc p, ∃ ℋ, CFib p rc Prod.snd T₀ N s ℋ M (bc p y) (κ (bc p y)) := by
  have hprob := pc_prob hp
  have hne : Nonempty Cp := ⟨pc (default, 0)⟩
  obtain ⟨⟨m, hm, hG⟩, N, s, hs, hsd, hpast, hgap, hrec⟩ := hP p hp
  obtain ⟨Y₁, i1, i2, F₁, S₁, T₀, e₁, he₁, k₁, r₁, q₁⟩ := hB p hp h728 hS hT
  have hh := eh_meas p.K
  -- the joint kernels on the fibres
  have hj : ∀ i, ∃ M : Cp → HField, Measurable M ∧ ∀ᵐ y ∂Pc p, ∃ ℋ : Unit → MeasurableSpace Cp, ℋ () ≤ (inferInstance : MeasurableSpace Cp) ∧
      readSigma (κ (bc p y)) (fun ω => cod (s i) (tr (rc ω))) ≤ ℋ () ∧
      (∀ φ : HTest, ∀ᵐ ω ∂κ (bc p y), condExp (ℋ ()) (κ (bc p y)) (fun ω => cis (Eh p.K ω.2 φ)) ω =
        charGaussian (M ω φ) (greenCov (Ao (bc p y) ∩ Or (rc ω) (s i)) φ φ)) ∧
      ∀ᵐ ω ∂κ (bc p y), IsOpen (Ao (bc p y) ∩ Or (rc ω) (s i)) ∧ HarmonicDist (M ω) (Ao (bc p y) ∩ Or (rc ω) (s i)) ∧
        inheritsOn (Ao (bc p y)) (Ao (bc p y) ∩ Or (rc ω) (s i)) (T₀ ω) (M ω) ∧
        inheritsOn (Or (rc ω) (s i)) (Ao (bc p y) ∩ Or (rc ω) (s i)) (Eh p.K (N (rc ω) (s i))) (M ω) ∧
        ∃ S : Set ℂ, H \ S = Ao (bc p y) ∩ Or (rc ω) (s i) ∧ Grows S (M ω) := fun i => by
    obtain ⟨Y₂, i3, i4, F₂, S₂, e₂, he₂, k₂, q₂⟩ := hrec (s i)
    obtain ⟨M, hM, kj, hin⟩ := hJ Cp Y₁ Y₂ (Pc p) _ m F₁ F₂ S₁ S₂ T₀ _ hm hG k₁ k₂ r₁ (by filter_upwards [q₁, q₂] with y a b using ⟨a.2.2, b.2.2⟩)
    refine ⟨M, hM, ?_⟩
    have g1 := fib_kern hκ hh kj (p := fun y => e₁ y.1.1) (he₁.comp (measurable_fst.comp measurable_fst)) (q₁.mono fun y hy => hy.1)
    filter_upwards [g1, fib_ae hκ q₁, fib_ae hκ q₂, fib_ae hκ kj.isOpen, fib_ae hκ kj.harm, fib_ae hκ hin, fib_same hκ] with y a1 a2 a3 a4 a5 a6 a7
    have hset : ∀ᵐ ω ∂κ (bc p y), H \ S₁ (F₁ ω) = Ao (bc p y) ∧ H \ S₂ (F₂ ω) = Or (rc ω) (s i) ∧
        H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω)) = Ao (bc p y) ∩ Or (rc ω) (s i) := by
      filter_upwards [a2, a3, a7] with ω b1 b2 b3
      have c1 : H \ S₁ (F₁ ω) = Ao (bc p y) := by rw [b1.2.1, b3]
      exact ⟨c1, b2.2.1, by rw [← sdiff_inter_sdiff, c1, b2.2.1]⟩
    refine ⟨fun _ => readSigma (κ (bc p y)) fun ω => ((F₁ ω, F₂ ω), M ω), N42_1Fin.readSigma_le _, N26_1Fin.readSigma_mono (G := fun ω => ((F₁ ω, F₂ ω), M ω)) (f := fun y : (Y₁ × Y₂) × HField => e₂ y.1.2) (he₂.comp (measurable_snd.comp measurable_fst))
      (a3.mono fun ω hω => hω.1), fun φ => ?_, ?_⟩
    · filter_upwards [a1.2 φ, hset] with ω b1 b2
      rw [← b2.2.2]; exact b1
    · filter_upwards [hset, a4, a5, a6] with ω b1 b2 b3 b4
      replace b2 : IsOpen (H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω))) := b2
      replace b3 : HarmonicDist (M ω) (H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω))) := b3
      rw [b1.2.2] at b2 b3
      rw [b1.1, b1.2.1, b1.2.2] at b4
      exact ⟨b2, b3, b4.1, b4.2.1, _, b1.2.2, b4.2.2⟩
  choose M hM hMk using hj
  refine ⟨T₀, N, s, M, hs, hsd, ?_⟩
  have g0 := fib_kern hκ hh k₁ he₁ (q₁.mono fun y hy => hy.1)
  have hrm : Measurable fun y : Cp => tr (rc y) := meas_tr.comp (measurable_fst.comp measurable_pd)
  filter_upwards [fib_prob hκ, pc_ae hp hS, fib_same hκ, fib_ae hκ (trav_ae hR hp hS), fib_ae hκ hpast, ae_all_iff.2 fun i => fib_ae hκ (hgap i), g0, fib_ae hκ q₁,
    fib_ae hκ k₁.green.1.ae_eq_mk, fib_ae hκ k₁.harm, ae_all_iff.2 hMk] with y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  choose ℋ b1 b2 b3 b4 using a11
  have hset : ∀ᵐ ω ∂κ (bc p y), H \ S₁ (F₁ ω) = Ao (bc p y) := by
    filter_upwards [a8, a3] with ω c1 c2
    rw [c1.2.1, c2]
  refine ⟨fun i => ℋ i (), a1, ⟨_, a2⟩, hrm.aemeasurable, measurable_snd, ?_, a5, a6, ⟨readSigma (κ (bc p y)) F₁, N42_1Fin.readSigma_le _, ⟨_, k₁.green.1.measurable_mk, a9⟩, fun φ => ?_⟩, ?_, b1, b2, hM, b3, b4⟩
  · filter_upwards [a3, a4] with ω c1 c2
    rwa [c1] at c2
  · filter_upwards [a7.2 φ, hset] with ω c1 c2
    rw [← c2]; exact c1
  · filter_upwards [a10, hset] with ω c1 c2
    rwa [c2] at c1

/-- **`GraphStep` from the parts**, if the banks have their shape. -/
theorem graphStep_of_shape (hK : KnownStep) (hR : RoughStep) (hP : PastStep) (hB : BankStep) (hJ : JoinStep) (hM : MeanStep)
    (hS : ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) : GraphStep := by
  intro p hp hT κ hκ
  have hprob := pc_prob hp
  have hpm := N72_4Fin.prob_marked hp
  have hpc : ∀ᵐ y ∂Pc p, pc (pd y) = y := by
    have h1 : Measurable fun y : Cp => pc (pd y) := measurable_pc.comp measurable_pd
    refine (ae_map_iff measurable_pc.aemeasurable (measurableSet_eq_fun h1 measurable_id)).2 ?_
    filter_upwards [code_ae hp] with x hx
    show pc (pd (pc x)) = pc x
    rw [hx]
  -- the conditional laws of the codes
  have hκ1 : Given ((Pc p).map pd) (banks p) pc fun z => (κ z).map pc := by rw [pc_law hp]; exact given_map measurable_pc hκ
  have hbm : AEMeasurable (bc p) (Pc p) := hκ1.1.comp_aemeasurable measurable_pd.aemeasurable
  have hκ2 := N72_4Fin.given_pull (F := bc p) measurable_pd.aemeasurable hbm hκ1 (m := id) (m' := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hκ' : Given (Pc p) (bc p) id fun z => (κ z).map pc := by
    refine ⟨hbm, aemeasurable_id, hκ2.2.2.1, hκ2.2.2.2.1, fun A B hA hB => ?_⟩
    rw [← show _ = ∫⁻ ω in bc p ⁻¹' A, ((κ (bc p ω)).map pc) B ∂Pc p from hκ2.2.2.2.2 A B hA hB]
    refine measure_congr ?_
    filter_upwards [hpc] with y hy
    refine propext ?_
    show (bc p y ∈ A ∧ y ∈ B) ↔ (bc p y ∈ A ∧ pc (pd y) ∈ B)
    rw [hy]
  obtain ⟨T₀, N, s, M, hs, hsd, hF⟩ := fib_of hR hP hB hJ hp (hK p hp) (hS p hp) hT hκ'
  -- from the codes to the banks
  have hF' : ∀ᵐ x ∂markedLaw p, ∃ ℋ, CFib p rc Prod.snd T₀ N s ℋ M (banks p x) ((κ (banks p x)).map pc) := by
    filter_upwards [ae_of_ae_map measurable_pc.aemeasurable hF, code_ae hp] with x h1 h2
    have e : bc p (pc x) = banks p x := by show banks p (pd (pc x)) = _; rw [h2]
    rwa [e] at h1
  have hgen : ∀ᵐ x ∂markedLaw p, ∀ᵐ x' ∂κ (banks p x), pd (pc x') = x' ∧ p.lift x' = liftC (tr x'.1) := by
    have h1 := N72_3Fin.ae_pth hp
    have h2 := N72_3Fin.ae_sol hp (h1.mono fun r h => h.whole.life)
    rw [← N72_3Fin.marginal hp] at h1 h2
    refine ae_of_ae_map hκ.1 (N72_4Fin.fibre_map hκ (A := fun x' => pd (pc x') = x' ∧ p.lift x' = liftC (tr x'.1)) ?_)
    filter_upwards [code_ae hp, ae_of_ae_map (N72_3Fin.ae_fst hp) h1, ae_of_ae_map (N72_3Fin.ae_fst hp) h2] with x a1 a2 a3
    exact ⟨a1, lift_tr a2.whole a2.gen a3.init.1⟩
  have hall : ∀ᵐ x ∂markedLaw p, ∀ C ∈ (banks p x).disks, ∀ d, Cell p (banks p x) C d →
      HasLawOn (κ (banks p x)) (cellField p d) ((d.b.innerWord p.K).field p.K) →
        ∀ᵐ x' ∂κ (banks p x), C.piece (p.lift x') = (graphPath p.K (d.b.innerWord p.K) (cellField p d x')).map (d.f ∘ exchange) := by
    filter_upwards [hF', hgen] with x ⟨ℋ, f⟩ h2 C hC d hv hL
    have hL' : HasLawOn ((κ (banks p x)).map pc) (fun y : Cp => cellField p d ((rc y), y.2)) ((d.b.innerWord p.K).field p.K) := by
      obtain ⟨x₀, hx₀⟩ := f.shp
      have m1 := meas_cell hx₀ hC hv.fits hv.ground
      have m2 : Measurable fun y : Cp => cellField p d ((rc y), y.2) := m1.comp measurable_pd
      refine ⟨m2.aemeasurable, ?_⟩
      rw [Measure.map_map m2 measurable_pc, ← hL.2]
      exact Measure.map_congr (h2.mono fun x' hx' => congrArg (cellField p d) hx'.1)
    filter_upwards [ae_of_ae_map measurable_pc.aemeasurable (cell_of hM hp.1 hp.2.1 hs hsd f hC hv hL'), h2] with x' b1 b2
    have e : pd (pc x') = x' := b2.1
    have e1 : ((rc (pc x')), (pc x').2) = x' := e
    have e2 : rc (pc x') = x'.1 := congrArg Prod.fst e
    rw [e1, e2, ← b2.2] at b1
    exact b1
  have e : (markedLaw p).map (banks p) = (Pc p).map (hbm.mk (bc p)) := by
    rw [← Measure.map_congr hbm.ae_eq_mk, ← pc_law hp]
    exact AEMeasurable.map_map_of_aemeasurable hκ1.1 measurable_pd.aemeasurable
  rw [e]
  refine AeFactor.ae_map_of_ae hbm.measurable_mk ?_
  filter_upwards [pc_ae hp hall, hbm.ae_eq_mk] with y h1 h2
  rw [← h2]; exact h1

/-- **`GraphStep` from the parts** and the inputs of the first half. -/
theorem graphStep_of (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4)
    (h25 : N43_2Fin.R25.Repaired25_6) (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (hK : KnownStep) (hR : RoughStep) (hP : PastStep) (hB : BankStep) (hJ : JoinStep) (hM : MeanStep) : GraphStep := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  have hO := N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep
  have hRo := N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep
  exact graphStep_of_shape hK hR hP hB hJ hM fun p hp =>
    (seamed (N72_2Fin.legal_of_42 h42) N72_3Fin.used72 hO hRo p hp).mono fun x hx => hx.1

end IGBlueprint.Lib.N72_6Fin.Gra
