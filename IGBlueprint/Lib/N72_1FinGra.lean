import IGBlueprint.Lib.N72_6FinGraJ
import IGBlueprint.Lib.N72_6FinPstC
import IGBlueprint.Lib.N72_6FinBnk
import IGBlueprint.Lib.N72_6FinRgh
import IGBlueprint.Lib.N72_6FinJoiC
import IGBlueprint.Lib.N72_6FinMeaI
import IGBlueprint.Lib.N72_8FinKnw

/-!
# Node 72.1: the graph paths in the disks, for one profile

ADAPTED COPY of `N72_6FinGraJ` for one good profile with `p.a₀ ≤ p.r`, without `p.c < avoid p.K`: the parts on the cone are `rough_cone`, `freeStep`, `bank_of`, and
`joinStep`, `meanStep`. `graph_one`: given the banks, the piece in a disk is the graph path of the field of its cell.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_6Fin IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint.Lib.N72_6Fin.Bnk (pd_pc_ae map_pd codes_ae bank_of)
open IGBlueprint.Lib.N43_5Fin (Grows)
open IGBlueprint.Lib.N24_2Fin (cod pc pd measurable_pc measurable_pd)
open IGBlueprint.Lib.N57_2Fin (liftC)

variable {p : ConeProfile}

/-- The whole path of a pair, its generation and its start. -/
theorem fine (hp : p.good) (hc : -2 < p.c) : ∀ᵐ x ∂markedLaw p, N47_2Fin.Whole x.1 ∧ N23_1Fin.AllGen x.1.W ∧ x.1.W 0 = 0 := N72_8Fin.fine_ae hp hc

/-- The traversals of the disks. -/
theorem trav_ae (hp : p.good) (hc : -2 < p.c) (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) :
    ∀ᵐ y ∂Pc p, ∀ C ∈ (bc p y).disks, ∀ F, StripChart F C.U C.enter C.leave → Trw (tr (rc y)) (trv (rc y) C F) := by
  refine codes_ae hp hc (q := fun x => ∀ C ∈ (banks p x).disks, ∀ F, StripChart F C.U C.enter C.leave → Trw (tr x.1) (trv x.1 C F)) ?_
  filter_upwards [hS, Rgh.rough_cone hp hc, fine hp hc] with x a1 a2 a3 C hC F hF
  have hf := frame_of a1 a3.1 a3.2.1 a3.2.2 a2.2
  have hg := trg_growth hf hC hF
  rw [lift_tr a3.1 a3.2.1 a3.2.2] at hg
  exact ⟨rfl, hf.whole, hf.gen, hf.start, rfl, hg⟩

/-- **Almost every fibre of the banks has the properties `CFib`.** -/
theorem fib_of (hp : p.good) (hc : -2 < p.c) (h728 : N72_8Fin.KnownClause p)
    (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (hT : ∃ T, Around p T) {κ : BankPair → Measure Cp} (hκ : Given (Pc p) (bc p) id κ) :
    ∃ (T₀ : Cp → HField) (N : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0) (M : ℕ → Cp → HField), Function.Injective s ∧ DenseRange s ∧
      ∀ᵐ y ∂Pc p, ∃ ℋ, CFib p rc Prod.snd T₀ N s ℋ M (bc p y) (κ (bc p y)) := by
  have hprob := Pst.pc_prob' hp
  have hne : Nonempty Cp := ⟨pc (default, 0)⟩
  obtain ⟨⟨m, hm, hG⟩, N, s, hs, hsd, hpast, hgap, hrec⟩ := Pst.freeStep p hp hc
  obtain ⟨Y₁, i1, i2, F₁, S₁, T₀, e₁, he₁, k₁, r₁, q₁⟩ := bank_of hp hc h728 hS hT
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
    obtain ⟨M, hM, kj, hin⟩ := joinStep Cp Y₁ Y₂ (Pc p) _ m F₁ F₂ S₁ S₂ T₀ _ hm hG k₁ k₂ r₁ (by filter_upwards [q₁, q₂] with y a b using ⟨a.2.2, b.2.2⟩)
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
  filter_upwards [fib_prob hκ, codes_ae hp hc hS, fib_same hκ, fib_ae hκ (trav_ae hp hc hS), fib_ae hκ hpast, ae_all_iff.2 fun i => fib_ae hκ (hgap i), g0, fib_ae hκ q₁,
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

/-- **The graph paths in the disks.** -/
theorem graph_one (hp : p.good) (hr : p.a₀ ≤ p.r) (hK : N72_8Fin.KnownClause p) (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (hT : ∃ T, Around p T)
    {κ : BankPair → Measure DiskPair} (hκ : Given (markedLaw p) (banks p) id κ) : ∀ᵐ Z ∂(markedLaw p).map (banks p),
      ∀ C ∈ Z.disks, ∀ d, Cell p Z C d → HasLawOn (κ Z) (cellField p d) ((d.b.innerWord p.K).field p.K) →
        ∀ᵐ x ∂κ Z, C.piece (p.lift x) = (graphPath p.K (d.b.innerWord p.K) (cellField p d x)).map (d.f ∘ exchange) := by
  have hc := N72_8Fin.low hp hr
  have hprob := Pst.pc_prob' hp
  have hpm := N72_8Fin.prob hp hc
  have hpc : ∀ᵐ y ∂Pc p, pc (pd y) = y := by
    have h1 : Measurable fun y : Cp => pc (pd y) := measurable_pc.comp measurable_pd
    refine (ae_map_iff measurable_pc.aemeasurable (measurableSet_eq_fun h1 measurable_id)).2 ?_
    filter_upwards [pd_pc_ae hp hc] with x hx
    show pc (pd (pc x)) = pc x
    rw [hx]
  -- the conditional laws of the codes
  have hκ1 : Given ((Pc p).map pd) (banks p) pc fun z => (κ z).map pc := by rw [map_pd hp hc]; exact given_map measurable_pc hκ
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
  obtain ⟨T₀, N, s, M, hs, hsd, hF⟩ := fib_of hp hc hK hS hT hκ'
  -- from the codes to the banks
  have hF' : ∀ᵐ x ∂markedLaw p, ∃ ℋ, CFib p rc Prod.snd T₀ N s ℋ M (banks p x) ((κ (banks p x)).map pc) := by
    filter_upwards [ae_of_ae_map measurable_pc.aemeasurable hF, pd_pc_ae hp hc] with x h1 h2
    have e : bc p (pc x) = banks p x := by show banks p (pd (pc x)) = _; rw [h2]
    rwa [e] at h1
  have hgen : ∀ᵐ x ∂markedLaw p, ∀ᵐ x' ∂κ (banks p x), pd (pc x') = x' ∧ p.lift x' = liftC (tr x'.1) := by
    refine ae_of_ae_map hκ.1 (N72_4Fin.fibre_map hκ (A := fun x' => pd (pc x') = x' ∧ p.lift x' = liftC (tr x'.1)) ?_)
    filter_upwards [pd_pc_ae hp hc, fine hp hc] with x a1 a2
    exact ⟨a1, lift_tr a2.1 a2.2.1 a2.2.2⟩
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
    filter_upwards [ae_of_ae_map measurable_pc.aemeasurable (Gra.cell_of Mea.meanStep hp hr hs hsd f hC hv hL'), h2] with x' b1 b2
    have e : pd (pc x') = x' := b2.1
    have e1 : ((rc (pc x')), (pc x').2) = x' := e
    have e2 : rc (pc x') = x'.1 := congrArg Prod.fst e
    rw [e1, e2, ← b2.2] at b1
    exact b1
  have e : (markedLaw p).map (banks p) = (Pc p).map (hbm.mk (bc p)) := by
    rw [← Measure.map_congr hbm.ae_eq_mk, ← map_pd hp hc]
    exact AEMeasurable.map_map_of_aemeasurable hκ1.1 measurable_pd.aemeasurable
  rw [e]
  refine AeFactor.ae_map_of_ae hbm.measurable_mk ?_
  filter_upwards [codes_ae hp hc hall, hbm.ae_eq_mk] with y h1 h2
  rw [← h2]; exact h1

end IGBlueprint.Lib.N72_1Fin
