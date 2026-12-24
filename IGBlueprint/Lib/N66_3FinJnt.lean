import IGBlueprint.Lib.N66_3FinKrb
import IGBlueprint.Lib.N43_5FinJoi
import IGBlueprint.Lib.N43_5FinAsm
import IGBlueprint.Lib.N65_4FinEnd

/-!
# Node 66.3: the joint kernel given the banks and the radial past

`pack`: at a fixed time the field given the banks, the mean around them, the radial past and its mean, with the inherited real line values and the
growth.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N43_5Fin (Kern Mean Grows joinStep oddStep growStep)
open IGBlueprint.Lib.N49_3Fin (Run toH)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N66_1Fin (Around trc sh trc_sh Arm)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem conn_rem {S : Set ℂ} {T : Set Sph} (hT : IsConnected T) (hT' : ∃ x ∈ T, x ∉ half) (hS : ∀ z ∈ H, z ∈ S ↔ pt z ∈ T) :
    IsConnected (pt '' (H \ S))ᶜ := by
  have e : (pt '' (H \ S))ᶜ = halfᶜ ∪ T := by
    ext p
    constructor
    · intro h
      by_cases hp : p ∈ half
      · obtain ⟨z, hz, rfl⟩ := hp
        exact .inr ((hS z hz).1 (by_contra fun h1 => h ⟨z, ⟨hz, h1⟩, rfl⟩))
      · exact .inl hp
    · rintro (h | h) ⟨z, hz, rfl⟩
      · exact h ⟨z, hz.1, rfl⟩
      · exact hz.2 ((hS z hz.1).2 h)
  rw [e]
  obtain ⟨x, hx, hx'⟩ := hT'
  exact N15_3Acc.isConnected_compl_half.union ⟨x, hx', hx⟩ hT

theorem conn_sb (hu : u ∈ H) {Z : BankPair} {q : Curve → Curve} (hq : ∀ Z, Arm u Z → q Z = Z.map (coverOut u)) (h : N66_1Fin.Tame u Z) (T : HField) :
    IsConnected (pt '' (H \ Sb (fun s => q (Z s), T)))ᶜ := by
  have e : sh (fun s => q (Z s)) = trc u Z := by rw [trc_sh h]; congr 1; funext s; exact hq _ (h.arm s)
  have hex : ∀ x, exchange (exchange x) = x := N3_2.exchange_exchange
  have h0 : ∀ s, pole ∈ (Z s).trace := fun s => by rw [← (h.arm s).fin]; exact mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  have hc : IsConnected Z.rim := (N74_1Full.isConnected_trace (A := Z .left)).union ⟨_, h0 _, h0 _⟩ (N74_1Full.isConnected_trace (A := Z .right))
  refine conn_rem (T := exchange '' (coverOut u '' Z.rim)) ((hc.image _ h.cont).image _ N17_2Rev.continuous_exchange.continuousOn)
    ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (.inl (h0 .left))), ?_⟩ fun z hz => ?_
  · rw [N65_4Fin.out_pole hu, N33_1Fin.exchange_pole]
    rintro ⟨z, hz, e'⟩
    have := OnePoint.coe_injective e'
    rw [this] at hz; exact lt_irrefl (0:ℝ) hz
  · show -z⁻¹ ∈ sh _ ↔ _
    rw [e]
    show pt (-z⁻¹) ∈ coverOut u '' Z.rim ↔ _
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz
    rw [← N6_3.exchange_pt hz0]
    exact ⟨fun h1 => ⟨_, h1, hex _⟩, fun ⟨x, h1, h2⟩ => by rw [← h2, hex]; exact h1⟩

theorem conn_sr (hu : u ∈ H) {r : Radial} (h : Whole r) (h0 : ‖r.tip 0‖ = 1) (s : ℝ≥0) (c : N21_1Pair.RadialCode) (T : HField) :
    IsConnected (pt '' (H \ Sr ((c, arcH u s r), T)))ᶜ := by
  refine conn_rem (T := (arcH u s r).trace) (N74_1Full.isConnected_trace (A := arcH u s r)) ⟨toH u (r.tip 0), ?_, ?_⟩ fun z _ => Iff.rfl
  · rw [arcH_trace hu h]; exact mem_image_of_mem _ (mem_image_of_mem _ ⟨le_rfl, bot_le⟩)
  · have h1 := N49_3Fin.toH_frontier hu h0
    rw [N17_2Far.isOpen_half.frontier_eq] at h1
    exact h1.2

/-- The record of the banks with the mean around them. -/
def Bh (K : ℝ) (w : Word) (u : ℂ) (q : Curve → Curve) (T₀ : HField → HField) (g : HField) : (Side → Curve) × HField :=
  (fun s => q (geometricBanks K w u g s), signedIn (dual K) (T₀ g))

/-- The joint record. -/
def Jh (K : ℝ) (w : Word) (hu : u ∈ H) (q : Curve → Curve) (T₀ : HField → HField) (Mr : Radial → ℝ≥0 → DiskField) (s : ℝ≥0) (M : HField → HField)
    (g : HField) := ((Bh K w u q T₀ g, Rh K w hu Mr s g), M g)

/-- The set removed by the joint record. -/
def Sj (y : (((Side → Curve) × HField) × ((N21_1Pair.RadialCode × Curve) × HField)) × HField) : Set ℂ := Sb y.1.1 ∪ Sr y.1.2

/-- **The joint kernel at a fixed time.** -/
theorem pack (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {T₀ : HField → HField}
    (hZ : AEMeasurable (geometricBanks K w u) (w.field K)) (hT : ∀ᵐ g ∂w.field K, N66_1Fin.Tame u (geometricBanks K w u g))
    (ho : ∀ᵐ g ∂w.field K, IsOpen (H \ trc u (geometricBanks K w u g))) (hA : Around K w u T₀) :
    ∃ (q : Curve → Curve) (Mr : Radial → ℝ≥0 → DiskField), Measurable q ∧ (∀ Z, Arm u Z → q Z = Z.map (coverOut u)) ∧
      (∀ᵐ g ∂w.field K, let r := radialTarget K w u g
        N51_1Fin.Tame r ∧ Run (w.circular K u) r ∧ r.sealedMeans (w.circular K u) K 0 (w.diskConstant K u) (Mr r)) ∧
      Kern (w.field K) (Bh K w u q T₀) Sb (fun g => signedIn (dual K) (T₀ g)) ∧
      ∀ s : ℝ≥0, ∃ M : HField → HField, Measurable M ∧ Kern (w.field K) (Jh K w hu q T₀ Mr s M) Sj M ∧
        ∀ᵐ g ∂w.field K, let y := Jh K w hu q T₀ Mr s M g
          inheritsOn (H \ Sb y.1.1) (H \ Sj y) (signedIn (dual K) (T₀ g)) (M g) ∧
          inheritsOn (H \ Sr y.1.2) (H \ Sj y) (Ed K hu (Mr (radialTarget K w u g) s)) (M g) ∧ Grows (Sj y) (M g) := by
  obtain ⟨q, hqm, hq, kb⟩ := kern_banks hu hZ hT ho hA
  obtain ⟨Mr, hgood, kr⟩ := kern_rad h35 hK hw hu
  have hG := N11_1FinCap.gff_field w K
  have hm : Mean (w.mean K) := ⟨(N7_1F.mean_spec K w).1, (N7_1F.mean_spec K w).2.1⟩
  refine ⟨q, Mr, hqm, hq, hgood, kb, fun s => ?_⟩
  obtain ⟨M, hM, kj⟩ := joinStep (w.field K) (w.mean K) _ _ _ _ _ _ hm hG kb (kr s)
  refine ⟨M, hM, kj, ?_⟩
  have o1 := oddStep (w.field K) (w.mean K) _ _ _ _ _ _ hm hG kb kj
    (N26_1Fin.readSigma_mono (f := fun y => y.1.1) (measurable_fst.comp measurable_fst) (ae_of_all _ fun g => rfl))
    (hT.mono fun g hg => ⟨subset_union_left, conn_sb hu hq hg _⟩)
  have o2 := oddStep (w.field K) (w.mean K) _ _ _ _ _ _ hm hG (kr s) kj
    (N26_1Fin.readSigma_mono (f := fun y => y.1.2) (measurable_snd.comp measurable_fst) (ae_of_all _ fun g => rfl))
    (hgood.mono fun g hg => ⟨subset_union_right, conn_sr hu hg.2.1.whole (by rw [show (radialTarget K w u g).tip 0 = cis ((radialTarget K w u g).W 0) from N49_3Fin.tip_zero hg.2.1.gen, norm_cis]) s _ _⟩)
  filter_upwards [o1, o2, growStep (w.field K) (w.mean K) _ _ _ hm hG kj] with g g1 g2 g3 using ⟨g1, g2, g3⟩

end IGBlueprint.Lib.N66_3Fin
