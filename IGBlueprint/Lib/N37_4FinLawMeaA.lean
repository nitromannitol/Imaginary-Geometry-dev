import IGBlueprint.Lib.N37_4FinLawDefs
import IGBlueprint.Lib.N37_4FinLawInhB
import IGBlueprint.Lib.N37_4FinFld
import IGBlueprint.Lib.N27_6FinFbI
import IGBlueprint.Lib.N27_1FinDsA
import IGBlueprint.Lib.N62_8FinPrMov
import IGBlueprint.Lib.N18_1FinPrb

/-!
# Node 37.4, bank heights: the mean of the field in a face at the banks of the first ray

`pathVals`: for almost every first ray, in every face the harmonic mean of the field has at the banks of the ray the values of the exterior
mean of the plane ray, in the chart of the cover at each rational time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_7Fin (Psi)
open IGBlueprint.Lib.N27_6Fin (FibL fibL to_fibres stage_nice max_std Res cc ae_imp har_int)
open QuantumZipper (H)

/-- **The values of `u` at the banks of the ray `a`** are the values of the exterior mean. -/
def BankVals (p : Seed) (U : Window) (a : Ray) (C : Set ℂ) (u : ℂ → ℝ) : Prop :=
  ∀ (q : ℚ) (e : PlaneRay), N29_7Fin.Fine e → (q : ℝ) ∈ Alive U a → Ray.atClock U a q = e.absolute q → ∀ θ ρ : ℝ, 0 < ρ →
    MapsTo (fun y => Complex.exp (Psi e q y)) (H ∩ ball (θ : ℂ) ρ) C →
      Tendsto (fun y => u (Complex.exp (Psi e q y)) - e.extMean p q (Complex.exp (Psi e q y))) (𝓝[H] (θ : ℂ)) (𝓝 0)

/-- The mean of a free field is determined by its law. -/
theorem mean_of_law {C : Window} (hC : ZBAdmissible C) {u v : ℂ → ℝ} (hu : Harmonic (points C) u) (hv : Harmonic (points C) v)
    (h : gffLaw C u = gffLaw C v) : EqOn u v (points C) := by
  have hul := har_int C.isOpen hu
  have hvl := har_int C.isOpen hv
  have e : ∀ φ : Test C, ∫ z, u z * φ z = ∫ z, v z * φ z := fun φ => by
    rw [← (N18_1Fin.gff_mean (N25_2.gff_gffLaw hC hul) φ).2, ← (N18_1Fin.gff_mean (N25_2.gff_gffLaw hC hvl) φ).2, h]
  intro z hz
  rw [← N26_2.hvalue_eq (U := C) (T := regular C u) C.isOpen subset_rfl hu (fun φ _ => N25_2.regular_apply hul φ) hz]
  exact N26_2.hvalue_eq (U := C) (T := regular C u) C.isOpen subset_rfl hv (fun φ _ => (N25_2.regular_apply hul φ).trans (e φ)) hz

/-- A chart cannot be constant. -/
theorem not_chart {A : Set ℂ} {r : ℝ} {c : ℂ} : ¬ bankChart A r fun _ => c := fun h => by
  have hr := h.1
  have h1 : ∀ t ∈ Ioo (0 : ℝ) r, Complex.I * (t : ℂ) ∈ halfDisk r := fun t ht => ⟨by
    show 0 < (Complex.I * (t : ℂ)).im
    simpa using ht.1, mem_ball_zero_iff.2 (by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2)⟩
  have h2 := h.2.2.1 (h1 (r / 2) ⟨by linarith, by linarith⟩) (h1 (r / 3) ⟨by linarith, by linarith⟩) rfl
  have h3 := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h2)
  linarith

/-- **The values at the banks, for the maximal pair.** -/
theorem vals_max {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good) (hq : p.q < 4) (hU : properData U m) {K : Ray → Measure (Fld U)}
    (hK : Given (maximal p U m) Prod.fst Prod.snd K) :
    ∀ᵐ γ ∂(maximal p U m).map Prod.fst, ∀ C, Face U γ C → ∀ u, Harmonic (points C) u → (K γ).map (restrictField C) = gffLaw C u →
      BankVals p U γ (points C) u := by
  set W : WallCollar := ⟨1, fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ => 0, 0⟩
  have h2 := to_fibres hp hq hU hK (Q := fun γ h => ∀ (s : ℚ) (n : ℕ), (s : ℝ) < Ray.endTime U γ n → ∃ N : Fld U,
    (γ n).grounded p m s N ∧ ∀ a r : ℚ, (r : ℝ) ≤ 1 → bankChart (points U \ (γ n).trace s) r (cc ((γ n).trace s) a) →
        N37_2Fin.Nice r (pullAdd (hCap r) (cc ((γ n).trace s) a) (fun _ => 0) (h - N))) (stage_nice hp hq hU)
  filter_upwards [fibL hp hq hU hK, (max_std hp hq hU).2.2, h2] with γ b1 b2 b5 C hC u hu hlaw
  obtain ⟨V, g, M, B⟩ := b1
  have hμ := B.prob
  have b7 : ∀ᵐ h ∂K γ, ∀ (s : ℚ) (n : ℕ) (a r : ℚ), bankChart (points V) r (cc ((γ n).trace s) a) →
      N37_2Fin.Nice r (pullAdd (hCap r) (cc ((γ n).trace s) a) (fun _ => 0) (h - M)) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun a => ae_all_iff.2 fun r => ae_imp fun hf => B.nice hU.1.2 hf
  obtain ⟨h, c5, c7⟩ := (b5.and b7).exists
  have R : Res p U m W γ V M h := ⟨fun _ _ h => absurd h not_chart, fun _ _ h => absurd h not_chart, c7, c5⟩
  -- the mean in the face
  have hCV : C ≤ V := fun w hw => by
    obtain ⟨v, hv, h5⟩ := hC
    have h6 : w ∈ points C := hw
    rw [h5, ← B.pts] at h6
    exact connectedComponentIn_subset _ _ h6
  have hsp : IsOpen (points V \ points C) := N4_5J.isOpen_diff_comp V.isOpen (by rw [B.pts]; exact hC)
  have hCU : C ≤ U := hCV.trans B.sub
  have hhar : HarmonicDist (restrictField C M) (points C) := harm_part ⟨g, B.har, B.rep⟩ hCV hCU
  have h7 := law_part hU.1.2 B.sub measurable_id B.chr hCV hsp hhar
  have h8 : gffLaw C u = gffLaw C (hvalue (restrictField C M)) := hlaw.symm.trans h7
  have hadm := InteractingSLE.GFF.zbAdmissible_mono hCU hU.1.2
  have h9 := mean_of_law hadm hu (harm_rep C.isOpen subset_rfl hhar).1 h8
  have h10 : ∀ z ∈ points C, u z = g z := fun z hz => by
    rw [h9 hz]
    refine N26_2.hvalue_eq C.isOpen subset_rfl (fun z hz => B.har z (hCV hz)) (fun φ _ => ?_) hz
    have e := InteractingSLE.GFF.coe_testIncl hCU φ
    rw [part_apply hCU, B.rep _ (by rw [e]; exact φ.tsupport_subset.trans hCV), e]
  intro q e he ha hc θ ρ hρ hm
  refine (B.path hU b2.fine R he ha hc hρ fun y hy => hCV (hm hy)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)] with y h1 h2
  rw [h10 _ (hm ⟨h1, h2⟩)]

/-- The conditional law for the pair itself. -/
theorem given_pair {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hK : Given P F G K) :
    Given (P.map fun x => (F x, G x)) Prod.fst Prod.snd K := by
  obtain ⟨κ, hκ, hκK, he⟩ := N1_1.map_pair_eq_compProd hK
  have hf : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hK.1).2 inferInstance
  have h1 := N14_4.given_compProd (P.map F) κ
  rw [he]
  have e : ((P.map F) ⊗ₘ κ).map Prod.fst = P.map F := Measure.fst_compProd _ _
  have hκK' : ∀ᵐ z ∂(P.map F) ⊗ₘ κ, κ z.1 = K z.1 := ae_of_ae_map measurable_fst.aemeasurable (by rw [e]; exact hκK)
  refine ⟨h1.1, h1.2.1, ?_, by rw [e]; exact hK.2.2.2.1, fun A B hA hB => (h1.2.2.2.2 A B hA hB).trans ?_⟩
  · rw [e]; exact hK.2.2.1
  · exact lintegral_congr_ae (ae_restrict_of_ae (hκK'.mono fun z hz => by show κ z.1 B = K z.1 B; rw [hz]))

/-- **The mean in a face at the banks of the first ray.** -/
theorem bankVals : AeLaw fun p U θ a J => ∀ C, Face U a C → ∀ M : Fld C, MeanIn C J M →
    BankVals p U a (points C) fun z => hvalue M z + θ 0 * p.σ := by
  intro p U Ω _ d m P hd K hK
  have hP := isProb hd
  obtain ⟨hp, hk, hu, -, -, -, -, -, -, hs, -⟩ := id hd
  have hUt := N37_2Fin.ne_top hd
  obtain ⟨hz, -, hs⟩ := hs 0
  have hs' : HasLawOn P (fun x => (d.γ x 0, moveField (around U 0) 0 (d.θ 0 * p.σ) (d.h x)))
      (maximal p (around U 0) fun w => m (w + 0) + d.θ 0 * p.σ) := Eq.mp (ite_eq_right (c := U = ⊤) hUt) hs
  have hu' := N30_2Around.properData_around (d.θ 0 * p.σ) hu.1 hUt hu.2.1 hu.2.2.2.2 hz
  rw [N25_6Fin.around_zero] at hs' hu'
  set c := d.θ 0 * p.σ
  have hmv : Measurable fun y : MaxPair U => moveField U 0 c y.2 :=
    (N28_2Fin.measurable_moveField (N27_1Fin.zero_maps U)).comp measurable_snd
  have hG : Given P d.first (fun x => moveField U 0 c (d.h x)) fun a => (K a).map fun y => moveField U 0 c y.2 :=
    N73_1Fin.given_map_right hK hmv
  have : Nonempty (Fld U) := ⟨0⟩
  have hG' := given_pair hG
  have e1 : (P.map fun x => (d.first x, moveField U 0 c (d.h x))) = maximal p U fun w => m (w + 0) + c := hs'.2
  have e2 : (maximal p U fun w => m (w + 0) + c).map Prod.fst = P.map d.first := by
    rw [← e1]; exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hs'.1
  rw [e1] at hG'
  have h1 := vals_max hp hk.2 hu' hG'
  rw [e2] at h1
  filter_upwards [h1] with a h2 C hC M hM
  have hCU : C ≤ U := hC.le
  have hadm : ZBAdmissible C := InteractingSLE.GFF.zbAdmissible_mono hCU hu.1.2
  have hh := (harm_rep C.isOpen subset_rfl hM.1).1
  refine h2 C hC _ (fun z hz => (hh z hz).add (InnerProductSpace.harmonicAt_const _)) ?_
  have hr : Measurable (restrictField C : Fld U → Fld C) := N2_3R.measurable_restrictField hCU
  have e3 : ∀ y : MaxPair U, restrictField C (moveField U 0 c y.2) = moveField C 0 c (restrictField C y.2) := fun y => by
    rw [N62_8Fin.restrict_move (N27_1Fin.zero_maps U) hCU, N62_8Fin.move_restrict hCU (N27_1Fin.zero_maps C)]
  rw [Measure.map_map hr hmv, show (restrictField C : Fld U → Fld C) ∘ (fun y : MaxPair U => moveField U 0 c y.2) =
    (moveField C 0 c) ∘ fun y => restrictField C y.2 from funext e3,
    ← Measure.map_map (f := fun y : MaxPair U => restrictField C y.2) (N28_2Fin.measurable_moveField (N27_1Fin.zero_maps C))
      (hr.comp measurable_snd), hM.2]
  exact N27_1Fin.law_shift hadm (fun z hz => (hh z hz).1.continuousAt.continuousWithinAt) c

end IGBlueprint.Lib.N37_4Fin
