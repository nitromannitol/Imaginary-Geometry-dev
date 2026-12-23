import IGBlueprint.Lib.N50_2FinLki
import IGBlueprint.Lib.N63_1FinUms

/-!
# Node 50.2, `KerStep`: preparations for the record

`fct_host`: the facts `Fct` hold for each clean host. `codd_ae`, `given_more`: the codes of the walls. `lnA_spec`: the lens at a point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N19_1Cor (outS outS_valid retS retS_valid)
open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N36_2Fin (flw Two Codd exists_list geo_ae walls_codd)
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin.Wal (UM meas_on)
open IGBlueprint.Lib.N47_2FinLaw (out)
open IGBlueprint.Lib.N63_1Fin (wd Dep chd meas_wd meas_val meas_chd meas_words' um_pre)

variable {K : ℝ}

/-- The inner word of the outward data is a measurable function of the depths. -/
theorem meas_innerWord (hK : narrow K) : Measurable fun e : Side → ℝ => (outS K (wd K e)).innerWord K := by
  have h : (fun e : Side → ℝ => (outS K (wd K e)).innerWord K) = fun e => (retS K (outS K (wd K e))).word K 0 0 :=
    funext fun e => N47_2Fin.Wal.inner_eq K _
  rw [h]
  refine meas_words' (by linarith [hK.1]) (fun e => retS_valid outS_valid) fun y => ?_
  show Measurable fun e => InteractingSLE.Sec7.StripSysField.returnData _ _ (outS K (wd K e)).value y
  unfold InteractingSLE.Sec7.StripSysField.returnData
  exact ((meas_val K measurable_id measurable_const).neg.add_const _).add_const _

/-- **The facts for fixed depths hold for each clean host.** -/
theorem fct_host (I : Inp) {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hK : narrow K) (hR : Rays K z L R) :
    Cln K z L R fun d => Fct d.K (depth d) (field d) := by
  have hE1 : UM {p : (Side → ℝ) × HField | jointGraph ((K, (outS K (wd K p.1)).innerWord K), p.2) = chd K p.1 p.2} := by
    refine UM.of (measurableSet_eq_fun ?_ (meas_chd K))
    exact N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk ((meas_innerWord hK).comp measurable_fst)).prodMk measurable_snd)
  have hE2 : UM {p : (Side → ℝ) × HField | ∀ y : Side × ℚ, 0 < y.1.sign * (y.2 : ℝ) → y.1.sign * (y.2 : ℝ) < |p.1 y.1| → realPt (y.2 : ℝ) ∉ (chd K p.1 p.2).trace} := by
    refine UM.of ?_
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun y => ?_
    by_cases h0 : 0 < y.1.sign * (y.2 : ℝ)
    · have m1 : MeasurableSet {p : (Side → ℝ) × HField | y.1.sign * (y.2 : ℝ) < |p.1 y.1|} :=
        measurableSet_lt measurable_const (((measurable_pi_apply y.1).comp measurable_fst).abs)
      have m2 : MeasurableSet {p : (Side → ℝ) × HField | realPt (y.2 : ℝ) ∈ (chd K p.1 p.2).trace} :=
        measurableSet_setOfPred.2 (meas_on (meas_chd K) measurable_const)
      refine (m1.compl.union m2.compl).congr (Set.ext fun p => ?_)
      show (¬ _ ∨ ¬ _) ↔ (_ → _ → _)
      exact ⟨fun h _ h1 => h.resolve_left fun h2 => h2 h1, fun h => (em _).elim (fun h1 => Or.inr (h h0 h1)) Or.inl⟩
    · refine MeasurableSet.univ.congr (Set.ext fun p => ⟨fun _ h => absurd h h0, fun _ => trivial⟩)
  have h1 := N63_1Fin.hostStep I K z L R hK hR _ ((um_pre hK).inter (hE1.inter hE2)) fun e he => by
    filter_upwards [fct_ae hK he, N63_1Fin.chd_ae hK he] with g h1 h2
    exact ⟨h1.pre, h2, fun y => h1.mis y.1 y.2⟩
  filter_upwards [h1] with h H i j hc
  obtain ⟨p1, p2, p3⟩ := H i j hc
  refine ⟨p1, ?_, fun s x => p3 (s, x)⟩
  have p2' : jointGraph ((K, (outS K (wd K (depth (hst K z L R h i j)))).innerWord K), field (hst K z L R h i j)) =
    chd K (depth (hst K z L R h i j)) (field (hst K z L R h i j)) := p2
  show out K (N64_2Fin.base K (wd K _)) (centeredOut (dual K) _) = _
  unfold out
  rw [N64_2Fin.base_inner hK.1, ← N47_2Fin.outS_eq, N42_3Fin.signedIn_eq, show QuantumZipper.chiC (dual K) = chi (dual K) from rfl, N47_2Fin.ret_out, p2']

/-- The walls have codes. -/
theorem codd_ae (I : Inp) (hK : narrow K) {z : ℂ} {L R : PlaneField → Ray} (T : Two (dual K) z L R) :
    ∀ᵐ h ∂plaw (sd (dual K)), Codd (wls (L h) (R h)) := by
  have hk := flw hK.1
  obtain ⟨q, L', R', i, S, T', rfl, rfl, rfl⟩ := exists_list hk T
  exact (geo_ae I.h343 I.h344 hk S T').mono fun h G => walls_codd (L := (L' · h)) (R := (R' · h)) G i

/-- **A conditional law for an equivalent condition.** -/
theorem given_more {Ω X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] {P : Measure Ω}
    {F : Ω → X} {A : Ω → X'} {G : Ω → Y} {κ : Kernel X Y} [IsMarkovKernel κ] (h : Given P F G κ) {c : X' → X} (hc : Measurable c) {d : X → X'}
    (hd : Measurable d) (h1 : ∀ᵐ ω ∂P, F ω = c (A ω)) (h2 : ∀ᵐ ω ∂P, A ω = d (F ω)) : Given P A G fun a => κ (c a) := by
  have hA : AEMeasurable A P := (hd.comp_aemeasurable h.1).congr (h2.mono fun ω h => h.symm)
  refine ⟨hA, h.2.1, (κ.measurable.comp hc).aemeasurable, ae_of_all _ fun _ => inferInstance, fun S B hS hB => ?_⟩
  have e1 : ({ω | A ω ∈ S ∧ G ω ∈ B} : Set Ω) =ᵐ[P] {ω | F ω ∈ d ⁻¹' S ∧ G ω ∈ B} := h2.mono fun ω h => propext (by
    show (A ω ∈ S ∧ _) ↔ (d (F ω) ∈ S ∧ _)
    rw [← h])
  have e2 : (A ⁻¹' S : Set Ω) =ᵐ[P] F ⁻¹' (d ⁻¹' S) := h2.mono fun ω h => propext (by
    show A ω ∈ S ↔ d (F ω) ∈ S
    rw [← h])
  rw [measure_congr e1, h.2.2.2.2 _ B (hd hS) hB, Measure.restrict_congr_set e2]
  exact lintegral_congr_ae (ae_restrict_of_ae (h1.mono fun ω h => by
    show κ (F ω) B = κ (c (A ω)) B
    rw [h]))

/-- The chosen lens at a point. -/
theorem lnA_spec {k : ℝ} {u : ℂ} {W : Walls} {l : Lens} (h1 : l.atWalls k W .left) (h2 : l.scaled) {p : ℂ} (hp : p ∈ points (l.window u)) : AtL k u W p := by
  rw [N34_5FinPrj.points_window] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  have h5 := Classical.epsilon_spec (p := fun l : Lens => l.atWalls k W .left ∧ l.scaled ∧ (x + u) - u ∈ l.physical)
    ⟨l, h1, h2, by rwa [add_sub_cancel_right]⟩
  refine ⟨h5.1, h5.2.1, ?_⟩
  rw [N34_5FinPrj.points_window]
  exact ⟨_, h5.2.2, sub_add_cancel _ _⟩

/-- A lens at the walls has points. -/
theorem lens_ne {k : ℝ} {u : ℂ} {W : Walls} {l : Lens} (h1 : l.atWalls k W .left) : ∃ n, TopologicalSpace.denseSeq ℂ n ∈ points (l.window u) := by
  obtain ⟨z, hz, e⟩ := h1.1.2.1
  have h2 : (points (l.window u)).Nonempty := by
    rw [N34_5FinPrj.points_window]
    exact ⟨_, _, ⟨z, by rw [e]; exact mem_connectedComponentIn hz, rfl⟩, rfl⟩
  exact (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open (l.window u).2 h2

end IGBlueprint.Lib.N50_2Fin
