import IGBlueprint.Lib.N69_1FinEfl
import IGBlueprint.Lib.N69_1FinUnq
import IGBlueprint.Lib.N69_1FinRnd
import IGBlueprint.Lib.N36_2FinReaCnd
import IGBlueprint.Lib.N61_2FinAsm
import IGBlueprint.Lib.N64_6FinInn

/-!
# Node 69.1: almost sure properties of the field in all gaps at once

`typ_step`: for almost every field, in each gap with a cell of the critical law the programs behave well, although the chart of the gap depends on the banks.
The charts are read from codes, which depend measurably on the banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (planOf)
open IGBlueprint.Lib.N47_2FinLaw (Cod meas_between meas_csp meas_mapF)
open IGBlueprint.Lib.N57_2Fin (Jc Gc Gd Gc_half meas_Gc)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)

variable {D : HitBook} {K : ℝ} {u : ℂ} {μ : Measure HField} {Z : HField → BankPair} {X : HField → Curve} {κ : BankPair → Measure HField}

/-- One gap with a cell of the critical law. -/
structure Fib (K : ℝ) (u : ℂ) (Z : HField → BankPair) (X : HField → Curve) (κ : BankPair → Measure HField) (n : ℕ) (g : HField) (C : Chamber) (d : RoundCell) : Prop where
  gp : Gp u (Z g) (X g) C n d
  lft : ContinuousOn (d.projected u).arg H
  good : Gd K (κ (Z g)) d u C X

/-- The two banks. -/
def prZ (z : BankPair) : Curve × Curve := (z .left, z .right)

theorem meas_prZ : Measurable prZ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)

/-- What holds for almost every field in the half-plane, for a map of the half-plane. -/
def Fine (D : HitBook) (K : ℝ) (Q : HField → Prop) (F : SphereMap) (h : HField) : Prop :=
  GapGood D K F h ∧ (∀ q ∈ Pool, Prg K (planOf q D F) (centeredOut (dual K) h)) ∧ Q h ∧ (Gc K h).trace ⊆ closure half

/-- The curve of a gap, read from the code. -/
def Drw (K : ℝ) (y : Cx) (A : Curve) (h : HField) : Prop :=
  A.between (y.1.1.sp pole) (y.1.1.sp (pt 0)) = mapOn (y.1.1.sp ∘ exchange) (closure half) (Gc K h)

/-- **The good event is null-measurable** for one choice of the code. -/
theorem null_ev [IsFiniteMeasure μ] (hu : u ∈ H) (hZ : AEMeasurable Z μ) (hX : AEMeasurable X μ) {c : Curve × Curve → Cx} (hc : Measurable c) (h : ∀ z, Okx u (c z)) (k : ℤ)
    {S : Set ((Curve × Curve) × HField)} (hS : MeasurableSet S) :
    NullMeasurableSet {g | (prZ (Z g), Efld K u k (c (prZ (Z g))) g) ∈ S ∧ Drw K (c (prZ (Z g))) (X g) (Efld K u k (c (prZ (Z g))) g)} μ := by
  have mp : AEMeasurable (fun g => prZ (Z g)) μ := meas_prZ.comp_aemeasurable hZ
  have mE : Measurable fun p : (Curve × Curve) × HField => Efld K u k (c p.1) p.2 := meas_efld hc h hu K k
  have h1 : MeasurableSet {q : ((Curve × Curve) × HField) × Curve | (q.1.1, Efld K u k (c q.1.1) q.1.2) ∈ S ∧ Drw K (c q.1.1) q.2 (Efld K u k (c q.1.1) q.1.2)} := by
    have m1 : Measurable fun q : ((Curve × Curve) × HField) × Curve => Efld K u k (c q.1.1) q.1.2 := mE.comp measurable_fst
    have m2 : Measurable fun q : ((Curve × Curve) × HField) × Curve => (c q.1.1).1.1 := (hc.comp measurable_fst.fst).fst.fst
    refine (hS.preimage (measurable_fst.fst.prodMk m1)).inter (measurableSet_eq_fun (meas_between measurable_snd (meas_csp m2 pole) (meas_csp m2 (pt 0)))
      (meas_mapF m2 ((meas_Gc K).comp m1)))
  exact ((mp.prodMk aemeasurable_id).prodMk hX).nullMeasurable h1

/-- **The good set of pairs.** -/
theorem good_set (h42 : Open42_2) (hK : narrow K) (hu : u ∈ H) (ν : Measure (Curve × Curve)) [IsFiniteMeasure ν] {c : Curve × Curve → Cx} (hc : Measurable c)
    (h : ∀ z, Okx u (c z)) {Q : HField → Prop} (hQ : ∀ᵐ h ∂Jc K, Q h) :
    ∃ S : Set ((Curve × Curve) × HField), MeasurableSet S ∧ (∀ᵐ z ∂ν, ∀ᵐ h ∂Jc K, (z, h) ∈ S) ∧ ∀ p ∈ S, Fine D K Q (Fy (c p.1)) p.2 := by
  have := N7_1F.isProb_word K (criticalPair K)
  have hF := charts_efl hc h
  have hC : ∀ᵐ z ∂ν, Chart (Fy (c z)) := Eventually.of_forall fun z => by obtain ⟨L, R, n, h2⟩ := h z; exact h2.chart
  have a1 := good_prod (D := D) h42 hK ν hF hC
  have a2 := (ways (D := D) hK.1 ν hF hC).1
  have a3 : ∀ᵐ p ∂ν.prod (Jw K), Q p.2 ∧ (Gc K p.2).trace ⊆ closure half := Measure.quasiMeasurePreserving_snd.ae (hQ.and (Gc_half hK))
  obtain ⟨S, h1, h2, h3⟩ := (a1.and (a2.and a3)).exists_measurable_mem
  exact ⟨S, h2, Measure.ae_ae_of_ae_prod h1, fun p hp => h3 p hp⟩

/-- **All gaps at once.** -/
theorem typ_step [IsProbabilityMeasure μ] (h42 : Open42_2) (hK : narrow K) (hu : u ∈ H) (hZ : AEMeasurable Z μ) (hX : AEMeasurable X μ) (hG : Given μ Z id κ)
    {Q : HField → Prop} (hQ : ∀ᵐ h ∂Jc K, Q h) (n : ℕ) : ∀ᵐ g ∂μ, ∀ C d, Fib K u Z X κ n g C d →
      ∃ y, Crl u (Z g .left) (Z g .right) n y ∧ Fine D K Q (Fy y) (d.coverField K u g) ∧ C.piece (X g) = (Gc K (d.coverField K u g)).map (d.f ∘ exchange) := by
  have hne : Nonempty HField := μ.nonempty_of_neZero
  have mp : AEMeasurable (fun g => prZ (Z g)) μ := meas_prZ.comp_aemeasurable hZ
  obtain ⟨G, hG1, hG2⟩ := exists_code_choice u n (μ.map fun g => prZ (Z g))
  have b1 := ae_of_ae_map mp hG2
  set M : Set (Curve × Curve) := {z | Crl u z.1 z.2 n (G z)} with hM
  have mM : MeasurableSet M := (meas_crl u n).preimage (measurable_id.prodMk hG1)
  rcases M.eq_empty_or_nonempty with hM0 | ⟨z₀, hz₀⟩
  · filter_upwards [b1] with g h1 C d hF
    have h2 : prZ (Z g) ∈ M := h1 hF.gp.code
    rw [hM0] at h2; exact h2.elim
  set c : Curve × Curve → Cx := fun z => if z ∈ M then G z else G z₀ with hc
  have mc : Measurable c := Measurable.ite mM hG1 measurable_const
  have hok : ∀ z, Okx u (c z) := fun z => by
    by_cases hz : z ∈ M
    · rw [hc]; simp only [ite_eq_left hz]; exact ⟨_, _, _, hz⟩
    · rw [hc]; simp only [ite_eq_right hz]; exact ⟨_, _, _, hz₀⟩
  obtain ⟨S, mS, hS, hS'⟩ := good_set (D := D) h42 hK hu (μ.map fun g => prZ (Z g)) mc hok hQ
  have b2 := ae_of_ae_map mp hS
  have b3 : ∀ᵐ g ∂μ, ∀ᵐ y ∂κ (Z g), Z y = Z g := by
    have h1 : ∀ᵐ x ∂μ.map Z, ∀ᵐ y ∂κ x, hZ.mk Z y = x := N64_6Fin.fib_pair hG (S := {q | hZ.mk Z q.2 = q.1})
      (measurableSet_eq_fun (hZ.measurable_mk.comp measurable_snd) measurable_fst) (hZ.ae_eq_mk.mono fun g hg => hg.symm)
    filter_upwards [ae_of_ae_map hZ (h1.and (N61_2Fin.ae_fib hG hZ.ae_eq_mk))] with g ⟨h2, h3⟩
    filter_upwards [h2, h3] with y h4 h5
    exact h5.trans h4
  have key : ∀ k : ℤ, ∀ᵐ g ∂μ, (∃ C d, Fib K u Z X κ n g C d ∧ prZ (Z g) ∈ M ∧ ∀ g', d.coverField K u g' = Efld K u k (c (prZ (Z g))) g') →
      g ∈ {g | (prZ (Z g), Efld K u k (c (prZ (Z g))) g) ∈ S ∧ Drw K (c (prZ (Z g))) (X g) (Efld K u k (c (prZ (Z g))) g)} := fun k => by
    refine N36_2Fin.of_cond hG (null_ev hu hZ hX mc hok k mS) ?_
    filter_upwards [b2, b3] with g h2 h3 ⟨C, d, hF, hm, he⟩
    have hy : Crl u (Z g .left) (Z g .right) n (c (prZ (Z g))) := by rw [hc]; simp only [ite_eq_left hm]; exact hm
    have h4 := h2.and (Gc_half hK)
    rw [← hF.good.law.2] at h4
    filter_upwards [h3, ae_of_ae_map hF.good.law.1 h4, hF.good.chord] with g' e1 ⟨e2, e3⟩ e4
    show (prZ (Z g'), _) ∈ S ∧ Drw K _ (X g') _
    rw [e1, ← he g']
    refine ⟨e2, ?_⟩
    unfold Drw
    rw [mapOn_eq e3, (hF.gp.code_ends hy).1, (hF.gp.code_ends hy).2]
    exact e4.trans (N60_4Fin.map_congr fun x hx => hF.gp.same1 hy (N17_2Raw.mapsTo_exchange (e3 hx)))
  filter_upwards [b1, ae_all_iff.2 key] with g h1 h2 C d hF
  have hm : prZ (Z g) ∈ M := h1 hF.gp.code
  have hy : Crl u (Z g .left) (Z g .right) n (c (prZ (Z g))) := by rw [hc]; simp only [ite_eq_left hm]; exact hm
  obtain ⟨k, hk⟩ := hF.gp.field hu hF.lft hy
  obtain ⟨h3, h4⟩ := h2 k ⟨C, d, hF, hm, hk K⟩
  rw [← hk K g] at h3 h4
  have h5 := hS' _ h3
  refine ⟨_, hy, h5, ?_⟩
  unfold Drw at h4
  rw [mapOn_eq h5.2.2.2, (hF.gp.code_ends hy).1, (hF.gp.code_ends hy).2] at h4
  exact h4.trans (N60_4Fin.map_congr fun x hx => (hF.gp.same1 hy (N17_2Raw.mapsTo_exchange (h5.2.2.2 hx))).symm)

end IGBlueprint.Lib.N69_1Fin
