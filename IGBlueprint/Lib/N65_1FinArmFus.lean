import IGBlueprint.Lib.N65_1FinArmRoo
import IGBlueprint.Lib.N65_1FinStp

/-!
# Node 65.1, `ArmStep`: the event of a window at the fusion

`entry_aem`: the entries are measurable. `fus_event`: at almost every fusion the event of every rational window holds, for every entry `ξ`, because the entries
are read from the past and the field of the banks is independent of it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N64_4Fin (arr slit_ae)
open IGBlueprint.Lib.N49_2Fin (JR)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nwrd)
open IGBlueprint.Lib.N65_3Fin (yr yr_half yr_meas to_signed read_meas nmap_aem piece_aem)
open IGBlueprint.Lib.N64_3Fin (fibreStep Same centered_root)

section
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {T : Set (Ω × ℝ)}

theorem fib_null (hT : MeasurableSet T) (σ : Side) (c : ℝ) : NullMeasurableSet {ω | ∃ y, (ω, y) ∈ T ∧ σ.sign * (y - c) ≤ 0} P :=
  pre_null (P := P) (F := fun ω => ω) aemeasurable_id (R := {z : Ω × ℝ | z ∈ T ∧ σ.sign * (z.2 - c) ≤ 0})
    (hT.inter (measurableSet_le (measurable_const.mul (measurable_snd.sub_const c)) measurable_const))

theorem non_null (hT : MeasurableSet T) : NullMeasurableSet {ω | ∃ y, (ω, y) ∈ T} P := pre_null (P := P) (F := fun ω => ω) aemeasurable_id hT

/-- The first point of a random compact set. -/
theorem inf_aem (hT : MeasurableSet T) (hc : ∀ ω, IsCompact {y | (ω, y) ∈ T}) : AEMeasurable (fun ω => sInf {y | (ω, y) ∈ T}) P := by
  refine NullMeasurable.aemeasurable (measurable_of_Iic (δ := NullMeasurableSpace Ω P) (f := fun ω => sInf {y | (ω, y) ∈ T}) fun c => ?_)
  have e : (fun ω => sInf {y | (ω, y) ∈ T}) ⁻¹' Iic c = ({ω | ∃ y, (ω, y) ∈ T}ᶜ ∩ {_ω | 0 ≤ c}) ∪ {ω | ∃ y, (ω, y) ∈ T ∧ Side.right.sign * (y - c) ≤ 0} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, Side.sign, one_mul, sub_nonpos]
    constructor
    · intro h
      by_cases hn : ∃ y, (ω, y) ∈ T
      · exact .inr ⟨_, (hc ω).sInf_mem hn, h⟩
      · have h1 : {y | (ω, y) ∈ T} = ∅ := eq_empty_of_forall_notMem fun y hy => hn ⟨y, hy⟩
        rw [h1, Real.sInf_empty] at h; exact .inl ⟨hn, h⟩
    · rintro (⟨hn, h⟩ | ⟨y, hy, h⟩)
      · have h1 : {y | (ω, y) ∈ T} = ∅ := eq_empty_of_forall_notMem fun y hy => hn ⟨y, hy⟩
        rw [h1, Real.sInf_empty]; exact h
      · exact (csInf_le (hc ω).bddBelow hy).trans h
  have hN : NullMeasurableSet ((fun ω => sInf {y | (ω, y) ∈ T}) ⁻¹' Iic c) P := by
    rw [e]
    exact ((non_null hT).compl.inter (MeasurableSet.const _).nullMeasurableSet).union (fib_null hT .right c)
  exact hN

/-- The last point of a random compact set. -/
theorem sup_aem (hT : MeasurableSet T) (hc : ∀ ω, IsCompact {y | (ω, y) ∈ T}) : AEMeasurable (fun ω => sSup {y | (ω, y) ∈ T}) P := by
  refine NullMeasurable.aemeasurable (measurable_of_Ici (δ := NullMeasurableSpace Ω P) (f := fun ω => sSup {y | (ω, y) ∈ T}) fun c => ?_)
  have e : (fun ω => sSup {y | (ω, y) ∈ T}) ⁻¹' Ici c = ({ω | ∃ y, (ω, y) ∈ T}ᶜ ∩ {_ω | c ≤ 0}) ∪ {ω | ∃ y, (ω, y) ∈ T ∧ Side.left.sign * (y - c) ≤ 0} := by
    ext ω
    simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, Side.sign, neg_mul, one_mul, neg_nonpos, sub_nonneg]
    constructor
    · intro h
      by_cases hn : ∃ y, (ω, y) ∈ T
      · exact .inr ⟨_, (hc ω).sSup_mem hn, h⟩
      · have h1 : {y | (ω, y) ∈ T} = ∅ := eq_empty_of_forall_notMem fun y hy => hn ⟨y, hy⟩
        rw [h1, Real.sSup_empty] at h; exact .inl ⟨hn, h⟩
    · rintro (⟨hn, h⟩ | ⟨y, hy, h⟩)
      · have h1 : {y | (ω, y) ∈ T} = ∅ := eq_empty_of_forall_notMem fun y hy => hn ⟨y, hy⟩
        rw [h1, Real.sSup_empty]; exact h
      · exact h.trans (le_csSup (hc ω).bddAbove hy)
  have hN : NullMeasurableSet ((fun ω => sSup {y | (ω, y) ∈ T}) ⁻¹' Ici c) P := by
    rw [e]
    exact ((non_null hT).compl.inter (MeasurableSet.const _).nullMeasurableSet).union (fib_null hT .left c)
  exact hN

end

variable {K : ℝ} {w : Word} {u : ℂ}

theorem disk_closed (m : ℚ × ℚ × ℚ) : IsClosed (disk m) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem chart_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    (∀ᵐ g ∂w.field K, ContinuousOn (outChart (fusedAt K w g u)) (closure half)) ∧
      ∀ p ∈ closure half, AEMeasurable (fun g => outChart (fusedAt K w g u) p) (w.field K) := by
  refine ⟨(N51_1Fin.Krn.tgt_ae h35 hK hw hu).mono fun g hg => (N64_3Fin.chartStep _ hg.ck).2.2.2.1, fun p hp => ?_⟩
  have h1 : AEMeasurable (fun g => (Fusion.code (fusedAt K w g u)).2.2.2.2 p) (w.field K) :=
    (measurable_pi_apply p).comp_aemeasurable (measurable_snd.snd.snd.snd.comp_aemeasurable (N51_1Fin.code_meas h35 N51_1Fin.codeStep hK hw hu))
  refine (N17_2Rev.continuous_exchange.measurable.comp_aemeasurable h1).congr (Eventually.of_forall fun g => ?_)
  exact congrArg exchange (ite_eq_left hp)

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A measurable version of the outer chart on the real line. -/
theorem exists_line (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∃ G : HField → ℝ → Sph, (∀ g, Continuous (G g)) ∧
    Measurable (fun z : HField × ℝ => G z.1 z.2) ∧ ∀ᵐ g ∂w.field K, ∀ y : ℝ, G g y = outChart (fusedAt K w g u) (realPt y) := by
  obtain ⟨h1, h2⟩ := chart_ae h35 hK hw hu
  obtain ⟨G, g1, g2, g3⟩ := N42_1Fin.exists_version ⟨pole, N1_1.pole_mem_closure_half⟩ h1 h2
  have hr : ∀ y : ℝ, realPt y ∈ closure half := fun y => N4_5.pt_mem_closure_half (by simp)
  have hrc : Continuous fun y : ℝ => (⟨realPt y, hr y⟩ : closure half) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).subtype_mk _
  refine ⟨fun g y => G g ⟨realPt y, hr y⟩, fun g => (g1 g).comp hrc, ?_, g3.mono fun g hg y => hg _⟩
  have h3 : Measurable (Function.uncurry fun (p : closure half) (g : HField) => G g p) := measurable_uncurry_of_continuous_of_measurable g1 g2
  exact h3.comp ((hrc.measurable.comp measurable_snd).prodMk measurable_fst)

end

/-- **The entries are measurable.** -/
theorem entry_aem (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (m : ℚ × ℚ × ℚ) (α β : ℚ) :
    AEMeasurable (fun g => entry (fusedAt K w g u) m α β) (w.field K) := by
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨G, g1, g2, g3⟩ := exists_line h35 hK hw hu
  set T : Set (HField × ℝ) := {z | z.2 ∈ Icc (α:ℝ) β ∧ G z.1 z.2 ∈ disk m}
  have hT : MeasurableSet T := (measurable_snd measurableSet_Icc).inter (g2 (disk_closed m).measurableSet)
  have hc : ∀ g, IsCompact {y | (g, y) ∈ T} := fun g => isCompact_Icc.inter_right ((disk_closed m).preimage (g1 g))
  have hS := N51_1Fin.side_meas h35 N51_1Fin.codeStep hK hw hu
  have h6 : Measurable fun p : Side × (Side → ℝ) => p.2 p.1 := measurable_from_prod_countable_right fun t => measurable_pi_apply t
  have h7 : ∀ σ : Side, AEMeasurable (fun g => σ.select (sInf {y | (g, y) ∈ T}) (sSup {y | (g, y) ∈ T})) (w.field K) := fun σ => by
    cases σ
    · exact inf_aem hT hc
    · exact sup_aem hT hc
  refine (h6.comp_aemeasurable (hS.prodMk (aemeasurable_pi_iff.2 h7))).congr (g3.mono fun g hg => ?_)
  have e : {y | (g, y) ∈ T} = hits (fusedAt K w g u) m α β := by
    ext y; show _ ∧ _ ↔ _ ∧ _; rw [← hg y]
  show (Fusion.side (fusedAt K w g u)).select (sInf {y | (g, y) ∈ T}) (sSup {y | (g, y) ∈ T}) = _
  rw [e]; rfl

/-- The event of a window for the arrival `a` with the unsigned field `h`. -/
def Evt (K : ℝ) (U : Set (Word × (Curve × HField))) (s t : Side) (j : ℕ) (h₀ x₁ r q p₀ p p' ξ : ℝ) (g : HField) : Prop :=
  let a := arr K s t g
  Win (dual K) (nwrd a j) (nmap a j) (yr a j) ξ h₀ x₁ r q p₀ p p' →
    Hit (dual K) h₀ (eo K s h₀) q U (((yr a j).part p p').map (nmap a j)) a.h ξ

variable {U : Set (Word × (Curve × HField))}

theorem evt_ae (h63 : N63_7Fin.Goal) (hK : narrow K) (hU : MarkSet (dual K) U) {h₀ : ℝ} (hh : |h₀| < lam (dual K)) (s t : Side) (j : ℕ) (ξ x₁ q p₀ p p' : ℝ)
    (r : ℚ) (h0 : 0 ≤ p₀) (h01 : p₀ ≤ p) (hpp : p < p') (hp1 : p' < 1) : ∀ᵐ g ∂JR K s, Evt K U s t j h₀ x₁ r q p₀ p p' ξ g := by
  filter_upwards [cell_event h63 hK hU hh s t j ξ x₁ q p₀ p p' r h0 h01 hpp hp1] with g hg W
  by_cases hj : j ≤ (arr K s t g).turns
  · have e : yr (arr K s t g) j = nrun (arr K s t g) j := ite_eq_left hj
    rw [e] at W ⊢; exact hg hj W
  · exfalso
    have e : yr (arr K s t g) j = Curve.const pole := ite_eq_right hj
    have h1 := W.near
    rw [e, N15_1.trace_part _ h0 (h01.trans hpp.le) hp1.le] at h1
    obtain ⟨z, -, hz⟩ := h1 ⟨p₀, ⟨le_rfl, h01.trans hpp.le⟩, rfl⟩
    have h2 : (Curve.const pole).run p₀ = pole := by
      have : (Curve.const pole).run p₀ ∈ (Curve.const pole).trace := ⟨p₀, ⟨h0, (h01.trans hpp.le).trans hp1.le⟩, rfl⟩
      rwa [N40_4Fin.const_trace] at this
    rw [h2] at hz
    exact OnePoint.coe_ne_infty z hz

/-- **The events of all windows at the fusion**, for a fixed set of parameters. -/
theorem fus_evt (h35 : Open35_3) (h63 : N63_7Fin.Goal) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hU : MarkSet (dual K) U) {h₀ : ℝ}
    (hh : |h₀| < lam (dual K)) (t : Side) (j : ℕ) (x₁ q p₀ p p' : ℝ) (r : ℚ) (h0 : 0 ≤ p₀) (h01 : p₀ ≤ p) (hpp : p < p') (hp1 : p' < 1)
    (m : ℚ × ℚ × ℚ) (α β : ℚ) : ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      Evt K U (Fusion.side d) t j h₀ x₁ r q p₀ p p' (entry d m α β) (rootSigned K 0 (Fusion.unsigned d)) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  refine fibreStep h35 K w hK hw u hu (fun g => N51_1Fin.Tre.Ck u (Fusion.r (fusedAt K w g u)).W (Fusion.time (fusedAt K w g u))) _
    ((N51_1Fin.Krn.tgt_ae h35 hK hw hu).mono fun g hg => hg.ck) ?_ ?_
  · -- measurability
    have hm := fun {X : Type} [MeasurableSpace X] {F : Side → HField → X} => read_meas (F := F) h35 hK hw hu
    have pc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ s, AEMeasurable (fun g => ((yr (arr K s t g) j).part a b).map (nmap (arr K s t g) j)) (JR K s) := fun h1 h2 h3 s =>
      piece_aem (yr_meas h63 hK s t j) ((slit_ae h63 hK s t).mono fun g hg => N63_3Fin.nmap_cont hg j) (fun p hp => nmap_aem h63 hK s t j hp)
        ((yr_half h63 hK s t).mono fun g hg => hg j) h1 h2 h3
    have key : ∀ s : Side, NullMeasurableSet {g | let d := fusedAt K w g u
        let a := arr K (Fusion.side d) t (rootSigned K 0 (Fusion.unsigned d))
        Win (dual K) (nwrd a j) (nmap a j) (yr a j) (entry d m α β) h₀ x₁ r q p₀ p p' →
          Hit (dual K) h₀ (eo K s h₀) q U (((yr a j).part p p').map (nmap a j)) a.h (entry d m α β)} (w.field K) := fun s => by
      refine event_null hU.car.1 (hm (F := fun s g => nwrd (arr K s t g) j) fun s => nwrd_aem h63 hK s t j)
        (fun z hz => hm (F := fun s g => nmap (arr K s t g) j z) fun s => nmap_aem h63 hK s t j hz) (hm (F := fun s g => yr (arr K s t g) j) fun s => yr_meas h63 hK s t j)
        (hm (F := fun s g => ((yr (arr K s t g) j).part p₀ p).map (nmap (arr K s t g) j)) (pc h0 h01 (hpp.trans hp1).le))
        (hm (F := fun s g => ((yr (arr K s t g) j).part p p').map (nmap (arr K s t g) j)) (pc (h0.trans h01) hpp.le hp1.le))
        (hm (F := fun s g => (arr K s t g).h) fun s => (N56_9Fin.meas_out (dual K)).aemeasurable) (entry_aem h35 hK hw hu m α β)
    have hS := N51_1Fin.side_meas h35 N51_1Fin.codeStep hK hw hu
    have hSs : ∀ s : Side, NullMeasurableSet {g | Fusion.side (fusedAt K w g u) = s} (w.field K) := fun s =>
      hS.nullMeasurableSet_preimage (MeasurableSet.of_discrete (s := {s}))
    have := ((hSs .left).inter (key .left)).union ((hSs .right).inter (key .right))
    convert this using 1
    ext g
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, Evt]
    cases Fusion.side (fusedAt K w g u) <;> simp
  · -- the fibres
    intro g₀ hC₀
    filter_upwards [to_signed hK _ (evt_ae h63 hK hU hh (Fusion.side (fusedAt K w g₀ u)) t j (entry (fusedAt K w g₀ u) m α β) x₁ q p₀ p p' r h0 h01 hpp hp1)] with V hV g hC hs hV'
    obtain ⟨-, s2, s3, s4, s5, s6⟩ := hs
    have e2 : outChart (fusedAt K w g u) = outChart (fusedAt K w g₀ u) := by unfold outChart; rw [s5]
    have e3 : entry (fusedAt K w g u) m α β = entry (fusedAt K w g₀ u) m α β := by unfold entry hits; rw [e2, s4]
    intro d
    show Evt K U (Fusion.side d) t j h₀ x₁ r q p₀ p p' (entry d m α β) (rootSigned K 0 (Fusion.unsigned d))
    rw [e3, hV', ← s4]; exact hV

end IGBlueprint.Lib.N65_1Fin.ArmS
