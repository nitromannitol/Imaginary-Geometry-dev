import IGBlueprint.Lib.N78_DecAem
import IGBlueprint.Lib.N78_BdsMid
import IGBlueprint.Lib.N78_TrlFin

/-! Node 78.1, the true marks. `trueDec_measurable_of` and `decor_exists_of`: the statements `trueDec_measurable` and `decor_exists` of the other group
(`open-pieces/78.1/TrueMarks.lean`, commit 9f451b82) in their words, from the one open fact `N78_Bds.MidSeen`, which is a clause of `receiver_arc`. -/

set_option autoImplicit false
noncomputable section
attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.E3 IGBlueprint.E3.Datum

/-- The receiver set is periodic. -/
theorem recv_turn {e : Exp} {m : Curve × Curve} {j : Bool} {x : ℝ} (h : x ∈ receiverSet e m j) (k : ℤ) :
    x + fullTurn * k ∈ receiverSet e m j := by
  have he : ∀ y, edge e m (y - fullTurn * k) = edge e m y := fun y => by
    unfold edge
    rw [show y - fullTurn * (k : ℝ) = y + fullTurn * ((-k : ℤ) : ℝ) by push_cast; ring, cis_turn]
  have hs : ∀ ε y : ℝ, y ∈ Ioo (x + fullTurn * k - ε) (x + fullTurn * k + ε) → y - fullTurn * k ∈ Ioo (x - ε) (x + ε) := fun ε y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← he, add_sub_cancel_right]; exact h1
  · by_cases hc : e.side false
    · rw [ite_eq_left hc] at h2 ⊢
      obtain ⟨ε, hε, τ, h3, h4⟩ := h2
      refine ⟨ε, hε, fun y => τ (y - fullTurn * k), fun a ha b hb hab => h3 (hs ε a ha) (hs ε b hb) (by linarith), fun y hy => ?_⟩
      rw [← he y]; exact h4 _ (hs ε y hy)
    · rw [ite_eq_right hc] at h2 ⊢
      obtain ⟨ε, hε, τ, h3, h4⟩ := h2
      refine ⟨ε, hε, fun y => τ (y - fullTurn * k), fun a ha b hb hab => h3 (hs ε a ha) (hs ε b hb) (by linarith), fun y hy => ?_⟩
      rw [← he y]; exact h4 _ (hs ε y hy)

/-- The middle of the arc in the first turn, from `MidSeen`. -/
theorem seen_of (hM : N78_Bds.MidSeen) {e : Exp} {q : DirectedPair × (Ray × Ray)} (h : Base e q.1 q.2) : Seen e (linesOf e q) := by
  intro j
  obtain ⟨y, hy, hye⟩ := hM e q.1 q.2 h j
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  have hf : y + fullTurn * ((-⌊y / fullTurn⌋ : ℤ) : ℝ) = fullTurn * Int.fract (y / fullTurn) := by
    unfold Int.fract; push_cast; field_simp; ring
  refine ⟨y + fullTurn * ((-⌊y / fullTurn⌋ : ℤ) : ℝ), ?_, recv_turn hy _, ?_⟩
  · rw [hf]
    exact ⟨mul_nonneg hT.le (Int.fract_nonneg _), by nlinarith [Int.fract_lt_one (y / fullTurn)]⟩
  · refine hye.symm.trans ?_
    unfold edge
    rw [cis_turn]
    rfl

/-- `ae_map_of_ae` for a measure which is carried by a measurable retract of a standard Borel space. -/
theorem ae_map_retract {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {c : Ω → Z} {d : Z → Ω} (hc : Measurable c) (hd : Measurable d) (hdc : ∀ᵐ ω ∂μ, d (c ω) = ω)
    {f : Ω → Y} (hf : AEMeasurable f μ) {P : Y → Prop} (h : ∀ᵐ ω ∂μ, P (f ω)) : ∀ᵐ y ∂μ.map f, P y := by
  have h1 : (μ.map c).map d = μ := by
    rw [Measure.map_map hd hc]
    exact (Measure.map_congr (f := d ∘ c) (g := id) hdc).trans Measure.map_id
  have h2 : AEMeasurable (f ∘ d) (μ.map c) := by
    refine AEMeasurable.comp_measurable ?_ hd
    rwa [h1]
  have h3 : μ.map f = (μ.map c).map (f ∘ d) := by
    rw [← AEMeasurable.map_map_of_aemeasurable (by rwa [h1]) hd.aemeasurable, h1]
  rw [h3]
  refine ae_map_of_ae h2 ?_
  have h4 : ∀ᵐ ω ∂(μ.map c).map d, P (f ω) := by rwa [h1]
  exact ae_of_ae_map hd.aemeasurable h4

/-- The property holds for almost all pairs of lines. -/
theorem lines_ae {Q : Measure (DirectedPair × (Ray × Ray))} [IsFiniteMeasure Q] {e : Exp} (hl : AEMeasurable (linesOf e) Q)
    (hr : ∀ᵐ q ∂Q, rayDecode (rayCode q.2) = q.2) {A : Curve × Curve → Prop}
    (h : ∀ᵐ q ∂Q, A (linesOf e q)) : ∀ᵐ m ∂Q.map (linesOf e), A m := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have h1 : StandardBorelSpace (Curve × Curve) := StandardBorelSpace.prod
  have h2 : StandardBorelSpace ((Curve × Curve) × RayCodes) := StandardBorelSpace.prod
  refine ae_map_retract (Z := (Curve × Curve) × RayCodes) (c := fun q => (q.1, rayCode q.2)) (d := fun z => (z.1, rayDecode z.2))
    (measurable_fst.prodMk (measurable_rayCode.comp measurable_snd)) (measurable_fst.prodMk (measurable_rayDecode.comp measurable_snd)) ?_ hl h
  exact hr.mono fun q hq => Prod.ext rfl hq

/-- Almost all rays are given back by their codes. -/
theorem rays_back {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ) :
    ∀ᵐ q ∂P ⊗ₘ κ, rayDecode (rayCode q.2) = q.2 := by
  have : IsProbabilityMeasure P := s.resampling.1
  have : IsMarkovKernel κ := s.markov
  have hm : MeasurableSet {q : DirectedPair × (Ray × Ray) | (∀ i : ℕ, q.2.1 i ∈ N24_5.Good) ∧ ∀ i : ℕ, q.2.2 i ∈ N24_5.Good} := by
    have h1 : ∀ i : ℕ, MeasurableSet {q : DirectedPair × (Ray × Ray) | q.2.1 i ∈ N24_5.Good} := fun i =>
      ((measurable_pi_apply i).comp measurable_snd.fst) N24_5.measurableSet_good
    have h2 : ∀ i : ℕ, MeasurableSet {q : DirectedPair × (Ray × Ray) | q.2.2 i ∈ N24_5.Good} := fun i =>
      ((measurable_pi_apply i).comp measurable_snd.snd) N24_5.measurableSet_good
    rw [ofPred_and, ofPred_forall, ofPred_forall]
    exact (MeasurableSet.iInter h1).inter (MeasurableSet.iInter h2)
  have hg : ∀ᵐ q ∂P ⊗ₘ κ, (∀ i : ℕ, q.2.1 i ∈ N24_5.Good) ∧ ∀ i : ℕ, q.2.2 i ∈ N24_5.Good := by
    refine (Measure.ae_compProd_iff hm).2 ?_
    filter_upwards [s.law] with x hx
    rw [hx]
    have := prob_auxLaw p e x false
    have := prob_auxLaw p e x true
    exact (Measure.quasiMeasurePreserving_fst.ae (auxLaw_cont N78_TrlFin.halfRayConv s.good e x false)).and
      (Measure.quasiMeasurePreserving_snd.ae (auxLaw_cont N78_TrlFin.halfRayConv s.good e x true))
  filter_upwards [hg] with q hq
  exact Prod.ext (funext fun i => N28_3.decode_encodeRay (hq.1 i)) (funext fun i => N28_3.decode_encodeRay (hq.2 i))

theorem line_eq (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : lineG x (aux e x γ) j = line e x γ j := by
  unfold lineG arriveG line arrive
  exact Eq.refl _

/-- The pair of lines of two paths and two curves is measurable. -/
theorem both_meas : Measurable fun w : Pairs => (lineG w.1 w.2 false, lineG w.1 w.2 true) :=
  (N78_TrlFin.line_meas false).prodMk (N78_TrlFin.line_meas true)

/-- The two paths and the two auxiliaries. -/
def auxPair (e : Exp) (q : DirectedPair × (Ray × Ray)) : Pairs := (q.1, aux e q.1 q.2)

theorem auxPair_meas {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ) :
    AEMeasurable (auxPair e) (P ⊗ₘ κ) :=
  measurable_fst.aemeasurable.prodMk (aemeasurable_pi_iff.2 fun j => N78_TrlFin.auxMeas p P e κ s j)

theorem lines_meas {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ) :
    AEMeasurable (linesOf e) (P ⊗ₘ κ) := by
  refine (both_meas.comp_aemeasurable (auxPair_meas s)).congr (Eventually.of_forall fun q => ?_)
  exact Prod.ext (line_eq e q.1 q.2 false) (line_eq e q.1 q.2 true)

end IGBlueprint.Lib.N78_Dec

namespace IGBlueprint.E3
open IGBlueprint.Lib.N78_Dec

variable {p : PairParameters} {P : Measure DirectedPair}

/-- **The true marks are measurable** (`trueDec_measurable`), from `MidSeen`. -/
theorem trueDec_measurable_of (hM : Lib.N78_Bds.MidSeen) (hp : p.good) (hP : OrderedResampling p P) (e : Exp) (S : Source p P e) :
    let Q := S.μ.map (fun ω => (S.X ω, S.Γ ω))
    NullMeasurableSet (baseSet e) Q ∧ AEMeasurable (linesOf e) (Q.restrict (baseSet e)) ∧
      AEMeasurable (Datum.trueDec p e) ((Q.restrict (baseSet e)).map (linesOf e)) := by
  intro Q
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨κ, hκm, hκ⟩ := kernel_of_source Lib.N78_TrlFin.halfRayConv hp S
  have s : Setting p P e κ := ⟨hp, hP, hκm, hκ⟩
  have hQ : Q = P ⊗ₘ κ := source_law S hκ
  rw [hQ]
  have hB : NullMeasurableSet (baseSet e) (P ⊗ₘ κ) := Lib.N78_TrlFin.baseMeas p P e κ s
  have hl : AEMeasurable (linesOf e) ((P ⊗ₘ κ).restrict (baseSet e)) := (lines_meas s).mono_measure Measure.restrict_le_self
  have hb : ∀ᵐ q ∂(P ⊗ₘ κ).restrict (baseSet e), Base e q.1 q.2 := ae_restrict_mem₀ hB
  have hr := ae_restrict_of_ae (s := baseSet e) (rays_back s)
  exact ⟨hB, hl, trueDec_aem (lines_ae hl hr (hb.mono fun q h => fine_of_base h)) (lines_ae hl hr (hb.mono fun q h => seen_of hM h)) p⟩

variable (p P)

/-- **A measurable marking with the true marks** (`decor_exists`), from `MidSeen`. The proof is that of the other group. -/
theorem decor_exists_of (hM : Lib.N78_Bds.MidSeen) (hp : p.good) (hP : OrderedResampling p P) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ TrueData p P δ := by
  have main : ∀ e : Exp, ∃ d : Curve × Curve → Dec, Measurable d ∧
      ∀ S : Source p P e, ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
        d (linesOf e (S.X ω, S.Γ ω)) = Datum.trueDec p e (linesOf e (S.X ω, S.Γ ω)) := by
    intro e
    by_cases hne : Nonempty (Source p P e)
    · obtain ⟨T⟩ := hne
      have : IsFiniteMeasure P := by
        rw [← T.law]
        infer_instance
      obtain ⟨-, -, hd⟩ := trueDec_measurable_of hM hp hP e T
      set d : Curve × Curve → Dec := hd.mk _ with hddef
      have h0 := hd.ae_eq_mk
      rw [← hddef] at h0
      have hdm : Measurable d := hd.measurable_mk
      refine ⟨d, hdm, fun S => ?_⟩
      obtain ⟨hB, hl, -⟩ := trueDec_measurable_of hM hp hP e S
      clear_value d
      rw [source_joint_eq T S] at h0
      have h1 := ae_of_ae_map hl h0
      rw [ae_restrict_iff'₀ hB] at h1
      have h2 := ae_of_ae_map (S.hX.prodMk S.hΓ) h1
      filter_upwards [h2] with ω hω hb
      exact (hω hb).symm
    · exact ⟨fun _ => default, measurable_const, fun S => (hne ⟨S⟩).elim⟩
  choose d hd hae using main
  refine ⟨⟨d, fun _ => Classical.choice ⟨(0 : PlaneField)⟩⟩, hd, measurable_const, fun J hJ e S => ?_⟩
  subst hJ
  exact hae e S

end IGBlueprint.E3
