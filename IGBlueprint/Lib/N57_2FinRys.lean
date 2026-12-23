import IGBlueprint.Lib.N57_2FinStn
import IGBlueprint.Lib.N57_2FinFbr
import IGBlueprint.Lib.N64_3FinRoot
import IGBlueprint.Lib.N64_4FinFot
import IGBlueprint.Lib.N63_7FinOut

/-!
# Node 57.2: the first part of a bank is the ordinary ray (`RayStep`)

`loc_ae`: the image of the ray of the later outward field is a start of the ray of the outward field (`loc_ray` with the past held fixed). With the last
clause of 50.2 and `stem_of` this gives `rayStep`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin (RR JR FineR fineRStep cr tl ix lvl ul gq markovR timeStep)
open IGBlueprint.Lib.N49_1Fin (Cu qs Cts)
open IGBlueprint.Lib.N36_2Fin (J)
open IGBlueprint.Lib.N63_7Fin (Fo ta Fo_cov Fo_cont cover_surj)
open IGBlueprint.Lib.N64_3Fin (stem_closed stem_open parent_ae flow_of)
open IGBlueprint.Lib.N59_2Fin (wc)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The ordinary ray of the outward field. -/
def Sm (K : ℝ) (w : Word) (u : ℂ) (e : Side) (g : HField) : Curve := halfPath (dual K) (e.θ + π - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)

theorem Sm_eq (K : ℝ) (w : Word) (u : ℂ) (e : Side) (g : HField) : (outwardArrival K w u (e.θ + π) g).stem = Sm K w u e g := rfl

theorem Sm_meas {K : ℝ} (hK : narrow K) (w : Word) {u : ℂ} (hu : u ∈ H) (e : Side) : AEMeasurable (Sm K w u e) (w.field K) := by
  obtain ⟨h1, h2⟩ := N47_2Fin.Pie.out_law K w
  have h3 := N56_9Fin.aem_path (θ := e.θ + π - π) (flow_of hK).1 (N47_2Fin.outerSteps_valid K w) (neg_inv_mem hu)
  rw [← h2] at h3
  exact h3.comp_aemeasurable h1

/-- A measurable function of a later variable. -/
theorem comp_const {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {ν : Measure Y} (h : Given P F G fun _ => ν) {f : Y → Z} (hf : AEMeasurable f ν) : AEMeasurable (fun ω => f (G ω)) P :=
  (hf.measurable_mk.comp_aemeasurable h.2.1).congr ((const_ae h hf.ae_eq_mk).mono fun _ hω => hω.symm)

variable {K : ℝ} {s : Side} {v : ℂ} {n : ℕ} {g : HField}

theorem Pth.cu (h : Pth K s v g) (hv : v ∈ H) (hn : g ∈ Sn K s v n) : Cu (cr K s v g (tl K s v n g)) ∧ (cr K s v g (tl K s v n g)).v = ul s n :=
  ⟨h.fine.cu hv (Sn_v hn).1, (Sn_v hn).2⟩

/-- The lifted chart at a point is a random variable. -/
theorem Ph_meas {P : Measure HField} {R : HField → Radial} (hR : Measurable R) {T : HField → ℝ≥0} (hT : AEMeasurable T P)
    (hg : ∀ᵐ g ∂P, Cts (R g) ∧ N23_1Fin.AllGen (R g).W) {x : Sph} (hx : x ∈ closure half) : AEMeasurable (fun g => Ph (R g).W (T g) x) P := by
  refine N42_1Fin.aemeasurable_closure (D := half) (F := fun g => Ph (R g).W (T g)) (hg.mono fun g h => Ph_cont h.2) (fun p hp => ?_) hx
  have h1 : AEMeasurable (fun g => wp (Pr (wc p) (R g, T g))) P :=
    wp_cont.measurable.comp_aemeasurable ((meas_Pr _).comp_aemeasurable (hR.aemeasurable.prodMk hT))
  refine h1.congr (hg.mono fun g h => ?_)
  show wp (Pr (wc p) (R g, T g)) = Ph (R g).W (T g) p
  rw [← ph_read h.1 h.2 (half_wc hp)]
  unfold Ph; rw [ite_eq_right (half_ne hp)]

/-- **The ray of the later outward field in the chart is a start of the ray.** -/
theorem loc_ae (h35 : Open35_3) (h50 : Used50_2) (hK : narrow K) (s : Side) (hv : v ∈ H) (n : ℕ) (e : Side) :
    ∀ᵐ g ∂JR K s, g ∈ Sn K s v n → ((Sm K .bare (ul s n) e (gN K s v n g)).map (Fo (cr K s v g (tl K s v n g)))).Prefix (Sm K (s.rootWord K) v e g) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hprob : IsProbabilityMeasure (JR K s) := N15_8Fin.isProb_field K _
  have hprobJ : IsProbabilityMeasure (J K) := N15_8Fin.isProb_field K .bare
  have hvm : ul s n ∈ H := N49_2Fin.ul_mem s n
  obtain ⟨hk, -⟩ := flow_of hK
  obtain ⟨ht1, -⟩ := timeStep (fineRStep h35) K s hK v hv
  let ρ : ℝ≥0 × (ℝ≥0 → ℝ × ℝ) → ℝ≥0 × (ℕ → ℝ × ℝ) := fun p => (p.1, fun k => p.2 (qs k))
  have hρ : Measurable ρ := measurable_fst.prodMk (Measurable.of_eval fun k => (measurable_pi_apply (qs k)).comp measurable_snd)
  obtain ⟨hG, hS⟩ : Given ((JR K s).restrict (Sn K s v n)) (Fp K s v n) (gN K s v n) (fun _ => J K) ∧ NullMeasurableSet (Sn K s v n) (JR K s) :=
    given_sub (N49_2Fin.mapMeasR h35 K s hK v hv _ (ht1 n).1).1 (markovR h35 K s hK v hv _ (ht1 n)).1 hρ (meas_En s n) fun g =>
      ⟨fun h => ⟨(Sn_v h).1, (mem_En n g).2 h⟩, fun h => (mem_En n g).1 h.2⟩
  have hE : ∀ᵐ g ∂(JR K s).restrict (Sn K s v n), (Pth K s v g ∧ g ∈ Sn K s v n) ∧
      N64_3Fin.Good (dual K) (e.θ + π - π) ((s.rootWord K).outerSteps K) (-v⁻¹) (centeredOut (dual K) g) := by
    refine (ae_restrict_iff'₀ hS).2 ?_
    filter_upwards [pth_ae h35 h50 hK s hv, parent_ae (s.rootWord K) (e.θ + π) hK hv] with g h1 h2 h3 using ⟨⟨h1, h3⟩, h2⟩
  refine (ae_restrict_iff'₀ hS).1 (fibre_ae hG ?_ hE ?_)
  · have m1 : AEMeasurable (fun g => Sm K .bare (ul s n) e (gN K s v n g)) ((JR K s).restrict (Sn K s v n)) := comp_const hG (Sm_meas hK .bare hvm e)
    have m2 : AEMeasurable (Sm K (s.rootWord K) v e) ((JR K s).restrict (Sn K s v n)) := (Sm_meas hK (s.rootWord K) hv e).restrict
    have m3 : ∀ p ∈ closure half, AEMeasurable (fun g => Fo (cr K s v g (tl K s v n g)) p) ((JR K s).restrict (Sn K s v n)) := fun p hp => by
      obtain ⟨x, hx, rfl⟩ := cover_surj hvm hp
      have h1 := Ph_meas (N49_2Fin.measurable_RR hK0 s hv) (ht1 n).1.restrict (hE.mono fun g h => ⟨⟨h.1.1.fine.cW, h.1.1.fine.cV⟩, h.1.1.gen⟩) hx
      refine ((N64_4Fin.meas_cover hv).comp_aemeasurable h1).congr (hE.mono fun g h => ?_)
      obtain ⟨hC, ev⟩ := h.1.1.cu hv h.1.2
      have h2 := Fo_cov hC h.1.1.gen h.1.1.fine.start hx
      rw [ev] at h2; exact h2.symm
    have m4 : ∀ᵐ g ∂(JR K s).restrict (Sn K s v n), (Sm K .bare (ul s n) e (gN K s v n g)).trace ⊆ closure half :=
      const_ae hG ((parent_ae .bare (e.θ + π) hK hvm).mono fun U hU => stem_closed (neg_inv_mem hvm) hU)
    have m5 := N42_1Fin.aemeasurable_mapCurve (hE.mono fun g h => Fo_cont (h.1.1.cu hv h.1.2).1) m3 m1 m4
    exact (m5.prodMk m2).nullMeasurableSet_preimage N64_3Fin.measurableSet_prefix
  · rintro g₀ ⟨⟨h0, hn0⟩, -⟩
    obtain ⟨hC, ev⟩ := h0.cu hv hn0
    obtain ⟨c1, c2, c3, c4⟩ := out_chart hC
    rw [ev] at c4
    have h1 := loc_ray (θ := e.θ + π - π) (b := Word.bare.outerSteps K) (b₀ := (s.rootWord K).outerSteps K) hk (N47_2Fin.outerSteps_valid K _)
      (N47_2Fin.outerSteps_valid K _) (neg_inv_mem hvm) (neg_inv_mem hv) (Fo_cont hC) c1 c2 c3 c4
    obtain ⟨o1, o2⟩ := N47_2Fin.Pie.out_law K Word.bare
    rw [← o2] at h1
    filter_upwards [ae_of_ae_map o1 h1] with U hU g ⟨⟨h, hn⟩, hgd⟩ hF hgU
    obtain ⟨hC', ev'⟩ := h.cu hv hn
    obtain ⟨s1, s2⟩ := same_chart h h0 hF
    have h3 := out_field hK0 hC' g
    rw [s1, s2] at h3
    rw [show (cr K s v g (tl K s v n g)).field K g = U from hgU] at h3
    show ((Sm K .bare (ul s n) e (gN K s v n g)).map (Fo (cr K s v g (tl K s v n g)))).Prefix _
    rw [s1, hgU]
    exact hU _ h3 hgd

/-- **The step `RayStep`.** -/
theorem rayStep : RayStep := fun h35 h50 K s hK v hv => by
  have hprob : IsProbabilityMeasure (JR K s) := N15_8Fin.isProb_field K _
  have hprobJ : IsProbabilityMeasure (J K) := N15_8Fin.isProb_field K .bare
  obtain ⟨ht1, -⟩ := timeStep (fineRStep h35) K s hK v hv
  let ρ : ℝ≥0 × (ℝ≥0 → ℝ × ℝ) → ℝ≥0 × (ℕ → ℝ × ℝ) := fun p => (p.1, fun k => p.2 (qs k))
  have hρ : Measurable ρ := measurable_fst.prodMk (Measurable.of_eval fun k => (measurable_pi_apply (qs k)).comp measurable_snd)
  have hG : ∀ n, Given ((JR K s).restrict (Sn K s v n)) (Fp K s v n) (gN K s v n) (fun _ => J K) ∧ NullMeasurableSet (Sn K s v n) (JR K s) := fun n =>
    given_sub (N49_2Fin.mapMeasR h35 K s hK v hv _ (ht1 n).1).1 (markovR h35 K s hK v hv _ (ht1 n)).1 hρ (meas_En s n) fun g =>
      ⟨fun h => ⟨(Sn_v h).1, (mem_En n g).2 h⟩, fun h => (mem_En n g).1 h.2⟩
  have hb : ∀ᵐ g ∂JR K s, ∀ n, g ∈ Sn K s v n → ∀ e : Side, ((Zb K s n (gN K s v n g) e).map (coverOut (ul s n))).through (frontier half) =
      Sm K .bare (ul s n) e (gN K s v n g) := ae_all_iff.2 fun n => by
    refine (ae_restrict_iff'₀ (hG n).2).1 (const_ae (hG n).1 (p := fun U => ∀ e : Side, ((Zb K s n U e).map (coverOut (ul s n))).through (frontier half) =
      Sm K .bare (ul s n) e U) ?_)
    exact (h50 K (ul s n) hK (N49_2Fin.ul_mem s n)).2.2.mono fun U hU => hU.2.2
  have hl : ∀ᵐ g ∂JR K s, ∀ (n : ℕ) (e : Side), g ∈ Sn K s v n →
      ((Sm K .bare (ul s n) e (gN K s v n g)).map (Fo (cr K s v g (tl K s v n g)))).Prefix (Sm K (s.rootWord K) v e g) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun e => loc_ae h35 h50 hK s hv n e
  have hp : ∀ᵐ g ∂JR K s, ∀ e : Side, N64_3Fin.Good (dual K) (e.θ + π - π) ((s.rootWord K).outerSteps K) (-v⁻¹) (centeredOut (dual K) g) :=
    ae_all_iff.2 fun e => parent_ae (s.rootWord K) (e.θ + π) hK hv
  filter_upwards [pth_ae h35 h50 hK s hv, hb, hl, hp] with g h h1 h2 h3 e
  have hv' := neg_inv_mem hv
  refine stem_of h hv e (R := Sm K (s.rootWord K) v e g) (stem_open hv' (h3 e)) ?_ fun n hn => by rw [h1 n hn e]; exact h2 n e hn
  obtain ⟨⟨hf, -⟩, q, hq, hl⟩ := h3 e
  have h4 : (Sm K (s.rootWord K) v e g).start = pt (-v⁻¹) := (N43_2Fin.closeStep (-v⁻¹) _ q hv' hf hq hl).1.2.2.1
  rw [h4]; exact ⟨_, hv', rfl⟩

end IGBlueprint.Lib.N57_2Fin
