import IGBlueprint.Lib.N63_4FinEst
import IGBlueprint.Lib.N63_3FinNmp
import IGBlueprint.Lib.N63_3FinStr
import IGBlueprint.Lib.N63_1FinLvo

/-!
# Node 63.3: the copies follow the curves of the field

`cop_ae`: a property of the layer of a copy holds almost surely, given the record. `cop_cvd`: each copy, in the chart of the plane field `-g`, follows
the curves of this field with the angle `s.opp.θ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos slitStep)
open IGBlueprint.Lib.N63_6Fin (lyr chd Facts)
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N63_1Fin (Cvd Ji null_cvd)

variable {K : ℝ} {u : ℂ} {s : Side}

/-- The arrivals of the field `g`. -/
abbrev Au (K : ℝ) (u : ℂ) (s : Side) (g : HField) : Arrival := outwardArrival K .bare u (s.θ + π) g

/-- The regular landings. -/
abbrev Lw (K : ℝ) (u : ℂ) (s : Side) : Measure HField := (Word.bare.field K).restrict {g | (Au K u s g).regularHit}

/-- **A property of a copy, given the record.** -/
theorem cop_ae (hK : narrow K) (hu : u ∈ H) (j : ℕ) {E : Set HField} (hE : NullMeasurableSet E (Lw K u s)) {Q : Arrival → HField → Prop}
    (h1 : ∀ g, let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam → (a.word j).legal → ∀ᵐ y ∂(a.word j).field (dual K), Q a y)
    (h2 : ∀ g g', let a := Au K u s g; let a' := Au K u s g'; SameRecord.sameSetting a' a → Slit a'.stem a'.z a'.x a'.port a'.seam →
      Q a (lyr a' j) → g' ∈ E) : ∀ᵐ g ∂Lw K u s, j ≤ (Au K u s g).turns → g ∈ E := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hz := N62_7Fin.seed_mem hu
  have hprob : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K _
  have hr := IGBlueprint.Lib.N63_4Fin.bare_returnRange hK
  set A := Au K u s with hA
  obtain ⟨⟨κ, hG, hc⟩, hrec⟩ := N62_5Fin.n62_5 K .bare u (s.θ + π) hK (N36_2Fin.bare_branching hK.1) hu (ang_mem s)
  have hrm : AEMeasurable (Arrival.record ∘ A) (Lw K u s) := hG.1
  have hc' := ae_of_ae_map hrm hc
  have hpr := ae_of_ae_map hrm hG.2.2.2.1
  have hcon : ∀ᵐ g ∂Lw K u s, ∀ᵐ g' ∂κ ((Arrival.record ∘ A) g), (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g := by
    have hE : MeasurableSet {p : (Curve × ℤ × ℝ) × HField | hrm.mk _ p.2 = p.1} :=
      measurableSet_eq_fun (hrm.measurable_mk.comp measurable_snd) measurable_fst
    have h1 := ae_of_ae_map hrm (N5_2Fin.ae_kernel_of_ae hG hE (hrm.ae_eq_mk.mono fun x hx => hx.symm))
    have h2 := ae_of_ae_map hrm (N43_1Fin.given_all hG hrm.ae_eq_mk)
    filter_upwards [h1, h2] with g a b
    filter_upwards [a, b] with g' a' b' using b'.trans a'
  have hsame : ∀ g g', (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g → SameRecord.sameSetting (A g') (A g) :=
    fun g g' h => ⟨rfl, rfl, rfl, h⟩
  refine N36_2Fin.of_cond hG hE (C := fun g => j ≤ (A g).turns) ?_
  filter_upwards [hc', hpr, hcon] with g h3 h4 h5 hj
  have : (ae (κ ((Arrival.record ∘ A) g))).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  have h6 : ∀ᵐ g' ∂κ ((Arrival.record ∘ A) g), Slit (A g').stem (A g').z (A g').x (A g').port (A g').seam := by
    filter_upwards [h3] with g' ⟨b1, b2, _⟩
    exact slitStep (A g') hz b1.1.1 b1 b2
  obtain ⟨g', ⟨⟨-, -, -, -, h7⟩, h8⟩, h9⟩ := ((h3.and h5).and h6).exists
  have e1 := hsame g g' h8
  obtain ⟨h10, h11⟩ := h7 hr
  have hj' : j ≤ (A g').turns := by rw [SameRecord.turns_eq e1]; exact hj
  have hleg := (h10.1 j hj').1
  have hpath := h11 j hj'
  rw [SameRecord.word_eq e1 j] at hleg hpath
  have hS : Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam := by
    have e4 : (A g').x = (A g).x := by unfold Arrival.x; rw [SameRecord.stem_eq e1]
    rwa [SameRecord.stem_eq e1, show (A g').port = (A g).port from funext (SameRecord.port_eq e1), SameRecord.seam_eq e1, e4] at h9
  have h12 := h1 g hS hleg
  rw [← N4_1.paired_snd' hk.1 hleg.1] at h12
  have h13 := ae_of_ae_map measurable_snd.aemeasurable h12
  rw [← show _ = paired (dual K) ((A g).word j) from hpath.2] at h13
  filter_upwards [ae_of_ae_map hpath.1 h13, h5, h6] with g'' b1 b2 b3
  exact h2 g g'' (hsame g g'' b2) b3 b1

/-- What is measurable at a regular landing. -/
theorem lw_meas (hK : narrow K) (hu : u ∈ H) (s : Side) : AEMeasurable (fun g => (Au K u s g).record) (Lw K u s) ∧
    AEMeasurable (fun g => (Au K u s g).unzipped) (Lw K u s) := by
  obtain ⟨⟨κ, hG, -⟩, hrec⟩ := N62_5Fin.n62_5 K .bare u (s.θ + π) hK (N36_2Fin.bare_branching hK.1) hu (ang_mem s)
  exact ⟨hG.1, measurable_snd.comp_aemeasurable (hrec (IGBlueprint.Lib.N63_4Fin.bare_returnRange hK)).1.1⟩

theorem meas_side (e : Side) : Measurable fun c : Curve => c.map e.toRight := by
  rw [N1_1.map_eq_cmap' (N1_1.iso_toRight e)]
  exact N1_1.measurable_cmap _

/-- The path of the copy, or a constant. -/
def yrun (a : Arrival) (j : ℕ) : Curve := if j ≤ a.turns then nrun a j else Curve.const pole

theorem yrun_aem (hK : narrow K) (hu : u ∈ H) (s : Side) (hS : ∀ᵐ g ∂Lw K u s, let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam) (j : ℕ) :
    AEMeasurable (fun g => yrun (Au K u s g) j) (Lw K u s) := by
  obtain ⟨hrec, hunz⟩ := lw_meas hK hu s
  have hb : (Word.bare.outerSteps K).valid := N47_2Fin.outerSteps_valid K _
  have h1 : AEMeasurable (fun g => chd (Au K u s g) j) (Lw K u s) :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable (N63_6Fin.meas_mem (h := centeredOut (dual K)) hb hrec hunz hS j)
  have hidx : AEMeasurable (fun g => (Au K u s g).index) (Lw K u s) := (measurable_fst.comp measurable_snd).comp_aemeasurable hrec
  refine aem_idx hidx fun m => ?_
  have hm : ∀ᵐ g ∂(Lw K u s).restrict ((fun g => (Au K u s g).index) ⁻¹' {m}), (Au K u s g).index = m :=
    (ae_restrict_iff'₀ (hidx.nullMeasurableSet_preimage (measurableSet_singleton m))).2 (ae_of_all _ fun g hg => hg)
  by_cases hj : j ≤ N62_7Fin.trn m
  · refine ((meas_side (N62_7Fin.side m)).comp_aemeasurable h1.restrict).congr (hm.mono fun g hg => ?_)
    obtain ⟨e1, e2⟩ := N62_5Fin.side_trn hg
    show _ = yrun _ _
    unfold yrun nrun
    rw [e2, ite_eq_left hj, e1]; rfl
  · refine (aemeasurable_const (b := Curve.const pole)).congr (hm.mono fun g hg => ?_)
    obtain ⟨e1, e2⟩ := N62_5Fin.side_trn hg
    show _ = yrun _ _
    unfold yrun
    rw [e2, ite_eq_right hj]

theorem reg_null (hK : narrow K) (hu : u ∈ H) (s : Side) : NullMeasurableSet {g | (Au K u s g).regularHit} (Word.bare.field K) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hk2 : dual K ≠ 2 := by
    have h1 : 2 < 16 / K := by rw [lt_div_iff₀ (by linarith [hK.1])]; linarith [hK.2]
    exact h1.ne'
  have hb : (Word.bare.outerSteps K).valid := N47_2Fin.outerSteps_valid K _
  have hz := N62_7Fin.seed_mem hu
  have hN := (N62_5Fin.lawStep (dual K) (s.θ + π - π) (Word.bare.outerSteps K) (-u⁻¹) hk hk2 hb hz
    (N62_5Fin.known_ae (θ := s.θ + π - π) N62_1Fin.statement N62_5Fin.seamStep hK hb hz)).1
  rw [← N56_9Fin.out_law K Word.bare] at hN
  exact hN.preimage ⟨N56_9Fin.meas_out _, Measure.AbsolutelyContinuous.rfl⟩

/-- **The field of a copy, read from the plane field.** -/
theorem lyr_rdg {g : HField} (j : ℕ) (S : let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam) :
    let a := Au K u s g; Rdg (chi (dual K)) s.opp.θ (Ji ∘ localCoord (nmap a j)) (nlyr a j) (-g) := by
  have h := ((nlyr_rdg (a := Au K u s g) S j).comp (out_rdg (dual K) g)).turn (s.select 0 1)
  have e : (Au K u s g).θ + -π + ((s.select 0 1 : ℤ) : ℝ) * (2 * π) = s.opp.θ := by
    show s.θ + π - π + -π + _ = _
    cases s <;> simp only [Side.select, Side.θ, Side.sign, Side.opp] <;> push_cast <;> ring
  rw [e] at h; exact h

theorem exc_pt {z : ℂ} (hz : z ∈ H) : exchange (pt z) = pt (Ji z) := N6_3.exchange_pt fun h => by
  rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)

section Cop

variable {ι : Type} [Countable ι] {q : ℕ → ℂ} {ws : ι → Window × Window}

theorem yrun_sub {S : Set N62_8Fin.Sample} {a : Arrival} {k : ℝ} {j : ℕ} (h : ∀ j ≤ a.turns, ∃ X, Str k S (nwrd a j) (nlyr a j) (nrun a j) X) :
    (yrun a j).trace ⊆ closure half := by
  unfold yrun
  split_ifs with hj
  · obtain ⟨X, hX⟩ := h j hj
    rw [← hX.path]; exact hX.good.upper
  · rw [N40_4Fin.const_trace]; exact singleton_subset_iff.2 N1_1.pole_mem_closure_half

theorem meas_cut (p r : ℝ) : Measurable fun c : Curve => c.part p r :=
  CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const (a := (p, r))))

/-- The coverage by a random chart is a null measurable event. -/
theorem null_gen {Ω ι' : Type} [MeasurableSpace Ω] [Countable ι'] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → Curve} {Φ : Ω → SphereMap} {R : Ω → ι' → Curve}
    (hY : AEMeasurable Y P) (hYt : ∀ᵐ g ∂P, (Y g).trace ⊆ closure half) (hC : ∀ᵐ g ∂P, ContinuousOn (Φ g) (closure half))
    (hP : ∀ p ∈ closure half, AEMeasurable (fun g => Φ g p) P) (hR : ∀ i, AEMeasurable (fun g => R g i) P) :
    NullMeasurableSet {g | Cvd (Y g) (Φ g) (R g)} P := by
  refine null_cvd hY (fun p r h1 h2 h3 => ?_) hR
  have h4 : AEMeasurable (fun g => (Y g).part (p : ℝ) (r : ℝ)) P := (meas_cut p r).comp_aemeasurable hY
  exact N42_1Fin.aemeasurable_mapCurve hC hP h4 (hYt.mono fun g hg => (N30_1Subparts.trace_part_subset h1.le h2.le h3.le).trans hg)

/-- The coverage is a null measurable event. -/
theorem cop_null (hK : narrow K) (hu : u ∈ H) (hws : Basis (points hWin) ws) (j : ℕ)
    (hSl : ∀ᵐ g ∂Lw K u s, let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam) (hYt : ∀ᵐ g ∂Lw K u s, (yrun (Au K u s g) j).trace ⊆ closure half) :
    NullMeasurableSet {g | Cvd (yrun (Au K u s g) j) (exchange ∘ nmap (Au K u s g) j) (cds (dual K) s.opp.θ q ws (-g))} (Lw K u s) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hprob : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K _
  obtain ⟨hrec, -⟩ := lw_meas hK hu s
  have hY := yrun_aem hK hu s hSl j
  have hC : ∀ᵐ g ∂Lw K u s, ContinuousOn (exchange ∘ nmap (Au K u s g) j) (closure half) :=
    hSl.mono fun g hS => N17_2Rev.continuous_exchange.comp_continuousOn (nmap_cont hS j)
  have hP : ∀ p ∈ closure half, AEMeasurable (fun g => (exchange ∘ nmap (Au K u s g) j) p) (Lw K u s) := fun p hp =>
    N17_2Rev.continuous_exchange.measurable.comp_aemeasurable (nmap_meas (h := centeredOut (dual K)) hrec hSl j hp)
  exact null_gen hY hYt hC hP fun i => ((N47_2Fin.Pie.measurable_cds hk (N47_2Fin.Pie.planeVersion hk) hws i).comp N7_1F.measurable_neg_fld).aemeasurable

/-- **The copies follow the curves of the field `-g`.** -/
theorem cop_cvd (hK : narrow K) (hu : u ∈ H) (s : Side) (hq : denseList hWin q)
    (hws : Basis (points hWin) ws) : ∀ᵐ g ∂Word.bare.field K, let a := Au K u s g; a.regularHit → ∀ j ≤ a.turns,
      Cvd (nrun a j) (exchange ∘ nmap a j) (cds (dual K) s.opp.θ q ws (-g)) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨S, hS, -, -⟩ := N62_8Fin.rigidStep hk
  have h0 : ∀ᵐ g ∂Lw K u s, let a := Au K u s g; Facts a ∧ ∀ j ≤ a.turns, ∃ X, Str (dual K) S (nwrd a j) (nlyr a j) (nrun a j) X :=
    (ae_restrict_iff'₀ (reg_null hK hu s)).2 (str_ae hK hu hS s)
  have hSl : ∀ᵐ g ∂Lw K u s, let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam := h0.mono fun g h => h.1.slit
  have key : ∀ j, ∀ᵐ g ∂Lw K u s, j ≤ (Au K u s g).turns → g ∈ {g | Cvd (yrun (Au K u s g) j) (exchange ∘ nmap (Au K u s g) j) (cds (dual K) s.opp.θ q ws (-g))} := by
    intro j
    refine cop_ae hK hu j (Q := fun a y => ∀ h : Fld hWin, Rdg (chi (dual K)) s.opp.θ (Ji ∘ localCoord (nmap a j)) (N63_6Fin.flp a.chosen y) h →
      Cvd ((jointGraph ((dual K, a.word j), y)).map a.chosen.toRight) (exchange ∘ nmap a j) (cds (dual K) s.opp.θ q ws h))
      (cop_null hK hu hws j hSl (h0.mono fun g h => yrun_sub h.2)) ?_ ?_
    · intro g a hS hl
      have R := lyr_rdg (K := K) (u := u) (s := s) (g := g) j hS
      obtain ⟨A₀, hA₀, -⟩ := R.ex
      refine chord_fix hk hl a.chosen R.hol R.inj R.maps hA₀ (N17_2Rev.continuous_exchange.comp_continuousOn (nmap_cont hS j)) (fun z hz => ?_) hq hws _
      obtain ⟨e1, e2⟩ := nmap_pt hS j hz
      show exchange (nmap a j (pt z)) = pt (Ji (localCoord (nmap a j) z))
      rw [e1, exc_pt e2]
    · intro g g' a a' hsm hS hQ
      show Cvd (yrun a' j) (exchange ∘ nmap a' j) _
      by_cases hj : j ≤ a'.turns
      · have R := lyr_rdg (K := K) (u := u) (s := s) (g := g') j hS
        have e1 : nmap a j = nmap a' j := (nmap_same hsm j).symm
        have e2 : a.chosen = a'.chosen := (SameRecord.chosen_eq hsm).symm
        have e3 : a.word j = a'.word j := (SameRecord.word_eq hsm j).symm
        have h1 := hQ (-g') (by rw [e1, e2]; exact R)
        rw [e1, e2, e3] at h1
        unfold yrun; rw [ite_eq_left hj]; exact h1
      · unfold yrun; rw [ite_eq_right hj]; exact N63_1Fin.cvd_const
  filter_upwards [ae_imp_of_ae_restrict (ae_all_iff.2 key)] with g hg a hr j hj
  have h1 : Cvd (yrun a j) _ _ := hg hr j hj
  unfold yrun at h1; rwa [ite_eq_left hj] at h1

end Cop

end IGBlueprint.Lib.N63_3Fin
