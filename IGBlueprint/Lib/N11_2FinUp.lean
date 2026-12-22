import IGBlueprint.Lib.N11_2FinUpB
import IGBlueprint.Lib.N11_2FinDefs
import IGBlueprint.Lib.N5_4FinComp
import IGBlueprint.Lib.N8_1FinHit
import IGBlueprint.Lib.N15_3Visit
import IGBlueprint.Lib.N15_2

/-!
# Node 11.2: a chord with two marks misses a compact set off the imaginary axis

**`up`**: with positive probability the driver stays near zero for a long time (`steer_pos`). Then the flow puts the compact set and the
two marks into two small balls at `±D`, and by `miss_ends` the restarted chord misses these balls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_2FinUp

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N5_4Fin
open QuantumZipper (fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

local notation "HH" => QuantumZipper.H

/-- **The restarted tip at the visit of an alive point** is the value of the flow at this point. -/
theorem tip_of_hit {W : ℝ → ℝ} {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) {x : ℂ} (hv : Alive W x t) (hhit : η (t + u) = x) :
    InteractingSLE.loewnerTip (shiftDrive W t) u = fwdMap W t x := by
  obtain ⟨hz, hF, -⟩ := hη.extendFrom_shift_tip hW hW0 ht hu
  set z := InteractingSLE.loewnerTip (shiftDrive W t) u with hzdef
  obtain ⟨y, hy⟩ := hη.hasBdryLimits hW hW0 ht z hz
  have hzc : z ∈ closure HH := by rw [InteractingSLE.closure_H]; exact hz
  have hyx : y = x := by
    rw [← hhit, ← hF]
    exact (extendFrom_eq hzc hy).symm
  rw [hyx] at hy
  obtain ⟨v, hv⟩ := hv
  have hc := (InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive hW ht hv).tendsto
  have h1 : Tendsto (fun p => fwdMap W t (fwdMapInv W t p)) (𝓝[HH] z) (𝓝 (fwdMap W t x)) := hc.comp hy
  have h2 : Tendsto id (𝓝[HH] z) (𝓝 (fwdMap W t x)) := by
    refine h1.congr' (eventually_nhdsWithin_of_forall fun p hp => ?_)
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hp
  have h3 : Tendsto id (𝓝[HH] z) (𝓝 z) := tendsto_id.mono_left nhdsWithin_le_nhds
  have : (𝓝[HH] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
  exact tendsto_nhds_unique h3 h2

/-- **The path misses an alive point** when the restarted path misses the value of the flow at this point. -/
theorem path_miss {w : Word} {a : Stage} (hg : a.generated) (hfr : a.toDrive.frozen w) (hW0 : a.W 0 = 0) (hl : a.life = ⊤)
    {T : ℝ≥0} {z : ℂ} (hz : Alive a.realDriver z T) (hm : pt (fwdMap a.realDriver T z) ∉ (rpath w T a).trace) :
    pt z ∉ a.path.trace := by
  intro h
  have hfin : a.path.finish = pole := by rw [N6_3Fin.path_finish_eq hg, Stage.endPoint, if_pos hl]
  obtain ⟨s, hs, e⟩ := N8_1Fin.mem_trace_path hg h (by rw [hfin]; exact (OnePoint.coe_ne_infty z).symm)
  have e' : a.η s = z := OnePoint.coe_injective e
  rcases le_total s T with h1 | h1
  · exact eta_ne_of_alive hg hfr.1 hW0 hs (hz.mono s.coe_nonneg h1) e'
  · refine hm ?_
    have hW : Continuous a.realDriver := hfr.1.comp continuous_real_toNNReal
    have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by have := hg.1; rwa [hl] at this
    have hL : InteractingSLE.IsLoewnerTrace a.realDriver (fun s : ℝ => a.η s.toNNReal) :=
      InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
    have h2 := tip_of_hit (u := ((s - T : ℝ≥0) : ℝ)) hL hW (by simpa [Drive.realDriver] using hW0) T.coe_nonneg (NNReal.coe_nonneg _) hz (by
      show a.η ((T : ℝ) + ((s - T : ℝ≥0) : ℝ)).toNNReal = z
      rw [← NNReal.coe_add, Real.toNNReal_coe, add_tsub_cancel_of_le h1]; exact e')
    rw [← h2]
    exact N15_3.mem_rpath_trace hfr.1 hfr.2.1 hW0 hg hl _

theorem reword_two {l r p q : ℝ} (a : Stage) (t : ℝ≥0) :
    a.reword (Word.two l r p q) t = Word.two l r (-(a.toDrive.left (Word.two l r p q) (0 : Fin 1) t - a.W t))
      (a.toDrive.right (Word.two l r p q) (0 : Fin 1) t - a.W t) := by
  show (⟨[(a.toDrive.left (Word.two l r p q) (0 : Fin 1) t - a.W t, l)],
    [(a.toDrive.right (Word.two l r p q) (0 : Fin 1) t - a.W t, r)]⟩ : Word) = ⟨[(- -(_), l)], [(_, r)]⟩
  rw [neg_neg]

/-- **The step `Up`.** -/
theorem up : N11_2FinDefs.Up := by
  intro k l r p q hk hl hr hp hq Q hQ hQi hQr
  have hk0 := hk.1
  set w := Word.two l r p q with hw
  have hleg : w.legal := N10_6Fin.two_legal hp hq hl hr
  have hrd : w.ready := N5_2.ready_of_legal hleg
  obtain ⟨θ, hθ, hθ1, hmiss⟩ := miss_ends hk hl hr
  set Q' : Set ℂ := Q ∪ {((-p : ℝ) : ℂ), (q : ℂ)} with hQ'
  have hQ'c : IsCompact Q' := hQ.union (Set.toFinite _).isCompact
  have hpQ : ((-p : ℝ) : ℂ) ∈ Q' := Or.inr (Or.inl rfl)
  have hqQ : (q : ℂ) ∈ Q' := Or.inr (Or.inr rfl)
  obtain ⟨T, D, ε, m, hT, hD, hε, hm, hfar⟩ := far_all hQ'c
    (by rintro z (hz | rfl | rfl); exacts [hQi z hz, (Complex.ofReal_im _).ge, (Complex.ofReal_im _).ge])
    (by rintro z (hz | rfl | rfl)
        exacts [hQr z hz, by rw [Complex.ofReal_re]; exact (neg_neg_of_pos hp).ne, by rw [Complex.ofReal_re]; exact hq.ne']) hθ
  have hmk : ∀ s, ∀ x ∈ w.atSide s, ((x.1 : ℝ) : ℂ) ∈ Q' ∧ x.1 ≠ 0 := by
    rintro (_ | _) x hx
    · have : x = (-p, l) := List.mem_singleton.1 hx
      rw [this]; exact ⟨hpQ, (neg_neg_of_pos hp).ne⟩
    · have : x = (q, r) := List.mem_singleton.1 hx
      rw [this]; exact ⟨hqQ, hq.ne'⟩
  have hpos := steer_pos hk0 hrd.1 (fun d x hx => (hmk d x hx).2) (U := fun _ => 0) continuous_const rfl (s := T) hε hm
    fun W hW hf d x hx => ⟨(hfar W hW hf _ (hmk d x hx).1).1, (hfar W hW hf _ (hmk d x hx).1).2.1⟩
  set S : Set Stage := {a | a.toDrive ∈ Steer (fun _ => 0) ε T} with hS
  have hSpast := pastMeasurable_steer w (fun _ => 0) ε T
  have hSm : MeasurableSet S := N5_4.measurableSet_of_pastW hSpast
  have hSl : ∀ b ∈ S, (T : ℝ≥0∞) < b.life := fun b hb => hb.1
  have hSr : ∀ b ∈ S, Continuous b.W → ∀ z ∈ Q', Alive b.realDriver z T ∧
      ‖fwdMap b.realDriver T z - sg z * (D : ℂ)‖ ≤ θ * D := by
    intro b hb hW z hz
    have h1 := hfar b.realDriver (hW.comp continuous_real_toNNReal) (fun u hu => by
      have := steer_all continuous_const hW hb u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
      exact this) z hz
    exact ⟨h1.1, h1.2.2⟩
  have hsgq : sg (q : ℂ) = 1 := if_pos (by rw [Complex.ofReal_re]; exact hq)
  have hsgp : sg ((-p : ℝ) : ℂ) = -1 := if_neg (by rw [Complex.ofReal_re]; linarith)
  -- the run of the stage law
  obtain ⟨e, X, hRun, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk0 hrd.1)
  have e1 : stageLaw k w = e.law.map X := hmap.symm
  obtain ⟨F', B', hEv⟩ := hRun.2.1
  have hsL : -2 < ∑ i, min (w.ρL i) 0 := by
    show -2 < ∑ i : Fin 1, min (w.ρL i) 0
    rw [Fin.sum_univ_one]; exact lt_min hl (by norm_num)
  have hsR : -2 < ∑ i, min (w.ρR i) 0 := by
    show -2 < ∑ i : Fin 1, min (w.ρR i) 0
    rw [Fin.sum_univ_one]; exact lt_min hr (by norm_num)
  have hfacts : ∀ᵐ ω ∂e.law, (X ω).generated ∧ (X ω).toDrive.frozen w ∧ (X ω).W 0 = 0 ∧
      (X ω).toDrive.transports w ∧ (X ω).life = ⊤ := by
    filter_upwards [hRun.2.2, N9_2Flow.ae_driver hRun, N2_1.ae_reciprocal_transports hEv, N15_2.life_eq_top_of_neg hsL hsR hRun]
      with ω h1 h2 h3 h4
    exact ⟨h1.2, h1.1, h2.2.2, h3.2, h4⟩
  set M : Set Curve := MB D (θ * D) ∩ MB (-D) (θ * D) with hM
  have hMm : MeasurableSet M := (measurableSet_MB _ _).inter (measurableSet_MB _ _)
  have hball : ∀ c ∈ M, ∀ z v : ℂ, ‖v - sg z * (D : ℂ)‖ ≤ θ * D → pt v ∉ c.trace := by
    intro c hc z v hv hvc
    unfold sg at hv
    split_ifs at hv
    · refine Set.disjoint_left.1 hc.1 hvc ⟨v, ?_, rfl⟩
      rw [mem_closedBall_iff_norm]; rwa [one_mul] at hv
    · refine Set.disjoint_left.1 hc.2 hvc ⟨v, ?_, rfl⟩
      rw [mem_closedBall_iff_norm, Complex.ofReal_neg]; rwa [neg_one_mul] at hv
  set g : Stage → ℝ≥0∞ := fun b => N6_3.rker hk0 w T b M with hg
  have hgm : Measurable g := Kernel.measurable_coe _ hMm
  have hae1 : ∀ᵐ b ∂stageLaw k w, b ∈ S → chordal k (b.reword w T) M = g b := by
    filter_upwards [N6_3.ae_rker hk0 hrd.1 hT] with b hrk hb
    rw [hrk (hSl b hb)]
  have hae2 : ∀ᵐ b ∂stageLaw k w, b ∈ S → 0 < g b := by
    have hms : MeasurableSet {b : Stage | b ∈ S → 0 < g b} := by
      have : {b : Stage | b ∈ S → 0 < g b} = Sᶜ ∪ {b | 0 < g b} := by
        ext b; simp [imp_iff_not_or]
      rw [this]
      exact hSm.compl.union (measurableSet_lt measurable_const hgm)
    rw [e1]
    refine (ae_map_iff hX hms).2 ?_
    have a1 := hae1
    rw [e1] at a1
    filter_upwards [hfacts, ae_of_ae_map hX a1] with ω h1 h2 hb
    obtain ⟨-, hfr, hW0, htr, -⟩ := h1
    rw [← h2 hb]
    show 0 < chordal k ((X ω).reword (Word.two l r p q) T) M
    rw [reword_two]
    have b1 := hSr _ hb hfr.1 _ hpQ
    have b2 := hSr _ hb hfr.1 _ hqQ
    have c1 := left_eq htr hfr.1 hW0 (hSl _ hb) (0 : Fin 1) b1.1
    have c2 := right_eq htr hfr.1 hW0 (hSl _ hb) (0 : Fin 1) b2.1
    have d1 := b1.2
    have d2 := b2.2
    rw [hsgp] at d1
    rw [hsgq] at d2
    set P' : ℝ := (X ω).toDrive.left w (0 : Fin 1) T - (X ω).W T with hP'
    set q' : ℝ := (X ω).toDrive.right w (0 : Fin 1) T - (X ω).W T with hq'
    have c1' : fwdMap (X ω).realDriver T ((-p : ℝ) : ℂ) = (P' : ℂ) := c1.symm
    have c2' : fwdMap (X ω).realDriver T (q : ℂ) = (q' : ℂ) := c2.symm
    rw [c1', show (P' : ℂ) - -1 * (D : ℂ) = ((P' + D : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at d1
    rw [c2', show (q' : ℂ) - 1 * (D : ℂ) = ((q' - D : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at d2
    have hθD : θ * D < D := by nlinarith
    refine hmiss (-P') q' D ?_ ?_ hD ?_ d2
    · linarith [(abs_le.1 d1).2]
    · linarith [(abs_le.1 d2).1]
    · rw [show -P' - D = -(P' + D) by ring, abs_neg]; exact d1
  have hS' : {b : Stage | b ∈ S ∧ (T : ℝ≥0∞) < b.life} = S :=
    Set.ext fun b => ⟨fun h => h.1, fun h => ⟨h, hSl b h⟩⟩
  have hint : 0 < ∫⁻ b in S, chordal k (b.reword w T) M ∂stageLaw k w := by
    rw [setLIntegral_congr_fun_ae hSm hae1,
      lintegral_pos_iff_support hgm, Measure.restrict_apply (measurableSet_support hgm)]
    refine hpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hae2] with b hb hbS
    exact ⟨(hb hbS).ne', hbS⟩
  have hmk' := stage_markov_restart hk0 hrd.1 hT hSpast hMm
  rw [hS'] at hmk'
  set A : Set Stage := {b | b ∈ S ∧ (T : ℝ≥0∞) < b.life ∧ rpath w T b ∈ M} with hA
  have hApos : 0 < stageLaw k w A := by rw [hmk']; exact hint
  have hAm : MeasurableSet A :=
    hSm.inter ((measurableSet_lt measurable_const PathMeasurable.measurable_life).inter
      (N6_3.measurable_rpath w T hMm))
  rw [e1, Measure.map_apply_of_aemeasurable hX hAm] at hApos
  have hE : MeasurableSet {c : Curve | c.finish = pole ∧ Disjoint c.trace (pt '' Q)} :=
    (N1_1.measurable_run 1 (measurableSet_singleton pole)).inter
      (N4_1.measurableSet_disjoint_trace (hQ.image OnePoint.continuous_coe))
  have hch : chordal k w = (stageLaw k w).map Stage.path := rfl
  rw [hch, Measure.map_apply_of_aemeasurable (PathMeasurable.aemeasurable_path hk0 hrd.1) hE, e1]
  refine hApos.trans_le (le_trans (measure_mono_ae ?_) (Measure.le_map_apply hX _))
  filter_upwards [hfacts] with ω hfa hω
  obtain ⟨hgen, hfr, hW0, htr, hlife⟩ := hfa
  refine ⟨by rw [N6_3Fin.path_finish_eq hgen, Stage.endPoint, if_pos hlife], Set.disjoint_right.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have b1 := hSr _ hω.1 hfr.1 z (Or.inl hz)
  exact path_miss hgen hfr hW0 hlife b1.1 (hball _ hω.2.2 z _ b1.2)

end IGBlueprint.Lib.N11_2FinUp
