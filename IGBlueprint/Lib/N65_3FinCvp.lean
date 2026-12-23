import IGBlueprint.Lib.N65_3FinCvc
import IGBlueprint.Lib.N65_3FinOld
import IGBlueprint.Lib.N65_3FinRid
import IGBlueprint.Lib.N63_1FinLvo

/-!
# Node 65.3: the chords of the matching bank follow the listed rays of the parent

`chord_lists`: in the chart of the fusion each chord follows the curves which are read from the original field. The cut is held fixed (`fibreStep`), then the list
of the root half-plane is the inverse image of the list of the parent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_4Fin (arr)
open IGBlueprint.Lib.N49_2Fin (JR)
open IGBlueprint.Lib.N63_3Fin (nmap nrun)
open IGBlueprint.Lib.N63_1Fin (Cvd null_cvd cvd_const)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis ratW ratW_basis ae_chart pullW ChartOk half_greenian)
open IGBlueprint.Lib.N64_3Fin (outChart outLift chartStep fibreStep Same root_ae const_valid centered_root)

variable {K : ℝ} {s t : Side}

/-- The path of the chord `j`, or a constant. -/
def yr (a : Arrival) (j : ℕ) : Curve := if j ≤ a.turns then nrun a j else Curve.const pole

/-- What is used about the arrival with the number `j`, in the root half-plane. -/
def Rcv {ι : Type} (K : ℝ) (t : Side) (q : ℕ → ℂ) (ws : ι → Window × Window) (s : Side) (h : HField) : Prop :=
  let a := arr K s t (rootSigned K 0 h)
  (∀ j, ContinuousOn (nmap a j) (closure half) ∧ MapsTo (nmap a j) (closure half) (closure half) ∧ (yr a j).trace ⊆ closure half) ∧
    ∀ j, Cvd (yr a j) (nmap a j) (cds (dual K) t.θ q ws a.h)

theorem yr_half (h63 : N63_7Fin.Goal) (hK : narrow K) (s t : Side) : ∀ᵐ g ∂JR K s, ∀ j, (yr (arr K s t g) j).trace ⊆ closure half := by
  obtain ⟨S, hS, -⟩ := N62_8Fin.rigidStep (N56_9Fin.flowing_dual hK.1)
  filter_upwards [root_str h63 hK hS s t] with g ⟨_, h3⟩ j
  unfold yr
  split_ifs with hj
  · obtain ⟨X, hX⟩ := h3 j hj
    rw [← hX.path]; exact hX.good.toStageGood.upper
  · rw [N40_4Fin.const_trace]; exact singleton_subset_iff.2 N1_1.pole_mem_closure_half

theorem rcv_ae (h63 : N63_7Fin.Goal) (hK : narrow K) (s t : Side) {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q)
    {ws : ι → Window × Window} (hws : Basis (points hWin) ws) : ∀ᵐ h ∂s.rootLaw K, Rcv K t q ws s h := by
  filter_upwards [to_signed hK s (chord_cvd h63 hK s t hq hws), to_signed hK s (N64_4Fin.slit_ae h63 hK s t), to_signed hK s (yr_half h63 hK s t)] with h a1 a2 a3
  refine ⟨fun j => ⟨N63_3Fin.nmap_cont a2 j, N63_3Fin.nmap_maps a2 j, a3 j⟩, fun j => ?_⟩
  unfold yr
  split_ifs with hj
  · have := a1 j hj
    rwa [show (arr K s t (rootSigned K 0 h)).θ = t.θ from add_sub_cancel_right _ _] at this
  · exact cvd_const

/-- The path is measurable. -/
theorem yr_meas (h63 : N63_7Fin.Goal) (hK : narrow K) (s t : Side) (j : ℕ) : AEMeasurable (fun g => yr (arr K s t g) j) (JR K s) := by
  obtain ⟨T, hT1, hT2⟩ := turns_null h63 hK s t j
  have hm := nrun_meas h63 hK s t j
  have h1 : Measurable (T.piecewise (hm.mk _) fun _ => Curve.const pole) := hm.measurable_mk.piecewise hT1 measurable_const
  refine h1.aemeasurable.congr ?_
  filter_upwards [hT2, hm.ae_eq_mk] with g hg hg2
  have hg : (j ≤ (arr K s t g).turns) = (g ∈ T) := hg
  show T.piecewise (hm.mk _) (fun _ => Curve.const pole) g = yr (arr K s t g) j
  unfold yr
  by_cases h : g ∈ T
  · rw [piecewise_eq_of_mem _ _ _ h, ite_eq_left (hg ▸ h)]; exact hg2.symm
  · rw [piecewise_eq_of_notMem _ _ _ h, ite_eq_right (hg ▸ h)]

/-- **A random variable of the root half-plane**, read at the unsigned field of the fusion, is measurable. -/
theorem read_meas (h35 : Open35_3) (hK : narrow K) {w : Word} {u : ℂ} (hw : w.branching K) (hu : u ∈ H) {X : Type} [MeasurableSpace X] {F : Side → HField → X}
    (hF : ∀ s, AEMeasurable (F s) (JR K s)) : AEMeasurable (fun g => F (Fusion.side (fusedAt K w g u)) (rootSigned K 0 (Fusion.unsigned (fusedAt K w g u)))) (w.field K) := by
  have hU : AEMeasurable (fun g => Fusion.unsigned (fusedAt K w g u)) (w.field K) := by
    obtain ⟨Z, _, _, ζ, σ, D, -, hG, -⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
    exact hG.2.1
  have hS := N51_1Fin.side_meas h35 N51_1Fin.codeStep hK hw hu
  have hL : ∀ s : Side, HasLawOn (s.rootLaw K) (rootSigned K 0) (JR K s) := fun s => N49_2Fin.law_root (by linarith [hK.1]) 0
  have h1 : ∀ s, AEMeasurable (fun h => F s (rootSigned K 0 h)) (s.rootLaw K) := fun s => by
    have := hF s
    rw [← (hL s).2] at this
    exact this.comp_aemeasurable (hL s).1
  let M : Side × HField → X := fun p => (h1 p.1).mk _ p.2
  have hM : Measurable M := measurable_from_prod_countable_right fun s => (h1 s).measurable_mk
  have h3 := N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => F s (rootSigned K 0 h) = (h1 s).mk _ h) fun s => (h1 s).ae_eq_mk
  exact (hM.comp_aemeasurable (hS.prodMk hU)).congr (h3.mono fun g hg => hg.symm)

variable {w : Word} {u : ℂ}

/-- The coverage is a measurable event. -/
theorem lists_null (h35 : Open35_3) (h63 : N63_7Fin.Goal) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) {ι : Type} [Countable ι] (q : ℕ → ℂ)
    {ws : ι → Window × Window} (hws : Basis (points hWin) ws) (j : ℕ) : NullMeasurableSet {g | let d := fusedAt K w g u
      let a := arr K (Fusion.side d) t (rootSigned K 0 (Fusion.unsigned d))
      Cvd (yr a j) (outChart d ∘ nmap a j) (cds (dual K) t.θ q ws (originalField d))} (w.field K) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hcode := N51_1Fin.code_meas h35 N51_1Fin.codeStep hK hw hu
  have hch : ∀ p ∈ closure half, AEMeasurable (fun g => outChart (fusedAt K w g u) p) (w.field K) := fun p hp => by
    have h1 : AEMeasurable (fun g => (Fusion.code (fusedAt K w g u)).2.2.2.2 p) (w.field K) :=
      (measurable_pi_apply p).comp_aemeasurable (measurable_snd.snd.snd.snd.comp_aemeasurable hcode)
    refine (N17_2Rev.continuous_exchange.measurable.comp_aemeasurable h1).congr (Eventually.of_forall fun g => ?_)
    exact congrArg exchange (ite_eq_left hp)
  have hck : ∀ᵐ g ∂w.field K, ContinuousOn (outChart (fusedAt K w g u)) (closure half) :=
    (N51_1Fin.Krn.tgt_ae h35 hK hw hu).mono fun g hg => (chartStep _ hg.ck).2.2.2.1
  have hR := N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => ContinuousOn (nmap (arr K s t (rootSigned K 0 h)) j) (closure half) ∧
      MapsTo (nmap (arr K s t (rootSigned K 0 h)) j) (closure half) (closure half) ∧ (yr (arr K s t (rootSigned K 0 h)) j).trace ⊆ closure half) fun s => by
    filter_upwards [to_signed hK s (N64_4Fin.slit_ae h63 hK s t), to_signed hK s (yr_half h63 hK s t)] with h a2 a3
      using ⟨N63_3Fin.nmap_cont a2 j, N63_3Fin.nmap_maps a2 j, a3 j⟩
  refine null_cvd (read_meas h35 hK hw hu (F := fun s g => yr (arr K s t g) j) fun s => yr_meas h63 hK s t j) (fun x y h3 h4 h5 => ?_) fun i => ?_
  · have h6 := read_meas h35 hK hw hu (F := fun s g => ((yr (arr K s t g) j).part x y).map (nmap (arr K s t g) j)) fun s =>
      piece_aem (yr_meas h63 hK s t j) ((N64_4Fin.slit_ae h63 hK s t).mono fun g hg => N63_3Fin.nmap_cont hg j) (fun p hp => nmap_aem h63 hK s t j hp)
        ((yr_half h63 hK s t).mono fun g hg => hg j) h3.le h4.le h5.le
    have hsub : ∀ᵐ g ∂w.field K, let a := arr K (Fusion.side (fusedAt K w g u)) t (rootSigned K 0 (Fusion.unsigned (fusedAt K w g u)))
        ((yr a j).part x y).trace ⊆ closure half := hR.mono fun g ⟨_, _, h7⟩ => by
      intro a
      rw [N15_1.trace_part _ h3.le h4.le h5.le]
      rintro _ ⟨r, hr, rfl⟩
      exact h7 ⟨r, ⟨h3.le.trans hr.1, hr.2.trans h5.le⟩, rfl⟩
    refine (N42_1Fin.aemeasurable_mapCurve hck hch h6 ?_).congr ?_
    · filter_upwards [hR, hsub] with g ⟨h7, h8, _⟩ h9
      rw [N19_2.trace_map_eq h9 h7]
      exact (h8.mono_left h9).image_subset
    · filter_upwards [hR, hsub, hck] with g ⟨h7, h8, _⟩ h9 h10
      exact N17_2Chart.map_map N47_2Fin.compact_chalf N47_2Fin.compact_chalf h9 h7 h8 h10
  · exact ((N47_2Fin.Pie.measurable_cds (θ := t.θ) hk (N47_2Fin.Pie.planeVersion hk) hws i).comp (N56_9Fin.meas_out (dual K))).aemeasurable

/-- **The chords follow the curves of the original field**, in the chart of the fusion. -/
theorem chord_lists (h35 : Open35_3) (h63 : N63_7Fin.Goal) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) {ι : Type} [Countable ι]
    {q : ℕ → ℂ} (hq : denseList hWin q) {ws : ι → Window × Window} (hws : Basis (points hWin) ws) (j : ℕ) : ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      let a := arr K (Fusion.side d) t (rootSigned K 0 (Fusion.unsigned d))
      Cvd (yr a j) (outChart d ∘ nmap a j) (cds (dual K) t.θ q ws (originalField d)) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  refine fibreStep h35 K w hK hw u hu (fun g => N51_1Fin.Tre.Ck u (Fusion.r (fusedAt K w g u)).W (Fusion.time (fusedAt K w g u))) _
    ((N51_1Fin.Krn.tgt_ae h35 hK hw hu).mono fun g hg => hg.ck) (lists_null h35 h63 hK hw hu t q hws j) ?_
  intro g₀ hC₀
  obtain ⟨-, -, -, c4, c5, c6, c7, -, -⟩ := chartStep (fusedAt K w g₀ u) hC₀
  set s := Fusion.side (fusedAt K w g₀ u)
  set f := outChart (fusedAt K w g₀ u) with hf
  set α := outLift (fusedAt K w g₀ u)
  obtain ⟨hpt, V, hV, C⟩ := N43_1Fin.cell_chart (U := hWin) c5 c6 c7
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hne : (points V).Nonempty := ⟨_, C.bij.mapsTo N64_3Fin.I_H⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq hV hne
  set b := StepConstant (s.rootHeight K + -(π * chi (dual K))) with hbd
  have hb : b.valid := const_valid _
  have hHm : Harmonic (points hWin) b.mean := (N25_6Fin.mean_spec hb).1
  have f1 : ∀ᵐ g ∂b.law, _ := ae_chart hk (N47_2Fin.Pie.planeVersion hk) C hHG hHt hHc le_rfl hHm t.θ hws hV (q := q) (e := en)
  filter_upwards [root_ae hk.1 s (-(π * chi (dual K))) f1, rcv_ae h63 hK s t (C.pull_dense hq hV hen) (C.pull_basis hws hV)] with U a1 ⟨a2, a3⟩ g hC hs hU
  obtain ⟨-, s2, s3, s4, s5, s6⟩ := hs
  intro d a
  have e1 : a = arr K s t (rootSigned K 0 U) := by show arr K (Fusion.side d) t (rootSigned K 0 (Fusion.unsigned d)) = _; rw [hU, ← s4]
  have e2 : outChart d = f := by rw [hf]; unfold outChart; rw [s5]
  obtain ⟨-, -, -, -, -, -, -, -, d9⟩ := chartStep d s2
  have hx : shift U (-(π * chi (dual K))) = coordField hWin (localCoord f) α (chi (dual K)) (originalField d) := by
    rw [e2, ← s6, hU] at d9; exact d9
  have hch : ChartOk (dual K) (t.θ * (Seed.flow (dual K) 0 0).σ) hWin V (localCoord f) _ q en ws (shift U (-(π * chi (dual K)))) (originalField d) :=
    a1 hWin (originalField d) hV fun O hO1 hO2 => by
      show restrictField O _ = _
      rw [hx]
      exact N27_5FinHR.restrict_pull (subset_closure.trans hO2) C.fd C.bij.injOn (fun z hz => hV (C.bij.mapsTo hz)) (continuousOn_const.mul C.acont) _
  rw [e1, e2]
  have hcd := N47_2Fin.Pie.cds_chart (θ := t.θ) hpt C hws hV hen hch
  have h4 : (arr K s t (rootSigned K 0 U)).h = shift U (-(π * chi (dual K))) := centered_root _
  have h5 := a3 j
  rw [h4] at h5
  refine (h5.push (a2 j).2.2 (a2 j).1 (a2 j).2.1 c4 fun i => (hcd i).1.trans subset_closure).pre fun i => ?_
  obtain ⟨p', hp'⟩ := (hcd i).2
  exact ⟨p', by rw [hp']; exact N63_1Fin.subarc_of_prefix ⟨1, ⟨zero_le_one, le_rfl⟩, N60_4Fin.part_all _⟩⟩

end IGBlueprint.Lib.N65_3Fin
