import IGBlueprint.Lib.SameRecord
import IGBlueprint.Lib.N63_3FinCov
import IGBlueprint.Lib.N63_3FinStr
import IGBlueprint.Lib.N63_3FinNmp
import IGBlueprint.Lib.N64_4FinCnd
import IGBlueprint.Lib.N47_2FinPieRay
import IGBlueprint.Lib.N63_7FinRot

/-!
# Node 65.3: the chords of the matching bank follow the curves of the field, in the root half-plane

`root_str`: each chord of the arrival of a bank is the path of a good stage (`str_ae` of 63.3 for the root words). `cond_pair`: `cond_ae` of 64.4 for a chord with
its field. `chord_cvd`: in the chart of its copy each chord follows the curves which are read from the field of the arrival at a dense list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N64_4Fin (arr chd I_mem turn_mem reg_ae slit_ae)
open IGBlueprint.Lib.N49_2Fin (JR)
open IGBlueprint.Lib.SameRecord (sameSetting)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nlyr nwrd Str exists_strands Rdg nlyr_rdg chord_fix)
open IGBlueprint.Lib.N63_6Fin (lyr Facts carry meas_mem)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N63_1Fin (Cvd null_cvd)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis)

variable {K : ℝ} {s e : Side}

/-- **The stage of each chord of the arrival.** -/
theorem root_str (h63 : N63_7Fin.Goal) (hK : narrow K) {S : Set Sample} (hS : Carrier (dual K) S) (s e : Side) :
    ∀ᵐ g ∂JR K s, let a := arr K s e g
      Facts a ∧ ∀ j ≤ a.turns, ∃ X, Str (dual K) S (nwrd a j) (nlyr a j) (nrun a j) X := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨U, hU, h1, h2⟩ := exists_strands hk hS
  have h3 := carry (w := s.rootWord K) (u := Complex.I) (θ := e.θ + π) N62_5Fin.n62_5 hK (N49_2Fin.word_ok hK).1 (N63_7Fin.root_range hK s) I_mem (turn_mem e)
    (U := {y | (y.1.1, y.2) ∈ U}) (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hU) fun w hw r _ => h1 w hw
  filter_upwards [h3, reg_ae h63 hK s e] with g hg hr a
  obtain ⟨F, h4⟩ := hg hr.hit
  refine ⟨F, fun j hj => ?_⟩
  obtain ⟨h5, h6⟩ := h2 _ _ _ (F.legal j hj) (h4 j hj)
  unfold nwrd nlyr nrun
  cases hc : a.chosen with
  | left => exact h6
  | right => rw [show Side.right.toRight = id from rfl, N1_1.map_id]; exact h5

/-- **From the conditional law of one chord with its field to an event.** -/
theorem cond_pair (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) (j : ℕ) {E : Set HField} (hE : NullMeasurableSet E (JR K s))
    {R : Arrival → Curve × HField → Prop} (hR : ∀ a a' x, sameSetting a a' → R a' x → R a x)
    (hdet : ∀ᵐ g ∂JR K s, j ≤ (arr K s e g).turns → R (arr K s e g) (chd (arr K s e g) j, lyr (arr K s e g) j) → g ∈ E)
    (hlaw : ∀ g, let a := arr K s e g; Slit a.stem a.z a.x a.port a.seam → j ≤ a.turns → (a.word j).legal →
      ∀ᵐ x ∂paired (dual K) (a.word j), R a x) :
    ∀ᵐ g ∂JR K s, j ≤ (arr K s e g).turns → g ∈ E := by
  have hw := (N49_2Fin.word_ok (s := s) hK).1
  have hr := N63_7Fin.root_range hK s
  have hprob : IsProbabilityMeasure (JR K s) := N7_1F.isProb_word K (s.rootWord K)
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set A := arr K s e with hA
  have hreg := reg_ae h63 hK s e
  obtain ⟨⟨κ, hG, hc⟩, hrec⟩ := N62_5Fin.n62_5 K (s.rootWord K) Complex.I (e.θ+π) hK hw I_mem (turn_mem e)
  have hP : (JR K s).restrict {g | (outwardArrival K (s.rootWord K) Complex.I (e.θ+π) g).regularHit} = JR K s :=
    Measure.restrict_eq_self_of_ae_mem (hreg.mono fun _ h => h.hit)
  rw [hP] at hG hc hrec
  have hrm : AEMeasurable (Arrival.record ∘ A) (JR K s) := hG.1
  have hc' := ae_of_ae_map hrm hc
  have hpr := ae_of_ae_map hrm hG.2.2.2.1
  have hcon : ∀ᵐ g ∂JR K s, ∀ᵐ g' ∂κ ((Arrival.record ∘ A) g), (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g := by
    have hE : MeasurableSet {p : (Curve × ℤ × ℝ) × HField | hrm.mk _ p.2 = p.1} :=
      measurableSet_eq_fun (hrm.measurable_mk.comp measurable_snd) measurable_fst
    have h1 := ae_of_ae_map hrm (N5_2Fin.ae_kernel_of_ae hG hE (hrm.ae_eq_mk.mono fun x hx => hx.symm))
    have h2 := ae_of_ae_map hrm (N43_1Fin.given_all hG hrm.ae_eq_mk)
    filter_upwards [h1, h2] with g a b
    filter_upwards [a, b] with g' a' b' using b'.trans a'
  have hsame : ∀ g g', (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g → sameSetting (A g') (A g) :=
    fun g g' h => ⟨rfl, rfl, rfl, h⟩
  have hd' := ae_of_ae_map hrm (N43_1Fin.given_all hG hdet)
  refine N36_2Fin.of_cond hG hE (C := fun g => j ≤ (A g).turns) ?_
  filter_upwards [hc', hpr, hcon, slit_ae h63 hK s e, hd'] with g h1 h2 h3 h4 h5 hj
  have : (ae (κ ((Arrival.record ∘ A) g))).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨g', ⟨-, -, -, -, h6⟩, h7⟩ := (h1.and h3).exists
  have h8 := hsame g g' h7
  obtain ⟨h9, h10⟩ := h6 hr
  have hj' : j ≤ (A g').turns := by rw [SameRecord.turns_eq h8]; exact hj
  have hleg := (h9.1 j hj').1
  have hpath := h10 j hj'
  rw [show (outwardArrival K (s.rootWord K) Complex.I (e.θ+π) g').word j = (A g).word j from SameRecord.word_eq h8 j] at hleg hpath
  have hgood := hlaw g h4 hj hleg
  rw [← show _ = paired (dual K) ((A g).word j) from hpath.2] at hgood
  filter_upwards [ae_of_ae_map hpath.1 hgood, h3, h5] with g'' h12 h13 h14
  have h15 := hsame g g'' h13
  exact h14 (by rw [SameRecord.turns_eq h15]; exact hj) (hR _ _ _ h15 h12)

theorem flp_lyr (a : Arrival) (j : ℕ) : N63_6Fin.flp a.chosen (lyr a j) = nlyr a j := by
  unfold nlyr; cases a.chosen <;> rfl

/-- The slit data of the arrival are measurable. -/
theorem arr_meas (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) : AEMeasurable (fun g => (arr K s e g).record) (JR K s) ∧
    AEMeasurable (fun g => (arr K s e g).unzipped) (JR K s) ∧ AEMeasurable (fun g => (arr K s e g).index) (JR K s) := by
  obtain ⟨-, hrec⟩ := N62_5Fin.n62_5 K (s.rootWord K) Complex.I (e.θ+π) hK (N49_2Fin.word_ok hK).1 I_mem (turn_mem e)
  have hP : (JR K s).restrict {g | (outwardArrival K (s.rootWord K) Complex.I (e.θ+π) g).regularHit} = JR K s :=
    Measure.restrict_eq_self_of_ae_mem ((reg_ae h63 hK s e).mono fun _ h => h.hit)
  rw [hP] at hrec
  have hrm : AEMeasurable (fun g => (arr K s e g).record) (JR K s) := measurable_fst.comp_aemeasurable (hrec (N63_7Fin.root_range hK s)).1.1
  exact ⟨hrm, measurable_snd.comp_aemeasurable (hrec (N63_7Fin.root_range hK s)).1.1, (measurable_fst.comp measurable_snd).comp_aemeasurable hrm⟩

theorem turns_null (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) (j : ℕ) : NullMeasurableSet {g | j ≤ (arr K s e g).turns} (JR K s) :=
  (arr_meas h63 hK s e).2.2.nullMeasurableSet_preimage (MeasurableSet.of_discrete (s := {m : ℤ | j ≤ if m ≤ 0 then (-m).toNat else (m - 1).toNat}))

/-- The chords in the mirror are measurable. -/
theorem nrun_meas (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) (j : ℕ) : AEMeasurable (fun g => nrun (arr K s e g) j) (JR K s) := by
  obtain ⟨hrm, hun, hidx⟩ := arr_meas h63 hK s e
  have h3 := (meas_mem (k := dual K) (θ := e.θ + π - π) (z := -Complex.I⁻¹) (h := centeredOut (dual K)) (N47_2Fin.outerSteps_valid K (s.rootWord K)) hrm hun
    (slit_ae h63 hK s e) j)
  have h4 : AEMeasurable (fun g => chd (arr K s e g) j) (JR K s) := (measurable_fst.comp measurable_snd).comp_aemeasurable h3
  have h5 : ∀ t : Side, AEMeasurable (fun g => (chd (arr K s e g) j).map t.toRight) (JR K s) := fun t => by
    cases t with
    | right => refine h4.congr (ae_of_all _ fun g => ?_); show _ = Curve.map _ id; rw [N1_1.map_id]
    | left =>
      refine ((N1_1.measurable_cmap N1_1.iso_mirror).comp_aemeasurable h4).congr (ae_of_all _ fun g => ?_)
      exact (N1_1.map_eq_cmap _ _).symm
  have h6 : Measurable fun p : Side × (Side → Curve) => p.2 p.1 := measurable_from_prod_countable_right fun t => measurable_pi_apply t
  have h7 : AEMeasurable (fun g => (arr K s e g).chosen) (JR K s) :=
    (measurable_from_top (f := fun m : ℤ => if m ≤ 0 then Side.right else Side.left)).comp_aemeasurable hidx
  exact h6.comp_aemeasurable (h7.prodMk (aemeasurable_pi_iff.2 h5))

theorem nrun_half (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) (j : ℕ) :
    ∀ᵐ g ∂(JR K s).restrict {g | j ≤ (arr K s e g).turns}, (nrun (arr K s e g) j).trace ⊆ closure half := by
  obtain ⟨S, hS, -⟩ := N62_8Fin.rigidStep (N56_9Fin.flowing_dual hK.1)
  filter_upwards [ae_restrict_of_ae (root_str h63 hK hS s e), (ae_restrict_iff'₀ (turns_null h63 hK s e j)).2 (ae_of_all _ fun g hg => hg)] with g ⟨_, h3⟩ hj
  obtain ⟨X, hX⟩ := h3 j hj
  rw [← hX.path]; exact hX.good.toStageGood.upper

/-- A piece of a random curve in random coordinates is measurable. -/
theorem piece_aem {P : Measure HField} {Y : HField → Curve} {F : HField → SphereMap} (hY : AEMeasurable Y P) (hc : ∀ᵐ g ∂P, ContinuousOn (F g) (closure half))
    (hF : ∀ p ∈ closure half, AEMeasurable (fun g => F g p) P) (ht : ∀ᵐ g ∂P, (Y g).trace ⊆ closure half) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    AEMeasurable (fun g => ((Y g).part u v).map (F g)) P := by
  have h0 : Measurable fun c : Curve => c.part u v := by
    have h1 : Measurable fun c : Curve => (c, u, v) := measurable_id.prodMk measurable_const
    exact CurveMeas.measurable_part.comp h1
  refine N42_1Fin.aemeasurable_mapCurve (c := fun g => (Y g).part u v) hc hF (h0.comp_aemeasurable hY) ?_
  filter_upwards [ht] with g hg
  rw [N15_1.trace_part _ hu huv hv]
  rintro _ ⟨r, hr, rfl⟩
  exact hg ⟨r, ⟨hu.trans hr.1, hr.2.trans hv⟩, rfl⟩

/-- The chart of a copy is measurable at each point. -/
theorem nmap_aem (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) (j : ℕ) {p : Sph} (hp : p ∈ closure half) :
    AEMeasurable (fun g => nmap (arr K s e g) j p) (JR K s) :=
  N63_3Fin.nmap_meas (k := dual K) (θ := e.θ + π - π) (b := (s.rootWord K).outerSteps K) (z := -Complex.I⁻¹) (h := centeredOut (dual K)) (arr_meas h63 hK s e).1
    (slit_ae h63 hK s e) j hp

/-- A piece of a copy is measurable. -/
theorem piece_meas (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) (j : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    AEMeasurable (fun g => ((nrun (arr K s e g) j).part u v).map (nmap (arr K s e g) j)) ((JR K s).restrict {g | j ≤ (arr K s e g).turns}) :=
  piece_aem (F := fun g => nmap (arr K s e g) j) (nrun_meas h63 hK s e j).restrict
    ((ae_restrict_of_ae (slit_ae h63 hK s e)).mono fun _ hg => N63_3Fin.nmap_cont hg j) (fun _ hp => (nmap_aem h63 hK s e j hp).restrict) (nrun_half h63 hK s e j) hu huv hv

/-- **A chord follows the curves of the field of the arrival**, in the chart of its copy. -/
theorem chord_cvd (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q)
    {ws : ι → Window × Window} (hws : Basis (points hWin) ws) : ∀ᵐ g ∂JR K s, let a := arr K s e g
      ∀ j ≤ a.turns, Cvd (nrun a j) (nmap a j) (cds (dual K) a.θ q ws a.h) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hprob : IsProbabilityMeasure (JR K s) := N7_1F.isProb_word K (s.rootWord K)
  have hstr := root_str h63 hK (N62_8Fin.rigidStep hk).choose_spec.1 s e
  have hsl := slit_ae h63 hK s e
  have key : ∀ j : ℕ, ∀ᵐ g ∂JR K s, j ≤ (arr K s e g).turns → Cvd (nrun (arr K s e g) j) (nmap (arr K s e g) j) (cds (dual K) (arr K s e g).θ q ws (arr K s e g).h) := fun j => by
    have hT := turns_null h63 hK s e j
    have h2 := (cond_pair h63 hK s e j (E := {g | Cvd (nrun (arr K s e g) j) (nmap (arr K s e g) j) (cds (dual K) (arr K s e g).θ q ws (arr K s e g).h)} ∩
        {g | j ≤ (arr K s e g).turns}) ((nullMeasurableSet_restrict hT).1 ?_)
      (R := fun a x => ∀ h : HField, Rdg (chi (dual K)) a.θ (localCoord (nmap a j)) (N63_6Fin.flp a.chosen x.2) h →
        Cvd (x.1.map a.chosen.toRight) (nmap a j) (cds (dual K) a.θ q ws h)) (fun a a' x h hh => ?_) ?_ ?_)
    · exact h2.mono fun g hg hj => (hg hj).1
    · refine null_cvd (Y := fun g => nrun (arr K s e g) j) (Φ := fun g => nmap (arr K s e g) j) (nrun_meas h63 hK s e j).restrict
        (fun u v h3 h4 h5 => piece_meas h63 hK s e j h3.le h4.le h5.le) fun i => ?_
      exact ((N47_2Fin.Pie.measurable_cds (θ := e.θ + π - π) hk (N47_2Fin.Pie.planeVersion hk) hws i).comp (N56_9Fin.meas_out (dual K))).aemeasurable
    · show ∀ h', _
      rw [N63_3Fin.nmap_same h j, SameRecord.chosen_eq h, show a.θ = a'.θ from h.2.1]
      exact hh
    · filter_upwards [hsl] with g S hj hR
      refine ⟨hR _ ?_, hj⟩
      show Rdg _ _ _ (N63_6Fin.flp _ (lyr _ j)) _
      rw [flp_lyr]; exact nlyr_rdg S j
    · intro g a S hj hleg
      have r := nlyr_rdg S j
      obtain ⟨A₀, hA₀, -⟩ := r.ex
      have h3 := chord_fix hk hleg a.chosen (U := hWin) r.hol r.inj r.maps hA₀ (N63_3Fin.nmap_cont S j) (fun z hz => (N63_3Fin.nmap_pt S j hz).1) hq hws a.θ
      have hr := N5_2.ready_of_legal hleg
      rw [← N37_3.paired_snd hk.1 hr.1] at h3
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h3, (N47_2Fin.Wal.jointGraph_spec.2 (dual K) _ hk.1 hr.1).2] with x x1 x2 h hh
      have := x1 h hh
      rwa [x2] at this
  filter_upwards [ae_all_iff.2 key] with g hg
  intro a j hj
  exact hg j hj

end IGBlueprint.Lib.N65_3Fin
