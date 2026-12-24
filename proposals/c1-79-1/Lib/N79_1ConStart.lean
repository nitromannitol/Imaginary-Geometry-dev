import IGBlueprint.Lib.N79_1SndJExtends
import IGBlueprint.Lib.N79_1ConTurn
import IGBlueprint.Lib.N79_1ConEdge
import IGBlueprint.Lib.N79_1ConTog
import IGBlueprint.Lib.N79_1EdgeReflect
import IGBlueprint.Lib.N79_1ConLaunch
import IGBlueprint.S04Local
import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.Lib.N79HalfDiscLine
import IGBlueprint.Lib.N37_3CapPath
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_4SubwindowField

/-! # The start of line 2 of `J` when line 1 of `I` is not met (`StartFreeStopped`) -/

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Lib
  IGBlueprint.Lib.HalfDiscLine IGBlueprint.Lib.N79Transfer MeasureTheory ProbabilityTheory Set Filter Topology
  Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.StartFree

noncomputable section

/-! ## The one word at the force point -/

/-- the word of line 2 at the force mark: the data on the two sides of the mark -/
def word (p : PairParameters) : Word := jumpWord p.q (lam p.q - p.r) (-lam p.q) (pathAngle p true)

def canon (p : PairParameters) (x0 : ℝ) : Steps := jumpSteps x0 (lam p.q - p.r) (-lam p.q)

/-- the distance from the force mark to the nearer driver image -/
def gapOf (I : AnnularCut) : ℝ := min (I.force - I.driver) (I.driver + fullTurn - I.force)

def rad (m : ℕ) : ℝ := (1/2 : ℝ)^m

theorem rad_pos (m : ℕ) : 0 < rad m := by unfold rad; positivity

theorem exists_rad_lt {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℕ, ∀ m ≥ M, rad m < δ := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).eventually
    (Iio_mem_nhds hδ)
  exact eventually_atTop.1 h

theorem gap_pos {I : AnnularCut} (h : I.separated) : 0 < gapOf I := by
  have h1 : I.force - I.driver ∈ Ioo 0 fullTurn := h
  unfold gapOf
  exact lt_min h1.1 (by linarith [h1.2])

theorem canon_valid (p : PairParameters) (x0 : ℝ) : (canon p x0).valid := jumpSteps_valid x0 _ _

theorem canon_word (p : PairParameters) (x0 : ℝ) : (canon p x0).word p.q x0 (pathAngle p true) = word p :=
  word_jump (fun _ _ => rfl)

theorem steps_canon (p : PairParameters) (I : AnnularCut) {c ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (ht : t ∉ (I.edgeSteps p c ε).changes)
    (h1 : I.driver < max (c-2*ε) (min (c+2*ε) (-t))) (h2 : max (c-2*ε) (min (c+2*ε) (-t)) < I.driver + fullTurn)
    (hiff : max (c-2*ε) (min (c+2*ε) (-t)) < I.force ↔ -t < I.force) :
    (I.edgeSteps p c ε).value t = (canon p (-I.force)).value t := by
  rw [(edgeSteps_spec p I c hε).2 t ht]
  set y := max (c-2*ε) (min (c+2*ε) (-t)) with hy
  have hft : (0 : ℝ) < fullTurn := h1.trans h2 |> fun h => by linarith
  have hn : ⌊(y - I.driver)/fullTurn⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg (by linarith) hft.le, (div_lt_one hft).2 (by linarith)⟩
  have hL : I.leftHeight p y = (-π*chi p.q/2) + (if y < I.force then -lam p.q else lam p.q - p.r) := by
    unfold AnnularCut.leftHeight
    simp [hn]
  rw [hL]
  show _ = if -I.force < t then -lam p.q else lam p.q - p.r
  by_cases h : y < I.force
  · have h' : -I.force < t := by have := hiff.1 h; linarith
    rw [if_pos h, if_pos h']; ring
  · have h' : ¬ -I.force < t := fun hc => h (hiff.2 (by linarith))
    rw [if_neg h, if_neg h']; ring

theorem steps_near (p : PairParameters) (I : AnnularCut) {c ε : ℝ} (hε : 0 < ε) (hf : |I.force - c| < ε)
    {t : ℝ} (ht : |t + I.force| < min (ε - |I.force - c|) (gapOf I)) (htc : t ∉ (I.edgeSteps p c ε).changes) :
    (I.edgeSteps p c ε).value t = (canon p (-I.force)).value t := by
  have h1 := lt_of_lt_of_le ht (min_le_left _ _)
  have h2 := lt_of_lt_of_le ht (min_le_right _ _)
  have h3 : |-t - c| < ε := by
    calc |-t - c| = |-(t + I.force) + (I.force - c)| := by congr 1; ring
      _ ≤ |-(t + I.force)| + |I.force - c| := abs_add_le _ _
      _ < ε := by rw [abs_neg]; linarith
  rw [abs_lt] at h3 h2
  have hg1 : gapOf I ≤ I.force - I.driver := min_le_left _ _
  have hg2 : gapOf I ≤ I.driver + fullTurn - I.force := min_le_right _ _
  have e : max (c-2*ε) (min (c+2*ε) (-t)) = -t := by
    rw [min_eq_right (by linarith [h3.2]), max_eq_right (by linarith [h3.1])]
  refine steps_canon p I hε htc ?_ ?_ ?_
  · rw [e]; linarith [h2.2]
  · rw [e]; linarith [h2.1]
  · rw [e]

theorem steps_far (p : PairParameters) (I : AnnularCut) {c ε : ℝ} (hε : 0 < ε) (hg : 4*ε ≤ gapOf I)
    (hf : |I.force - c| < ε) {t : ℝ} (htc : t ∉ (I.edgeSteps p c ε).changes) :
    (I.edgeSteps p c ε).value t = (canon p (-I.force)).value t := by
  rw [abs_lt] at hf
  have hg1 : gapOf I ≤ I.force - I.driver := min_le_left _ _
  have hg2 : gapOf I ≤ I.driver + fullTurn - I.force := min_le_right _ _
  have ha : c - 2*ε < I.force := by linarith [hf.2]
  have hb : I.force < c + 2*ε := by linarith [hf.1]
  have hlo : c - 2*ε ≤ max (c-2*ε) (min (c+2*ε) (-t)) := le_max_left _ _
  have hhi : max (c-2*ε) (min (c+2*ε) (-t)) ≤ c+2*ε := max_le (by linarith) (min_le_left _ _)
  refine steps_canon p I hε htc (by linarith [hf.1]) (by linarith [hf.2]) ?_
  rw [max_lt_iff, min_lt_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · exact absurd h (not_lt.2 hb.le)
    · exact h
  · exact fun h => ⟨ha, Or.inr h⟩

theorem word_ready (p : PairParameters) (hk : 0 < p.q) (I : AnnularCut) (hsep : I.separated) {c ε : ℝ} (hε : 0 < ε)
    (hf : |I.force - c| < ε) (h : ((I.edgeSteps p c ε).word p.q (-I.force) (pathAngle p true)).ready) :
    (word p).ready := by
  have hR : 0 < min (ε - |I.force - c|) (gapOf I) := lt_min (by linarith) (gap_pos hsep)
  rw [← canon_word p (-I.force)]
  refine ready_agree hk (edgeSteps_spec p I c hε).1 (canon_valid p _) (c := I.force)
    (R := min (ε - |I.force - c|) (gapOf I)) (fun t ht htc _ => steps_near p I hε hf ht htc) ?_ h
  rw [neg_add_cancel, abs_zero]; exact hR

/-! ## Curve facts -/

/-- copy of `through_through` of `N77_3FinSpa` -/
theorem through_through {c : Curve} {A B : Set Sph} (hAB : A ⊆ B) : (c.through A).through B = c.through B := by
  have hTA := N15_3G1Cut.firstTime_mem c A
  have hTB := N15_3G1Cut.firstTime_mem c B
  have hle : c.firstTime B ≤ c.firstTime A := by
    refine le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_
    rcases hs with rfl | hs
    · exact hTB.2
    · exact N15_3G1Cut.firstTime_le hs.1 (hAB hs.2)
  have hTS := N15_3G1Cut.firstTime_mem (c.through A) B
  have e1 : (c.through A).through B = c.part 0 (c.firstTime A * (c.through A).firstTime B) := N1_1.part_part c hTA hTS
  rw [e1]
  show _ = c.part 0 (c.firstTime B)
  congr 1
  have hr : ∀ u ∈ unitInterval, (c.through A).run u = c.run (c.firstTime A * u) := fun u hu => N17_1Fin.part_run c hTA hu
  rcases hTA.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact le_antisymm hTB.1 (h0 ▸ hle)
  refine le_antisymm (le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_) ?_
  · rcases hs with rfl | hs
    · exact (unitInterval.mul_mem hTA hTS).2
    · rcases le_total s (c.firstTime A) with h1 | h1
      · have h2 : s / c.firstTime A ∈ unitInterval := ⟨div_nonneg hs.1.1 h0.le, (div_le_one h0).2 h1⟩
        have h3 := N15_3G1Cut.firstTime_le h2 (by rw [hr _ h2, mul_div_cancel₀ _ h0.ne']; exact hs.2)
        rw [le_div_iff₀ h0] at h3; linarith
      · exact (mul_le_of_le_one_right hTA.1 hTS.2).trans h1
  · rw [← div_le_iff₀' h0]
    refine le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_
    rcases hs with rfl | hs
    · exact (div_le_one h0).2 hle
    · rw [div_le_iff₀' h0]
      exact N15_3G1Cut.firstTime_le (unitInterval.mul_mem hTA hs.1) (by rw [← hr _ hs.1]; exact hs.2)

/-- a path stopped at the first visit of `A` stays in a closed set which holds its start and all of it off `A` -/
theorem through_trace_sub {c : Curve} {A K : Set Sph} (hK : IsClosed K) (h0 : c.start ∈ K) (h : c.trace ∩ Aᶜ ⊆ K) :
    (c.through A).trace ⊆ K := by
  have hT := N15_3G1Cut.firstTime_mem c A
  have e : (c.through A).trace = c.run '' Icc 0 (c.firstTime A) := N15_1.trace_part c le_rfl hT.1 hT.2
  rw [e]
  have hrc : Continuous fun t : ℝ => c.run t := N62_6Fin.run_c c
  have hin : ∀ t, 0 ≤ t → t < c.firstTime A → c.run t ∈ K := by
    intro t ht0 ht
    have htI : t ∈ unitInterval := ⟨ht0, ht.le.trans hT.2⟩
    exact h ⟨mem_image_of_mem _ htI, fun hA => absurd (N15_3G1Cut.firstTime_le htI hA) (not_le.2 ht)⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases hT.1.eq_or_lt with h1 | h1
  · have : t = 0 := le_antisymm (ht.2.trans h1.symm.le) ht.1
    rw [this]; exact h0
  have hcl : t ∈ closure (Ico 0 (c.firstTime A)) := by rw [closure_Ico h1.ne]; exact ht
  have h2 : MapsTo (fun t : ℝ => c.run t) (Ico 0 (c.firstTime A)) K := fun s hs => hin s hs.1 hs.2
  have h3 := h2.closure hrc
  rw [hK.closure_eq] at h3
  exact h3 hcl

/-! ## The line of `I` from its force mark, near that mark -/

/-- What the field of `I` knows: the edge lines from the force mark are simple, start at the force point, and near it are
given by a reader which does not depend on the line. -/
def ForceRead (p : PairParameters) (I : AnnularCut) (R : ∀ m : ℕ, Fld (halfDisc I.force (rad m)) → Curve)
    (h : Fld I.window) : Prop :=
  ∀ c ε : ℚ, EdgeOk p I true (c,ε,I.force) →
    (I.edgeLine p true c ε I.force h).Simple ∧ (I.edgeLine p true c ε I.force h).run 0 = I.start true ∧
      ∀ m, 2*rad m ≤ min ((ε:ℝ) - |I.force - c|) (gapOf I) →
        R m (restrictField (halfDisc I.force (rad m)) (I.edgeField p h c ε)) =
          (Classical.epsilon (I.EdgeVersion p true c ε I.force) (I.edgeField p h c ε)).through (openCap I.force (rad m))ᶜ

theorem win_mono {s t : Set ℂ} (h : s ⊆ t) : win s ≤ win t := interior_mono h

theorem halfDisc_sub {c c' ε ε' : ℝ} (h : ε' + |c' - c| ≤ ε) : halfDisc c' ε' ≤ halfDisc c ε := by
  refine win_mono fun ζ hζ => ⟨hζ.1, ?_⟩
  have h2 : ‖((c - c' : ℝ) : ℂ)‖ = |c' - c| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  calc ‖ζ + c‖ = ‖(ζ + c') + ((c - c' : ℝ) : ℂ)‖ := by push_cast; congr 1; ring
    _ ≤ ‖ζ + c'‖ + ‖((c - c' : ℝ) : ℂ)‖ := norm_add_le _ _
    _ < ε := by rw [h2]; linarith [hζ.2]

theorem openCap_sub {c c' ε ε' : ℝ} (h : ε' + |c' - c| ≤ ε) : openCap c' ε' ⊆ openCap c ε := by
  refine image_mono fun ζ hζ => ⟨hζ.1, ?_⟩
  have h2 : ‖((c - c' : ℝ) : ℂ)‖ = |c' - c| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  calc ‖ζ + c‖ = ‖(ζ + c') + ((c - c' : ℝ) : ℂ)‖ := by push_cast; congr 1; ring
    _ ≤ ‖ζ + c'‖ + ‖((c - c' : ℝ) : ℂ)‖ := norm_add_le _ _
    _ < ε := by rw [h2]; linarith [hζ.2]

set_option maxHeartbeats 1000000 in
theorem read_edge (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked)
    (hw : (word p).ready) (c ε : ℚ) (hok : EdgeOk p I true (c,ε,I.force)) (m : ℕ)
    (hm : 2*rad m ≤ min ((ε:ℝ) - |I.force - c|) (gapOf I))
    (F : Fld (halfDisc c ε) → Curve) (hV : I.EdgeVersion p true c ε I.force F)
    (R : Fld (halfDisc I.force (rad m)) → Curve) (hRm : Measurable R)
    (hR : ∀ᵐ h ∂(canon p (-I.force)).law, R (restrictField (halfDisc I.force (rad m)) h) =
      ((canon p (-I.force)).line p.q (-I.force) (pathAngle p true) h).through (openCap I.force (rad m))ᶜ) :
    ∀ᵐ h ∂I.gaussian p, R (restrictField (halfDisc I.force (rad m)) (I.edgeField p h c ε)) =
      (F (I.edgeField p h c ε)).through (openCap I.force (rad m))ᶜ := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hF := edgeFacts_marked p I hI
  have hok' := hok
  obtain ⟨hε, hεm, hfc, -, -⟩ := hok'
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hm1 : rad m + |I.force - c| ≤ (ε:ℝ) := by
    have := le_trans hm (min_le_left _ _)
    linarith [rad_pos m]
  set b := I.edgeSteps p c ε with hb
  have hbv : b.valid := (edgeSteps_spec p I c hε').1
  have htr : ∀ᵐ h ∂b.law, R (restrictField (halfDisc I.force (rad m)) h) =
      (b.line p.q (-I.force) (pathAngle p true) h).through (openCap I.force (rad m))ᶜ := by
    refine stopped_line_transfer hk (canon_valid p _) hbv (x := -I.force) (θ := pathAngle p true)
      (c := I.force) (ε := rad m) (fun t ht _ htc => ?_) ?_ ?_ hRm hR
    · exact (steps_near p I hε' hfc (lt_of_lt_of_le ht hm) htc).symm
    · rw [canon_word]; exact hw
    · rw [neg_add_cancel, abs_zero]; exact rad_pos m
  have hQ : ∀ᵐ h ∂b.law, (fun y : Fld (halfDisc c ε) =>
      R (restrictField (halfDisc I.force (rad m)) y) = (F y).through (openCap I.force (rad m))ᶜ)
      (restrictField (halfDisc c ε) h) := by
    filter_upwards [htr, hV.2] with h h1 h2
    show R (restrictField (halfDisc I.force (rad m)) (restrictField (halfDisc c ε) h)) =
      (F (restrictField (halfDisc c ε) h)).through (openCap I.force (rad m))ᶜ
    have hle : halfDisc c ε ≤ hWin := fun z hz =>
      (interior_subset hz : z ∈ {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + ((c:ℝ):ℂ)‖ < (ε:ℝ)}).1
    rw [IGBlueprint.Lib.N5_4.restrict_restrict (halfDisc_sub hm1) hle, h2, h1]
    exact (through_through (compl_subset_compl.2 (openCap_sub hm1))).symm
  refine edge_ae p I hF (m := (c:ℝ)) (R := (ε:ℝ)) (ρ := 2*ε) hε' (by linarith) hεm.le b hbv
    (G := (b.changes : Set ℝ)) b.changes.finite_toSet (fun t ht htc => ?_)
    (Q := fun y => R (restrictField (halfDisc I.force (rad m)) y) = (F y).through (openCap I.force (rad m))ᶜ) hQ
  rw [(edgeSteps_spec p I c hε').2 t htc]
  have h3 := abs_lt.1 ht
  have e : max ((c:ℝ)-2*ε) (min ((c:ℝ)+2*ε) (-t)) = -t := by
    rw [min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
  rw [e]

theorem read_exists (p : PairParameters) (hp : p.good) (I : AnnularCut) (hw : (word p).ready) (m : ℕ) :
    ∃ F : Fld (halfDisc I.force (rad m)) → Curve, Measurable F ∧
      ∀ᵐ h ∂(canon p (-I.force)).law, F (restrictField (halfDisc I.force (rad m)) h) =
        ((canon p (-I.force)).line p.q (-I.force) (pathAngle p true) h).through (openCap I.force (rad m))ᶜ := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  refine exists_stopped_line_reader hk (canon_valid p _) (-I.force) (pathAngle p true) I.force (rad m) ?_ ?_
  · rw [canon_word]; exact hw
  · rw [neg_add_cancel, abs_zero]; exact rad_pos m

theorem read_stopped (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked)
    (hw : (word p).ready) (R : ∀ m : ℕ, Fld (halfDisc I.force (rad m)) → Curve) (hRm : ∀ m, Measurable (R m))
    (hR : ∀ m, ∀ᵐ h ∂(canon p (-I.force)).law, R m (restrictField (halfDisc I.force (rad m)) h) =
        ((canon p (-I.force)).line p.q (-I.force) (pathAngle p true) h).through (openCap I.force (rad m))ᶜ) :
    ∀ᵐ h ∂I.gaussian p, ∀ c ε : ℚ, EdgeOk p I true (c,ε,I.force) → ∀ m : ℕ,
      2*rad m ≤ min ((ε:ℝ) - |I.force - c|) (gapOf I) →
        R m (restrictField (halfDisc I.force (rad m)) (I.edgeField p h c ε)) =
          (Classical.epsilon (I.EdgeVersion p true c ε I.force) (I.edgeField p h c ε)).through
            (openCap I.force (rad m))ᶜ := by
  rw [ae_all_iff]; intro c; rw [ae_all_iff]; intro ε
  by_cases hok : EdgeOk p I true (c,ε,I.force)
  swap
  · exact Eventually.of_forall fun h hc => absurd hc hok
  suffices ∀ᵐ h ∂I.gaussian p, ∀ m : ℕ, 2*rad m ≤ min ((ε:ℝ) - |I.force - c|) (gapOf I) →
      R m (restrictField (halfDisc I.force (rad m)) (I.edgeField p h c ε)) =
        (Classical.epsilon (I.EdgeVersion p true c ε I.force) (I.edgeField p h c ε)).through
          (openCap I.force (rad m))ᶜ from this.mono fun h hh _ => hh
  rw [ae_all_iff]; intro m
  by_cases hm : 2*rad m ≤ min ((ε:ℝ) - |I.force - c|) (gapOf I)
  swap
  · exact Eventually.of_forall fun h hc => absurd hc hm
  have hmem := (edgeWords p I hp true).member c ε I.force hok
  have hV : I.EdgeVersion p true c ε I.force (Classical.epsilon (I.EdgeVersion p true c ε I.force)) :=
    Classical.epsilon_spec hmem
  have H := read_edge p hp I hI hw c ε hok m hm _ hV (R m) (hRm m) (hR m)
  revert H
  generalize Classical.epsilon (I.EdgeVersion p true c ε I.force) = F
  intro H
  exact H.mono fun _ e _ => e

theorem read_I (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (hsep : I.separated)
    (hw : (word p).ready) :
    ∃ R : ∀ m : ℕ, Fld (halfDisc I.force (rad m)) → Curve, (∀ m, Measurable (R m)) ∧
      (∀ m, ∀ᵐ h ∂(canon p (-I.force)).law, R m (restrictField (halfDisc I.force (rad m)) h) =
        ((canon p (-I.force)).line p.q (-I.force) (pathAngle p true) h).through (openCap I.force (rad m))ᶜ) ∧
      ∀ᵐ h ∂I.gaussian p, ForceRead p I R h := by
  choose R hRm hR using read_exists p hp I hw
  refine ⟨R, hRm, hR, ?_⟩
  have hF := edgeFacts_marked p I hI
  have hlines := lines_ae_of_facts p I hp hF true
  have hsp := read_stopped p hp I hI hw R hRm hR
  filter_upwards [hlines, hsp] with h hl hs
  intro c ε hok
  have hy : I.startHeight true = I.force := rfl
  have hr : I.refOk p true (.inr (c,ε,I.startHeight true)) := by
    rw [hy]; exact hok
  have h1 := hl.1 _ hr
  have h2 := (hl.2.2 c ε c ε hr hr).1
  rw [hy] at h1 h2
  exact ⟨h1, h2, hs c ε hok⟩

end

end IGBlueprint.StartFree
