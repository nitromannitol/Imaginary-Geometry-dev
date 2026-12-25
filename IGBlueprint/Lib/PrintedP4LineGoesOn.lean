import IGBlueprint.Lib.PrintedP18Line
import IGBlueprint.Lib.PrintedP4BdryTipMain
import IGBlueprint.Lib.PrintedP4AnyRoot
import IGBlueprint.Lib.N4_6FutureMap

/-! # Existence: from its stop a line from the real line goes on as a flow line

The germ at the tip is the germ of a line which is stopped at times in order (`bdryTipFuture`). The
stops of `Lines` come in any order and allow interior lines of which nothing is drawn. For each
pattern of such pieces a new family of stops is built whose stops are in order, and which agrees
with the given one on the event that the pattern occurs. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (H)

variable {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A frame for a line whose stage is generated. -/
theorem exists_frame_line [IsProbabilityMeasure P] (S : Lines p q N Ω) (i : Fin p)
    (hk : flowing S.k)
    (hη : IsFlowLine S.k S.b.value S.b.changes (S.x i) (S.φ i) P S.h (S.η i) (S.ζ i)) :
    ∃ (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ), S.frame P i h' W ∧
      ∀ᵐ ω ∂P, (bdryStage (W ω) (S.η i ω) (S.ζ i ω) (S.x i)).generated := by
  have hη' := hη
  obtain ⟨h', F, W, VL, VR, B, hT, hC, hgen⟩ := hη'
  have hae := hC.1.2.2.2.2
  set W' : Ω → ℝ≥0 → ℝ := fun ω => heldDriver (fun t => W t ω) (S.ζ i ω) with hW'
  have hdr : ∀ᵐ ω ∂P, Continuous (W' ω) ∧ W' ω 0 = 0 ∧
      IsGeneratingTrace (W' ω) (S.ζ i ω) (fun t => S.η i ω t - S.x i) := by
    filter_upwards [hae, hgen,
      InteractingSLE.Theorem14.GW2JDetR7.ae_terminal_bad_prefix hk.1 hC.1] with ω hp hg hl
    obtain ⟨h1, h2⟩ := heldDriver_spec (w := fun t => W t ω) (ζ := S.ζ i ω) hp.1 hp.2.2.2.1
      fun T hT0 hTζ => by
        obtain ⟨w₀, vL₀, vR₀, hconv, -⟩ := hl T hT0 hTζ
        exact ⟨w₀, (continuous_fst.tendsto _).comp hconv⟩
    refine ⟨h1, h2, hg.1, hg.2.1, fun t ht => ?_⟩
    obtain ⟨r, htr, hrζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    have hcg : QuantumZipper.fwdHull (fun s : ℝ => W' ω s.toNNReal) t =
        QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω) t := by
      refine fwdHull_eq_of_eqOn_lt (r := (r : ℝ)) (by exact_mod_cast htr) t.2 fun s hs => ?_
      have hsr : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hs.2
      exact if_pos (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hsr) hrζ)
    rw [hcg]
    exact hg.2.2 t ht
  refine ⟨h', W', ⟨hT, hdr⟩, ?_⟩
  filter_upwards [hdr, BdryTip.ae_bdry_base P S.k hk S.b S.h (S.x i) (S.φ i) (S.η i) (S.ζ i) hη]
    with ω h1 h2
  exact (h2.2.2 (W' ω) h1.2.2).1

/-- The future of a generated line, read in its own chart, is carried by some curve. -/
theorem exists_lifted {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {s : ℝ≥0} (hs0 : 0 < s) (hs : (s : ℝ≥0∞) < a.life) :
    ∃ c : Curve, c.start = pt 0 ∧ c.trace ⊆ closure half ∧ c.map (a.zipChart s) = a.future s := by
  have hbW : (N62_4.futureStage a s).W = fun u => a.W (s + u) - a.W s := by
    simp only [N62_4.futureStage, N62_4.futureDrive, StageLaw.reg_eq hW]
  have hb := BdryTip.futureStage_generated hg hW h0 hs
  have hbc : Continuous (N62_4.futureStage a s).W := by
    rw [hbW]; exact (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hb0 : (N62_4.futureStage a s).W 0 = 0 := by rw [hbW]; simp
  refine ⟨(N62_4.futureStage a s).path, ?_, ?_, ?_⟩
  · rw [N4_3Start.path_start hb]
    show pt ((0 : ℝ) : ℂ) = pt 0
    rw [Complex.ofReal_zero]
  · rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb)]
    exact N3_2.trace_raw hb
  · exact (N4_6FutureMap.future_eq_map hg hb hW hbc h0 hb0 hs0 hs rfl
      fun u _ => congrFun hbW u).symm

/-! ### The new family of stops -/

noncomputable section

namespace Order

variable (S : Lines p q N Ω) (i₀ : Fin p) (B E : Finset (Fin N)) (n : ℕ)

/-- An interior piece of which nothing is drawn: it becomes a piece of the studied line, stopped at
its start. -/
def dummy (m : Fin N) : Prop := (S.ξ m).isRight = true ∧ m ∈ B

/-- The line of a new piece. -/
def line' (m : Fin N) : Fin p ⊕ Fin q := if dummy S B m then .inl i₀ else S.ξ m

/-- The pattern of the piece `m`. -/
def good (m : Fin N) (r : Fin N → EReal) : Prop :=
  (S.ξ m).isRight = true →
    if m ∈ B then r m = ⊥
    else if m ∈ E then r m = ⊤
    else (((-(n : ℝ)) : ℝ) : EReal) ≤ r m ∧ r m ≤ ((n : ℝ) : EReal)

/-- The pattern holds for all pieces up to `m`. -/
def upto (m : Fin N) (r : Fin N → EReal) : Prop := ∀ k ≤ m, good S B E n k r

def stopB (m : Fin N) (ω : Ω) : ℝ≥0∞ :=
  if upto S B E n m (fun k => S.ρ k ω) then (if dummy S B m then 0 else S.σ m ω) else 0

/-- The earlier pieces of the same new line, the piece itself included. -/
def same (m : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun k => k ≤ m ∧ line' S i₀ B k = line' S i₀ B m

/-- The new stops of the lines from the real line: running maxima. -/
def σn (m : Fin N) (ω : Ω) : ℝ≥0∞ := (same S i₀ B m).sup fun k => stopB S B E n k ω

def stopI (m : Fin N) (ω : Ω) : ℝ :=
  if upto S B E n m (fun k => S.ρ k ω) then (S.ρ m ω).toReal else (n : ℝ) + 1

def sameI (m : Fin N) : Finset (Fin N) := (same S i₀ B m).filter fun k => k ∉ E

/-- The new stops of the interior lines. -/
def ρn (m : Fin N) (ω : Ω) : ℝ :=
  if h : (sameI S i₀ B E m).Nonempty then (sameI S i₀ B E m).sup' h fun k => stopI S B E n k ω
  else 0

def wh (m : Fin N) : Bool := decide (m ∈ E)

theorem mem_same {m k : Fin N} :
    k ∈ same S i₀ B m ↔ k ≤ m ∧ line' S i₀ B k = line' S i₀ B m := by
  simp [same]

theorem self_mem_same (m : Fin N) : m ∈ same S i₀ B m := (mem_same S i₀ B).2 ⟨le_rfl, rfl⟩

theorem same_mono {j l : Fin N} (h : j < l) (e : line' S i₀ B j = line' S i₀ B l) :
    same S i₀ B j ⊆ same S i₀ B l := fun k hk => by
  rw [mem_same] at hk ⊢
  exact ⟨hk.1.trans h.le, hk.2.trans e⟩

theorem line'_inl {m : Fin N} {i : Fin p} (h : line' S i₀ B m = .inl i) (hd : ¬ dummy S B m) :
    S.ξ m = .inl i := by
  unfold line' at h
  rwa [if_neg hd] at h

theorem line'_inr {m : Fin N} {a : Fin q} (h : line' S i₀ B m = .inr a) :
    S.ξ m = .inr a ∧ m ∉ B := by
  unfold line' at h
  split_ifs at h with hd
  refine ⟨h, fun hm => hd ⟨?_, hm⟩⟩
  rw [h]; rfl

theorem sameI_spec {m l : Fin N} {a : Fin q} (hl : line' S i₀ B l = .inr a)
    (hm : m ∈ sameI S i₀ B E l) : m ≤ l ∧ S.ξ m = .inr a ∧ m ∉ B ∧ m ∉ E := by
  simp only [sameI, Finset.mem_filter, mem_same] at hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  obtain ⟨h4, h5⟩ := line'_inr S i₀ B (h2.trans hl)
  exact ⟨h1, h4, h5, h3⟩

theorem self_mem_sameI {l : Fin N} (hl : l ∉ E) : l ∈ sameI S i₀ B E l :=
  Finset.mem_filter.2 ⟨self_mem_same S i₀ B l, hl⟩

theorem ρn_eq {l : Fin N} (hl : l ∉ E) (ω : Ω) :
    ρn S i₀ B E n l ω = (sameI S i₀ B E l).sup' ⟨l, self_mem_sameI S i₀ B E hl⟩
      fun k => stopI S B E n k ω := by
  unfold ρn
  exact dif_pos _

theorem good_range {k : Fin N} {r : Fin N → EReal} {a : Fin q} (hk : S.ξ k = .inr a) (hB : k ∉ B)
    (hE : k ∉ E) : good S B E n k r ↔
      (((-(n : ℝ)) : ℝ) : EReal) ≤ r k ∧ r k ≤ ((n : ℝ) : EReal) := by
  unfold good
  rw [if_neg hB, if_neg hE, hk]
  simp

theorem real_of_range {r : EReal} (h : (((-(n : ℝ)) : ℝ) : EReal) ≤ r ∧ r ≤ ((n : ℝ) : EReal)) :
    (r.toReal : EReal) = r ∧ -(n : ℝ) ≤ r.toReal ∧ r.toReal ≤ n := by
  have hb : r ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h.1
  have ht : r ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h.2
  have e := EReal.coe_toReal ht hb
  refine ⟨e, ?_, ?_⟩
  · have := h.1
    rw [← e] at this
    exact_mod_cast this
  · have := h.2
    rw [← e] at this
    exact_mod_cast this

/-! ### Measurability -/

theorem measurableSet_good (m : Fin N) : MeasurableSet {r : Fin N → EReal | good S B E n m r} := by
  have hm : Measurable fun r : Fin N → EReal => r m := measurable_pi_apply m
  unfold good
  by_cases h1 : (S.ξ m).isRight = true
  · simp only [h1, forall_const]
    by_cases h2 : m ∈ B
    · simp only [if_pos h2]
      exact hm (measurableSet_singleton _)
    by_cases h3 : m ∈ E
    · simp only [if_neg h2, if_pos h3]
      exact hm (measurableSet_singleton _)
    simp only [if_neg h2, if_neg h3]
    exact hm measurableSet_Icc
  · simp [h1]

theorem measurableSet_upto (m : Fin N) : MeasurableSet {r : Fin N → EReal | upto S B E n m r} := by
  unfold upto
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_good S B E n k

theorem aemeasurable_stopB (hρ : ∀ j, AEMeasurable (S.ρ j) P) (m : Fin N)
    (hσ : AEMeasurable (S.σ m) P) : AEMeasurable (stopB S B E n m) P := by
  have hr : AEMeasurable (fun ω k => S.ρ k ω) P := aemeasurable_pi_iff.2 hρ
  have hF : Measurable fun y : (Fin N → EReal) × ℝ≥0∞ =>
      if upto S B E n m y.1 then (if dummy S B m then (0 : ℝ≥0∞) else y.2) else 0 := by
    refine Measurable.ite (measurable_fst (measurableSet_upto S B E n m)) ?_ measurable_const
    by_cases hd : dummy S B m
    · simp only [if_pos hd]; exact measurable_const
    · simp only [if_neg hd]; exact measurable_snd
  exact hF.comp_aemeasurable (hr.prodMk hσ)

theorem aemeasurable_stopI (hρ : ∀ j, AEMeasurable (S.ρ j) P) (m : Fin N) :
    AEMeasurable (stopI S B E n m) P := by
  have hr : AEMeasurable (fun ω k => S.ρ k ω) P := aemeasurable_pi_iff.2 hρ
  have hF : Measurable fun r : Fin N → EReal =>
      if upto S B E n m r then (r m).toReal else (n : ℝ) + 1 :=
    Measurable.ite (measurableSet_upto S B E n m)
      (measurable_ereal_toReal.comp (measurable_pi_apply m)) measurable_const
  exact hF.comp_aemeasurable hr

theorem aemeasurable_σn (hρ : ∀ j, AEMeasurable (S.ρ j) P) (hσ : ∀ j, AEMeasurable (S.σ j) P)
    (m : Fin N) : AEMeasurable (σn S i₀ B E n m) P := by
  unfold σn
  simp only [Finset.sup_eq_iSup]
  exact AEMeasurable.iSup fun k => AEMeasurable.iSup fun _ =>
    aemeasurable_stopB S B E n hρ k (hσ k)

theorem aemeasurable_ρn (hρ : ∀ j, AEMeasurable (S.ρ j) P) (m : Fin N) :
    AEMeasurable (ρn S i₀ B E n m) P := by
  by_cases h : (sameI S i₀ B E m).Nonempty
  · have e : ρn S i₀ B E n m =
        (sameI S i₀ B E m).sup' h (fun k => stopI S B E n k) := by
      funext ω
      unfold ρn
      rw [dif_pos h, Finset.sup'_apply]
    rw [e]
    exact Finset.sup'_induction (p := fun f => AEMeasurable f P) h _
      (fun a ha b hb => ha.sup' hb) fun k _ => aemeasurable_stopI S B E n hρ k
  · have e : ρn S i₀ B E n m = fun _ => 0 := funext fun ω => dif_neg h
    rw [e]; exact aemeasurable_const

/-! ### The new record and the recovery of the given one -/

/-- An entry of the new record. -/
abbrev New : Type := (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))

def toEnt : New → Ent := Sum.map id (Prod.map Real.toEReal id)

theorem measurable_toEnt : Measurable toEnt :=
  measurable_id.sumMap (measurable_coe_real_ereal.prodMap measurable_id)

/-- The new record. -/
def new (m : Fin N) (ω : Ω) : New :=
  fullRec S.η S.ζ S.z S.γ S.k S.θ (line' S i₀ B) (σn S i₀ B E n) (ρn S i₀ B E n) (wh E) m ω

theorem new_inl {m : Fin N} {i : Fin p} (h : line' S i₀ B m = .inl i) (ω : Ω) :
    new S i₀ B E n m ω = .inl (σn S i₀ B E n m ω,
      linePast (S.η i) (S.ζ i) (σn S i₀ B E n m ω) ω) := by
  unfold new fullRec
  rw [h]; rfl

theorem new_inr {m : Fin N} {a : Fin q} (h : line' S i₀ B m = .inr a) (ω : Ω) :
    new S i₀ B E n m ω = .inr (if m ∈ E then (0, rayWhole (S.z a) (S.γ a) S.k (S.θ a) ω)
      else (ρn S i₀ B E n m ω,
        rayPast (S.z a) (S.γ a) S.k (S.θ a) (ρn S i₀ B E n m ω) ω)) := by
  unfold new fullRec wh
  rw [h]
  simp only [Sum.elim_inr, decide_eq_true_eq]

/-- Entries rebuilt one after another from the earlier rebuilt entries. -/
def rebuild (V : (j : Fin N) → ({l : Fin N // l < j} → Ent) × Ent → Ent) (x : Fin N → Ent) :
    Fin N → Ent :=
  wellFounded_lt.fix fun j ih => V j (fun l : {l : Fin N // l < j} => ih l.1 l.2, x j)

theorem rebuild_eq (V : (j : Fin N) → ({l : Fin N // l < j} → Ent) × Ent → Ent)
    (x : Fin N → Ent) (j : Fin N) :
    rebuild V x j = V j (fun l => rebuild V x l.1, x j) :=
  wellFounded_lt.fix_eq _ j

theorem measurable_rebuild (V : (j : Fin N) → ({l : Fin N // l < j} → Ent) × Ent → Ent)
    (hV : ∀ j, Measurable (V j)) (j : Fin N) : Measurable fun x => rebuild V x j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    simp only [rebuild_eq V _ j]
    exact (hV j).comp ((measurable_pi_iff.2 fun l : {l : Fin N // l < j} => ih l.1 l.2).prodMk
      (measurable_pi_apply j))

theorem rebuild_congr (V : (j : Fin N) → ({l : Fin N // l < j} → Ent) × Ent → Ent)
    (x y : Fin N → Ent) (j : Fin N) (h : ∀ l ≤ j, x l = y l) : rebuild V x j = rebuild V y j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [rebuild_eq V x j, rebuild_eq V y j, h j le_rfl]
    congr 2
    funext l
    exact ih l.1 l.2 fun m hm => h m (hm.trans l.2.le)

/-- The new pieces before `j`, continued by a constant. -/
def ext (j : Fin N) (b : {l : Fin N // l < j} → New) (k : Fin N) : New :=
  if h : k < j then b ⟨k, h⟩ else .inl (0, (0, 0))

theorem measurable_ext (j : Fin N) : Measurable (ext j) := by
  refine measurable_pi_iff.2 fun k => ?_
  unfold ext
  by_cases h : k < j
  · simp only [dif_pos h]; exact measurable_pi_apply _
  · simp only [dif_neg h]; exact measurable_const

/-- The rebuilt entry `k`, read from the new pieces before `j`. -/
def old (V : (j : Fin N) → ({l : Fin N // l < j} → Ent) × Ent → Ent) (j : Fin N)
    (b : {l : Fin N // l < j} → New) (k : Fin N) : Ent :=
  rebuild V (fun l => toEnt (ext j b l)) k

theorem measurable_old (V : (j : Fin N) → ({l : Fin N // l < j} → Ent) × Ent → Ent)
    (hV : ∀ j, Measurable (V j)) (j k : Fin N) : Measurable fun b => old V j b k :=
  (measurable_rebuild V hV k).comp (measurable_pi_iff.2 fun l =>
    measurable_toEnt.comp ((measurable_pi_apply l).comp (measurable_ext j)))

theorem old_eq (V : (j : Fin N) → ({l : Fin N // l < j} → Ent) × Ent → Ent) (j k : Fin N)
    (hk : k < j) (ω : Ω) :
    old V j (fun l => new S i₀ B E n l.1 ω) k =
      rebuild V (fun l => toEnt (new S i₀ B E n l ω)) k := by
  refine rebuild_congr V _ _ k fun l hl => ?_
  have h : l < j := lt_of_le_of_lt hl hk
  simp only [ext, dif_pos h]

/-! ### The stopping times of the new family -/

/-- **Both properties of stopping times pass to the new family.** -/
theorem known_new [IsProbabilityMeasure P] (hL : S.legal (fun _ _ _ => True) P) :
    (∀ l i, line' S i₀ B l = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => ((fun m : {m : Fin N // m < l} => new S i₀ B E n m.1 ω),
        linePast (S.η i) (S.ζ i) t ω))) {ω | σn S i₀ B E n l ω ≤ t}) ∧
    (∀ l a, line' S i₀ B l = .inr a → l ∉ E → ∀ t : ℝ, Known P
      (observed (fun ω => ((fun m : {m : Fin N // m < l} => new S i₀ B E n m.1 ω),
        rayPast (S.z a) (S.γ a) S.k (S.θ a) t ω))) {ω | ρn S i₀ B E n l ω ≤ t}) := by
  obtain ⟨hk, hb, -, -, hη, hγ, -, -, hm, -, hbot, hsl, hsr, -, -⟩ := hL
  have hcont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (S.η i ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ S.ζ i ω} :=
    fun i => ae_line_continuous (hη i)
  have hfine : ∀ a, ∀ᵐ ω ∂P, N28_2Fin.Fine (around hWin (S.z a)) (S.γ a ω) :=
    fun a => ae_ray_fine hk hb (hγ a)
  -- the sets of the given stopping properties
  have hCL : ∀ (m : Fin N) (i : Fin p), ∃ C : ℝ≥0∞ →
      Set (({l : Fin N // l < m} → Ent) × (ℝ≥0∞ × (ℚ≥0 → ℂ))), (∀ t, MeasurableSet (C t)) ∧
      (S.ξ m = .inl i → ∀ t, ∀ᵐ ω ∂P, S.σ m ω ≤ t ↔
        (S.before m ω, linePast (S.η i) (S.ζ i) t ω) ∈ C t) := by
    intro m i
    by_cases h : S.ξ m = .inl i
    · have := fun t => N21_2FinK.known_iff.1 (hsl m i h t)
      choose C hC hCa using this
      exact ⟨C, hC, fun _ => hCa⟩
    · exact ⟨fun _ => ∅, fun _ => .empty, fun h' => absurd h' h⟩
  have hCR : ∀ (m : Fin N) (a : Fin q), ∃ C : ℝ →
      Set (({l : Fin N // l < m} → Ent) × (ℚ → ℂ)), (∀ t, MeasurableSet (C t)) ∧
      (S.ξ m = .inr a → ∀ t : ℝ, ∀ᵐ ω ∂P, S.ρ m ω ≤ (t : EReal) ↔
        (S.before m ω, rayPast (S.z a) (S.γ a) S.k (S.θ a) t ω) ∈ C t) := by
    intro m a
    by_cases h : S.ξ m = .inr a
    · have := fun t => N21_2FinK.known_iff.1 (hsr m a h t)
      choose C hC hCa using this
      exact ⟨C, hC, fun _ => hCa⟩
    · exact ⟨fun _ => ∅, fun _ => .empty, fun h' => absurd h' h⟩
  have hCB : ∀ (m : Fin N), ∃ C : Set ({l : Fin N // l < m} → Ent), MeasurableSet C ∧
      ((S.ξ m).isRight = true → ∀ᵐ ω ∂P, S.ρ m ω = ⊥ ↔ S.before m ω ∈ C) := by
    intro m
    rcases h : S.ξ m with i | a
    · exact ⟨∅, .empty, fun h' => by simp at h'⟩
    · obtain ⟨C, hC, hCa⟩ := N21_2FinK.known_iff.1 (hbot m a h)
      exact ⟨C, hC, fun _ => hCa⟩
  choose CL hCLm hCLa using hCL
  choose CR hCRm hCRa using hCR
  choose CB hCBm hCBa using hCB
  -- the recovery of one entry
  have hV : ∀ m : Fin N, ∃ V : ({l : Fin N // l < m} → Ent) × Ent → Ent, Measurable V ∧
      ∀ᵐ ω ∂P, upto S B E n m (fun k => S.ρ k ω) →
        V (S.before m ω, toEnt (new S i₀ B E n m ω)) = S.shows m ω := by
    intro m
    rcases hj : S.ξ m with i | a
    · have hd : ¬ dummy S B m := fun h => by
        have := h.1; rw [hj] at this; simp at this
      have hline : line' S i₀ B m = .inl i := by unfold line'; rw [if_neg hd, hj]
      let C : ℚ≥0 → Set (({l : Fin N // l < m} → Ent) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) :=
        fun t => CL m i ((t : ℝ≥0) : ℝ≥0∞)
      refine ⟨backL C, measurable_backL C fun t => hCLm _ _ _, ?_⟩
      filter_upwards [ae_all_iff.2 fun t : ℚ≥0 => hCLa m i hj ((t : ℝ≥0) : ℝ≥0∞), hcont i]
        with ω h1 h2 hu
      have hs : S.shows m ω =
          .inl (S.σ m ω, linePast (S.η i) (S.ζ i) (S.σ m ω) ω) := by
        unfold Lines.shows; rw [hj]; rfl
      have hle : S.σ m ω ≤ σn S i₀ B E n m ω := by
        have e : stopB S B E n m ω = S.σ m ω := by
          unfold stopB; rw [if_pos hu, if_neg hd]
        rw [← e]
        exact Finset.le_sup (f := fun k => stopB S B E n k ω) (self_mem_same S i₀ B m)
      rw [new_inl S i₀ B E n hline, hs]
      exact backL_eq (S.η i) (S.ζ i) ω h2 C _ _ _ hle h1
    have hright : (S.ξ m).isRight = true := by rw [hj]; rfl
    by_cases hmB : m ∈ B
    · refine ⟨fun _ => .inr (⊥, 0), measurable_const, Eventually.of_forall fun ω hu => ?_⟩
      have h1 : S.ρ m ω = ⊥ := by
        have := hu m le_rfl hright
        rwa [if_pos hmB] at this
      unfold Lines.shows
      rw [hj]
      simp [h1]
    have hd : ¬ dummy S B m := fun h => hmB h.2
    have hline : line' S i₀ B m = .inr a := by unfold line'; rw [if_neg hd, hj]
    by_cases hmE : m ∈ E
    · refine ⟨fun y => .inr (⊤, (getR y.2).2), ?_, Eventually.of_forall fun ω hu => ?_⟩
      · exact measurable_inr.comp (measurable_const.prodMk (measurable_getR.comp measurable_snd).snd)
      have h1 : S.ρ m ω = ⊤ := by
        have := hu m le_rfl hright
        rwa [if_neg hmB, if_pos hmE] at this
      rw [new_inr S i₀ B E n hline, if_pos hmE]
      unfold Lines.shows
      rw [hj]
      simp [h1, toEnt, getR]
    let C : ℚ → Set (({l : Fin N // l < m} → Ent) × (ℚ → ℂ)) := fun t => CR m a (t : ℝ)
    refine ⟨backR C, measurable_backR C fun t => hCRm _ _ _, ?_⟩
    filter_upwards [ae_all_iff.2 fun t : ℚ => hCRa m a hj (t : ℝ), hfine a] with ω h1 h2 hu
    have hg := (good_range S B E n hj hmB hmE).1 (hu m le_rfl)
    obtain ⟨e, -, -⟩ := real_of_range n hg
    have hle : S.ρ m ω ≤ ((ρn S i₀ B E n m ω : ℝ) : EReal) := by
      rw [← e, EReal.coe_le_coe_iff, ρn_eq S i₀ B E n hmE]
      have e' : stopI S B E n m ω = (S.ρ m ω).toReal := by unfold stopI; rw [if_pos hu]
      rw [← e']
      exact Finset.le_sup' (fun k => stopI S B E n k ω) (self_mem_sameI S i₀ B E hmE)
    have hn : toEnt (new S i₀ B E n m ω) = .inr (((ρn S i₀ B E n m ω : ℝ) : EReal),
        rayLog (S.z a) (S.γ a) S.k (S.θ a) ((ρn S i₀ B E n m ω : ℝ) : EReal) ω) := by
      rw [new_inr S i₀ B E n hline, if_neg hmE]
      simp [toEnt, rayLog]
    have hs : S.shows m ω =
        .inr (S.ρ m ω, rayLog (S.z a) (S.γ a) S.k (S.θ a) (S.ρ m ω) ω) := by
      unfold Lines.shows rayLog; rw [hj]; rfl
    rw [hn, hs]
    exact backR_eq (S.z a) (S.γ a) S.k (S.θ a) ω h2 C _ _ _ hle h1
  choose V hVm hVa using hV
  -- the test of one piece, read from the new pieces
  let test : (m : Fin N) → ({l : Fin N // l < m} → Ent) → New → Prop := fun m x y =>
    (S.ξ m).isRight = true →
      if m ∈ B then x ∈ CB m
      else if m ∈ E then ∀ a, S.ξ m = .inr a → ∀ t : ℕ, (x, cutR (t : ℝ) (getR (toEnt y)).2) ∉ CR m a t
      else (getR (toEnt y)).1 ≤ ((n : ℝ) : EReal)
  have htest : ∀ m : Fin N, ∀ (j : Fin N) (hm : m < j), MeasurableSet
      {c : {l : Fin N // l < j} → New |
        test m (fun l => old V j c l.1) (c ⟨m, hm⟩)} := by
    intro m j hm
    have hx : Measurable fun c : {l : Fin N // l < j} → New =>
        fun l : {l : Fin N // l < m} => old V j c l.1 :=
      measurable_pi_iff.2 fun l => measurable_old V hVm j l.1
    have hy : Measurable fun c : {l : Fin N // l < j} → New => getR (toEnt (c ⟨m, hm⟩)) :=
      measurable_getR.comp (measurable_toEnt.comp (measurable_pi_apply _))
    by_cases h1 : (S.ξ m).isRight = true
    swap
    · simp [test, h1]
    by_cases h2 : m ∈ B
    · simp only [test, h1, forall_const, if_pos h2]
      exact hx (hCBm m)
    by_cases h3 : m ∈ E
    · simp only [test, h1, forall_const, if_neg h2, if_pos h3, setOf_forall]
      refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun t => ?_
      have hc : Measurable fun c : {l : Fin N // l < j} → New =>
          cutR (t : ℝ) (getR (toEnt (c ⟨m, hm⟩))).2 :=
        measurable_cutR.comp (measurable_const.prodMk hy.snd)
      exact ((hx.prodMk hc) (hCRm m a t)).compl
    simp only [test, h1, forall_const, if_neg h2, if_neg h3]
    exact hy.fst measurableSet_Iic
  -- the test says what the pattern says
  have hone : ∀ m : Fin N, ∀ᵐ ω ∂P, (∀ k < m, good S B E n k (fun k => S.ρ k ω)) →
      (test m (S.before m ω) (new S i₀ B E n m ω) ↔ good S B E n m (fun k => S.ρ k ω)) := by
    intro m
    rcases hj : S.ξ m with i | a
    · refine Eventually.of_forall fun ω _ => ?_
      simp [test, good, hj]
    have hright : (S.ξ m).isRight = true := by rw [hj]; rfl
    by_cases hmB : m ∈ B
    · filter_upwards [hCBa m hright] with ω h1 _
      simp only [test, good, hright, forall_const, if_pos hmB]
      exact h1.symm
    have hd : ¬ dummy S B m := fun h => hmB h.2
    have hline : line' S i₀ B m = .inr a := by unfold line'; rw [if_neg hd, hj]
    by_cases hmE : m ∈ E
    · filter_upwards [ae_all_iff.2 fun t : ℕ => hCRa m a hj (t : ℝ), hfine a] with ω h1 h2 _
      simp only [test, good, hright, forall_const, if_neg hmB, if_pos hmE]
      have hy : (getR (toEnt (new S i₀ B E n m ω))).2 =
          rayLog (S.z a) (S.γ a) S.k (S.θ a) ⊤ ω := by
        rw [new_inr S i₀ B E n hline, if_pos hmE]
        simp [toEnt, getR, rayLog]
      have hc : ∀ t : ℕ, cutR (t : ℝ) (getR (toEnt (new S i₀ B E n m ω))).2 =
          rayPast (S.z a) (S.γ a) S.k (S.θ a) t ω := fun t => by
        rw [hy]
        exact cutR_rayLog (S.z a) (S.γ a) S.k (S.θ a) ω h2 _ _ (EReal.coe_lt_top _)
      constructor
      · intro h
        by_contra hne
        have hb : ∃ t : ℕ, S.ρ m ω ≤ ((t : ℝ) : EReal) := by
          induction hr : S.ρ m ω using EReal.rec with
          | bot => exact ⟨0, bot_le⟩
          | coe r =>
            obtain ⟨t, ht⟩ := exists_nat_ge r
            exact ⟨t, EReal.coe_le_coe_iff.2 ht⟩
          | top => exact absurd hr hne
        obtain ⟨t, ht⟩ := hb
        refine h a hj t ?_
        rw [hc t]
        exact (h1 t).1 ht
      · intro h a' ha' t hmem
        obtain rfl : a = a' := Sum.inr.inj (hj.symm.trans ha')
        rw [hc t] at hmem
        have := (h1 t).2 hmem
        rw [h] at this
        exact not_le.2 (EReal.coe_lt_top _) this
    refine Eventually.of_forall fun ω hbefore => ?_
    have hy : (getR (toEnt (new S i₀ B E n m ω))).1 = ((ρn S i₀ B E n m ω : ℝ) : EReal) := by
      rw [new_inr S i₀ B E n hline, if_neg hmE]
      simp [toEnt, getR]
    have e : test m (S.before m ω) (new S i₀ B E n m ω) ↔ ρn S i₀ B E n m ω ≤ n := by
      simp only [test, hright, forall_const, if_neg hmB, if_neg hmE]
      rw [hy, EReal.coe_le_coe_iff]
    rw [e, ρn_eq S i₀ B E n hmE]
    constructor
    · intro h
      by_contra hne
      have h1 : stopI S B E n m ω = (n : ℝ) + 1 := by
        unfold stopI
        rw [if_neg fun hu => hne (hu m le_rfl)]
      have h2 := (Finset.sup'_le_iff _ _).1 h m (self_mem_sameI S i₀ B E hmE)
      linarith
    · intro h
      refine (Finset.sup'_le_iff _ _).2 fun k hk => ?_
      obtain ⟨hkm, hξ, hkB, hkE⟩ := sameI_spec S i₀ B E hline hk
      have hu : upto S B E n k (fun k => S.ρ k ω) := fun l hl => by
        rcases (hl.trans hkm).lt_or_eq with h' | h'
        · exact hbefore l h'
        · exact h' ▸ h
      have hg := (good_range S B E n hξ hkB hkE).1 (hu k le_rfl)
      unfold stopI
      rw [if_pos hu]
      exact (real_of_range n hg).2.2
  -- all tests together
  have hall : ∀ᵐ ω ∂P,
      (∀ m, upto S B E n m (fun k => S.ρ k ω) →
        rebuild V (fun l => toEnt (new S i₀ B E n l ω)) m = S.shows m ω) ∧
      ∀ D : Fin N → Prop, (∀ j k, j < k → D k → D j) →
        ((∀ k, D k → test k (fun l => rebuild V (fun l => toEnt (new S i₀ B E n l ω)) l.1)
            (new S i₀ B E n k ω)) ↔ ∀ k, D k → good S B E n k (fun k => S.ρ k ω)) := by
    filter_upwards [ae_all_iff.2 hVa, ae_all_iff.2 hone] with ω h1 h2
    have hrec : ∀ m, upto S B E n m (fun k => S.ρ k ω) →
        rebuild V (fun l => toEnt (new S i₀ B E n l ω)) m = S.shows m ω := by
      intro m
      induction m using WellFoundedLT.induction with
      | ind m ih =>
        intro hu
        rw [rebuild_eq]
        have e : (fun l : {l : Fin N // l < m} =>
            rebuild V (fun l => toEnt (new S i₀ B E n l ω)) l.1) = S.before m ω := by
          funext l
          exact ih l.1 l.2 fun k hk => hu k (hk.trans l.2.le)
        rw [e]
        exact h1 m hu
    refine ⟨hrec, fun D hD => ?_⟩
    have hiff : ∀ k, (∀ j < k, good S B E n j (fun k => S.ρ k ω)) →
        (test k (fun l => rebuild V (fun l => toEnt (new S i₀ B E n l ω)) l.1)
          (new S i₀ B E n k ω) ↔ good S B E n k (fun k => S.ρ k ω)) := by
      intro k hk
      have e : (fun l : {l : Fin N // l < k} =>
          rebuild V (fun l => toEnt (new S i₀ B E n l ω)) l.1) = S.before k ω := by
        funext l
        exact hrec l.1 fun j hj => hk j (lt_of_le_of_lt hj l.2)
      rw [e]
      exact h2 k hk
    constructor
    · intro h k
      induction k using WellFoundedLT.induction with
      | ind k ih =>
        intro hk
        exact (hiff k fun j hj => ih j hj (hD j k hj hk)).1 (h k hk)
    · intro h k hk
      exact (hiff k fun j hj => h j (hD j k hj hk)).2 (h k hk)
  -- the sets for the new family
  refine ⟨fun l i hl t => ?_, fun l a hl hlE t => ?_⟩
  · refine N21_2FinK.known_iff.2 ⟨{c : ({m : Fin N // m < l} → New) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) |
      ∀ m ∈ same S i₀ B l, ¬ dummy S B m →
        (∀ (k : Fin N) (hk : k < l), k ≤ m → test k (fun j => old V l c.1 j.1) (c.1 ⟨k, hk⟩)) →
        (∀ hm : m < l, (getL (old V l c.1 m)).1 ≤ t) ∧
        (m = l → ((fun j : {j : Fin N // j < l} => old V l c.1 j.1), c.2) ∈ CL l i t)}, ?_, ?_⟩
    · simp only [setOf_forall]
      refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => ?_
      refine MeasurableSet.imp ?_ (MeasurableSet.inter ?_ ?_)
      · simp only [setOf_forall]
        exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
          MeasurableSet.iInter fun _ => measurable_fst (htest k l hk)
      · exact measurableSet_setOf.2 (Measurable.forall fun _ => measurableSet_setOf.1
          ((measurable_getL.comp ((measurable_old V hVm l m).comp measurable_fst)).fst
            measurableSet_Iic))
      · exact measurableSet_setOf.2 (Measurable.forall fun _ => measurableSet_setOf.1 (((measurable_pi_iff.2 fun j : {j : Fin N // j < l} =>
          (measurable_old V hVm l j.1).comp measurable_fst).prodMk measurable_snd) (hCLm _ _ _)))
    · have hsl' : ∀ᵐ ω ∂P, ¬ dummy S B l → (S.σ l ω ≤ t ↔
          (S.before l ω, linePast (S.η i) (S.ζ i) t ω) ∈ CL l i t) := by
        by_cases hd : dummy S B l
        · exact Eventually.of_forall fun ω h => absurd hd h
        · filter_upwards [hCLa l i (line'_inl S i₀ B hl hd) t] with ω h _
          exact h
      filter_upwards [hall, hsl'] with ω ⟨hrec, hD⟩ hsl'
      have hold : ∀ k < l, old V l (fun m => new S i₀ B E n m.1 ω) k =
          rebuild V (fun l => toEnt (new S i₀ B E n l ω)) k :=
        fun k hk => old_eq S i₀ B E n V l k hk ω
      have hx : (fun j : {j : Fin N // j < l} =>
          old V l (fun m => new S i₀ B E n m.1 ω) j.1) =
          fun j => rebuild V (fun l => toEnt (new S i₀ B E n l ω)) j.1 :=
        funext fun j => hold j.1 j.2
      show (σn S i₀ B E n l ω ≤ t) ↔ ∀ m ∈ same S i₀ B l, ¬ dummy S B m →
        (∀ (k : Fin N) (hk : k < l), k ≤ m →
          test k (fun j => old V l (fun m => new S i₀ B E n m.1 ω) j.1)
            (new S i₀ B E n k ω)) →
        (∀ hm : m < l, (getL (old V l (fun m => new S i₀ B E n m.1 ω) m)).1 ≤ t) ∧
        (m = l → ((fun j : {j : Fin N // j < l} => old V l (fun m => new S i₀ B E n m.1 ω) j.1),
          linePast (S.η i) (S.ζ i) t ω) ∈ CL l i t)
      rw [hx]
      unfold σn
      rw [Finset.sup_le_iff]
      refine forall₂_congr fun m hm => ?_
      obtain ⟨hml, hmline⟩ := (mem_same S i₀ B).1 hm
      by_cases hd : dummy S B m
      · simp [stopB, hd]
      have hξ : S.ξ m = .inl i := line'_inl S i₀ B (hmline.trans hl) hd
      have hgm : good S B E n m (fun k => S.ρ k ω) := fun h => by rw [hξ] at h; simp at h
      have htests : (∀ (k : Fin N) (hk : k < l), k ≤ m →
            test k (fun j => rebuild V (fun l => toEnt (new S i₀ B E n l ω)) j.1)
              (new S i₀ B E n k ω)) ↔ upto S B E n m (fun k => S.ρ k ω) := by
        have h := hD (fun k => k < l ∧ k ≤ m) fun j k hjk h => ⟨hjk.trans h.1, hjk.le.trans h.2⟩
        constructor
        · intro ht k hk
          rcases (hk.trans hml).lt_or_eq with h' | h'
          · exact h.1 (fun k hk => ht k hk.1 hk.2) k ⟨h', hk⟩
          · obtain rfl : k = m := le_antisymm hk (h' ▸ hml)
            exact hgm
        · intro hu k hk hkm
          exact h.2 (fun k hk => hu k hk.2) k ⟨hk, hkm⟩
      have htests' : (∀ (k : Fin N) (hk : k < l), k ≤ m →
            test k (fun j => old V l (fun m => new S i₀ B E n m.1 ω) j.1)
              (new S i₀ B E n k ω)) ↔ upto S B E n m (fun k => S.ρ k ω) := by
        refine Iff.trans (forall_congr' fun k => forall_congr' fun hk => ?_) htests
        rw [show (fun j : {j : Fin N // j < k} => old V l (fun m => new S i₀ B E n m.1 ω) j.1) =
          fun j => rebuild V (fun l => toEnt (new S i₀ B E n l ω)) j.1 from
          funext fun j => hold j.1 (j.2.trans hk)]
      rw [htests']
      have e : stopB S B E n m ω ≤ t ↔ (upto S B E n m (fun k => S.ρ k ω) → S.σ m ω ≤ t) := by
        unfold stopB
        by_cases hu : upto S B E n m (fun k => S.ρ k ω)
        · simp [hu, hd]
        · simp [hu]
      rw [e]
      simp only [hd, not_false_eq_true, forall_const]
      refine imp_congr_right fun hu => ?_
      rcases hml.lt_or_eq with h' | h'
      · have e1 : (getL (old V l (fun m => new S i₀ B E n m.1 ω) m)).1 = S.σ m ω := by
          rw [hold m h', hrec m hu]
          unfold Lines.shows
          rw [hξ]; rfl
        rw [e1]
        exact ⟨fun h => ⟨fun _ => h, fun e => absurd e h'.ne⟩, fun h => h.1 h'⟩
      · subst h'
        have e2 : (fun j : {j : Fin N // j < m} =>
            rebuild V (fun l => toEnt (new S i₀ B E n l ω)) j.1) = S.before m ω := by
          funext j
          exact hrec j.1 fun k hk => hu k (hk.trans j.2.le)
        rw [e2]
        exact ⟨fun h => ⟨fun h' => absurd h' (lt_irrefl _), fun _ => (hsl' hd).1 h⟩,
          fun h => (hsl' hd).2 (h.2 rfl)⟩
  · obtain ⟨hξl, hlB⟩ := line'_inr S i₀ B hl
    have hstop : ∀ ω k, k ∈ sameI S i₀ B E l →
        -(n : ℝ) ≤ stopI S B E n k ω ∧ stopI S B E n k ω ≤ n + 1 := by
      intro ω k hk
      obtain ⟨-, hξ, hkB, hkE⟩ := sameI_spec S i₀ B E hl hk
      unfold stopI
      split_ifs with hu
      · have h := real_of_range n ((good_range S B E n hξ hkB hkE).1 (hu k le_rfl))
        exact ⟨h.2.1, h.2.2.trans (by linarith)⟩
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        exact ⟨by linarith, le_rfl⟩
    have hself := self_mem_sameI S i₀ B E hlE
    by_cases h1 : (n : ℝ) + 1 ≤ t
    · refine ⟨univ, .univ, Eventually.of_forall fun ω => iff_of_true ?_ (mem_univ _)⟩
      show ρn S i₀ B E n l ω ≤ t
      rw [ρn_eq S i₀ B E n hlE]
      exact (Finset.sup'_le_iff _ _).2 fun k hk => (hstop ω k hk).2.trans h1
    by_cases h2 : t < -(n : ℝ)
    · refine ⟨∅, @MeasurableSet.empty _ (observed _),
        Eventually.of_forall fun ω => iff_of_false (fun h => ?_) (notMem_empty _)⟩
      replace h : ρn S i₀ B E n l ω ≤ t := h
      rw [ρn_eq S i₀ B E n hlE] at h
      have := (hstop ω l hself).1.trans ((Finset.sup'_le_iff _ _).1 h l hself)
      linarith
    push Not at h1 h2
    let cut : ℝ → (ℚ → ℂ) → ℚ → ℂ := fun s g => if s < t then cutR s g else g
    have hcutm : ∀ s, Measurable (cut s) := fun s => by
      by_cases h : s < t
      · have e : cut s = fun g => cutR s g := funext fun g => if_pos h
        rw [e]
        exact measurable_cutR.comp (measurable_const.prodMk measurable_id)
      · have e : cut s = id := funext fun g => if_neg h
        rw [e]; exact measurable_id
    have hcut : ∀ᵐ ω ∂P, ∀ s ≤ t, cut s (rayPast (S.z a) (S.γ a) S.k (S.θ a) t ω) =
        rayPast (S.z a) (S.γ a) S.k (S.θ a) s ω := by
      filter_upwards [hfine a] with ω h s hs
      by_cases h' : s < t
      · have e : rayLog (S.z a) (S.γ a) S.k (S.θ a) (t : EReal) ω =
            rayPast (S.z a) (S.γ a) S.k (S.θ a) t ω := by
          simp [rayLog]
        simp only [cut, if_pos h']
        rw [← e]
        exact cutR_rayLog (S.z a) (S.γ a) S.k (S.θ a) ω h _ _ (EReal.coe_lt_coe_iff.2 h')
      · obtain rfl : s = t := le_antisymm hs (not_lt.1 h')
        simp only [cut, if_neg h']
    refine N21_2FinK.known_iff.2 ⟨{c : ({m : Fin N // m < l} → New) × (ℚ → ℂ) |
      (∀ (k : Fin N) (hk : k < l), test k (fun j => old V l c.1 j.1) (c.1 ⟨k, hk⟩)) ∧
      (∀ m ∈ sameI S i₀ B E l, m < l → (getR (old V l c.1 m)).1 ≤ (t : EReal)) ∧
      ((fun j : {j : Fin N // j < l} => old V l c.1 j.1), cut (min t n) c.2) ∈ CR l a (min t n) ∧
      ∀ r : ℚ, (r : ℝ) < -n →
        ((fun j : {j : Fin N // j < l} => old V l c.1 j.1), cut r c.2) ∉ CR l a r}, ?_, ?_⟩
    · have hx : Measurable fun c : ({m : Fin N // m < l} → New) × (ℚ → ℂ) =>
          fun j : {j : Fin N // j < l} => old V l c.1 j.1 :=
        measurable_pi_iff.2 fun j => (measurable_old V hVm l j.1).comp measurable_fst
      simp only [setOf_and, setOf_forall]
      refine MeasurableSet.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
        measurable_fst (htest k l hk)) (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
      · refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun _ => ?_
        exact (measurable_getR.comp ((measurable_old V hVm l m).comp measurable_fst)).fst
          measurableSet_Iic
      · exact (hx.prodMk ((hcutm _).comp measurable_snd)) (hCRm _ _ _)
      · exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
          ((hx.prodMk ((hcutm _).comp measurable_snd)) (hCRm _ _ _)).compl
    · filter_upwards [hall, hcut, hCRa l a hξl (min t n),
        ae_all_iff.2 fun r : ℚ => hCRa l a hξl (r : ℝ)] with ω ⟨hrec, hD⟩ hcut hmin hq
      have hold : ∀ k < l, old V l (fun m => new S i₀ B E n m.1 ω) k =
          rebuild V (fun l => toEnt (new S i₀ B E n l ω)) k :=
        fun k hk => old_eq S i₀ B E n V l k hk ω
      have hx : (fun j : {j : Fin N // j < l} =>
          old V l (fun m => new S i₀ B E n m.1 ω) j.1) =
          fun j => rebuild V (fun l => toEnt (new S i₀ B E n l ω)) j.1 :=
        funext fun j => hold j.1 j.2
      show (ρn S i₀ B E n l ω ≤ t) ↔
        (∀ (k : Fin N) (hk : k < l),
          test k (fun j => old V l (fun m => new S i₀ B E n m.1 ω) j.1)
            (new S i₀ B E n k ω)) ∧
        (∀ m ∈ sameI S i₀ B E l, m < l →
          (getR (old V l (fun m => new S i₀ B E n m.1 ω) m)).1 ≤ (t : EReal)) ∧
        ((fun j : {j : Fin N // j < l} => old V l (fun m => new S i₀ B E n m.1 ω) j.1),
          cut (min t n) (rayPast (S.z a) (S.γ a) S.k (S.θ a) t ω)) ∈ CR l a (min t n) ∧
        ∀ r : ℚ, (r : ℝ) < -n →
          ((fun j : {j : Fin N // j < l} => old V l (fun m => new S i₀ B E n m.1 ω) j.1),
            cut r (rayPast (S.z a) (S.γ a) S.k (S.θ a) t ω)) ∉ CR l a r
      rw [hx]
      have htests : (∀ (k : Fin N) (_ : k < l),
            test k (fun j => rebuild V (fun l => toEnt (new S i₀ B E n l ω)) j.1)
              (new S i₀ B E n k ω)) ↔ ∀ k < l, good S B E n k (fun k => S.ρ k ω) :=
        hD (fun k => k < l) fun j k hjk h => hjk.trans h
      have htests' : (∀ (k : Fin N) (hk : k < l),
            test k (fun j => old V l (fun m => new S i₀ B E n m.1 ω) j.1)
              (new S i₀ B E n k ω)) ↔ ∀ k < l, good S B E n k (fun k => S.ρ k ω) := by
        refine Iff.trans (forall_congr' fun k => forall_congr' fun hk => ?_) htests
        rw [show (fun j : {j : Fin N // j < k} => old V l (fun m => new S i₀ B E n m.1 ω) j.1) =
          fun j => rebuild V (fun l => toEnt (new S i₀ B E n l ω)) j.1 from
          funext fun j => hold j.1 (j.2.trans hk)]
      rw [htests']
      -- the pattern up to `l`
      have hG : ρn S i₀ B E n l ω ≤ t ↔ upto S B E n l (fun k => S.ρ k ω) ∧
          ∀ m ∈ sameI S i₀ B E l, S.ρ m ω ≤ (t : EReal) := by
        rw [ρn_eq S i₀ B E n hlE]
        refine (Finset.sup'_le_iff _ _).trans ?_
        constructor
        · intro h
          have hu : upto S B E n l (fun k => S.ρ k ω) := by
            by_contra hne
            have := h l hself
            unfold stopI at this
            rw [if_neg hne] at this
            linarith
          refine ⟨hu, fun m hm => ?_⟩
          obtain ⟨hml, hξ, hmB, hmE⟩ := sameI_spec S i₀ B E hl hm
          have hum : upto S B E n m (fun k => S.ρ k ω) := fun k hk => hu k (hk.trans hml)
          have e := (real_of_range n ((good_range S B E n hξ hmB hmE).1 (hum m le_rfl))).1
          have := h m hm
          unfold stopI at this
          rw [if_pos hum] at this
          rw [← e]
          exact EReal.coe_le_coe_iff.2 this
        · rintro ⟨hu, h⟩ m hm
          obtain ⟨hml, hξ, hmB, hmE⟩ := sameI_spec S i₀ B E hl hm
          have hum : upto S B E n m (fun k => S.ρ k ω) := fun k hk => hu k (hk.trans hml)
          have e := (real_of_range n ((good_range S B E n hξ hmB hmE).1 (hum m le_rfl))).1
          have := h m hm
          rw [← e] at this
          unfold stopI
          rw [if_pos hum]
          exact EReal.coe_le_coe_iff.1 this
      by_cases hb : ∀ k < l, good S B E n k (fun k => S.ρ k ω)
      swap
      · exact iff_of_false (fun h => hb fun k hk => (hG.1 h).1 k hk.le) fun h => hb h.1
      have hbefore : (fun j : {j : Fin N // j < l} =>
          rebuild V (fun l => toEnt (new S i₀ B E n l ω)) j.1) = S.before l ω := by
        funext j
        exact hrec j.1 fun k hk => hb k (lt_of_le_of_lt hk j.2)
      rw [hbefore, hG]
      have e1 : ∀ m ∈ sameI S i₀ B E l, m < l →
          (getR (old V l (fun m => new S i₀ B E n m.1 ω) m)).1 = S.ρ m ω := by
        intro m hm hml
        obtain ⟨-, hξ, -, -⟩ := sameI_spec S i₀ B E hl hm
        rw [hold m hml, hrec m fun k hk => hb k (lt_of_le_of_lt hk hml)]
        unfold Lines.shows
        rw [hξ]; rfl
      have e2 : (S.before l ω, cut (min t n) (rayPast (S.z a) (S.γ a) S.k (S.θ a) t ω)) ∈
          CR l a (min t n) ↔ S.ρ l ω ≤ ((min t n : ℝ) : EReal) := by
        rw [hcut _ (min_le_left _ _)]
        exact hmin.symm
      have e3 : ∀ r : ℚ, (r : ℝ) < -n →
          ((S.before l ω, cut r (rayPast (S.z a) (S.γ a) S.k (S.θ a) t ω)) ∈ CR l a r ↔
            S.ρ l ω ≤ ((r : ℝ) : EReal)) := by
        intro r hr
        rw [hcut _ (hr.le.trans h2)]
        exact (hq r).symm
      have emin : ((min t n : ℝ) : EReal) = min (t : EReal) ((n : ℝ) : EReal) :=
        EReal.coe_strictMono.monotone.map_min
      constructor
      · rintro ⟨hu, h⟩
        have hg := (good_range S B E n hξl hlB hlE).1 (hu l le_rfl)
        refine ⟨hb, fun m hm hml => (e1 m hm hml).le.trans (h m hm),
          e2.2 (emin ▸ le_min (h l hself) hg.2), fun r hr hmem => ?_⟩
        have h3 := hg.1.trans ((e3 r hr).1 hmem)
        rw [EReal.coe_le_coe_iff] at h3
        linarith
      · rintro ⟨-, h1', h2', h3'⟩
        have hle := e2.1 h2'
        rw [emin, le_min_iff] at hle
        have hge : (((-(n : ℝ)) : ℝ) : EReal) ≤ S.ρ l ω := by
          by_contra hne
          obtain ⟨r, hr1, hr2⟩ := EReal.exists_rat_btwn_of_lt (not_le.1 hne)
          have hr : (r : ℝ) < -n := EReal.coe_lt_coe_iff.1 hr2
          exact h3' r hr ((e3 r hr).2 hr1.le)
        have hu : upto S B E n l (fun k => S.ρ k ω) := fun k hk => by
          rcases hk.lt_or_eq with h | h
          · exact hb k h
          · exact h ▸ (good_range S B E n hξl hlB hlE).2 ⟨hge, hle.2⟩
        refine ⟨hu, fun m hm => ?_⟩
        rcases (sameI_spec S i₀ B E hl hm).1.lt_or_eq with h | h
        · rw [← e1 m hm h]
          exact h1' m hm h
        · exact h ▸ hle.1

/-- **The germ at the tip** of a line at its stop, for stops in any order. -/
theorem ae_germ [IsProbabilityMeasure P] (hL : S.legal (fun _ _ _ => True) P) (h' : Ω → HField)
    (W : Ω → ℝ≥0 → ℝ) (hf : S.frame P i₀ h' W) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, S.lineTip i₀ ω s →
      bdryTipGerm S.k (bdryStage (W ω) (S.η i₀ ω) (S.ζ i₀ ω) (S.x i₀)) (S.x i₀) (h' ω)
        (H \ S.others (.inl i₀) ω) s := by
  have hL' := hL
  obtain ⟨hk, hb, h3, h4, h5, h6, -, -, h9, h10, -, -, -, -, -⟩ := hL'
  have hA : ∀ (B E : Finset (Fin N)) (n : ℕ), ∀ᵐ ω ∂P, ∀ j, line' S i₀ B j = .inl i₀ →
      (∀ l, j < l → line' S i₀ B l ≠ .inl i₀) →
      ∀ s : ℝ≥0, (s : ℝ≥0∞) = σn S i₀ B E n j ω → (s : ℝ≥0∞) < S.ζ i₀ ω → S.η i₀ ω s ∈ H →
        S.η i₀ ω s ∉ otherSeenBdry S.η S.z S.γ S.k S.θ (line' S i₀ B) (σn S i₀ B E n)
          (ρn S i₀ B E n) (wh E) i₀ ω →
        ∀ᶠ m : ℕ in atTop,
          ((bdryStage (W ω) (S.η i₀ ω) (S.ζ i₀ ω) (S.x i₀)).liftedFuture s).through
              (outerCircle ((1/2 : ℝ)^m)) =
            capGraph S.k (Word.bare, (1/2 : ℝ)^m, ⟨hCap (2*(1/2 : ℝ)^m),
              restrictField (hCap (2*(1/2 : ℝ)^m))
              ((bdryStage (W ω) (S.η i₀ ω) (S.ζ i₀ ω) (S.x i₀)).active S.k (h' ω) s)⟩) := by
    intro B E n
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : line' S i₀ B j = .inl i₀ ∧ ∀ l, j < l → line' S i₀ B l ≠ .inl i₀
    swap
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hj
    have hk' := known_new S i₀ B E n hL
    have hσζ : ∀ j i, line' S i₀ B j = .inl i → ∀ᵐ ω ∂P, σn S i₀ B E n j ω ≤ S.ζ i ω := by
      intro j i hji
      have h : ∀ k, ∀ᵐ ω ∂P, S.ξ k = .inl i → S.σ k ω ≤ S.ζ i ω := fun k => by
        by_cases hki : S.ξ k = .inl i
        · exact (h10 k i hki).mono fun ω h _ => h
        · exact Eventually.of_forall fun ω h => absurd h hki
      filter_upwards [ae_all_iff.2 h] with ω h
      refine Finset.sup_le fun k hk => ?_
      unfold stopB
      split_ifs with hu hd
      · exact zero_le
      · exact h k (line'_inl S i₀ B (((mem_same S i₀ B).1 hk).2.trans hji) hd)
      · exact zero_le
    have hwh : ∀ l, wh E l = false → l ∉ E := fun l h => by
      simpa only [wh, decide_eq_false_iff_not] using h
    filter_upwards [BdryTip.bdryTipFuture P S.k hk S.b hb S.h h3 h4 S.x S.φ S.z S.θ S.η S.ζ S.γ h5
      h6 (line' S i₀ B) (σn S i₀ B E n) (ρn S i₀ B E n) (wh E)
      (aemeasurable_σn S i₀ B E n (fun j => (h9 j).2) fun j => (h9 j).1)
      (aemeasurable_ρn S i₀ B E n fun j => (h9 j).2) hσζ hk'.1
      (fun l a h1 h2 => hk'.2 l a h1 (hwh l h2))
      (fun j l hjl e hwj hwl => Eventually.of_forall fun ω => by
        rw [ρn_eq S i₀ B E n (hwh j hwj), ρn_eq S i₀ B E n (hwh l hwl)]
        refine Finset.sup'_mono _ (fun k hk => ?_) _
        simp only [sameI, Finset.mem_filter] at hk ⊢
        exact ⟨same_mono S i₀ B hjl e hk.1, hk.2⟩)
      (fun j l i hjl h1 h2 => Eventually.of_forall fun ω =>
        Finset.sup_mono (same_mono S i₀ B hjl (h1.trans h2.symm)))
      j i₀ hj.1 hj.2 h' W hf.1 hf.2] with ω h _ _ using h
  filter_upwards [ae_all_iff.2 fun B => ae_all_iff.2 fun E => ae_all_iff.2 fun n => hA B E n, hf.2]
    with ω h hd s htip
  obtain ⟨⟨⟨j0, hj0, hs0⟩, hle⟩, hsζ, hsH, hsT⟩ := htip
  set B : Finset (Fin N) := Finset.univ.filter fun m => S.ρ m ω = ⊥ with hBdef
  set E : Finset (Fin N) := Finset.univ.filter fun m => S.ρ m ω = ⊤ with hEdef
  have hmB : ∀ m, m ∈ B ↔ S.ρ m ω = ⊥ := fun m => by simp [hBdef]
  have hmE : ∀ m, m ∈ E ↔ S.ρ m ω = ⊤ := fun m => by simp [hEdef]
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ m, |(S.ρ m ω).toReal|)
  have hgood : ∀ k, good S B E n k (fun k => S.ρ k ω) := by
    intro k _
    split_ifs with h1 h2
    · exact (hmB k).1 h1
    · exact (hmE k).1 h2
    have e := EReal.coe_toReal (mt (hmE k).2 h2) (mt (hmB k).2 h1)
    have hb' : |(S.ρ k ω).toReal| ≤ n :=
      (Finset.single_le_sum (f := fun m => |(S.ρ m ω).toReal|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)).trans hn
    obtain ⟨b1, b2⟩ := abs_le.1 hb'
    constructor
    · show _ ≤ S.ρ k ω
      rw [← e]; exact EReal.coe_le_coe_iff.2 b1
    · show S.ρ k ω ≤ _
      rw [← e]; exact EReal.coe_le_coe_iff.2 b2
  have hupto : ∀ m, upto S B E n m (fun k => S.ρ k ω) := fun _ k _ => hgood k
  have hnd : ∀ m (i : Fin p), S.ξ m = .inl i → ¬ dummy S B m := fun m i hm hd => by
    have := hd.1; rw [hm] at this; simp at this
  have hline : ∀ m, ¬ dummy S B m → line' S i₀ B m = S.ξ m := fun m hm => by
    unfold line'; rw [if_neg hm]
  have hj0' : line' S i₀ B j0 = .inl i₀ := (hline j0 (hnd j0 i₀ hj0)).trans hj0
  set F : Finset (Fin N) := Finset.univ.filter fun m => line' S i₀ B m = .inl i₀ with hF
  have hj0F : j0 ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0'⟩
  have hne : F.Nonempty := ⟨j0, hj0F⟩
  set j := F.max' hne with hjdef
  have hj1 : line' S i₀ B j = .inl i₀ := (Finset.mem_filter.1 (F.max'_mem hne)).2
  have hj2 : ∀ l, j < l → line' S i₀ B l ≠ .inl i₀ := fun l hl e =>
    not_le.2 hl (F.le_max' l (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩))
  have hσ : σn S i₀ B E n j ω = s := by
    refine le_antisymm (Finset.sup_le fun k hk => ?_) ?_
    · unfold stopB
      rw [if_pos (hupto k)]
      split_ifs with hd'
      · exact zero_le
      · exact hle k (line'_inl S i₀ B (((mem_same S i₀ B).1 hk).2.trans hj1) hd')
    · have e : stopB S B E n j0 ω = s := by
        unfold stopB
        rw [if_pos (hupto j0), if_neg (hnd j0 i₀ hj0), hs0]
      rw [← e]
      exact Finset.le_sup (f := fun k => stopB S B E n k ω)
        ((mem_same S i₀ B).2 ⟨F.le_max' j0 hj0F, hj0'.trans hj1.symm⟩)
  have hother : S.η i₀ ω s ∉ otherSeenBdry S.η S.z S.γ S.k S.θ (line' S i₀ B) (σn S i₀ B E n)
      (ρn S i₀ B E n) (wh E) i₀ ω := by
    intro hmem
    refine hsT ?_
    obtain ⟨l, hl, hmem⟩ := mem_iUnion₂.1 hmem
    have hdl : ¬ dummy S B l := fun hd' => hl (if_pos hd')
    suffices ∃ m, S.ξ m ≠ .inl i₀ ∧ S.η i₀ ω s ∈ S.seen m ω from by
      obtain ⟨m, hm1, hm2⟩ := this
      exact mem_iUnion₂.2 ⟨m, hm1, hm2⟩
    unfold fullSeen at hmem
    rw [hline l hdl] at hmem hl
    rcases hξ : S.ξ l with a | a
    · rw [hξ] at hmem hl
      replace hmem : S.η i₀ ω s ∈ lineSeen (S.η a) (σn S i₀ B E n l) ω := hmem
      obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup (same S i₀ B l) ⟨l, self_mem_same S i₀ B l⟩
        (fun k => stopB S B E n k ω)
      have hml : line' S i₀ B m = .inl a :=
        ((mem_same S i₀ B).1 hm).2.trans ((hline l hdl).trans hξ)
      have hdm : ¬ dummy S B m := fun hd' => hl ((if_pos hd').symm.trans hml).symm
      have hξm : S.ξ m = .inl a := line'_inl S i₀ B hml hdm
      have e' : σn S i₀ B E n l ω = S.σ m ω := by
        refine e.trans ?_
        unfold stopB
        rw [if_pos (hupto m), if_neg hdm]
      refine ⟨m, hξm ▸ hl, ?_⟩
      unfold Lines.seen
      rw [hξm]
      show S.η i₀ ω s ∈ lineSeen (S.η a) (S.σ m) ω
      unfold lineSeen at hmem ⊢
      rw [e'] at hmem
      exact hmem
    · rw [hξ] at hmem hl
      replace hmem : S.η i₀ ω s ∈ (if wh E l = true then rayAll (S.z a) (S.γ a) S.k (S.θ a) ω
          else raySeen (S.z a) (S.γ a) S.k (S.θ a) (ρn S i₀ B E n l) ω) := hmem
      by_cases hlE : l ∈ E
      · rw [if_pos (by simp [wh, hlE])] at hmem
        refine ⟨l, hξ ▸ hl, ?_⟩
        unfold Lines.seen
        rw [hξ]
        show S.η i₀ ω s ∈ (if S.ρ l ω = ⊤ then _ else _)
        rw [if_pos ((hmE l).1 hlE)]
        exact hmem
      rw [if_neg (by simp [wh, hlE])] at hmem
      have hlline : line' S i₀ B l = .inr a := (hline l hdl).trans hξ
      obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup' (s := sameI S i₀ B E l)
        ⟨l, self_mem_sameI S i₀ B E hlE⟩ (fun k => stopI S B E n k ω)
      obtain ⟨-, hξm, hmB', hmE'⟩ := sameI_spec S i₀ B E hlline hm
      have e' : ρn S i₀ B E n l ω = (S.ρ m ω).toReal := by
        rw [ρn_eq S i₀ B E n hlE]
        refine e.trans ?_
        unfold stopI
        rw [if_pos (hupto m)]
      refine ⟨m, by rw [hξm]; exact Sum.inr_ne_inl, ?_⟩
      unfold Lines.seen
      rw [hξm]
      show S.η i₀ ω s ∈ (if S.ρ m ω = ⊤ then rayAll (S.z a) (S.γ a) S.k (S.θ a) ω
        else if S.ρ m ω = ⊥ then ∅
        else raySeen (S.z a) (S.γ a) S.k (S.θ a) (fun ω => (S.ρ m ω).toReal) ω)
      rw [if_neg (mt (hmE m).2 hmE'), if_neg (mt (hmB m).2 hmB')]
      unfold raySeen at hmem ⊢
      rw [e'] at hmem
      exact hmem
  have hfut := h B E n j hj1 hj2 s hσ.symm hsζ hsH hother
  have hclosed : IsClosed (S.others (.inl i₀) ω) :=
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => by
      unfold Lines.seen
      rcases S.ξ l with a | a
      · exact isClosed_closure
      · show IsClosed (if S.ρ l ω = ⊤ then _ else _)
        split_ifs
        · exact isClosed_closure
        · exact isClosed_empty
        · exact isClosed_closure
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have htend := hd.2.2.tendsto_fwdMapInv_tip hd.1.continuousOn hd.2.1 hsζ
  have hopen : IsOpen ((fun w : ℂ => w + (S.x i₀ : ℂ)) ⁻¹' (H \ S.others (.inl i₀) ω)) :=
    (hHo.sdiff hclosed).preimage (continuous_id.add continuous_const)
  have hmem : S.η i₀ ω s - (S.x i₀ : ℂ) ∈
      (fun w : ℂ => w + (S.x i₀ : ℂ)) ⁻¹' (H \ S.others (.inl i₀) ω) := by
    rw [mem_preimage, sub_add_cancel]
    exact ⟨hsH, hsT⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (htend.eventually (hopen.mem_nhds hmem))
  have hsmall : ∀ᶠ m : ℕ in atTop, 2 * (1/2 : ℝ)^m < δ := by
    have h1 : Tendsto (fun m : ℕ => 2 * (1/2 : ℝ)^m) atTop (𝓝 (2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
    rw [mul_zero] at h1
    exact h1.eventually_lt_const hδ
  have hchart : ∀ᶠ m : ℕ in atTop, ∀ w ∈ halfDisk (2 * (1/2 : ℝ)^m),
      (bdryStage (W ω) (S.η i₀ ω) (S.ζ i₀ ω) (S.x i₀)).unzip s w + (S.x i₀ : ℂ) ∈
        H \ S.others (.inl i₀) ω := by
    filter_upwards [hsmall] with m hm w hw
    exact hsub ⟨Metric.ball_subset_ball hm.le hw.2, hw.1⟩
  exact hchart.and hfut

end Order

end

/-- **Existence**: from its stop a line from the real line goes on as a flow line of the
conditional field. -/
theorem lineGoesOn {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : CommutationHalfPlaneAnyStopsFor Gap) : InHalfPlane Gap LineGoesOn := by
  intro p q N Ω _ P _ S hS i
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hS
  have hS' : S.legal (fun _ _ _ => True) P :=
    ⟨h1, h2, h3, h4, h5, h6, h7, trivial, h9, h10, h11, h12, h13, h14, h15⟩
  obtain ⟨h', W, hf, hg⟩ := exists_frame_line S i h1 (h5 i)
  refine ⟨h', W, hf, ?_⟩
  obtain ⟨-, M, -, -, -, hlaw, -⟩ := H₀ Ω P S.k S.b S.h h1 h2 h3 h4 p q S.x S.φ S.z S.θ S.η S.ζ
    S.γ h5 h6 h7 h8 N S.ξ S.σ S.ρ h9 h10 h11 h12 h13 S.zs S.C h14 h15
  filter_upwards [Order.ae_germ S i hS' h' W hf, hg, hf.2, hlaw] with ω hgerm hgen hd hgo s hs t
    hst hfree
  have hs0 : 0 < s := by
    refine pos_of_ne_zero fun h => ?_
    have e : S.η i ω s = (S.x i : ℂ) := by
      rw [h]; exact sub_eq_zero.1 hd.2.2.1
    have h' := hs.2.2.1
    rw [e] at h'
    exact absurd (show (0 : ℝ) < (S.x i : ℂ).im from h') (by simp)
  refine ⟨hst, ⟨hd.1, hd.2.1, hgen⟩, exists_lifted hgen hd.1 hd.2.1 hs0 hs.2.1,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, hfree, hgerm s hs, fun v hv hvt => ?_⟩
  obtain ⟨j, hj, hsj⟩ := hs.1.1
  have hlast : ∀ l, S.ξ l = S.ξ j → S.σ l ω ≤ S.σ j ω := fun l hl =>
    hsj ▸ hs.1.2 l (hl.trans hj)
  have hv0 : 0 ≤ v := s.coe_nonneg.trans hv.le
  have ev : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v hv0
  have hsv : s < v.toNNReal := by rw [← NNReal.coe_lt_coe, ev]; exact hv
  have hvt' : v.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.2 hvt.le)
  obtain ⟨n, a, c, ha1, ha2, ha3, ha4, ha5, ha6⟩ := hgo.2.2.2.2.1 j i hj hlast v.toNNReal
    (by rw [hsj]; exact ENNReal.coe_lt_coe.2 hsv) (hfree _ ⟨hsv.le, hvt'⟩).1
    fun u hu1 hu2 => by
      rw [hsj, ENNReal.coe_lt_coe] at hu1
      have h := hfree u ⟨hu1.le, hu2.trans hvt'⟩
      exact ⟨h.2.1, by rw [hj]; exact h.2.2⟩
  rw [hsj, ENNReal.coe_lt_coe] at ha1
  rw [hj] at ha5 ha6
  refine ⟨n, a, c, NNReal.coe_lt_coe.2 ha1, ?_, ?_, ?_, ?_, ha6⟩
  · rw [← ev]; exact NNReal.coe_lt_coe.2 ha2
  · rw [← ev]; exact NNReal.coe_lt_coe.2 ha3
  · intro u hu
    exact ⟨a.coe_nonneg.trans hu.1,
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)) ha4⟩
  · intro u hu
    refine (ha5 u.toNNReal ⟨?_, Real.toNNReal_le_iff_le_coe.2 hu.2⟩).2
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal u (a.coe_nonneg.trans hu.1)]
    exact hu.1

/-- Existence under gaps below `π`, without further premise. -/
theorem lineGoesOn_narrow : InHalfPlane (fun _ x φ => BoundaryNarrow x φ) LineGoesOn :=
  lineGoesOn commutationHalfPlaneAnyStopsNarrow_holds

end IGBlueprint.PrintedIV.P18
