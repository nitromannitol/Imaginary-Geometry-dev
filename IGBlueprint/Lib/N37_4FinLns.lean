import IGBlueprint.Lib.N37_4FinPck
import IGBlueprint.Lib.N37_4FinDefs
import IGBlueprint.Lib.N29_8PropSame
import IGBlueprint.Lib.N27_6FinRte

/-!
# Node 37.4: the lens of a pocket, in the plane and in the domain

`Pck.lens`: the calibrated and scaled lens of a pocket. `wall_to`: a wall as a part of the line stopped at the closing.
`Mate U a T e`: the ray `a` of the domain and the ray `e` of the plane have the same line up to the time `T`. `Mate.pck`: a pocket which is
closed before the time `T` is a pocket for each such ray. `Mate.lens`: its lens has the walls and the calibration of the ray of the domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin

variable {e e' : PlaneRay} {T T' s₀ s₁ t₀ t₁ : ℝ} {z : ℂ}

theorem Pck.reg_ne (P : Pck e T s₀ s₁ t₀ t₁) (h : Ln e) : (reg e s₀ s₁ t₀ t₁).Nonempty := by
  obtain ⟨w, hw⟩ : (jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁)).Nonempty := by
    refine closure_nonempty_iff.1 ⟨lineArc e.tipLog s₀, ?_⟩
    rw [InteractingSLE.WangWu.closure_jordanIn (P.jordan' h)]
    exact Or.inr (Or.inl ⟨s₀, left_mem_Icc.2 P.cell.slt.le, rfl⟩)
  exact ⟨_, unpk w, by show pk (unpk w) ∈ jordanIn _; rw [pk_unpk (P.cell.inside_Diam hw)]; exact hw, rfl⟩

/-- **The lens of a pocket.** -/
theorem Pck.lens (P : Pck e T s₀ s₁ t₀ t₁) (h : Ln e) (p : Seed) : ∃ l : Lens, l.based p 0 e.sequence ∧ l.scaled ∧
    points l.dom = pk ⁻¹' jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁) ∧
    l.entry = pt (lineArc e.tipLog s₀) ∧ l.exit = pt (lineArc e.tipLog s₁) := by
  obtain ⟨_, w, hw, -⟩ := P.reg_ne h
  have ha := sheet_zero h.fine p 0
  have hc := (sheet_line h.fine p 0 1).2.1
  have hac : (sheets p 0 e.sequence 1).pos = deck 1 ∘ (sheets p 0 e.sequence 0).pos := by rw [ha, hc]
  have hl0 : ProperLine (sheets p 0 e.sequence 0).pos := by rw [ha]; exact h.fine.line
  have hb : Below (sheets p 0 e.sequence 0).pos (sheets p 0 e.sequence 1).pos := by rw [ha, hc]; exact h.below
  have hwG : w ∈ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
    obtain ⟨y, hy, he⟩ := P.cell.inside_gap h.fine.line h.line' h.below hw
    exact pk_injective he ▸ hy
  have hwg : w ∈ (sheets p 0 e.sequence 0).gapRegion (sheets p 0 e.sequence 1) := by rw [gap_sheets h.fine]; exact hwG
  obtain ⟨l, hl, hd⟩ := exists_incident hl0 hac hb hwg
  have hdom : points l.dom = pk ⁻¹' jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁) := by
    rw [hd, gap_sheets h.fine]; exact P.cell.comp_eq h.fine.line h.line' h.below hw
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap h.fine p 0 hl
  have hslit : ∀ z ∈ H, ∀ t, cexp (l.liftMap z) ≠ e.η t := by
    intro y hy t he
    exact P.reg_slit h ⟨_, hdom ▸ hL.maps hy, rfl⟩ (Or.inr ⟨t, he.symm⟩)
  obtain ⟨n, hn⟩ := C.exists_calib hslit
  have C' : Cellmap e l.liftMap τ σ (fun z w => l.turn z w - n * (2 * π)) := ⟨C.fine, C.diff, C.cont, C.inj, C.wall, pairLift_sub C.turn n⟩
  have hbd : (turnBy l n).based p 0 e.sequence := ⟨incident_turnBy hl n, (calibrated_iff (l := turnBy l n) h.fine p 0 C' rfl rfl).2 hn⟩
  obtain ⟨j, hj, hjd, hjs⟩ := exists_scaled (exists_cellmap h.fine p 0 hbd.1).1 hbd
  have hjdom : points j.dom = pk ⁻¹' jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁) := by rw [hjd]; exact hdom
  obtain ⟨s₀', s₁', t₀', t₁', c, hen, hex, hroom⟩ := cell_of_incident hl0 hac hb hj.1
  have hwj : pk w ∈ jordanIn (loop (sheets p 0 e.sequence 0).pos (sheets p 0 e.sequence 1).pos s₀' s₁' t₀' t₁') := by
    have h1 : packed w ∈ j.room := mem_image_of_mem _ (hjdom ▸ hw)
    rw [hroom] at h1
    obtain ⟨y, hy, he⟩ := h1
    have h7 : y = pk w := OnePoint.coe_injective he
    rw [← h7]; exact hy
  rw [ha, hc] at c hwj
  obtain ⟨rfl, rfl, rfl, rfl⟩ := cell_eq h.fine.line h.line' h.below P.cell c hw hwj
  rw [ha] at hen hex
  exact ⟨j, hj, hjs, hjdom, hen, hex⟩

/-- **A wall as a part of the stopped line.** -/
theorem wall_to {a : Passage} (ha : ProperLine a.pos) {u₀ u₁ : ℝ} (h0 : 0 ≤ u₀) (h01 : u₀ < u₁) (h1 : u₁ < 1) :
    (a.packedTo (lt u₁)).precedes (pt (lineArc a.pos u₀)) (pt (lineArc a.pos u₁)) ∧
      ((a.packedTo (lt u₁)).between (pt (lineArc a.pos u₀)) (pt (lineArc a.pos u₁))).openTrace = pt '' (lineArc a.pos '' Ioo u₀ u₁) := by
  obtain ⟨φ, h⟩ := stopped_par ha (lt u₁)
  have hu1 : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt h01, h1⟩
  have e1 : clk (lt u₁) 1 = u₁ :=
    lt_strictMono.injOn ⟨clk_pos one_pos, (clk_mem zero_le_one).2⟩ hu1 (clk_one _)
  obtain ⟨v, hv, e0⟩ : ∃ v ∈ Ico (0 : ℝ) 1, clk (lt u₁) v = u₀ := by
    rcases h0.eq_or_lt with rfl | h0
    · exact ⟨0, ⟨le_rfl, one_pos⟩, clk_zero _⟩
    · have : u₀ ∈ clk (lt u₁) '' Ioo 0 1 := by rw [clk_image le_rfl one_pos, clk_zero, e1]; exact ⟨h0, h01⟩
      obtain ⟨v, hv, he⟩ := this
      exact ⟨v, ⟨hv.1.le, hv.2⟩, he⟩
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 := par_precedes h hvI h1I hv.2.le
  have h3 := par_open h hvI h1I hv.2
  simp only [e0, e1] at h2 h3
  have hI : clk (lt u₁) '' Ioo v 1 = Ioo u₀ u₁ := by rw [clk_image hv.1 hv.2, e0, e1]
  refine ⟨h2, h3.trans ?_⟩
  rw [← hI, image_image, image_image]

/-! ### The ray of the domain -/

variable {U : Window} {a : Ray}

/-- The ray `a` of the domain and the ray `e` of the plane have the same line up to the time `T`. -/
structure Mate (U : Window) (a : Ray) (T : ℝ) (e : PlaneRay) : Prop where
  ln : Ln e
  live : T ∈ Alive U a
  pos : ∀ t ≤ T, Ray.logPath U a t = e.tipLog t
  arg : ∀ j s t, s < t → t ≤ T → logSecants {t | Ray.live U a t} (deck j ∘ Ray.logPath U a) s t = N29_7Fin.arc e s t

namespace Mate

theorem eta (m : Mate U a T e) (hf : N28_2Fin.Fine U a) {t : ℝ} (ht : t ≤ T) : posAt U a t = e.η t := by
  have h1 := N28_2Fin.low_alive m.live ht
  rw [← hf.walks.exp_logPath h1 (hf.ne_zero h1), m.pos t ht, m.ln.fine.exp]

theorem trace (m : Mate U a T e) (hf : N28_2Fin.Fine U a) : e.trace T = insert 0 (posAt U a '' Iic T) := by
  have h1 : posAt U a '' Iic T = e.η '' Iic T := image_congr fun t ht => m.eta hf ht
  rw [h1]; rfl

variable (m : Mate U a T e) (m' : Mate U a T' e') (hT : T ≤ T')
include m m' hT

theorem arc_eq {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (h : lt s ≤ T) :
    lineArc e.tipLog s = lineArc e'.tipLog s ∧ lineArc (deck 1 ∘ e.tipLog) s = lineArc (deck 1 ∘ e'.tipLog) s := by
  rcases h0.eq_or_lt with rfl | h0
  · simp only [lineArc_zero, and_self]
  · rw [lineArc_mid ⟨h0, h1⟩, lineArc_mid ⟨h0, h1⟩, lineArc_mid ⟨h0, h1⟩, lineArc_mid ⟨h0, h1⟩, Function.comp_apply, Function.comp_apply,
      ← m.pos _ h, m'.pos _ (h.trans hT)]
    exact ⟨rfl, rfl⟩

theorem arc_le {s r : ℝ} (h0 : 0 ≤ s) (hsr : s ≤ r) (h1 : r < 1) (h : lt r ≤ T) :
    lineArc e.tipLog s = lineArc e'.tipLog s ∧ lineArc (deck 1 ∘ e.tipLog) s = lineArc (deck 1 ∘ e'.tipLog) s := by
  rcases h0.eq_or_lt with rfl | h0'
  · simp only [lineArc_zero, and_self]
  · exact m.arc_eq m' hT h0 (hsr.trans_lt h1) ((lt_strictMono.monotoneOn ⟨h0', hsr.trans_lt h1⟩ ⟨h0'.trans_le hsr, h1⟩ hsr).trans h)

/-- **The pockets do not depend on the ray of the plane.** -/
theorem pck (P : Pck e T s₀ s₁ t₀ t₁) : Pck e' T' s₀ s₁ t₀ t₁ ∧ reg e' s₀ s₁ t₀ t₁ = reg e s₀ s₁ t₀ t₁ := by
  have hs : ∀ s ∈ Icc s₀ s₁, lineArc e.tipLog s = lineArc e'.tipLog s := fun s hs =>
    (m.arc_le m' hT (P.cell.s0.trans hs.1) hs.2 P.s1 P.st).1
  have ht : ∀ t ∈ Icc (0 : ℝ) t₁, lineArc (deck 1 ∘ e.tipLog) t = lineArc (deck 1 ∘ e'.tipLog) t := fun t ht =>
    (m.arc_le m' hT ht.1 ht.2 P.t1 P.tt).2
  have hc : lineArc e'.tipLog s₁ = lineArc (deck 1 ∘ e'.tipLog) t₁ := by
    rw [← hs _ (right_mem_Icc.2 P.cell.slt.le), ← ht _ ⟨P.cell.t0.trans P.cell.tlt.le, le_rfl⟩]; exact P.cell.closing
  refine ⟨⟨⟨P.cell.s0, P.cell.slt, P.cell.s1, P.cell.t0, P.cell.tlt, P.cell.t1, ?_, hc, ?_⟩, P.s1, P.t1, P.st.trans hT, P.tt.trans hT⟩, ?_⟩
  · rw [← hs _ (left_mem_Icc.2 P.cell.slt.le), ← ht _ ⟨P.cell.t0, P.cell.tlt.le⟩]; exact P.cell.opening
  · intro s hsI t htI he
    have h1 := contact_lt m'.ln.fine.line m'.ln.line' m'.ln.below (P.cell.sIcc (Ioo_subset_Icc_self hsI)) htI P.cell.s1I P.cell.t1I he hc hsI.2
    refine P.cell.free s hsI t htI ?_
    rw [hs _ (Ioo_subset_Icc_self hsI), ht t ⟨htI.1, h1.le⟩]; exact he
  · have : loop e'.tipLog (deck 1 ∘ e'.tipLog) s₀ s₁ t₀ t₁ = loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁ := by
      unfold loop
      rw [image_congr hs, image_congr fun t h => ht t ⟨P.cell.t0.trans h.1, h.2⟩]
    unfold reg; rw [this]

end Mate

end IGBlueprint.Lib.N37_4Fin
