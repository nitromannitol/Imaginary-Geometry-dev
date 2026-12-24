import IGBlueprint.Lib.N78_MymTim
import IGBlueprint.Lib.N34_4PinchEnd

/-!
# Node 78.1, `FitStep`: the ends of a complete chamber in its lens

`ends`: the exit of the chamber is read as the exit of the lens, and its entrance as the entry of the lens, unless the chamber is entered at the tip of the stub
(then the tip is in the lens). `seen`: in every interval of times between the two the crossing is in the open chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mym
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N77_5Second (Triple Span gap)
open IGBlueprint.Lib.N78_Mxh (Rd)

attribute [-instance] IGBlueprint.curveTopology

/-- A component is closed in the set. -/
theorem comp_closed' {X : Type} [TopologicalSpace X] {S U : Set X} (hU : IsComp S U) {p : X} (h : p ∈ closure U) (hp : p ∈ S) : p ∈ U := by
  obtain ⟨x, hx, e⟩ := hU
  have hs : U ⊆ insert p U := subset_insert _ _
  have h1 : IsPreconnected (insert p U) := (e ▸ isPreconnected_connectedComponentIn : IsPreconnected U).subset_closure hs
    (insert_subset h subset_closure)
  have h2 : insert p U ⊆ S := insert_subset hp (e ▸ connectedComponentIn_subset _ _)
  have h3 : x ∈ insert p U := Or.inr (e ▸ mem_connectedComponentIn hx)
  have h4 := h1.subset_connectedComponentIn h3 h2 (Or.inl rfl)
  rwa [← e] at h4

variable {P Q : Passage} {k : ℤ} {t : ℝ}

/-- A turn of the held line is not in the gap. -/
theorem no_turn (hc : N77_2Fin.Core P.pos Q.pos) (h : deck k (P.pos t) ∈ gap P (P.translate 1)) : False := by
  have la := hc.lf
  have hb := hc.lo.trans hc.hi
  obtain ⟨h1, h2⟩ := h
  have h1 : deck k (P.pos t) ∈ upSet P.pos := h1
  have h2 : deck k (P.pos t) ∈ downSet (deck 1 ∘ P.pos) := h2
  rcases le_or_gt k 0 with hk | hk
  · have b := below_deck la hb hk
    rw [deck_zero_comp] at b
    exact b.down (N77_2Fin.proper_deck la k) t h1
  · have b := below_deck la hb (show (1:ℤ) ≤ k by omega)
    exact b.up (N77_2Fin.proper_deck la k) t h2

/-- A turn of the moving line in the gap is the line. -/
theorem one_turn (hc : N77_2Fin.Core P.pos Q.pos) (h : deck k (Q.pos t) ∈ gap P (P.translate 1)) : k = 0 :=
  N78_Mwc.turn_eq (N := 0) hc.lf hc.lg hc.lo hc.hi (by rw [deck_zero_comp]; exact h.1) (by rw [zero_add]; exact h.2)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D D₀ : Chamber} {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ ue ul u₀ : ℝ}

/-- The points of the chamber. -/
abbrev cel (D : Chamber) : Set ℂ := pt ⁻¹' D.U

theorem cel_eq (hD : D ∈ I.disks A second) : D.U = pt '' cel D :=
  (image_preimage_eq_of_subset fun x hx => by obtain ⟨w, -, rfl⟩ := N79_1RulMov.disk_sub hD hx; exact ⟨w, rfl⟩).symm

theorem cel_closure (hD : D ∈ I.disks A second) {w : ℂ} : pt w ∈ closure D.U ↔ w ∈ closure (cel D) := by
  conv_lhs => rw [cel_eq hD]
  exact N79_1RulHld.closure_pt

theorem cel_strip (hD : D ∈ I.disks A second) : cel D ⊆ I.openStrip := fun w hw => by
  obtain ⟨w', h, e⟩ := N79_1RulMov.disk_sub hD hw
  rwa [OnePoint.coe_injective e] at h

theorem cel_pre (hD : D ∈ I.disks A second) : IsPreconnected (cel D) := by
  have h1 : IsPreconnected D.U := by
    obtain ⟨z, -, e⟩ := hD.1
    rw [e]; exact isPreconnected_connectedComponentIn
  rw [cel_eq hD] at h1
  exact N79_1RulHld.pt_emb.isInducing.isPreconnected_image.1 h1

theorem cel_gap (hD : D ∈ I.disks A second) {w : ℂ} (hw : w ∈ cel D) : w ∈ I.gap A second := by
  obtain ⟨w', h, e⟩ := hD.2.2.1 hw
  rwa [OnePoint.coe_injective e] at h

theorem cel_re (hD : D ∈ I.disks A second) {w : ℂ} (hw : w ∈ closure (cel D)) : w.re ∈ Icc 0 I.modulus :=
  closure_minimal (fun z hz => (⟨(cel_strip hD hz).1.le, (cel_strip hD hz).2.le⟩ : z.re ∈ Icc 0 I.modulus)) (isClosed_Icc.preimage Complex.continuous_re) hw

/-- A point of the closed chamber which is in the open strip and off the walls is in the chamber. -/
theorem cel_mem (hD : D ∈ I.disks A second) {w : ℂ} (hw : w ∈ closure (cel D)) (h1 : w ∈ I.openStrip)
    (h2 : pt w ∉ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) : w ∈ cel D :=
  N78_Mwc.comp_closed hD.1 ((cel_closure hD).2 hw) ⟨⟨w, h1, rfl⟩, h2⟩

/-- The two gates of a complete chamber are on both walls. -/
theorem gates (hD : D ∈ full I A second) : D.enter ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace ∧
    D.leave ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace := by
  refine ⟨hD.1.2.2.2.1, ?_⟩
  rcases hD.1.2.2.2.2 with h | h
  · exact absurd h fun h => disjoint_left.1 hD.2 (by
      rw [← N79_1RulWtr.chart_onto hD.1.2.1]
      exact ⟨pole, N4_5.pole_mem_closure_half, (N79_1Rul.chart_strip hD.1.2.1).1.2.2⟩) h
  · exact h.1

section Read

variable (R : Rd I A B second P.pos Q.pos Φ β θ dm y τ) (T : Triple P Q (P.translate 1))
include R

theorem beta_mem {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : pt (β u) ∈ B.trace := ⟨θ u, R.ride.maps hu, R.ride.run u hu⟩

theorem in_gap (hD : D ∈ I.disks A second) {w : ℂ} (hw : w ∈ cel D) : Φ w ∈ gap P (P.translate 1) := R.gap w (cel_strip hD hw) (cel_gap hD hw)

theorem cel_near (hD : D ∈ I.disks A second) {w : ℂ} (hw : w ∈ closure (cel D)) (hF : w ∈ Fine I) : Φ w ∈ closure (Φ '' cel D) := by
  have h1 : ContinuousWithinAt Φ (cel D) w := (R.cont w hF).mono fun z hz => N78_FlfFin.open_fine R.marked (cel_strip hD hz)
  exact h1.mem_closure_image hw

/-- A time of the crossing read in the gap is in the open strip, off the walls. -/
theorem free (hu : u₀ ∈ dm) (hpos : second = false → 0 < u₀) (hg : Q.pos (y u₀) ∈ gap P (P.translate 1)) :
    β u₀ ∈ I.openStrip ∧ pt (β u₀) ∉ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace := by
  obtain ⟨hF, e⟩ := R.move u₀ hu
  have hu1 := R.sub hu
  have hre : (β u₀).re ≠ 0 := fun h0 => by
    cases second
    · obtain ⟨k, t, ht, e1⟩ := R.base₂ rfl _ hF h0
      have hk : k = 0 := one_turn R.core (t := t) (by rw [← e1, e]; exact hg)
      rw [hk, N78_FlfFin.deck_zero, e] at e1
      have h1 := R.core.lg.inj e1
      obtain ⟨z0, z1, -⟩ := R.tip rfl
      have h2 := R.ymono z0 hu (hpos rfl)
      rw [z1, h1] at h2
      exact not_lt.2 ht h2
    · obtain ⟨k, t, e1⟩ := R.base₁ rfl _ hF h0
      have e1 : deck k (P.pos t) = Φ (β u₀) := e1
      exact no_turn R.core (k := k) (t := t) (by rw [e1, e]; exact hg)
  have hs : β u₀ ∈ I.openStrip := ⟨lt_of_le_of_ne hF.1.1 (Ne.symm hre), lt_of_le_of_ne hF.1.2 (R.edge u₀ hu1)⟩
  refine ⟨hs, fun h => ?_⟩
  have h1 := R.wall _ hs h
  rw [e] at h1
  rcases h1 with ⟨t, h1⟩ | ⟨t, h1⟩
  · exact (range_notMem_sides R.core.lf t).1 (h1 ▸ hg.1)
  · exact (range_notMem_sides (N77_2Fin.proper_deck R.core.lf 1) t).2 (h1 ▸ hg.2)

include T in
/-- **In every interval of times of the visit the crossing is in the open chamber.** -/
theorem seen (hD : D ∈ full I A second) (V : Vis β D D₀ ue ul u₀) {v w : ℝ} (hv : ue ≤ v) (hvw : v < w) (hw : w ≤ ul) :
    ∃ u ∈ Ioo v w, β u ∈ cel D ∧ Q.pos (y u) ∈ gap P (P.translate 1) := by
  have hl1 : ul < 1 := V.le.trans_lt V.one
  obtain ⟨p, q, h1, h2, h3, h4⟩ : ∃ p q, v < p ∧ p < q ∧ q < w ∧ 0 < p := ⟨v + (w - v) / 3, v + 2 * (w - v) / 3, by linarith, by linarith, by linarith, by linarith [V.zero]⟩
  have hpq : Icc p q ⊆ dm := fun u hu => R.most u ⟨h4.trans_le hu.1, by linarith [hu.2]⟩
  have hy := R.ymono (hpq ⟨le_rfl, h2.le⟩) (hpq ⟨h2.le, le_rfl⟩) h2
  obtain ⟨t, ht, hg⟩ := N77_5Second.exists_gap T hy
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc h2.le (R.ycont.mono hpq) ht
  have hu0 : 0 < u := h4.trans_le hu.1
  obtain ⟨f1, f2⟩ := free R (hpq hu) (fun _ => hu0) hg
  exact ⟨u, ⟨h1.trans_le hu.1, hu.2.trans_lt h3⟩, cel_mem hD.1 ((cel_closure hD.1).1 (V.stay u ⟨by linarith [hu.1], by linarith [hu.2]⟩)) f1 f2, hg⟩

variable {l : Lens} {s' t' : ℝ}

/-- What is used of the lens of the chamber. -/
structure Hol (P Q : Passage) (Φ : ℂ → ℂ) (D : Chamber) (l : Lens) (s' t' : ℝ) : Prop where
  trip : Triple P Q (P.translate 1)
  above : N29_1.Above P.pos (P.translate 1).pos
  inc : l.incident P (P.translate 1)
  crs : l.crosses Q.packedLine
  span : Span l Q s' t'
  sub : Φ '' cel D ⊆ points l.dom

/-- The times of the visit are in the span of the lens. -/
theorem in_span (hD : D ∈ full I A second) (V : Vis β D D₀ ue ul u₀) (H : Hol P Q Φ D l s' t') {u : ℝ} (hu : u ∈ Icc ue ul) (hud : u ∈ dm) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) (e : lt r = y u) : r ∈ Icc s' t' ∧ Q.pos (y u) ∈ closure (points l.dom) := by
  obtain ⟨hF, e1⟩ := R.move u hud
  have h1 : Q.pos (y u) ∈ closure (points l.dom) := by
    rw [← e1]
    exact closure_mono H.sub (cel_near R hD.1 ((cel_closure hD.1).1 (V.stay u hu)) hF)
  refine ⟨N77_5Second.mem_span H.trip.hb H.span H.crs (Ioo_subset_Icc_self hr) ?_, h1⟩
  rw [N77_5Second.arc_mid hr, e]
  exact N77_5Second.mem_closure_packed.2 h1

/-- A common point of the walls on the crossing, other than the tip, is an end of the lens. -/
theorem at_end (hD : D ∈ full I A second) (V : Vis β D D₀ ue ul u₀) (H : Hol P Q Φ D l s' t') {u : ℝ} (hu : u ∈ Icc ue ul) (hud : u ∈ dm)
    (hp : pt (β u) ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace) (hne : second = false → pt (β u) ≠ I.start false) :
    packed (Q.pos (y u)) = l.entry ∨ packed (Q.pos (y u)) = l.exit := by
  obtain ⟨hF, e1⟩ := R.move u hud
  have hu1 := R.sub hud
  obtain ⟨c1, c2⟩ := R.con _ hF (R.edge u hu1) hp (beta_mem R (Ico_subset_Icc_self hu1)) hne
  rw [e1] at c1 c2
  obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt (y u)
  exact N34_4.pinch_is_end l P (P.translate 1) H.trip.ha H.trip.hc H.inc H.above _ (in_span R hD V H hu hud hr er).2 c1 c2

/-- **The ends of the chamber in its lens.** -/
theorem ends (hD : D ∈ full I A second) (V : Vis β D D₀ ue ul u₀) (H : Hol P Q Φ D l s' t')
    (hoff : second = false → Q.pos τ ∉ range P.pos ∪ range (P.translate 1).pos) :
    ul ∈ dm ∧ packed (Φ (β ul)) = l.exit ∧ (∃ r ∈ Ioo (0:ℝ) 1, lt r = y ul ∧ r = t') ∧
      ((ue ∈ dm ∧ packed (Φ (β ue)) = l.entry ∧ (second = false → D.enter ≠ I.start false ∧ ∀ r ∈ Ioo (0:ℝ) 1, lt r = τ → r ≤ s')) ∨
        (second = false ∧ ue = 0 ∧ ue ∈ dm ∧ y ue = τ ∧ D.enter = I.start false ∧ Q.pos τ ∈ points l.dom) ∨
        (second = true ∧ ue = 0 ∧ I.logPoint (β ue) = pt 0 ∧ l.entry = pt (-1))) := by
  have hl1 : ul < 1 := V.le.trans_lt V.one
  have hl0 : 0 < ul := V.zero.trans_lt V.lt
  have dl : ul ∈ dm := R.most ul ⟨hl0, hl1⟩
  obtain ⟨g1, g2⟩ := gates hD
  have nst : second = false → ∀ u ∈ Icc (0:ℝ) 1, pt (β u) = I.start false → u = 0 := fun h u hu e => by
    obtain ⟨z0, -, z2, -⟩ := R.tip h
    refine beta_inj R hu ⟨le_rfl, zero_le_one⟩ (OnePoint.coe_injective (e.trans ?_))
    rw [z2]; rfl
  obtain ⟨rl, hrl, erl⟩ := N29_5Fin.exists_lt (y ul)
  have before : ∀ u ∈ Icc ue ul, u ∈ dm → u < ul → ∀ r ∈ Ioo (0:ℝ) 1, lt r = y u → r < rl := fun u hu hud hlt r hr e =>
    (lt_strictMono.lt_iff_lt hr hrl).1 (by rw [e, erl]; exact R.ymono hud dl hlt)
  have inS := fun u (hu : u ∈ Icc ue ul) (hud : u ∈ dm) r (hr : r ∈ Ioo (0:ℝ) 1) e => (in_span R hD V H hu hud hr e).1
  have mid : (ue + ul) / 2 ∈ Icc ue ul ∧ (ue + ul) / 2 ∈ dm ∧ (ue + ul) / 2 < ul := by
    have h1 := V.lt
    have h2 := V.zero
    exact ⟨⟨by linarith, by linarith⟩, R.most _ ⟨by linarith, by linarith⟩, by linarith⟩
  have hs : s' < rl := by
    obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt (y ((ue + ul) / 2))
    exact (inS _ mid.1 mid.2.1 r hr er).1.trans_lt (before _ mid.1 mid.2.1 mid.2.2 r hr er)
  have ml : ul ∈ Icc ue ul := ⟨V.lt.le, le_rfl⟩
  have arc : ∀ {u r : ℝ}, r ∈ Ioo (0:ℝ) 1 → lt r = y u → packed (Q.pos (y u)) = pt (lineArc Q.pos r) := fun hr e => by
    rw [N77_5Second.arc_mid hr, e]
  have hex : packed (Q.pos (y ul)) = l.exit ∧ rl = t' := by
    rcases at_end R hD V H ml dl (by rw [V.leave]; exact g2) (fun h e => hl0.ne' (nst h ul ⟨hl0.le, hl1.le⟩ e)) with h | h
    · rw [arc hrl erl, H.span.entry] at h
      exact absurd (N77_5Second.arc_inj H.trip.hb (Ioo_subset_Icc_self hrl) H.span.s0 h) hs.ne'
    · refine ⟨h, ?_⟩
      rw [arc hrl erl, H.span.exit] at h
      exact N77_5Second.arc_inj H.trip.hb (Ioo_subset_Icc_self hrl) H.span.t1 h
  refine ⟨dl, by rw [(R.move ul dl).2]; exact hex.1, ⟨rl, hrl, erl, hex.2⟩, ?_⟩
  have me : ue ∈ Icc ue ul := ⟨le_rfl, V.lt.le⟩
  by_cases de : ue ∈ dm
  · obtain ⟨hF, e1⟩ := R.move ue de
    by_cases hst : second = false ∧ D.enter = I.start false
    · right; left
      obtain ⟨h2, he⟩ := hst
      obtain ⟨z0, z1, z2, -⟩ := R.tip h2
      have h0 : ue = 0 := nst h2 ue ⟨V.zero, V.lt.le.trans hl1.le⟩ (V.enter.trans he)
      have hy : y ue = τ := by rw [h0]; exact z1
      refine ⟨h2, h0, de, hy, he, ?_⟩
      obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt (y ue)
      have h3 := (in_span R hD V H me de hr er).2
      rw [hy] at h3
      exact comp_closed' H.inc.2.1 h3 (N77_5Second.mem_gap H.trip (hoff h2))
    · left
      have hne : second = false → D.enter ≠ I.start false := fun h e => hst ⟨h, e⟩
      obtain ⟨re, hre, ere⟩ := N29_5Fin.exists_lt (y ue)
      have hlt := before ue me de V.lt re hre ere
      have hen : packed (Q.pos (y ue)) = l.entry := by
        rcases at_end R hD V H me de (by rw [V.enter]; exact g1) (fun h => by rw [V.enter]; exact hne h) with h | h
        · exact h
        · rw [arc hre ere, H.span.exit] at h
          have := N77_5Second.arc_inj H.trip.hb (Ioo_subset_Icc_self hre) H.span.t1 h
          rw [this, ← hex.2] at hlt
          exact absurd hlt (lt_irrefl _)
      refine ⟨de, by rw [e1]; exact hen, fun h => ⟨hne h, fun r hr er => ?_⟩⟩
      rw [arc hre ere, H.span.entry] at hen
      have h5 := N77_5Second.arc_inj H.trip.hb (Ioo_subset_Icc_self hre) H.span.s0 hen
      obtain ⟨z0, z1, -⟩ := R.tip h
      rw [← h5]
      refine (lt_strictMono.le_iff_le hr hre).1 ?_
      rw [er, ere, ← z1]
      exact R.ymono.monotoneOn z0 de V.zero
  · right; right
    have h0 : ue = 0 := by
      by_contra h
      exact de (R.most ue ⟨lt_of_le_of_ne V.zero (Ne.symm h), V.lt.trans hl1⟩)
    obtain ⟨h2, h3, h4⟩ := R.zero (h0 ▸ de)
    refine ⟨h2, h0, by rw [h0]; exact h3, ?_⟩
    have hs0 : s' = 0 := by
      by_contra h
      have h5 : s' ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne H.span.s0.1 (Ne.symm h), H.span.lt.trans_le H.span.t1.2⟩
      obtain ⟨u, hu, hlt⟩ := h4 (min (lt s') (y ul))
      have h6 : u < ul := (R.ymono.lt_iff_lt hu dl).1 (hlt.trans_le (min_le_right _ _))
      obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt (y u)
      have h7 := (inS u ⟨by rw [h0]; exact (R.sub hu).1, h6.le⟩ hu r hr er).1
      exact not_lt.2 h7 ((lt_strictMono.lt_iff_lt hr h5).1 (by rw [er]; exact hlt.trans_le (min_le_left _ _)))
    rw [H.span.entry, hs0, lineArc_zero]

end Read

end IGBlueprint.Lib.N78_Mym
