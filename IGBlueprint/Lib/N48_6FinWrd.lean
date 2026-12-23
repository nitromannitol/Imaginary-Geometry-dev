import IGBlueprint.Lib.N48_6FinKer
import IGBlueprint.Lib.N42_4FinAsm

/-!
# Node 48.6: the closure of the strict words

`run_trace`: the trace of the strip path is the closure of the chords of the lenses. `words_ae`: the lines of the strict words move with the
sheets, and their physical paths do not depend on the section. `wordStep`: the clause `lowWordClosure` from 42.4.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_6Fin

open IGBlueprint IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc pk packed_trace)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl dk_vertex dk_pk expPacked_dk arc_deck)
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_2Rep (n40_2_rep)
open IGBlueprint.Lib.N40_3Fin (ae_ln tipProps_of_proper)
open IGBlueprint.StrictPlan (line)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift shiftStep turned)

variable {K : ℝ} {p : Seed} {l : Lens} {g : PlaneField} {S : ℝ → ℂ} {T : Set Lens} {φ : Lens → ℝ → ℝ}

theorem strip_trace (cS : Continuous S) (top : Tendsto (Complex.re ∘ S) atBot atTop) (bot : Tendsto (Complex.re ∘ S) atTop atBot) :
    (strip S).trace = (fun u => pt (stp S u)) '' Icc 0 1 :=
  N5_2.trace_ofFun (OnePoint.continuous_coe.comp_continuousOn (stp_cont cS top bot))

theorem strip_deck (cS : Continuous S) (top : Tendsto (Complex.re ∘ S) atBot atTop) (bot : Tendsto (Complex.re ∘ S) atTop atBot) (m : ℤ) :
    (strip fun s => deck m (S s)).trace = dk m '' (strip S).trace := by
  have hre : Complex.re ∘ (fun s => deck m (S s)) = Complex.re ∘ S := funext fun s => deck_reE m _
  rw [strip_trace (S := fun s => deck m (S s)) ((deck_cont m).comp cS) (hre ▸ top) (hre ▸ bot), strip_trace cS top bot, image_image]
  refine image_congr fun t ht => ?_
  rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
  · rw [stp_zero, stp_zero]; exact (dk_vertex m).2.symm
  · rw [stp_one, stp_one]; exact (dk_vertex m).1.symm
  · rw [stp_mid _ h, stp_mid _ h, dk_pk]

/-- **The trace of the strip path is the closure of the chords.** -/
theorem run_trace (hT : ∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled)
    (R : Run (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2 T (crd K p g) φ S)
    (hC : concatenates K p g (strip S)) : (strip S).trace = gapRanges K p g := by
  have htr := strip_trace R.cS R.top R.bot
  have hcf : ContinuousOn (fun u => pt (stp S u)) (Icc 0 1) := R.cF
  refine Subset.antisymm ?_ ?_
  · -- the times in the lenses are dense
    set D : Set ℝ := {s | ∃ l ∈ T, ∃ v ∈ Ioo (0:ℝ) 1, s = Real.sigmoid (φ l v)} with hD
    have hD1 : D ⊆ Icc 0 1 := by rintro _ ⟨l, -, v, -, rfl⟩; exact Ioo_subset_Icc_self (sig_mem _)
    have hD2 : ∀ x ∈ Icc (0:ℝ) 1, x ∈ closure D := by
      intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨s, h1, h2⟩ := exists_between (max_lt (lt_min zero_lt_one (show 0 < x + ε by linarith [hx.1]))
        (lt_min (show x - ε < 1 by linarith [hx.2]) (show x - ε < x + ε by linarith)))
      obtain ⟨t, h3, h4⟩ := exists_between h2
      have hs : s ∈ Ioo (0:ℝ) 1 := ⟨(le_max_left _ _).trans_lt h1, h2.trans_le (min_le_left _ _)⟩
      have ht : t ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans h3, h4.trans_le (min_le_left _ _)⟩
      obtain ⟨l, hl, _, ⟨g1, g2⟩, v, hv, rfl⟩ := R.dens _ _ (N29_5Fin.lt_strictMono hs ht h3)
      refine ⟨_, ⟨l, hl, v, hv, rfl⟩, ?_⟩
      have g3 := Real.sigmoid_lt g1
      have g4 := Real.sigmoid_lt g2
      rw [sig_lt hs] at g3
      rw [sig_lt ht] at g4
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right _ _).trans_lt h1, h4.trans_le (min_le_right _ _)]
    rw [htr]
    rintro _ ⟨x, hx, rfl⟩
    have h1 := ((hcf x hx).mono hD1).mem_closure_image (hD2 x hx)
    refine closure_mono ?_ h1
    rintro _ ⟨_, ⟨l, hl, v, hv, rfl⟩, rfl⟩
    refine .inr (.inr ⟨l, (hT l hl).1, (hT l hl).2, ?_⟩)
    have hvI := Ioo_subset_Icc_self hv
    have e : l.gapChord K p g = l.inward (strip S) := (hC.2.2.2 l (hT l hl).1 (hT l hl).2).symm
    show pt (stp S (Real.sigmoid (φ l v))) ∈ (l.gapChord K p g).trace
    rw [R.stp_lens hl hvI, show l.gapChord K p g = (crd K p g l).map (l.chart ∘ exchange) from rfl]
    have hc : ContinuousOn ((l.chart ∘ exchange) ∘ (crd K p g l).run) (Icc 0 1) :=
      (R.inc l hl).1.2.2.1.comp (N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run _)).continuousOn
        fun v hv => R.toBase.mem_cl hl hv
    rw [show ((crd K p g l).map (l.chart ∘ exchange)).trace = _ from N5_2.trace_ofFun hc]
    exact ⟨v, hvI, rfl⟩
  · refine closure_minimal ?_ (N37_3.isCompact_trace _).isClosed
    rintro z (rfl | rfl | ⟨l, h1, h2, h3⟩)
    · rw [htr]; exact ⟨1, i1, by show pt (stp S 1) = _; rw [stp_one]⟩
    · rw [htr]; exact ⟨0, i0, by show pt (stp S 0) = _; rw [stp_zero]⟩
    · rw [← hC.2.2.2 l h1 h2] at h3
      exact N47_2Fin.between_sub (hC.2.2.1.2.1 l h1).1 h3

/-- **The lines of a strict word on the sheets.** -/
theorem words_ae (hp : p.sector K) {u : StrictPlan} (hu : u.valid) : ∀ᵐ x ∂wpField p.r, ∀ m : ℤ,
    (line u p (shift x.rep (m * p.r))).packedLine.trace = dk m '' (line u p x.rep).packedLine.trace ∧
    (run u p (shift x.rep (m * p.r))).e.path.trace = (run u p x.rep).e.path.trace := by
  have hpr := (n40_2_rep K p {u} hp (countable_singleton u) (by rintro _ rfl; exact hu)).2.2.1
  filter_upwards [hpr, ae_ln n40_2_rep hp hu, shiftStep K p u hp hu] with x a1 a2 a3 m
  have t1 := tipProps_of_proper (a1 u rfl).2
  have e1 : ∀ m : ℤ, (line u p (shift x.rep (m * p.r))).pos = deck m ∘ (run u p x.rep).e.tipLog := fun m => by
    show (sheets p u.first (run u p (shift x.rep (m * p.r))).e.sequence 0).pos = _
    rw [a3 m]
    have := N29_1.logLine_pos t1 m 0 ⊤ rfl p u.first
    rwa [add_zero] at this
  have e0 : (line u p x.rep).pos = (run u p x.rep).e.tipLog := by
    have := e1 0
    rwa [Int.cast_zero, zero_mul, N25_2Pin.shift_zero, N29_5Fin.deck_zero_comp] at this
  have e2 : (line u p (shift x.rep (m * p.r))).pos = deck m ∘ (line u p x.rep).pos := by rw [e1, e0]
  have l0 : ProperLine (line u p x.rep).pos := e0 ▸ a2.line
  refine ⟨?_, by rw [a3 m]; rfl⟩
  rw [packed_trace l0, packed_trace (e2 ▸ N29_2.properLine_deck l0 m), image_image, image_image, image_image]
  exact image_congr fun t _ => arc_deck e2 t

/-- **The closure of the strict words.** -/
theorem wordStep : WordStep := by
  intro h42 K p hK hp _ D hD
  have hcount := N42_4Fin.countable_offers D N42_4Fin.countable_rational
  have hw : ∀ᵐ x ∂wpField p.r, ∀ u, D.offers rationalAngles u → ∀ m : ℤ,
      (line u p (shift x.rep (m * p.r))).packedLine.trace = dk m '' (line u p x.rep).packedLine.trace ∧
      (run u p (shift x.rep (m * p.r))).e.path.trace = (run u p x.rep).e.path.trace :=
    (ae_ball_iff hcount).2 fun u hu => words_ae hp (N42_4Fin.offers_valid hD hu)
  filter_upwards [realStep K p hK hp, h42 K p D hp hD, hw] with x a1 a2 a3
  obtain ⟨T, hT, hF⟩ := a1.fam hK
  obtain ⟨φ, S, R⟩ := pathStep _ _ _ _ hF
  have hG := stg_of a1 hT R
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2, -⟩ := a2
  rw [hm] at b1 b2
  have c0 : (strip S).trace = gapRanges K p x.rep := by
    have h0 := (hG.low 0).1
    rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h0
    have e : (fun s => deck 0 (S s)) = S := funext fun s => by simp [deck]
    rw [e] at h0
    exact run_trace hT R h0
  have c1 : dk m '' (strip S).trace = gapRanges K p (shift x.rep (m * p.r)) := by
    obtain ⟨h1, h2⟩ := a1.shf m
    rw [← strip_deck R.cS R.top R.bot m]
    refine run_trace (fun l hl => ?_) (R.deck h1 h2 fun l hl => crd_shf a1.shape (hT l hl).1 m x.rep) (hG.low m).1
    have h3 := occ_shf a1.shape h1 h2 (hT _ hl).1
    have h4 := scaled_dl (j := m).2 (hT _ hl).2
    rw [dl_neg'] at h3 h4
    exact ⟨h3, h4⟩
  have c2 : N42_4Fin.strictRanges D p (shift x.rep (m * p.r)) = dk m '' N42_4Fin.strictRanges D p x.rep := by
    unfold N42_4Fin.strictRanges
    rw [(dk m).image_closure]
    congr 1
    ext z
    constructor
    · rintro ⟨u, hu, hz⟩
      rw [(a3 u hu m).1] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨y, ⟨u, hu, hy⟩, rfl⟩
    · rintro ⟨y, ⟨u, hu, hy⟩, rfl⟩
      exact ⟨u, hu, by rw [(a3 u hu m).1]; exact mem_image_of_mem _ hy⟩
  have c3 : N42_4Fin.strictPhysical D p (shift x.rep (m * p.r)) = N42_4Fin.strictPhysical D p x.rep := by
    unfold N42_4Fin.strictPhysical
    congr 1
    ext z
    exact ⟨fun ⟨u, hu, hz⟩ => ⟨u, hu, (a3 u hu m).2 ▸ hz⟩, fun ⟨u, hu, hz⟩ => ⟨u, hu, (a3 u hu m).2.symm ▸ hz⟩⟩
  have hX : lowStrip K p x.rep = strip S := hG.eq0
  refine ⟨?_, ?_, ?_⟩
  · show (lowStrip K p x.rep).trace = _
    rw [hX]
    rw [c2, ← c1] at b1
    exact ((dk m).injective.image_injective b1).symm
  · show (lowStrip K p x.rep).trace = _
    rw [hX, c0]
  · show ((lowStrip K p x.rep).map expPacked).trace = _
    rw [hX, strip_exp hG.cont hG.top hG.bot, N5_2.trace_ofFun (estp_cont hG.cont hG.top hG.bot), ← c3, b2, ← c1, image_image,
      strip_trace hG.cont hG.top hG.bot, image_image]
    exact image_congr fun t _ => (expPacked_dk m _).symm

end IGBlueprint.Lib.N48_6Fin
