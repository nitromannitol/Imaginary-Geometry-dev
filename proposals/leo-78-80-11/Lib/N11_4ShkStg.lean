import IGBlueprint.Lib.N11_4ShkCnd
import IGBlueprint.Lib.N11_4RfcReb
import IGBlueprint.Lib.N10_6FinSeg
import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N11_4SsnLnk
import IGBlueprint.Lib.N9_4FinCnjA
import IGBlueprint.Lib.N11_4ScwRea
import IGBlueprint.Lib.N11_4RflPath
import IGBlueprint.Lib.N7_4FinAJ

/-! # Node 11.4, `KerStep`: for almost every chord a stroke is a beginning which satisfies `Cnd`

`seg_of`: each beginning of the path of a stage is a segment of the stage, up to the end of a path with a finite life. `Path`: what almost every chord satisfies
(`ae_path`). `stroke_iff`: **for such a chord the beginning up to the time `t` is a stroke iff `Cnd` holds.** -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdm (Pt Ready Stroke Sofar wnd core wal ded)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_3Fin (I0 I1)
open IGBlueprint.Lib.StrongMarkov (cl cl_mem)

local notation "I" => unitInterval

/-! ### Beginnings of the path of a stage -/

theorem gst {w : Word} {a : Stage} (h : Fine w a) : a ∈ N10_6Fin.GSt ∧ 0 < a.life := ⟨⟨h.reg.gen, h.reg.cont, h.reg.zero⟩, h.reg.pos⟩

theorem cl_top {a : Stage} (ha : a ∈ N10_6Fin.GSt) (hl : 0 < a.life) {s : ℝ} (hs : s < 1) : ∃ t : ℝ≥0, s ≤ cl a t := by
  have h1 : StrongMarkov.phr (PathMeasurable.raw a) 1 = 1 := StrongMarkov.phr_one (N10_6Fin.Lpos ha hl)
  have h2 : Tendsto (fun n : ℕ => ((n:ℝ≥0) : ℝ) / (1 + ((n:ℝ≥0) : ℝ))) atTop (𝓝 1) := by
    have h := tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1
    refine h.congr fun n => ?_
    simp [add_comm]
  have h3 := ((StrongMarkov.continuous_phr (PathMeasurable.raw a)).tendsto 1).comp h2
  rw [h1] at h3
  obtain ⟨n, hn⟩ := (h3.eventually (Ioi_mem_nhds hs)).exists
  exact ⟨n, le_of_lt hn⟩

theorem path_life {a : Stage} (ha : a.generated) (hl : a.life ≠ ⊤) : a.path = a.segment a.life.toNNReal := by
  rw [← N11_1FinHit.path_cut ha]
  have h := N11_1FinCur.cutE_life ha
  rw [N11_1FinCur.cutE, ite_eq_right hl] at h
  exact h.symm

/-- **Each beginning of the path is a segment.** -/
theorem seg_of {w : Word} {a : Stage} (h : Fine w a) {s : ℝ} (hs : s ∈ I) (h0 : 0 < s) (h1 : s = 1 → a.life ≠ ⊤) :
    ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) ≤ a.life ∧ a.segment T = a.path.part 0 s := by
  obtain ⟨ha, hl⟩ := gst h
  obtain ⟨t, ht, hle⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ s ≤ cl a t := by
    by_cases ht : a.life = ⊤
    · obtain ⟨t, h2⟩ := cl_top ha hl (lt_of_le_of_ne hs.2 fun e => h1 e ht)
      exact ⟨t, ht ▸ le_top, h2⟩
    · refine ⟨a.life.toNNReal, (ENNReal.coe_toNNReal ht).le, ?_⟩
      have e := (path_life h.reg.gen ht).trans (N10_6Fin.seg_part ha hl _)
      have e2 := congrArg N1_1.Lc e
      rw [N1_1.Lc_part _ (cl_mem a _)] at e2
      have e3 : cl a a.life.toNNReal = 1 := by
        have h5 := N10_6Fin.Lc_pos ha hl
        have : cl a a.life.toNNReal * N1_1.Lc a.path = 1 * N1_1.Lc a.path := by rw [← e2, one_mul]
        exact mul_right_cancel₀ h5.ne' this
      rw [e3]; exact hs.2
  obtain ⟨T, hT, e⟩ := N10_6Fin.exists_cl ha hl hs.1 hle
  refine ⟨T, ?_, (ENNReal.coe_le_coe.2 hT).trans ht, by rw [N10_6Fin.seg_part ha hl, e]⟩
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ T from bot_le) with h2 | h2
  · rw [← h2, N10_6Fin.cl_zero ha hl] at e
    exact absurd e h0.ne
  · exact h2

/-! ### Almost every chord -/

/-- The chord `c` is the picture of the path of a fine stage. -/
def Path (d : ChordData) (c : Curve) : Prop := ∃ a, Fine d.w a ∧ a.path.map d.f = c

theorem ae_path {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) : ∀ᵐ c ∂d.law k, Path d c := by
  have h := N11_4Rfc.ae_nice_path hk hd.1
  have : IsProbabilityMeasure (chordal k d.w) := StageLaw.isProbabilityMeasure_chordal hk.1 hd.1.1
  show ∀ᵐ c ∂(chordal k d.w).map (fun c : Curve => c.map d.f), Path d c
  have hm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) := by
    refine ⟨fun c => N8_1Fin.imgB (N8_1Fin.bk d.f, c), N8_1Fin.measurable_imgB.comp measurable_prodMk_left, ?_⟩
    filter_upwards [N11_3Fin.ae_trace_half hk hd.1] with c h
    exact ((ite_eq_left h).trans (N17_2Chart.map_congr h (N8_1Fin.fill_bk hd.2.1.2))).symm
  filter_upwards [N11_1Rep.rd_fib hm h] with c hc
  obtain ⟨_, ⟨a, h1, -, rfl⟩, h3⟩ := hc
  exact ⟨a, h1, h3⟩

/-! ### The ends -/

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {z : Pt} {N₀ : ℕ} {B₀ : ℝ}

theorem turn_ends (e : End) : e.turn (pt 0) = pt 0 ∨ e.turn (pt 0) = pole := by
  cases e
  · exact Or.inl rfl
  · exact Or.inr N7_1C.exchange_zero

theorem turn_wal (h : Ready Φ N₀ B₀ z) (e : End) : e.turn (pt 0) ∈ wal Φ z.y := by
  rw [← wc_trace]
  unfold wc
  split_ifs with hi
  · rw [N9_4Fin.ray_split]; exact Or.inl (turn_ends e)
  · have hy := ((N11_4Sdj.firstTest_iff z.y).1 (h.around.first (by simpa using hi))).2.1
    rcases turn_ends e with h1 | h1
    · rw [h1]; exact ⟨0, I0, hy.1⟩
    · rw [h1]; exact ⟨1, I1, hy.2.1⟩

theorem turn_gate (G : N11_4Sdj.Geo Φ) (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) (e : End) : e.turn (pt 0) ∉ Φ.V Φ.b := fun hV => by
  obtain ⟨h1, h2⟩ := N11_4Sdj.act_box hb
  rw [(N11_4Sdj.V_act h1).1] at hV
  obtain ⟨q, hq, e1⟩ := hV
  have hB := (G.tube Φ.b h2).box
  obtain ⟨w, hw, rfl⟩ := hB.2.2 (image_mono (fun _ h => h.1) hq)
  have e2 : pt ((Real.exp (Φ.b.sign * Φ.h Φ.b) : ℂ) * w) = e.turn (pt 0) := e1
  have h3 : 0 < ((Real.exp (Φ.b.sign * Φ.h Φ.b) : ℂ) * w).im := by
    rw [Complex.im_ofReal_mul]
    exact mul_pos (Real.exp_pos _) hw
  rcases turn_ends e with h4 | h4
  · rw [h4] at e2; rw [OnePoint.coe_injective e2] at h3; exact lt_irrefl _ h3
  · rw [h4] at e2; exact OnePoint.coe_ne_infty _ e2

/-! ### The strokes of a chord -/

theorem run_part {c : Curve} {t v : ℝ} (ht : t ∈ I) (hv : v ∈ I) : (c.part 0 t).run v = c.run (t * v) := N1_1.part_run c ht hv

/-- The two forms of the clause `first`. -/
theorem first_iff {σ : Curve} (hs : σ.Simple) {V W E : Set Sph} : σ.trace ∩ (V ∪ (W ∩ (E \ {σ.start}))) ⊆ {σ.finish} ↔
    σ.trace ∩ V ⊆ {σ.finish} ∧ Disjoint σ.openTrace (W ∩ E) := by
  constructor
  · intro h
    refine ⟨fun p hp => h ⟨hp.1, Or.inl hp.2⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨v, hv, rfl⟩ ⟨h1, h2⟩
    have hvI : v ∈ I := ⟨hv.1.le, hv.2.le⟩
    have h3 : σ.run v = σ.run 1 := h ⟨⟨v, hvI, rfl⟩, Or.inr ⟨h1, h2, fun e => hv.1.ne' (hs hvI I0 e)⟩⟩
    exact hv.2.ne (hs hvI I1 h3)
  · rintro ⟨h1, h2⟩ p ⟨hp, hV | ⟨hW, hE, hne⟩⟩
    · exact h1 ⟨hp, hV⟩
    · obtain ⟨v, hv, rfl⟩ := hp
      rcases hv.1.eq_or_lt with h3 | h3
      · exact absurd (by rw [← h3]; rfl) hne
      rcases hv.2.eq_or_lt with h4 | h4
      · rw [h4]; rfl
      · exact (disjoint_left.1 h2 ⟨v, ⟨h3, h4⟩, rfl⟩ ⟨hW, hE⟩).elim

/-- **For almost every chord: the beginning up to the time `t` is a stroke iff it satisfies `Cnd`.** -/
theorem stroke_iff (T : N11_4Sch.Site Φ Dm) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {c : Curve} (hc : Path z.d c) {t : ℝ} (ht : t ∈ I) :
    Stroke Φ z (c.part 0 t) ↔ Cnd Φ z.x z.y z.u z.m (c.part 0 t) := by
  have hP := (N11_4Ssn.linked h hi).path
  constructor
  · intro H
    obtain ⟨h1, h2⟩ := (first_iff H.simple).1 H.first
    refine ⟨H.simple, H.mid.symm, hP ▸ H.meet, h1, h2, H.sofar, ?_, fun hg => ?_⟩
    · rcases H.stop with ⟨a, b, c, d⟩ | h3
      · exact Or.inl ⟨a, b, (mid_iff a d H.sofar).1 c, d⟩
      · exact Or.inr h3
    · rcases H.stop with ⟨a, b, -⟩ | ⟨-, -, a, -⟩
      · exact turn_gate T.geo a Φ.b (hg ▸ b)
      · exact a (hg ▸ Or.inr (N11_4Rfl.end_near _ _))
  · intro H
    have p := part_pos ht H.simple
    obtain ⟨a, hf, e⟩ := hc
    have hcl : a.path.trace ⊆ closure half := N4_1.trace_path_subset hf.reg.gen
    have hcf : ContinuousOn z.d.f (closure half) := h.good.2.1.2
    obtain ⟨φ, k1, k2, k3, k4, k5, k6⟩ := N77_3Fin.Sup.map_clock (c := a.path) (F := z.d.f) (hcf.mono hcl)
    rw [e] at k5 k6
    have k0 : φ 0 = 0 := by
      obtain ⟨s, hs, h1⟩ := k4 0 I0
      exact le_antisymm (h1 ▸ k1 I0 hs hs.1) (k2 I0).1
    have r0 : a.path.run 0 = pt 0 := (N4_3Start.path_start hf.reg.gen).trans (by simp [realPt])
    have st : c.run 0 = z.d.launch := by
      have h1 := k5 0 I0
      rw [k0, r0] at h1; exact h1
    have st' : (c.part 0 t).start = z.d.launch := by
      show (c.part 0 t).run 0 = _
      rw [run_part ht I0, mul_zero]; exact st
    have stop : (N11_4Sde.Boxed Φ.i Φ.b Φ.u ∧ (c.part 0 t).finish ∈ Φ.V Φ.b ∧ Φ.Mid z.y (way z.u (z.m.join (c.part 0 t))) ∧
        Φ.arc (way z.u (z.m.join (c.part 0 t))) = z.m.join (c.part 0 t)) ∨
        ((c.part 0 t).finish ∈ wal Φ z.y ∧ (c.part 0 t).finish ∈ ded Φ z.y ∧ (c.part 0 t).finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b ∧
          Disjoint (c.part 0 t).trace (core Φ Φ.b)) := by
      rcases H.stop with ⟨a, b, c, d⟩ | h3
      · exact Or.inl ⟨a, b, (mid_iff a d H.sofar).2 c, d⟩
      · exact Or.inr h3
    refine ⟨H.simple, st', ?_, ?_, H.mid.symm, hP ▸ H.meet, (first_iff H.simple).2 ⟨H.gate, H.low⟩, H.sofar, stop, hi⟩
    · obtain ⟨s, hs, rfl⟩ := k4 t ht
      have s0 : 0 < s := lt_of_le_of_ne hs.1 fun h0 => p.ne' (by rw [← h0]; exact k0)
      obtain ⟨S, h1, h2, h3⟩ := seg_of hf hs s0 fun h1 h2 => by
        refine H.goal ?_
        show (c.part 0 (φ s)).run 1 = _
        rw [run_part ht I1, mul_one, k5 s hs, h1]
        rw [show a.path.run 1 = pole from StrongMarkov.path_finish' hf.reg.gen h2]
        exact h.goal
      exact ⟨a, S, hf, h1, h2, by rw [h3]; exact k6 s hs⟩
    · rintro _ ⟨v, hv, rfl⟩
      have hvI : v ∈ I := ⟨hv.1.le, hv.2.le⟩
      set q := (c.part 0 t).run v with hq
      have qt : q ∈ (c.part 0 t).trace := ⟨v, hvI, rfl⟩
      have qs : q ≠ (c.part 0 t).start := fun h1 => hv.1.ne' (H.simple hvI I0 h1)
      have qP : q ∉ z.P.trace := fun h1 => qs (H.meet ⟨qt, hP ▸ h1⟩)
      obtain ⟨s, hs, h1⟩ := k4 (t * v) (unitInterval.mul_mem ht hvI)
      have eq : q = z.d.f (a.path.run s) := by rw [hq, run_part ht hvI, ← h1, k5 s hs]
      have hx : a.path.run s ∈ closure half := hcl ⟨s, hs, rfl⟩
      have bk : ∀ (τ : Side) (r : ℝ), r ∈ τ.ray → a.path.run s = realPt r → q ∈ wal Φ z.y := by
        intro τ r hr h2
        have h3 : q ∈ bank z.d.f τ := ⟨_, ⟨r, hr, rfl⟩, by rw [eq, h2]⟩
        rcases h.banks τ h3 with h4 | h4
        · by_cases h5 : N11_4.departSide Φ.a τ = Φ.s
          · rw [h5, N11_4Scw.wal_flk] at h4; exact h4
          · have h6 : flk Φ z.x z.y (N11_4.departSide Φ.a τ) = z.x := by simp [flk, h5]
            rw [h6] at h4
            rcases N11_4Scw.mid_ends h h4 fun h7 => disjoint_left.1 H.mid h7 qt with h7 | h7
            · rw [h7]; exact turn_wal h _
            · rw [h7]; exact turn_wal h _
        · exact absurd h4 qP
      rcases N7_4Fin.real_cases .left hx with h2 | h2 | h2 | h2 | h2
      · exact Or.inl ⟨_, h2, eq.symm⟩
      · right
        rw [eq, h2, show z.d.f pole = Φ.b.turn (pt 0) from h.goal]; exact turn_wal h _
      · exact absurd (by rw [eq, h2, st']; rfl) qs
      · obtain ⟨r, hr, h3⟩ := h2; exact Or.inr (bk _ r hr h3.symm)
      · obtain ⟨r, hr, h3⟩ := h2; exact Or.inr (bk _ r hr h3.symm)

end IGBlueprint.Lib.N11_4Shk
