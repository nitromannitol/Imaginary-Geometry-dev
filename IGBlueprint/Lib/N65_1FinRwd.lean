import IGBlueprint.Lib.N65_1FinWin
import IGBlueprint.Lib.N65_1FinRnd

/-!
# Node 65.1: the reference world at the base time

`shore_base`: at a visit `T` of the opposite side which is a limit of earlier real points there are a base time `t₀ < T` and a time `t₃ > T` such that the rest
of the line from `t₀` until `t₃` is, in a window, the line of a reference world. The tests of the cuts between `t₀` and `t₃` are the ones of the reference line.
`cutd_word`: the word and the field behind a cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zip_plate trace_eta pt_zip)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later)
open IGBlueprint.Lib.N47_3Fin (HP mv logG robT robT_eq eta_im mem_cl)
open IGBlueprint.Lib.N63_6Fin (Sym)
open QuantumZipper (Hbar fwdHull)

variable {U : Set (Word × (Curve × HField))} {d : Fusion} {c : Candidate}

/-- **The word and the field behind the cut.** -/
theorem cutd_word {m : ℚ × ℚ × ℚ} {b : ℝ} {t' : ℝ≥0} (hF : Fit d c) (hC : IsCut d c m t') (hl : (t' : ℝ≥0∞) < (str d c).life) :
    (run d c m b 1).state.w = (str d c).reword (strW d c) t' ∧ (run d c m b 1).state.h = (str d c).active (dual d.K) (ini d c).state.h t' := by
  set i := shiftT (slt d c).log (cutT c (Fusion.side d) m) with hi
  have e1 : run d c m b 1 = (ini d c).flow (dual d.K) i := by
    show Outward.step (dual d.K) [i, heldT d b] (ini d c) = _
    refine step_flow (fun h => ?_) rfl hF.runs
    rcases h with h | h
    · exact Bool.false_ne_true h
    · exact absurd h (by show ¬ 2 ≤ 0; norm_num)
  have e2 : i.test (ini d c).log ((ini d c).state.strand (dual d.K) i.θ) = t' := cut_test hF hC
  have e3 : ftime (ini d c) (dual d.K) i = t' := by
    unfold ftime; rw [e2]; exact min_eq_left hl.le
  have e4 : ftime (ini d c) (dual d.K) i < ⊤ := by rw [e3]; exact ENNReal.coe_lt_top
  have e6 : (ini d c).state.strand (dual d.K) i.θ = str d c := rfl
  rw [e1, flow_fin e4, e3, e2, e6]
  exact ⟨rfl, rfl⟩

/-- **The test of a cut on a line which follows the rest of the first line.** -/
theorem test_later {t₀ t₃ t' : ℝ≥0} {m : ℚ × ℚ × ℚ} {l : WordLog} {w' : Word} {a' : Stage} (hF : Fit d c)
    (R : Rst (str d c) (later (str d c) (strW d c) t₀) t₀) (hl : ∀ z : HP, pt (mv l z) = (slt d c).state.chart ((str d c).zipChart t₀ (pt z)))
    (ha' : Reg w' a') (hs : ∀ s ≤ t₃ - t₀, (later (str d c) (strW d c) t₀).η s = a'.η s) (h1 : t₀ < t') (h2 : t' < t₃) (hC : IsCut d c m t') :
    (cutT c (Fusion.side d) m).test l a' = ((t' - t₀ : ℝ≥0) : ℝ≥0∞) := by
  have hreg := hF.ok.reg
  have g := hreg.geo R.pos R.lt.le
  have hpl := zip_plate hreg R.pos R.lt.le
  have hc : ContinuousOn (fun z : ℂ => place d c (pt (zipMap (str d c) t₀ z))) {z | 0 ≤ z.im} :=
    ((place_cont hF).comp OnePoint.continuous_coe.continuousOn fun z hz => mem_cl hz).comp hpl.cont hpl.maps
  have hG : ∀ z : HP, logG c.outward l z = place d c (pt (zipMap (str d c) t₀ z)) := fun z => by
    unfold logG
    rw [hl z, pt_zip g (show 0 ≤ (z:ℂ).im from le_of_lt z.2)]; rfl
  show robT (disk m) (logG c.outward l) a'.η = _
  rw [robT_eq (disk_closed m) hc hG ha'.cont (eta_im ha')]
  have key : ∀ s ≤ t₃ - t₀, zipMap (str d c) t₀ (a'.η s) = (str d c).η (t₀ + s) := fun s h => by rw [← hs s h, N59_1Fin.later_tip R s]
  have h3 : t' - t₀ ≤ t₃ - t₀ := tsub_le_tsub_right h2.le _
  unfold HitProgram.firstHit
  refine le_antisymm (sInf_le ⟨t' - t₀, ?_, rfl⟩) (le_sInf ?_)
  · show place d c (pt (zipMap (str d c) t₀ (a'.η (t' - t₀)))) ∈ disk m
    rw [key _ h3, add_tsub_cancel_of_le h1.le]; exact hC.first.1
  · rintro _ ⟨s, h4, rfl⟩
    rw [ENNReal.coe_le_coe]
    rcases le_total s (t₃ - t₀) with h5 | h5
    · have h6 : place d c (pt (zipMap (str d c) t₀ (a'.η s))) ∈ disk m := h4
      rw [key _ h5] at h6
      exact tsub_le_iff_left.2 (hC.first.2 h6)
    · exact h3.trans h5

/-- **The base time and its reference world.** -/
theorem shore_base (hU : MarkSet (dual d.K) U) (S : Shore U d c) (hc : c ∈ radialComparisons d.K d.w d.u) {T : ℝ≥0}
    (hT : (T : ℝ≥0∞) < (str d c).life) {x : ℝ} (hx : x ∈ (Fusion.side d).opp.ray) (he : (str d c).η T = (x : ℝ))
    (hcon : ∀ s₂ < T, ∃ s₁, s₂ < s₁ ∧ s₁ < T ∧ ((str d c).η s₁).im = 0) :
    ∃ t₀ t₃ : ℝ≥0, 0 < t₀ ∧ t₀ < T ∧ T < t₃ ∧ (t₃ : ℝ≥0∞) < (str d c).life ∧ Rst (str d c) (later (str d c) (strW d c) t₀) t₀ ∧
      Reg ((str d c).reword (strW d c) t₀) (later (str d c) (strW d c) t₀) ∧
      ∃ (T' : cuts d.K d.w d.u → Stage → ℝ≥0∞) (w' : Word) (a' : Stage) (h' : HField) (V : Set ℂ),
        World (dual d.K) (Fusion.side d) U T' (gaps (dual d.K)) w' a' h' ∧ IsOpen V ∧ Agr V ((str d c).active (dual d.K) (strF d c) t₀) h' ∧
        (∀ s ≤ t₃ - t₀, (later (str d c) (strW d c) t₀).η s = a'.η s ∧ (later (str d c) (strW d c) t₀).W s = a'.W s) ∧
        a'.η (T - t₀) ∈ V ∧ fwdHull a'.toDrive.realDriver ((T - t₀ : ℝ≥0) : ℝ) ⊆ V ∧
        ∀ m t', t₀ < t' → t' < t₃ → IsCut d c m t' → ∃ i, T' i a' = ((t' - t₀ : ℝ≥0) : ℝ≥0∞) := by
  have hF := S.fit
  have hreg := hF.ok.reg
  have hw : (strW d c).ordered := hF.runs.2.1
  have hT0 : 0 < T := pos_iff_ne_zero.2 fun e => by
    rw [e, hreg.gen.1.1] at he
    have h1 : (0:ℝ) = x := ofReal_injective he
    rw [← h1] at hx; simp [Side.ray] at hx
  have hm : x ∉ (strW d c).marks := fun hm => by
    obtain ⟨m, hm, e⟩ := N42_1Fin.mark_side hw hx hm
    exact (hF.ok.visit T hT0 hT.le _ x hx he).1 ⟨m.2, by rw [← e]; exact hm⟩
  obtain ⟨q, t₀, t₃, hq, h0, h0T, hT3, h3l, ρ₁, ρ₂, r1, r2, c1, c2, n, hn⟩ :=
    base_time hreg hw hT hx he hm (S.low T hT0 hT _ x hx he) hcon hF.rat
  have h0l : (t₀ : ℝ≥0∞) < (str d c).life := (ENNReal.coe_lt_coe.2 h0T).trans hT
  obtain ⟨R, hb⟩ := hF.rat q (hq ▸ h0) (hq ▸ h0l)
  obtain ⟨e, he1, he2⟩ := S.ref q (hq ▸ h0) (hq ▸ h0l)
  have hself := S.self q (hq ▸ h0) (hq ▸ h0l)
  rw [← hq] at R hb he1 he2 hself
  have hwo : ((str d c).reword (strW d c) t₀).ordered := by
    obtain ⟨W, -, -, -, -, -, -, h5⟩ := hreg.alive h0 h0l.le
    exact h5 hw
  obtain ⟨h', hA, hset⟩ := he2 (Fusion.side d) ρ₁ ρ₂ n ⟨r1, r2, hwo, fun r hr => c1 r hr.2, fun r hr => c2 r hr.2⟩
  have X := world_of (cutw_flat hwo (r1.trans_le r2) fun r hr => c2 r hr.2) hset
  obtain ⟨a1, a2, a3⟩ := rays_spec (Fusion.side d) r1 (r1.trans_le r2)
  obtain ⟨θ, hθ⟩ := Lb_sym a1 a2 n
  have hLV := Lb_image (A := (rays (Fusion.side d) ρ₁ ρ₂).1) (β := (rays (Fusion.side d) ρ₁ ρ₂).2) n
  have hVo := Vb_open a1 a2 n
  obtain ⟨v, hv⟩ := X.samp
  have h03 : t₀ < t₃ := h0T.trans hT3
  have hbl : ((t₃ - t₀ : ℝ≥0) : ℝ≥0∞) < (later (str d c) (strW d c) t₀).life := by
    rw [R.life]
    refine lt_tsub_iff_right.2 ?_
    rw [← ENNReal.coe_add, tsub_add_cancel_of_le h03.le]; exact h3l
  have hsame := same_upto hU hb hself X.reg X.top hv hθ (by rw [hLV]; exact hVo) (by rw [hLV]; exact hA) (tsub_pos_of_lt h03) hbl (by rw [hLV]; exact hn)
  have hle : T - t₀ ≤ t₃ - t₀ := tsub_le_tsub_right hT3.le _
  have himg : (sampleStage (dual d.K, cutw (Fusion.side d) ρ₂ ((str d c).reword (strW d c) t₀), h')).η '' Icc 0 (T - t₀) ⊆ Vr (Fusion.side d) ρ₁ ρ₂ n := by
    rintro _ ⟨s, hs, rfl⟩
    rw [← (hsame s (hs.2.trans hle)).1]; exact hn ⟨s, ⟨hs.1, hs.2.trans hle⟩, rfl⟩
  refine ⟨t₀, t₃, h0, h0T, hT3, h3l, R, hb, _, _, _, h', Vr (Fusion.side d) ρ₁ ρ₂ n, X, hVo, hA, hsame, himg ⟨_, ⟨zero_le, le_rfl⟩, rfl⟩,
    hull_in X.reg (by rw [X.top]; exact ENNReal.coe_lt_top) a1 a2 himg, fun m t' h1 h2 hC => ?_⟩
  exact ⟨⟨cutT c (Fusion.side d) m, c, hc, Fusion.side d, m, rfl⟩, test_later hF R he1 X.reg (fun s hs => (hsame s hs).1) h1 h2 hC⟩

end IGBlueprint.Lib.N65_1Fin
