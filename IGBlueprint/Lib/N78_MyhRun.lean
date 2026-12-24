import IGBlueprint.Lib.N78_MyhPos
import IGBlueprint.Lib.N78_MvcHrm
import IGBlueprint.Lib.N78_MubFlw
import IGBlueprint.Lib.N78_MugEx

/-!
# Node 78.1, `MoveSideStep`: the run of the piece, and its clock

`reg_of_run`, `env_of_run`: a run which traces a simple curve is regular, with all that is needed for its boundary values. `stay_clock`: the change of clock between the
moving path in a chamber and its piece in the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mub IGBlueprint.Lib.N78_Mvp
open IGBlueprint.Lib.N42_1Fin (Reg)

variable {k : ℝ} {w : Word} {c : Curve} {a : Stage}

/-- **A run which traces a simple curve is regular.** -/
theorem reg_of_run (h : IsRunOf w c a) (hs : c.Simple) : Reg w a := by
  refine ⟨h.1, h.2.1, h.2.2.1.1, transports_of h (life_pos h hs), ?_⟩
  by_cases hl : a.life = ⊤
  · refine fun s _ t _ e => (facts_of_run h hs).simple.1 ?_ ?_ e
    · show (s : ℝ≥0∞) < a.life; rw [hl]; exact ENNReal.coe_lt_top
    · show (t : ℝ≥0∞) < a.life; rw [hl]; exact ENNReal.coe_lt_top
  · obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, a.life = T := ⟨a.life.toNNReal, (ENNReal.coe_toNNReal hl).symm⟩
    obtain ⟨b, hb, h1, -, h2, -⟩ := exists_long h hs hT
    refine fun s hs' t ht e => ?_
    have hs' : (s : ℝ≥0∞) ≤ a.life := hs'
    have ht : (t : ℝ≥0∞) ≤ a.life := ht
    rw [hT] at hs' ht
    refine hb.simple.1 ?_ ?_ ((h2 s (ENNReal.coe_le_coe.1 hs')).trans (e.trans (h2 t (ENNReal.coe_le_coe.1 ht)).symm))
    · show (s : ℝ≥0∞) < b.life; rw [h1]; exact ENNReal.coe_lt_top
    · show (t : ℝ≥0∞) < b.life; rw [h1]; exact ENNReal.coe_lt_top

theorem env_of_run (h : IsRunOf w c a) (hs : c.Simple) (hw : w.ordered) : Env k w a (flowMean k w c) := by
  have hc : a.path = c := h.2.2.2
  subst hc
  exact N78_Mvc.env_of (facts_of_run h hs) (reg_of_run h hs) hw h (life_pos h hs) (lims_of_run h hs)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {α β : ℝ}

/-- The word of a chamber is ordered. -/
theorem word_ord (hp : p.good) (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) {v : Word}
    (hv : ChamberWord p I A second D v) : v.ordered := by
  rcases hv with ⟨-, rfl⟩ | ⟨-, h, -⟩
  · exact (N78_Mug.word_ready hp hI o hD).1
  · exact h.1.1

theorem back (hM : D.marked) {x : Sph} (hx : x ∈ closure D.U) :
    InverseOn D.chart (closure half) x ∈ closure half ∧ D.chart (InverseOn D.chart (closure half) x) = x := by
  obtain ⟨q, hq, e1, e2, -⟩ := N78_Mhd.place hM hx
  rw [e2]; exact ⟨hq, e1⟩

/-- **The clock of the piece.** -/
theorem stay_clock (hB : B.Simple) (hM : D.marked) (St : Stay I B D α β) : ∃ κ : ℝ → ℝ, StrictMonoOn κ (Icc α β) ∧ ContinuousOn κ (Icc α β) ∧
    MapsTo κ (Icc α β) (Icc 0 1) ∧ (∀ r ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc α β, κ t = r) ∧
      ∀ t ∈ Icc α β, (cellPiece I D B).run (κ t) = InverseOn D.chart (closure half) (B.run t) := by
  have hd : 0 < β - α := sub_pos.2 St.lt
  have cB := N17_2Window.continuous_run B
  set g := InverseOn D.chart (closure half) with hg
  obtain ⟨φ, f1, f2, f3, -, -, f6, f7⟩ := N11_1FinFin.clock_exists (F := fun s => B.run (α + (β - α) * s)) (cB.comp (by fun_prop)).continuousOn
  have eP : Curve.ofFun (fun s => B.run (α + (β - α) * s)) = B.part α β := rfl
  rw [eP] at f7
  have m : ∀ s ∈ Icc (0 : ℝ) 1, α + (β - α) * s ∈ Icc α β := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hU : MapsTo (B.part α β).run (Icc 0 1) (closure D.U) := fun s hs => by
    obtain ⟨s', hs', rfl⟩ := f6 s hs
    rw [f7 s' hs']; exact St.sub _ (m s' hs')
  obtain ⟨ψ, g1, g2, g3, -, -, g6, g7⟩ := N11_1FinFin.clock_exists (F := fun s => g ((B.part α β).run s))
    ((N78_Mxd.inv_cont hM).comp (N17_2Window.continuous_run _).continuousOn hU)
  have eC : Curve.ofFun (fun s => g ((B.part α β).run s)) = cellPiece I D B := St.piece.symm
  rw [eC] at g7
  set ι : ℝ → ℝ := fun t => (t - α) / (β - α) with hι
  have i1 : MapsTo ι (Icc α β) (Icc 0 1) := fun t ht => ⟨div_nonneg (sub_nonneg.2 ht.1) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  have i2 : ∀ t, α + (β - α) * ι t = t := fun t => by simp only [hι]; field_simp; ring
  have run : ∀ t ∈ Icc α β, (cellPiece I D B).run (ψ (φ (ι t))) = g (B.run t) := fun t ht => by
    rw [g7 _ (f3 (i1 ht)), f7 _ (i1 ht), i2]
  have mono : MonotoneOn (fun t => ψ (φ (ι t))) (Icc α β) := fun s hs t ht h =>
    g1 (f3 (i1 hs)) (f3 (i1 ht)) (f1 (i1 hs) (i1 ht) (div_le_div_of_nonneg_right (by linarith) hd.le))
  have inj : InjOn (fun t => ψ (φ (ι t))) (Icc α β) := fun s hs t ht h => by
    have h1 : g (B.run s) = g (B.run t) := by rw [← run s hs, ← run t ht]; exact congrArg _ h
    have h2 := congrArg D.chart h1
    rw [(back hM (St.sub s hs)).2, (back hM (St.sub t ht)).2] at h2
    exact hB ⟨St.pos.trans hs.1, hs.2.trans St.le⟩ ⟨St.pos.trans ht.1, ht.2.trans St.le⟩ h2
  refine ⟨fun t => ψ (φ (ι t)), fun s hs t ht h => lt_of_le_of_ne (mono hs ht h.le) fun e => h.ne (inj hs ht e), ?_, fun t ht => g3 (f3 (i1 ht)), fun r hr => ?_, run⟩
  · exact g2.comp (f2.comp (by fun_prop) i1) fun t ht => f3 (i1 ht)
  · obtain ⟨s, hs, rfl⟩ := g6 r hr
    obtain ⟨u, hu, rfl⟩ := f6 s hs
    refine ⟨α + (β - α) * u, m u hu, ?_⟩
    have : ι (α + (β - α) * u) = u := by simp only [hι]; field_simp; ring
    show ψ (φ (ι _)) = _
    rw [this]

end IGBlueprint.Lib.N78_Myh
