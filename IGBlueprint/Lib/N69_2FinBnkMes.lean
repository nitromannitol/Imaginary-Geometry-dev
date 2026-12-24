import IGBlueprint.Lib.N69_2FinBnkTrk
import IGBlueprint.Lib.N69_3FinPth
import IGBlueprint.Lib.N47_4FinTog
import IGBlueprint.Lib.N47_2FinPieRun
import IGBlueprint.Lib.N63_1FinCvd

/-!
# Node 69.2, `BankStep`: the outward chart of a copy is measurable, and a fixed walk follows the curves of its field

`toO a i` (69.3): from the half-plane of the copy `i` to the outward half-plane. `out_meas`: at each closed point it is a measurable function of the field.
`wk_cvd`: for fixed boundary data the walk `Wal.wk k b s ω` follows the curves (`cds`) of the field `ω`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_3Fin (toO toD toO_cont toO_maps code code_meas exists_charts toD_cont Charts)
open IGBlueprint.Lib.N63_1Fin (Cvd cvd_of_fol)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N59_1Fin (ev)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ}

/-- Each closed point is a limit of interior points. -/
theorem seq_to {p : Sph} (hp : p ∈ closure half) : ∃ x : ℕ → ℂ, (∀ n, x n ∈ H) ∧ Tendsto (fun n => pt (x n)) atTop (𝓝 p) := by
  obtain ⟨y, hy, h1⟩ := mem_closure_iff_seq_limit.1 hp
  choose x hx e using hy
  exact ⟨x, hx, h1.congr fun n => (e n).symm⟩

/-- **The outward chart is measurable.** -/
theorem out_meas (hK : narrow K) (hu : u ∈ H) (i : ℕ) {p : Sph} (hp : p ∈ closure half) :
    AEMeasurable (fun g => toO (low K w u g) (cpyN (low K w u g) i) p) ((w.field K).restrict (Reg K w u)) := by
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  obtain ⟨h1, h2, κ, h⟩ := low_rdm (w := w) hK hu i
  have hcode : AEMeasurable (fun g => code (low K w u g)) ((w.field K).restrict (Reg K w u)) := code_meas hb h.given.1 (h2.mono fun g e => e.slit)
  obtain ⟨F, hF, hFe⟩ := exists_charts hu i
  have hto : Measurable (toOut u) := (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u hu)).measurable
  obtain ⟨x, hx, hl⟩ := seq_to hp
  have h3 : AEMeasurable (fun g => toD u (low K w u g) (cpyN (low K w u g) i) p) ((w.field K).restrict (Reg K w u)) := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun (m : ℕ) g => F (code (low K w u g)) (pt (x m)))
      (fun m => (hF.meas ⟨x m, hx m⟩).comp_aemeasurable hcode) ?_
    filter_upwards [h2] with g e
    have h4 : ∀ m, F (code (low K w u g)) (pt (x m)) = toD u (low K w u g) (cpyN (low K w u g) i) (pt (x m)) := fun m => hFe _ e.slit ⟨_, hx m, rfl⟩
    simp only [h4]
    exact (toD_cont (i := cpyN (low K w u g) i) hu e.slit (gap_ne e.slit.mid) p hp).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun m => subset_closure ⟨_, hx m, rfl⟩⟩)
  refine (hto.comp_aemeasurable h3).congr ?_
  filter_upwards [h2] with g e
  show toOut u (roundOut u (toO _ _ _)) = _
  rw [N47_4Fin.back_out hu (toO_maps e.slit (gap_ne e.slit.mid) hp)]

/-- The normalized curve of a run is the curve. -/
theorem fun_run (c : Curve) : Curve.ofFun c.run = c := by
  have e : c.part 0 1 = Curve.ofFun c.run := by unfold Curve.part; congr 1; funext s; simp
  rw [← e]; exact StrongMarkov.part_zero_one' c

/-- **A walk of fixed data follows the curves of its field.** -/
theorem wk_cvd {ι : Type} [Countable ι] {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (s : Side) (ha : b.permits k [ev s]) {q : ℕ → ℂ} (hq : denseList hWin q)
    {ws : ι → Window × Window} (hws : Basis (points hWin) ws) : ∀ᵐ g ∂b.law, Cvd (N47_2Fin.Wal.wk k b s g) id (cds k s.θ q ws g) := by
  filter_upwards [ae_all_iff.2 (N47_2Fin.Pie.run_fol (θ := s.θ) (s := s) hk (N47_2Fin.Pie.shortHelpers hk) (N47_2Fin.Pie.planeVersion hk) hb (N47_2Fin.side_valid s) ha hq hws)] with g h
  have h1 := h (Outward.count k b [ev s] g)
  rw [← fun_run (N47_2Fin.Wal.wk k b s g)]
  refine cvd_of_fol (Ψ := id) (N17_2Window.continuous_run _).continuousOn continuousOn_id ?_
  rw [image_id]; exact h1

end IGBlueprint.Lib.N69_2Fin
