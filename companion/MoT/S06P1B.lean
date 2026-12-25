import MoT.S06O3
import MoT.Anc6EDef

/-!
# P1, part B: along one path the field beyond the cut is right continuous; fields read on countably many tests
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P1

open Anc6

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip}
  {pos : ℝ≥0 → Ω → ℝ}

omit mΩ in
/-- A time of positive separation after the initial zero lies in a gap. -/
theorem exists_gap {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {ω : Ω} (hc : Continuous fun t => D t ω)
    (hz : ∀ j, D (S j ω) ω = 0) (hex : ∀ t, ∃ j, t ≤ S j ω) {s : ℝ≥0} (h0 : S 0 ω ≤ s) (hs : 0 < D s ω) :
    ∃ g : Gap D S ω, s ∈ Ioo g.1.1 g.1.2 := by
  set F : Set ℝ≥0 := {t | D t ω = 0} with hF
  have hcl : IsClosed F := isClosed_eq hc continuous_const
  have hsF : s ∉ F := fun h => hs.ne' h
  have hb : (F ∩ Ici s).Nonempty := by
    obtain ⟨j, hj⟩ := hex s
    exact ⟨S j ω, hz j, hj⟩
  have hb' : sInf (F ∩ Ici s) ∈ F ∩ Ici s := (hcl.inter isClosed_Ici).csInf_mem hb (OrderBot.bddBelow _)
  have ha : (F ∩ Iic s).Nonempty := ⟨S 0 ω, hz 0, h0⟩
  have hbd : BddAbove (F ∩ Iic s) := ⟨s, fun _ h => h.2⟩
  have ha' : sSup (F ∩ Iic s) ∈ F ∩ Iic s := (hcl.inter isClosed_Iic).csSup_mem ha hbd
  have h1 : sSup (F ∩ Iic s) < s := lt_of_le_of_ne ha'.2 fun h => hsF (h ▸ ha'.1)
  have h2 : s < sInf (F ∩ Ici s) := lt_of_le_of_ne hb'.2 fun h => hsF (h ▸ hb'.1)
  have h3 : S 0 ω ≤ sSup (F ∩ Iic s) := le_csSup hbd ⟨hz 0, h0⟩
  have h4 : Lev.IsGap F (sSup (F ∩ Iic s)) (sInf (F ∩ Ici s)) := by
    refine ⟨h1.trans h2, ha'.1, hb'.1, fun t ht hFt => ?_⟩
    rcases le_total t s with h | h
    · exact absurd (le_csSup hbd (show t ∈ F ∩ Iic s from ⟨hFt, h⟩)) (not_le.2 ht.1)
    · exact absurd (csInf_le (OrderBot.bddBelow _) (show t ∈ F ∩ Ici s from ⟨hFt, h⟩)) (not_le.2 ht.2)
  exact ⟨⟨(sSup (F ∩ Iic s), sInf (F ∩ Ici s)), h4, h3⟩, h1, h2⟩

/-- **Continuity along a path.** For almost every path: if `t_n → s` and `s` is a legal cut, then `t_n` is legal eventually, and the
field beyond the cut converges on each test. -/
theorem ae_tendsto (E : Exploration γ w P 𝒢 D S H pos) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, S 0 ω ≤ s → 0 < D s ω →
    ∀ t : ℕ → ℝ≥0, (∀ n, s ≤ t n) → Tendsto t atTop (𝓝 s) →
      (∀ᶠ n in atTop, S 0 ω ≤ t n ∧ 0 < D (t n) ω) ∧
      ∀ (d : ℝ) (φ : Test rightStrip), Tendsto (fun n => fresh d (H (t n) ω) φ) atTop (𝓝 (fresh d (H s ω) φ)) := by
  filter_upwards [E.cont, E.nonneg, E.zero, E.exhaust, E.chart, E.cut, E.modes] with ω hc hn hz hex hch hcut hm s h0 hs t hst ht
  obtain ⟨g, hg⟩ := exists_gap hc hz hex h0 hs
  have hev : ∀ᶠ n in atTop, t n ∈ Ioo g.1.1 g.1.2 := ht.eventually (isOpen_Ioo.mem_nhds hg)
  have hpos : ∀ r ∈ Ioo g.1.1 g.1.2, 0 < D r ω := fun r hr => lt_of_le_of_ne (hn r) fun h => g.2.1.empty r hr h.symm
  have htog : ∀ᶠ n in atTop, Together D S ω s (t n) := hev.mono fun n h =>
    ⟨le_min h0 (h0.trans (hst n)), fun r hr => hpos r (ordConnected_Ioo.uIcc_subset hg h hr)⟩
  refine ⟨hev.mono fun n h => ⟨h0.trans (hst n), hpos _ h⟩, fun d φ => ?_⟩
  have h00 : slide 0 (H s ω) = H s ω := by
    have h := hch s s ⟨by simpa using h0, by simpa using hs⟩
    rw [sub_self] at h; exact h.symm
  have hp : Tendsto (fun n => pos (t n) ω - pos s ω) atTop (𝓝 0) := by
    have h1 : ContinuousAt (fun r => pos r ω) s := (hcut g).1.continuousAt (isOpen_Ioo.mem_nhds hg)
    simpa using (h1.tendsto.comp ht).sub_const (pos s ω)
  have h2 := ((S06O3.continuous_fresh (hm s h0 hs) d φ).tendsto 0).comp hp
  rw [h00] at h2
  refine h2.congr' (htog.mono fun n h => ?_)
  simp only [Function.comp_apply]
  rw [hch s (t n) h]

/-- A map into the distributions is a.e. measurable if its pairings with the tests are. -/
theorem aemeasurable_fld {U : Window} {μ : Measure Ω} {f : Ω → Fld U} (h : ∀ φ : Test U, AEMeasurable (fun ω => f ω φ) μ) :
    AEMeasurable f μ := by
  have hm : Measurable fun (g : Fld U) (j : ℕ × ℕ) => g (LQGMetric.distGen U j) :=
    measurable_pi_iff.2 fun j => LQGMetric.measurable_distOn_apply _
  have he := hm.measurableEmbedding (LQGMetric.injective_distOn_pairings U)
  exact he.aemeasurable_comp_iff.1 (aemeasurable_pi_iff.2 fun j => h _)

end MoT.S06P1
