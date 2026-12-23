import IGBlueprint.Lib.N72_7FinFmkWrd
import IGBlueprint.Lib.N72_7FinFmkStp
import IGBlueprint.Lib.N72_3FinNor
import IGBlueprint.Lib.N72_4FinCod

/-!
# Node 72.7, `MarkovStep`: one stop after the collision

`Bad`: the Borel set of the pairs whose rest at the stop `stb s n` is not in `𝒜`, although the mark is away from the driver. `bad_ae`: for each word `d` of total weight `p.c` with
all marks at the driver, the pair of `d` is almost surely not in `Bad`: the strong Markov property of 21.1 at the stop, and `At.kernel_mg` at the word of the stop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fmk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_2Fin N20_1Z
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem measurable_radC_W measurable_radC_V measurable_radC_rest measurable_rechart)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_7Fin.Fnr (Lan Usual aft)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : ConeProfile} {δ ε : ℝ} {𝒜 : Set DiskPair} {d : CircleWord}

/-- The rest at the stop is not usual. -/
def Bad (p : ConeProfile) (δ : ℝ) (𝒜 : Set DiskPair) (s : ℝ) (n : ℝ≥0) : Set DiskPair :=
  {u | (radC u.1).V 0 (stb s n u.1) - (radC u.1).W (stb s n u.1) ∈ Icc δ (2 * π - δ) ∧
    (mg ((radC u.1).rest (stb s n u.1)), (radC u.1).rechart (p.circular.strength p.K) (chi p.K) (-p.b) (stb s n u.1) u.2) ∉ 𝒜}

theorem meas_bad (hA : MeasurableSet 𝒜) (s : ℝ) (n : ℝ≥0) : MeasurableSet (Bad p δ 𝒜 s n) := by
  have h0 : Measurable fun u : DiskPair => (stb s n u.1, u.1) := ((measurable_stb s n).comp measurable_fst).prodMk measurable_fst
  have hW : Measurable fun u : DiskPair => (radC u.1).W (stb s n u.1) :=
    measurable_radC_W.comp (g := fun x : ℝ≥0 × Radial => (radC x.2).W x.1) h0
  have hV : Measurable fun u : DiskPair => (radC u.1).V 0 (stb s n u.1) :=
    (measurable_radC_V 0).comp (g := fun x : ℝ≥0 × Radial => (radC x.2).V 0 x.1) h0
  have hr : Measurable fun u : DiskPair => (radC u.1).rest (stb s n u.1) :=
    measurable_radC_rest.comp (g := fun x : ℝ≥0 × Radial => (radC x.2).rest x.1) h0
  have h3 : Measurable fun u : DiskPair => (radC u.1).rechart (p.circular.strength p.K) (chi p.K) (-p.b) (stb s n u.1) u.2 := by
    exact (measurable_rechart (p.circular.strength p.K) (chi p.K) (-p.b)).comp
      (g := fun x : DiskField × (ℝ≥0 × Radial) => (radC x.2.2).rechart (p.circular.strength p.K) (chi p.K) (-p.b) x.2.1 x.1)
      (f := fun u : DiskPair => (u.2, (stb s n u.1, u.1))) (measurable_snd.prodMk h0)
  exact MeasurableSet.inter (measurableSet_preimage (hV.sub hW) measurableSet_Icc) (measurableSet_preimage ((measurable_mg.comp hr).prodMk h3) hA).compl

theorem cls_self {a : CircleWord} (h : Cls a ε d) : Cls d ε d := ⟨sib_refl d, h.ord, h.low, h.high⟩

/-- The word of a stop. -/
theorem At.cut {q μ : ℝ} (h : At d ε 0) {r : Radial} (hr : Good d ε q μ r) (h0 : r.atCut d 0 = d) (t : ℝ≥0) :
    At (r.atCut d t) ε (r.oneGap t) := by
  obtain ⟨B, -, -, hrun, -⟩ := hr.run
  have hg := h.same hrun fun i => by
    rw [← N21_1Pair.cutLabel_gap r d 0 i]
    have h2 : ∀ (e : CircleWord) (he : e = d) (j : e.Idx), e.gap j = d.gap i := fun e he j => by subst he; rw [h.gap, h.gap]
    exact h2 _ h0 _
  refine ⟨h.pos, cls_self (hr.cut t), ?_, fun j => ?_, fun j => ?_⟩
  · rw [(sib_atCut (sib_refl d) r t).length]; exact h.len
  · obtain ⟨i, rfl⟩ := (N21_1Pair.cutLabel r d t).surjective j
    rw [N21_1Pair.cutLabel_offset, h.off]
  · obtain ⟨i, rfl⟩ := (N21_1Pair.cutLabel r d t).surjective j
    rw [N21_1Pair.cutLabel_gap, hg]

theorem strength_eq (ht : d.total = p.c) : d.strength p.K = p.circular.strength p.K := by
  unfold CircleWord.strength
  rw [ht, N72_2Fin.Fo.circ_total]

/-- **The pair of a word with all marks at the driver.** -/
theorem bad_ae (hp : Fit p) (hA : MeasurableSet 𝒜) (hU : Usual p δ 𝒜) (hd : At d ε 0) (ht : d.total = p.c) (s : ℝ) (n : ℝ≥0) :
    ∀ᵐ u ∂diskK p.K (-p.b) p.C d, u ∉ Bad p δ 𝒜 s n := by
  have hq := hK0 hp
  have h1 := ae_good (μ := -p.b / Real.sqrt p.K) hq hd.pos hd.cls
  have h2 : ∀ᵐ r ∂radial p.K (-p.b / Real.sqrt p.K) d, AllGen r.W := by
    filter_upwards [h1, N21_1Pair.ae_radialValidityEvent (μ := -p.b / Real.sqrt p.K) hq hd.cls.ord] with r hr hv
    exact N40_2Cor.allGen_of_event hr.1.life ⟨hr.1.contW, hr.1.contV⟩ hv
  obtain ⟨M, hM⟩ := exists_data (diskK_spec p.K (-p.b) p.C hq) hd.cls.ord (h1.mono fun r hr => hr.1.life)
  have hP := hM.prob
  have hτ : RecordStop (radial p.K (-p.b / Real.sqrt p.K) d) Radial.past (visitStop (ob s) 0 0 n) :=
    recordStop_visitStop (obs_ob s) (h2.mono fun r hr => ob_cont hr s) 0 zero_le
  have hG := hM.given _ hτ
  have hm : Measurable fun y : DiskPair => (mg y.1, y.2) := (measurable_mg.comp measurable_fst).prodMk measurable_snd
  have key := N72_3Fin.giv_out hG (N := {z | (mg z.2.1, z.2.2) ∉ 𝒜}) ((hm.comp measurable_snd) hA).compl
    (R := {z | ∃ x ∈ Icc δ (2 * π - δ), At z.2.2 ε x ∧ z.2.2.total = p.c}) (by
      rintro z ⟨x, hx, hz, hzt⟩
      have h3 := hU z.2.2.w x hx
      rw [← hzt, hz.kernel_mg hq] at h3
      exact (ae_of_ae_map hm.aemeasurable h3).mono fun y hy hn => hn hy)
  have h1' : ∀ᵐ u ∂diskK p.K (-p.b) p.C d, (Good d ε p.K (-p.b / Real.sqrt p.K) u.1 ∧ u.1.atCut d 0 = d) ∧ AllGen u.1.W := by
    have h3 := h1.and h2
    rw [← hM.fst] at h3
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  filter_upwards [key, h1'] with u hk ⟨⟨hg, h0⟩, hgen⟩ hbad
  have hC : u.1 ∈ Cset := ⟨hg.contW, hg.contV⟩
  obtain ⟨b1, b2⟩ := hbad
  rw [radC_of_mem hC, stb_eq hgen] at b1 b2
  refine hk ⟨_, b1, hd.cut hg h0 _, (sib_atCut (sib_refl d) _ _).total_eq.trans ht⟩ ?_
  rw [← strength_eq ht] at b2
  exact b2

end IGBlueprint.Lib.N72_7Fin.Fmk
