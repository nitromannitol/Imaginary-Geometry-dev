import IGBlueprint.Lib.N37_3G1
import QuantumZipper.Proofs.Thm14.FromThm13

/-!
# Node 37.3: the killed stage and the trace clause

The IG I stage from `0` lives forever but may touch the real line outside `I`. The stage of the
graph of 37.3 is that stage stopped at its first exit from `H ∪ I`, the first time it meets the
closed set `ofReal '' Iᶜ` (`exitK`, `killK`). This file proves the trace clause of 37.3 for the
killed stage from properties of the full stage (`trace_kill`):

* stopped stages of a generated frozen stage are generated and frozen (`generated_stopped`,
  `frozen_stopped`); the killed stage agrees with the stage before its lifetime (`kill_eq_at`),
  so it transports the root marks (`transports_kill`);
* before the exit time the trace lies in `H ∪ I`;
* every valid cap with base in `I` is crossed before the exit (`crosses_kill`). A preconnected set
  of the closure of `half` from `0` that misses the edge of the cap stays in the closed cap
  (`subset_closure_inside`); at a finite exit the trace sits at a real point off `I`, which is
  not in the closed cap, and with an infinite exit the trace tends to the pole, which is not in
  the closed cap either.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Kl

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

/-! ### Stopped stages -/

@[simp] theorem stopped_W (a : Stage) (s u : ℝ≥0) : (stopped a s).W u = a.W (min s u) := rfl
@[simp] theorem stopped_V (a : Stage) (s : ℝ≥0) (e : Side) (j : ℕ) (u : ℝ≥0) :
    (stopped a s).V e j u = a.V e j (min s u) := rfl
@[simp] theorem stopped_life (a : Stage) (s : ℝ≥0) : (stopped a s).life = s := rfl
@[simp] theorem stopped_eta (a : Stage) (s u : ℝ≥0) : (stopped a s).η u = a.η (min s u) := rfl

theorem stopped_stopped (a : Stage) {s t : ℝ≥0} (h : t ≤ s) :
    stopped (stopped a s) t = stopped a t := by
  have e : ∀ u : ℝ≥0, min s (min t u) = min t u := fun u =>
    min_eq_right ((min_le_left t u).trans h)
  unfold stopped Drive.stopW
  simp only [Function.comp_def, e]

theorem frozen_stopped {a : Stage} {w : Word} (hf : a.toDrive.frozen w) (t : ℝ≥0) :
    (stopped a t).toDrive.frozen w := by
  have hm : Continuous fun u : ℝ≥0 => min t u := continuous_const.min continuous_id
  refine ⟨hf.1.comp hm, fun s i => (hf.2.1 s i).comp hm, fun s i hi => ?_, fun u hu => ?_⟩
  · show a.V s i ∘ min t = fun _ => 0
    rw [hf.2.2.1 s i hi]
    rfl
  · have hl : (stopped a t).life.toNNReal = t := ENNReal.toNNReal_coe t
    have hu' : t ≤ u := ENNReal.coe_le_coe.1 hu
    rw [hl]
    refine ⟨?_, fun s i => ?_⟩
    · show a.W (min t u) = a.W (min t t)
      rw [min_eq_left hu', min_self]
    · show a.V s i (min t u) = a.V s i (min t t)
      rw [min_eq_left hu', min_self]

theorem generated_stopped {a : Stage} (hg : a.generated) (hW : Continuous a.W) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ a.life) : (stopped a t).generated := by
  have hm : Continuous fun u : ℝ≥0 => min t u := continuous_const.min continuous_id
  have hle : ∀ u : ℝ≥0, ((min t u : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun u =>
    (ENNReal.coe_le_coe.2 (min_le_left t u)).trans ht
  refine ⟨⟨?_, ?_, fun s hs => ?_⟩, fun u _ => hg.2.1 _ (hle u), fun u hu => ?_, fun h => ?_⟩
  · show a.η (min t 0) = 0
    rw [min_eq_right (by simp)]
    exact hg.1.1
  · exact (hg.1.2.1.comp_continuous hm hle).continuousOn
  · have hs' : s < t := ENNReal.coe_lt_coe.1 hs
    have hsl : (s : ℝ≥0∞) < a.life := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs') ht
    have hcW : Continuous fun r : ℝ => a.W r.toNNReal := hW.comp continuous_real_toNNReal
    have hcW' : Continuous fun r : ℝ => (stopped a t).W r.toNNReal :=
      (hW.comp hm).comp continuous_real_toNNReal
    have hH : QuantumZipper.fwdHull (fun r : ℝ => (stopped a t).W r.toNNReal) (s : ℝ) =
        QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ) := by
      refine QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hcW' hcW s.2 fun r hr => ?_
      have hr' : r.toNNReal ≤ t := by
        refine (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs'.le
      show a.W (min t r.toNNReal) = a.W r.toNNReal
      rw [min_eq_right hr']
    have hI : (stopped a t).η '' Icc 0 s = a.η '' Icc 0 s := by
      refine image_congr fun u hu => ?_
      show a.η (min t u) = a.η u
      rw [min_eq_right (hu.2.trans hs'.le)]
    show InteractingSLE.IsFilling _ _
    rw [hH, hI]
    exact hg.1.2.2 s hsl
  · have hu' : t ≤ u := ENNReal.coe_le_coe.1 hu
    show a.η (min t u) = a.η (min t ((t : ℝ≥0∞).toNNReal))
    rw [ENNReal.toNNReal_coe, min_eq_left hu', min_self]
  · exact absurd h ENNReal.coe_ne_top

/-! ### The exit time from `H ∪ I` -/

/-- The real points off `I`. -/
def cset (I : Set ℝ) : Set ℂ := Complex.ofReal '' Iᶜ

theorem isClosed_cset {I : Set ℝ} (hI : IsOpen I) : IsClosed (cset I) :=
  Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hI.isClosed_compl

open scoped Classical in
/-- The first time the trace meets the real line off `I`. -/
def exitK (I : Set ℝ) (a : Stage) : ℝ≥0∞ :=
  if ∃ t, a.η t ∈ cset I then ((sInf {t | a.η t ∈ cset I} : ℝ≥0) : ℝ≥0∞) else ⊤

theorem not_mem_of_lt_exitT {I : Set ℝ} {a : Stage} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < exitK I a) :
    a.η t ∉ cset I := by
  intro hm
  unfold exitK at ht
  rw [if_pos ⟨t, hm⟩] at ht
  exact absurd (csInf_le (OrderBot.bddBelow {t : ℝ≥0 | a.η t ∈ cset I})
    (show t ∈ {t : ℝ≥0 | a.η t ∈ cset I} from hm)) (not_le.2 (by exact_mod_cast ht))

theorem exitK_mem {I : Set ℝ} (hI : IsOpen I) {a : Stage} (hc : Continuous a.η)
    (h : exitK I a ≠ ⊤) : a.η (exitK I a).toNNReal ∈ cset I := by
  unfold exitK at h ⊢
  split_ifs at h ⊢ with hex
  · rw [ENNReal.toNNReal_coe]
    exact ((isClosed_cset hI).preimage hc).csInf_mem hex (OrderBot.bddBelow _)
  · exact absurd rfl h

theorem exitT_pos {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) {a : Stage}
    (hc : Continuous a.η) (hη : a.η 0 = 0) : 0 < exitK I a := by
  rw [pos_iff_ne_zero]
  intro hz
  have hm := exitK_mem hI hc (by rw [hz]; exact ENNReal.zero_ne_top)
  rw [hz, ENNReal.toNNReal_zero, hη] at hm
  obtain ⟨x, hx, hx0⟩ := hm
  have : x = 0 := by exact_mod_cast hx0
  exact hx (this ▸ h0)

/-! ### The killed stage -/

open scoped Classical in
/-- The stage stopped at its exit from `H ∪ I`. -/
def killK (I : Set ℝ) (a : Stage) : Stage :=
  if exitK I a < a.life then stopped a (exitK I a).toNNReal else a

theorem life_kill (I : Set ℝ) (a : Stage) : (killK I a).life = min (exitK I a) a.life := by
  unfold killK
  split_ifs with h
  · rw [stopped_life, ENNReal.coe_toNNReal (ne_top_of_lt h), min_eq_left h.le]
  · rw [min_eq_right (not_lt.1 h)]

theorem life_kill_le (I : Set ℝ) (a : Stage) : (killK I a).life ≤ a.life := by
  rw [life_kill]
  exact min_le_right _ _

theorem life_kill_le_exitT (I : Set ℝ) (a : Stage) : (killK I a).life ≤ exitK I a := by
  rw [life_kill]
  exact min_le_left _ _

/-- Before its lifetime the killed stage is the stage. -/
theorem kill_eq_at (I : Set ℝ) (a : Stage) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < (killK I a).life) :
    (killK I a).W u = a.W u ∧ (∀ e j, (killK I a).V e j u = a.V e j u) ∧
      (killK I a).η u = a.η u := by
  unfold killK at hu ⊢
  split_ifs at hu ⊢ with h
  · have hu' : u ≤ (exitK I a).toNNReal := by
      rw [stopped_life] at hu
      exact_mod_cast hu.le
    refine ⟨?_, fun e j => ?_, ?_⟩
    · rw [stopped_W, min_eq_right hu']
    · rw [stopped_V, min_eq_right hu']
    · rw [stopped_eta, min_eq_right hu']
  · exact ⟨rfl, fun _ _ => rfl, rfl⟩

theorem kill_stopped (I : Set ℝ) (a : Stage) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < (killK I a).life) :
    stopped (killK I a) t = stopped a t := by
  unfold killK at ht ⊢
  split_ifs at ht ⊢ with h
  · rw [stopped_life] at ht
    exact stopped_stopped a (by exact_mod_cast ht.le)
  · rfl

theorem transports_kill (I : Set ℝ) {a : Stage} {w : Word} (htr : a.toDrive.transports w) :
    (killK I a).toDrive.transports w := by
  intro t ht
  have ht' : (t : ℝ≥0∞) < a.life := lt_of_lt_of_le ht (life_kill_le I a)
  have hlt : ∀ u : ℝ≥0, u ≤ t → (u : ℝ≥0∞) < (killK I a).life := fun u hu =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht
  have hst : (killK I a).toDrive.stopW t = a.toDrive.stopW t := by
    funext u
    exact (kill_eq_at I a (hlt _ (min_le_left t u))).1
  obtain ⟨hL, hR⟩ := htr t ht'
  rw [hst]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨v, hv, he⟩ := hL i
    refine ⟨v, hv, fun u hu => ?_⟩
    rw [← he hu]
    exact (kill_eq_at I a (hlt u hu.2)).2.1 _ _
  · obtain ⟨v, hv, he⟩ := hR i
    refine ⟨v, hv, fun u hu => ?_⟩
    rw [← he hu]
    exact (kill_eq_at I a (hlt u hu.2)).2.1 _ _

/-! ### Caps -/

/-- A real point of the edge of a valid cap is an end of the edge. -/
theorem mem_flat_of_edge {B : Cap} (hB : B.valid) {x : ℝ} (hx : realPt x ∈ B.edge.trace) :
    x ∈ B.flat := by
  obtain ⟨t, ht, he⟩ := hx
  have hinj : ∀ y : ℝ, realPt x = realPt y → x = y := fun y h =>
    Complex.ofReal_injective (OnePoint.coe_injective h)
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have : realPt x = realPt B.l := by
      rw [← he, ← h0, ← hB.2.2.2.1]
      rfl
    rw [hinj _ this]
    exact ⟨le_rfl, hB.1.le.trans hB.2.1.le⟩
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · have : realPt x = realPt B.r := by
      rw [← he, h1, ← hB.2.2.2.2.1]
      rfl
    rw [hinj _ this]
    exact ⟨hB.1.le.trans hB.2.1.le, le_rfl⟩
  · have hh : realPt x ∈ half := hB.2.2.1.1.2.1 ⟨t, ⟨h0, h1⟩, he⟩
    obtain ⟨z, hz, hzx⟩ := hh
    have : z = (x : ℂ) := OnePoint.coe_injective hzx
    have him : 0 < z.im := hz
    rw [this, Complex.ofReal_im] at him
    exact absurd him (lt_irrefl 0)

/-- **A preconnected set of the closure of `half` from `0` that misses the edge of a valid cap
lies in the closed cap.** -/
theorem subset_closure_inside {A : Cap} (hA : A.valid) {S : Set Sph} (hS : IsPreconnected S)
    (hSh : S ⊆ closure half) (hSE : ∀ y ∈ S, y ∉ A.edge.trace) (h0 : pt 0 ∈ S) :
    S ⊆ closure (onSphere A.inside) := by
  set F := closure (onSphere A.inside) with hF
  set E := A.edge.trace with hE
  have h0F : pt 0 ∈ F := N37_3.realPt_mem_closure hA ⟨hA.1.le, hA.2.1.le⟩
  have hloc : ∀ p ∈ F, p ∉ E → ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧ V ∩ closure half ⊆ F := by
    intro p hpF hpE
    by_cases hpi : p ∈ onSphere A.inside
    · exact ⟨_, N37_3.isOpen_onSphere _, hpi, fun y hy => subset_closure hy.1⟩
    · have hfr : p ∈ frontier (onSphere A.inside) := by
        rw [(N37_3.isOpen_onSphere _).frontier_eq]
        exact ⟨hpF, hpi⟩
      rw [N37_3.frontier_of_valid hA] at hfr
      rcases hfr with hpE' | ⟨x, hx, rfl⟩
      · exact absurd hpE' hpE
      obtain ⟨ε, hε, hεF⟩ := N37_3.nhd_closure_inside hA hx hpE
      refine ⟨pt '' Metric.ball (x : ℂ) ε,
        OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball,
        ⟨x, Metric.mem_ball_self hε, rfl⟩, ?_⟩
      rintro _ ⟨⟨w, hw, rfl⟩, hwh⟩
      exact hεF w hw (N1_1.mem_closure_half hwh)
  set W := ⋃₀ {V : Set Sph | IsOpen V ∧ V ∩ closure half ⊆ F} with hW
  have hWo : IsOpen W := isOpen_sUnion fun V hV => hV.1
  have hWF : W ∩ closure half ⊆ F := by
    rintro y ⟨⟨V, hV, hyV⟩, hyh⟩
    exact hV.2 ⟨hyV, hyh⟩
  have hSWF : S ⊆ W ∪ Fᶜ := by
    intro y hy
    by_cases hyF : y ∈ F
    · obtain ⟨V, hVo, hyV, hVF⟩ := hloc y hyF (hSE y hy)
      exact Or.inl ⟨V, ⟨hVo, hVF⟩, hyV⟩
    · exact Or.inr hyF
  have hdisj : S ∩ (W ∩ Fᶜ) = ∅ := by
    ext y
    exact ⟨fun ⟨hyS, hyW, hyF⟩ => hyF (hWF ⟨hyW, hSh hyS⟩), fun h => h.elim⟩
  rcases (isPreconnected_iff_subset_of_disjoint.1 hS) W Fᶜ hWo isClosed_closure.isOpen_compl
    hSWF hdisj with hSW | hSF'
  · exact fun y hy => hWF ⟨hSW hy, hSh hy⟩
  · exact absurd h0F (hSF' h0)

/-- **The killed stage crosses every valid cap with base in `I`**, for a stage from `0` with a
continuous trace in the closure of `half` that tends to the pole. -/
theorem crosses_kill (d : RootData) (hI : IsOpen d.I) (h0 : (0 : ℝ) ∈ d.I) {a : Stage}
    (hc : Continuous a.η) (hη : a.η 0 = 0) (him : ∀ t, 0 ≤ (a.η t).im) (hl : a.life = ⊤)
    (hpole : Tendsto (pt ∘ a.η) atTop (𝓝 pole)) {B : Cap} (hB : B.valid)
    (hBI : B.flat ⊆ d.I) : d.crosses (killK d.I a) B := by
  by_contra hno
  have hno' : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (killK d.I a).life → pt ((killK d.I a).η t) ∉ B.edge.trace :=
    fun t ht he => hno ⟨t, ht, he⟩
  set T := exitK d.I a with hT
  have hlife : (killK d.I a).life = T := by rw [life_kill, hl, min_top_right]
  have hT0 : 0 < T := exitT_pos hI h0 hc hη
  set J := {t : ℝ≥0 | (t : ℝ≥0∞) < T} with hJ
  set S := (pt ∘ a.η) '' J with hS
  have hJc : J.OrdConnected :=
    ⟨fun x _ y hy z hz => lt_of_le_of_lt (ENNReal.coe_le_coe.2 hz.2) hy⟩
  have hcp : Continuous (pt ∘ a.η) := OnePoint.continuous_coe.comp hc
  have hSp : IsPreconnected S := hJc.isPreconnected.image _ hcp.continuousOn
  have hSh : S ⊆ closure half := by
    rintro _ ⟨t, -, rfl⟩
    exact N37_3.pt_mem_closure_half (him t)
  have hSE : ∀ y ∈ S, y ∉ B.edge.trace := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : (t : ℝ≥0∞) < (killK d.I a).life := by rw [hlife]; exact ht
    have := hno' t ht'
    rwa [(kill_eq_at d.I a ht').2.2] at this
  have hS0 : pt 0 ∈ S := ⟨0, by simpa [hJ] using hT0, by simp [hη]⟩
  have hSF := subset_closure_inside hB hSp hSh hSE hS0
  have hFc : IsClosed (closure (onSphere B.inside)) := isClosed_closure
  by_cases hTt : T = ⊤
  · have hJu : J = univ := by
      ext t
      simp [hJ, hTt]
    have hmem : pole ∈ closure S :=
      mem_closure_of_tendsto hpole (Eventually.of_forall fun t => ⟨t, by rw [hJu]; trivial, rfl⟩)
    exact hB.2.2.2.2.2.2.2 (hFc.closure_subset_iff.2 hSF hmem)
  · set s := T.toNNReal with hs
    have hsT : (s : ℝ≥0∞) = T := ENNReal.coe_toNNReal hTt
    have hJs : J = Iio s := by
      ext t
      simp only [hJ, mem_setOf_eq, mem_Iio, ← hsT, ENNReal.coe_lt_coe]
    have hs0 : 0 < s := by
      have : (0 : ℝ≥0∞) < s := by rw [hsT]; exact hT0
      exact_mod_cast this
    have hscl : s ∈ closure J := by
      rw [hJs, closure_Iio' (show (Iio s).Nonempty from ⟨0, hs0⟩)]
      exact mem_Iic.2 le_rfl
    have hmem : pt (a.η s) ∈ closure S :=
      map_mem_closure (f := pt ∘ a.η) hcp hscl (mapsTo_image _ _)
    have hF : pt (a.η s) ∈ closure (onSphere B.inside) := hFc.closure_subset_iff.2 hSF hmem
    obtain ⟨x, hx, hxe⟩ := exitK_mem hI hc hTt
    rw [← hxe] at hF
    have hnot : realPt x ∉ onSphere B.inside :=
      N37_3.not_mem_onSphere_real (N37_3.inside_le_hWin hB) x
    have hfr : realPt x ∈ frontier (onSphere B.inside) := by
      rw [(N37_3.isOpen_onSphere _).frontier_eq]
      exact ⟨hF, hnot⟩
    rw [N37_3.frontier_of_valid hB] at hfr
    rcases hfr with hE | ⟨y, hy, hyx⟩
    · exact hx (hBI (mem_flat_of_edge hB hE))
    · have : y = x := Complex.ofReal_injective (OnePoint.coe_injective hyx)
      exact hx (this ▸ hBI hy)

/-! ### The trace clause -/

/-- **The trace clause for the killed stage.** The stage stopped at its exit from `H ∪ I` has the
trace of 37.3 when the full stage is generated, frozen, transports the root marks, has driver
from `0` and lives forever. -/
theorem trace_kill (d : RootData) (hI : IsOpen d.I) (h0 : (0 : ℝ) ∈ d.I) {a : Stage}
    (hg : a.generated) (hfr : a.toDrive.frozen d.word) (htr : a.toDrive.transports d.word)
    (hW0 : a.W 0 = 0) (hl : a.life = ⊤) : d.trace (killK d.I a) := by
  have hc : Continuous a.η :=
    continuousOn_univ.1 (hg.1.2.1.mono fun t _ => by rw [mem_setOf_eq, hl]; exact le_top)
  have him : ∀ t, 0 ≤ (a.η t).im := fun t => hg.2.1 t (by rw [hl]; exact le_top)
  have hT0 : 0 < exitK d.I a := exitT_pos hI h0 hc hg.1.1
  have hlife : (killK d.I a).life = exitK d.I a := by rw [life_kill, hl, min_top_right]
  have hlife0 : ((0 : ℝ≥0) : ℝ≥0∞) < (killK d.I a).life := by rw [hlife]; exact_mod_cast hT0
  refine ⟨by rw [hlife]; exact hT0, ?_, ?_, transports_kill d.I htr, fun t ht => ?_,
    fun B hB hBI => crosses_kill d hI h0 hc hg.1.1 him hl (hg.2.2.2 hl) hB hBI⟩
  · rw [(kill_eq_at d.I a hlife0).2.2]
    exact hg.1.1
  · rw [(kill_eq_at d.I a hlife0).1]
    exact hW0
  · rw [kill_stopped d.I a ht, (kill_eq_at d.I a ht).2.2]
    refine ⟨generated_stopped hg hfr.1 (by rw [hl]; exact le_top), frozen_stopped hfr t, ?_⟩
    have hnot : a.η t ∉ cset d.I := not_mem_of_lt_exitT (by rw [← hlife]; exact ht)
    rcases (him t).lt_or_eq with hpos | hzero
    · exact Or.inl hpos
    · refine Or.inr ⟨(a.η t).re, ?_, ?_⟩
      · by_contra hre
        refine hnot ⟨(a.η t).re, hre, ?_⟩
        exact Complex.ext (by simp) (by simp [hzero])
      · exact Complex.ext (by simp) (by simp [hzero])

end IGBlueprint.Lib.N37_3Kl
