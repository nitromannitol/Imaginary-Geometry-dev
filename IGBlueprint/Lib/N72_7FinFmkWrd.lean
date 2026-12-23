import IGBlueprint.Lib.N57_2FinInB
import IGBlueprint.Lib.N49_1FinRst
import IGBlueprint.Lib.N35_2FinField

/-!
# Node 72.7, `MarkovStep`: a word whose marks are all at one place

`mg r`: the path `r` with its first mark only. `kernel_mg`: if all marks of the word `d` have the same gap `x` (and no offsets), then the pair of `d`, with its first mark only,
is the pair of the word with ONE mark of the total weight at the gap `x`. For the gap `0` this is `N35_2Fin.kernel_retr`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fmk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_2Fin N20_1Z
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N57_2Fin (TurnAt TurnsAe kernel_ae)

variable {d : CircleWord} {ε q μ b C x : ℝ}

/-- The path with its first mark only. -/
def mg (r : Radial) : Radial :=
  if r ∈ Cset then ⟨r.W, fun i => if i = 0 then r.V 0 else fun _ => 0, r.life⟩ else ⟨fun _ => 0, fun _ _ => 0, ⊤⟩

theorem mg_eq {r : Radial} (hr : r ∈ Cset) : mg r = ⟨r.W, fun i => if i = 0 then r.V 0 else fun _ => 0, r.life⟩ := ite_eq_left hr

theorem mg_mem (r : Radial) : mg r ∈ Cset := by
  unfold mg
  split_ifs with h
  · refine ⟨h.1, fun i => ?_⟩
    show Continuous (if i = 0 then r.V 0 else fun _ => 0)
    split_ifs
    · exact h.2 0
    · exact continuous_const
  · exact ⟨continuous_const, fun _ => continuous_const⟩

theorem measurable_mg : Measurable mg := by
  refine measurable_of_mem (fun t => ?_) (fun i t => ?_) ?_ mg_mem
  · have : (fun x => (mg x).W t) = fun x => if x ∈ Cset then x.W t else 0 := by
      funext x; unfold mg; split_ifs <;> rfl
    rw [this]; exact (measurable_W t).ite measurableSet_Cset measurable_const
  · have : (fun x => (mg x).V i t) = fun x => if x ∈ Cset then (if i = 0 then x.V 0 t else 0) else 0 := by
      funext x; unfold mg; split_ifs with h1 h2
      · subst h2; rfl
      · show (if i = 0 then x.V 0 else fun _ => 0) t = 0
        rw [ite_eq_right h2]
      · rfl
    rw [this]
    refine Measurable.ite measurableSet_Cset ?_ measurable_const
    split_ifs
    · exact measurable_V 0 t
    · exact measurable_const
  · have : (fun x => (mg x).life) = fun x => if x ∈ Cset then x.life else ⊤ := by
      funext x; unfold mg; split_ifs <;> rfl
    rw [this]; exact OneUnique.measurable_life.ite measurableSet_Cset measurable_const

/-- All marks of the word `d` are at the gap `x`. -/
structure At (d : CircleWord) (ε x : ℝ) : Prop where
  pos : 0 < ε
  cls : Cls d ε d
  len : 0 < d.data.length
  off : ∀ i, d.offset i = 0
  gap : ∀ i, d.gap i = x

namespace At

variable (h : At d ε x)
include h

/-- The first label. -/
def i₀ : d.Idx := ⟨0, h.len⟩

theorem mem : x ∈ Icc 0 (2 * π) := h.gap h.i₀ ▸ h.cls.ord.2 _

theorem tot : -2 < d.total := by linarith [h.cls.total_ge, h.pos]

theorem v (i : d.Idx) : d.v i = d.w + x := by
  have h1 := h.gap i
  have h2 := h.off i
  unfold CircleWord.gap at h1
  linarith

theorem oleg : (CircleWord.one d.w (d.w + x) d.total).legal := one_legal h.mem h.tot

/-- The gaps stay equal. -/
theorem same {r : Radial} {B : Angle} (hr : Run d q μ r B) (h0 : ∀ i, r.gap d i 0 = d.gap i) (i : d.Idx) (t : ℝ≥0) : r.gap d i t = r.oneGap t := by
  have h1 := hr.decay i h.i₀ (show (0 : ℝ≥0) ≤ t from zero_le)
  rw [h0, h0, h.gap, h.gap, sub_self, abs_zero, mul_zero] at h1
  rw [sub_eq_zero.1 (abs_nonpos_iff.1 h1)]
  show r.V 0 t + d.offset h.i₀ - r.W t = _
  rw [h.off, add_zero]; rfl

omit h in
theorem sum_same {r : Radial} (hg : ∀ i t, r.gap d i t = r.oneGap t) (t : ℝ≥0) : ∑ i, d.ρ i * cotInt (r.gap d i) t = d.total * cotInt r.oneGap t := by
  have : ∀ i, r.gap d i = r.oneGap := fun i => funext (hg i)
  simp only [this]
  rw [← Finset.sum_mul]; rfl

/-- **One mark for all.** -/
theorem solves {r : Radial} {B : Angle} (hC : r ∈ Cset) (hl : r.life = ⊤) (hs : r.solves q μ d B) (hB : B 0 = 0) :
    (mg r).solves q μ (.one d.w (d.w + x) d.total) B := by
  have hle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ r.life := fun t => by rw [hl]; exact le_top
  have hrun := run_of_solves (sib_refl d) hs hl hB
  have hg := h.same hrun fun i => N21_1Pair.radial_gap_zero hs hB i
  have hoG : (mg r).oneGap = r.oneGap := by rw [mg_eq hC]; rfl
  have hog : ∀ i, (mg r).gap (.one d.w (d.w + x) d.total) i = r.oneGap := fun i => by rw [one_gap, hoG]
  have hW : (mg r).W = r.W := by rw [mg_eq hC]
  have hV : (mg r).V 0 = r.V 0 := by rw [mg_eq hC]; rfl
  have hlm : (mg r).life = ⊤ := by rw [mg_eq hC]; exact hl
  refine ⟨⟨(mg_mem r).1, (mg_mem r).2, fun i hi => ?_, fun t ht => ?_⟩, fun t _ => ⟨?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩⟩
  · rw [mg_eq hC]
    have hi' : i ≠ 0 := Nat.one_le_iff_ne_zero.1 hi
    show (if i = 0 then r.V 0 else fun _ => 0) = _
    rw [ite_eq_right hi']
  · rw [hlm] at ht; exact absurd ht (by simp)
  · rw [N21_1Pair.ordered_cut_iff]
    refine ⟨fun i j _ => by simp only [hog]; exact le_rfl, fun i => ?_⟩
    rw [hog, ← hg h.i₀]; exact hrun.mem _ t
  · refine iff_of_false ?_ (by rw [hlm]; exact ENNReal.coe_ne_top)
    have hat : ∀ y, ((mg r).atCut (.one d.w (d.w + x) d.total) t).atGap y = if r.oneGap t = y then d.total else 0 := fun y => by
      rw [N21_1Pair.cut_atGap_sum, one_sum, hog]; rfl
    have h3 := h.tot
    rintro (h | h) <;> rw [hat] at h <;> split_ifs at h <;> linarith
  · rw [hog, ← funext (hg h.i₀)]; exact hrun.nc _ t
  · have h1 := ((hs.2 t (hle t)).2.2.1 h.i₀).2
    have hi : i = i1 _ _ _ := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    rw [hog]
    show (mg r).V 0 t = d.w + x + _
    rw [hV, ← h.v h.i₀, ← funext (hg h.i₀)]; exact h1
  · have h1 := (hs.2 t (hle t)).2.2.2
    rw [one_sum, hog, hW]
    rw [sum_same hg] at h1
    exact h1

theorem harm (z : ℂ) : (CircleWord.one d.w (d.w + x) d.total).harmonic q C z = d.harmonic q C z := by
  have h1 : ∑ i, d.ρ i * d.v i = d.total * (d.w + x) := by
    simp only [h.v]; rw [← Finset.sum_mul]; rfl
  have h2 : ∑ i, d.ρ i / Real.sqrt q * (1 - z * cis (-d.v i)).arg = d.total / Real.sqrt q * (1 - z * cis (-(d.w + x))).arg := by
    simp only [h.v]
    rw [← Finset.sum_mul, ← Finset.sum_div]; rfl
  unfold CircleWord.harmonic
  rw [h1, h2, one_sum, one_sum]; rfl

theorem turns (hq : 0 < q) : TurnsAe q b 0 d (.one d.w (d.w + x) d.total) mg := by
  refine ⟨measurable_mg, ?_, ?_⟩
  · obtain ⟨P, hP, F, X, ⟨-, hX, hB, hA, hs⟩, hXc, hL⟩ :=
      N21_1Pair.exists_radialCode_experiment (μ := b / Real.sqrt q) hq h.cls.ord (h.cls.not_killed h.pos)
    have hl : radial q (b / Real.sqrt q) (.one d.w (d.w + x) d.total) = P.map fun ω => mg (X ω) :=
      N21_1Pair.radialLaw_unique hq (N40_2Rep.radial_spec hq h.oleg.1) ⟨⟨_, _, P⟩, F, fun ω => mg (X ω), _,
        ⟨hP, measurable_mg.comp hX, hB, fun t => ?_, hs.mono fun ω hω => h.solves (hXc ω)
          (life_eq_top h.pos h.cls hω (N21_1Pair.codeNoise_zero ω)) hω (N21_1Pair.codeNoise_zero ω)⟩, (measurable_mg.comp hX).aemeasurable, rfl⟩
    · rw [hl, ← hL, Measure.map_map measurable_mg hX]; rfl
    · let _ := F t
      have h1 := hA t
      have e : (fun ω => (mg (X ω)).past t) = (fun H : Hist => (H.1, (fun i => if i = 0 then H.2.1 0 else fun _ => 0), H.2.2)) ∘ fun ω => (X ω).past t := by
        funext ω
        rw [mg_eq (hXc ω)]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        funext i s
        show (if i = 0 then (X ω).V 0 else fun _ => 0) (min t s) = (if i = 0 then ((X ω).past t).2.1 0 else fun _ => 0) s
        split_ifs <;> rfl
      show Measurable fun ω => (mg (X ω)).past t
      rw [e]
      refine Measurable.comp ?_ h1
      refine measurable_fst.prodMk (Measurable.prodMk (Measurable.of_eval fun i => ?_) (measurable_snd.comp measurable_snd))
      split_ifs
      · exact (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
      · exact measurable_const
  · filter_upwards [ae_good (μ := b / Real.sqrt q) hq h.pos h.cls] with r ⟨hr, h0⟩
    have hC : r ∈ Cset := ⟨hr.contW, hr.contV⟩
    obtain ⟨B, -, -, hrun, -⟩ := hr.run
    have hg := h.same hrun fun i => by
      have h1 := N21_1Pair.cutLabel_gap r d 0 i
      rw [← h1]
      have h2 : ∀ (e : CircleWord) (he : e = d) (j : e.Idx), e.gap j = d.gap i := fun e he j => by subst he; rw [h.gap, h.gap]
      exact h2 _ h0 _
    refine ⟨fun t => ?_, fun t w => ?_, by rw [mg_eq hC]⟩
    · unfold Radial.innovation
      rw [sum_same hg, one_sum, one_gap, show (mg r).oneGap = r.oneGap by rw [mg_eq hC]; rfl, show (mg r).W = r.W by rw [mg_eq hC]]; rfl
    · rw [neg_zero, N36_2Fin.Rad.cis_zero, one_mul, mg_eq hC]; rfl

/-- **The kernel at a word whose marks are at one place.** -/
theorem kernel_mg (hq : 0 < q) (b C : ℝ) : diskK q b C (.one d.w (d.w + x) d.total) = (diskK q b C d).map fun y => (mg y.1, y.2) := by
  obtain ⟨e, he, hcl⟩ := exists_cls h.oleg
  rw [kernel_ae (C := C) (C' := C) (d := 0) hq h.cls.ord (h.cls.not_killed h.pos) h.oleg.1 (hcl.not_killed he) (h.turns hq) fun z _ => by
    rw [neg_zero, N36_2Fin.Rad.cis_zero, one_mul, add_zero, h.harm]]
  congr 1
  funext y
  rw [N49_1Fin.rot_zero y.2 neg_zero rfl]

end At

end IGBlueprint.Lib.N72_7Fin.Fmk
