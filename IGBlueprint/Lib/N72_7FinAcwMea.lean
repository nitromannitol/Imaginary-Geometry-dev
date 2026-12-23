import IGBlueprint.Lib.N72_7FinAcnPts
import IGBlueprint.Lib.N65_1FinRfw
import IGBlueprint.Lib.N64_2FinMsA
import IGBlueprint.Lib.N7_3FinLists

/-!
# Node 72.7, `WordStep`: measurability

`filt_map`: a list, filtered and mapped with a parameter, is measurable. `opb_meas`: the word of the far chord is measurable in the circle word, as the pivot does not depend on
the word. `wf_meas`: so is the word of the chord to `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_2Fin.Fo (ze)

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Filter and map with a parameter.** -/
theorem filt_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Inhabited α] [Inhabited β] {l : Ω → List α} (hl : Measurable l) {g : Ω → α → ℝ} {f : Ω → α → β}
    (hg : Measurable (Function.uncurry g)) (hf : Measurable (Function.uncurry f)) : Measurable fun ω => ((l ω).filter fun a => decide (0 < g ω a)).map (f ω) := by
  have h1 : Measurable fun ω => (l ω).map fun a => (g ω a, f ω a) := N42_1Fin.measurable_map hl (f := fun ω a => (g ω a, f ω a)) (hg.prodMk hf)
  have hp : Measurable fun m : ℝ × β => decide (0 < m.1) :=
    measurable_to_bool (by convert (measurableSet_lt measurable_const measurable_fst : MeasurableSet {m : ℝ × β | 0 < m.1}) using 1; ext m; simp)
  have h2 := N42_1Fin.measurable_map (N65_1Fin.measurable_filter h1 hp) (f := fun _ m => m.2) (measurable_snd.snd)
  convert h2 using 2 with ω
  rw [List.filter_map, List.map_map]
  rfl

/-! ### The far chord -/

theorem cis_add' (s t : ℝ) : cis (s + t) = cis s * cis t := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_ne' (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _

/-- The pivot does not depend on the circle word. -/
theorem piv_eq (b b' : CircleWord) (e : ℝ) : (opb b e).pivot = (opb b' e).pivot := by
  have key : ∀ (d : CircleWord) (y : ℝ), cis (d.w + y) = (opb d e).poleImage ↔ cis y = star (ze e) / ze e := fun d y => by
    show cis (d.w + y) = cis d.w * star (ze e) / ze e ↔ _
    rw [cis_add', mul_div_assoc]
    exact mul_right_inj' (cis_ne' _)
  unfold Opening.pivot
  congr 1
  funext y
  exact propext (and_congr_right fun _ => (key b y).trans (key b' y).symm)

/-- The value of a mark. -/
def mk1 (e : ℝ) (b : CircleWord) (d : ℝ × ℝ × ℤ) : ℝ × ℝ := (((opb b e).inv (cis d.1)).re, d.2.1)

/-- The gap of a mark. -/
def gp1 (b : CircleWord) (d : ℝ × ℝ × ℤ) : ℝ := d.1 + 2 * π * (d.2.2 : ℝ) - b.w

theorem get_list {α β : Type} (l : List α) (q : α → Bool) (f : α → β) :
    ((List.ofFn fun i : Fin l.length => i).filter fun i => q (l.get i)).map (fun i => f (l.get i)) = (l.filter q).map f := by
  conv_rhs => rw [← List.ofFn_get l]
  rw [show List.ofFn l.get = (List.ofFn fun i : Fin l.length => i).map l.get by rw [List.map_ofFn]; rfl, List.filter_map, List.map_map]
  rfl

theorem opb_word (b : CircleWord) (e : ℝ) : (opb b e).word =
    ⟨((b.data.filter fun d => decide (0 < gp1 b d - (opb default e).pivot)).map (mk1 e b)).reverse, (b.data.filter fun d => decide (0 < (opb default e).pivot - gp1 b d)).map (mk1 e b)⟩ := by
  rw [← piv_eq b default e, ← get_list b.data, ← get_list b.data]
  unfold Opening.word
  simp only [sub_pos]
  congr 1
  rw [List.filter_reverse, List.map_reverse]
  rfl

theorem data_meas : Measurable fun b : CircleWord => b.data := measurable_snd.comp (comap_measurable _)

theorem w_meas : Measurable fun b : CircleWord => b.w := measurable_fst.comp (comap_measurable _)

theorem cis_meas : Measurable cis := Complex.continuous_exp.measurable.comp (Complex.measurable_ofReal.mul_const _)

theorem mk1_meas (e : ℝ) : Measurable (Function.uncurry (mk1 e)) := by
  have key : ∀ z : ℂ, Measurable fun q : CircleWord × (ℝ × ℝ × ℤ) => (((cis q.2.1 * star z - cis q.1.w * star z / z * z) / (cis q.2.1 - cis q.1.w * star z / z)).re, q.2.2.1) := fun z => by
    have a1 : Measurable fun q : CircleWord × (ℝ × ℝ × ℤ) => cis q.2.1 := cis_meas.comp measurable_snd.fst
    have a2 : Measurable fun q : CircleWord × (ℝ × ℝ × ℤ) => cis q.1.w := cis_meas.comp (w_meas.comp measurable_fst)
    have a3 : Measurable fun q : CircleWord × (ℝ × ℝ × ℤ) => cis q.1.w * star z / z := (a2.mul_const _).div_const _
    have a4 : Measurable fun q : CircleWord × (ℝ × ℝ × ℤ) => (cis q.2.1 * star z - cis q.1.w * star z / z * z) / (cis q.2.1 - cis q.1.w * star z / z) :=
      ((a1.mul_const _).sub (a3.mul_const _)).div (a1.sub a3)
    exact (Complex.measurable_re.comp a4).prodMk measurable_snd.snd.fst
  exact key (ze e)

theorem opb_meas (e : ℝ) : Measurable fun b : CircleWord => (opb b e).word := by
  have h1 : Measurable (Function.uncurry gp1) := by
    have h : Measurable fun n : ℤ => (n : ℝ) := measurable_from_top
    exact (measurable_snd.fst.add (measurable_const.mul (h.comp measurable_snd.snd.snd))).sub (w_meas.comp measurable_fst)
  have h2 := mk1_meas e
  simp only [opb_word]
  exact N7_3Fin.measurable_word (N42_1Fin.measurable_reverse (filt_map data_meas (g := fun b d => gp1 b d - (opb default e).pivot) (h1.sub_const _) h2))
    (filt_map data_meas (g := fun b d => (opb default e).pivot - gp1 b d) (measurable_const.sub h1) h2)

/-! ### The change of the target -/

theorem pos_meas (K : ℝ) {w : Ω → Word} (hw : Measurable w) {e : Ω → ℝ} (he : Measurable e) : Measurable fun ω => (w ω).positiveTarget K (e ω) := by
  have hL := N7_3Fin.measurable_left.comp hw
  have hR := N7_3Fin.measurable_right.comp hw
  have h1 : Measurable fun q : Ω × (ℝ × ℝ) => e q.1 := he.comp measurable_fst
  have hg : Measurable (Function.uncurry fun (ω : Ω) (m : ℝ × ℝ) => ((e ω * m.1 / (e ω - m.1), m.2) : ℝ × ℝ)) :=
    ((h1.mul measurable_snd.fst).div (h1.sub measurable_snd.fst)).prodMk measurable_snd.snd
  have hb : Measurable fun ω => ([(-e ω, (w ω).balance K)] : Marks) :=
    N42_1Fin.measurable_cons (he.neg.prodMk ((N64_2Fin.meas_balance K).comp hw)) measurable_const
  have a1 := N42_1Fin.measurable_map hL hg
  have a2 := N42_1Fin.measurable_reverse (filt_map hR (g := fun ω m => m.1 - e ω) (measurable_snd.fst.sub h1) hg)
  have a3 := filt_map hR (g := fun ω m => e ω - m.1) (h1.sub measurable_snd.fst) hg
  have h4 := N7_3Fin.measurable_word (N42_1Fin.measurable_append (N42_1Fin.measurable_append a1 hb) a2) a3
  convert h4 using 2 with ω
  unfold Word.positiveTarget
  simp only [sub_pos, List.map_reverse, Function.comp]

theorem swap_meas {w : Ω → Word} (hw : Measurable w) : Measurable fun ω => (w ω).swap := by
  have hg : Measurable (Function.uncurry fun (_ : Ω) (m : ℝ × ℝ) => ((-m.1, m.2) : ℝ × ℝ)) := measurable_snd.fst.neg.prodMk measurable_snd.snd
  exact N7_3Fin.measurable_word (N42_1Fin.measurable_map (N7_3Fin.measurable_right.comp hw) hg) (N42_1Fin.measurable_map (N7_3Fin.measurable_left.comp hw) hg)

theorem ret_meas (K : ℝ) {w : Ω → Word} (hw : Measurable w) {e : Ω → ℝ} (he : Measurable e) : Measurable fun ω => (w ω).retarget K (e ω) :=
  Measurable.ite (measurableSet_lt measurable_const he) (pos_meas K hw he) (swap_meas (pos_meas K (swap_meas hw) he.neg))

/-- **The word of the chord to `y`.** -/
theorem wf_meas (K y e : ℝ) : Measurable (wf K y e) := by
  have w0 := w_meas
  have hx : Measurable fun b : CircleWord => px y e b.w := by unfold px; fun_prop
  have hc : Measurable fun b : CircleWord => pc y e b.w := by unfold pc; fun_prop
  have h1 := ret_meas K (opb_meas e) hx
  have hg : Measurable (Function.uncurry fun (b : CircleWord) (m : ℝ × ℝ) => (((pc y e b.w)⁻¹ * m.1, m.2) : ℝ × ℝ)) :=
    ((hc.comp measurable_fst).inv.mul measurable_snd.fst).prodMk measurable_snd.snd
  exact N7_3Fin.measurable_word (N42_1Fin.measurable_map (N7_3Fin.measurable_left.comp h1) hg) (N42_1Fin.measurable_map (N7_3Fin.measurable_right.comp h1) hg)

end IGBlueprint.Lib.N72_7Fin.Acn
