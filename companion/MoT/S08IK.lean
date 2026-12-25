import MoT.S08IJ
import MoT.SrfGroup
import MoT.AncBTest2
import MoT.S05M6
import MoT.S08IE

/-!
# Piece 8i, part K: the reverse block as a `Run`, its geometry

`runI`: the exploration in the frames centered at the driving point (tip `0`, force point the separation). After the end `T` of the block all
is frozen: the transitions are those of the times `min t T`. `run_geom`: `Run.Geom`, if each path is the reverse block of a good chord or
trivial (`T = 0`, `q = 0`), and the filtration knows the path and the events `{T ≤ t}`. `fieldI`: the pinned field in the current frame.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Real NNReal ENNReal Classical

namespace MoT.S08I
open Anc6 Anc8 Sk08

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The reverse exploration of the chord. -/
def runI (𝒢 : Filtration ℝ≥0 mΩ) (a : Ω → Stage) (T : Ω → ℝ≥0) (q : Ω → C(ℝ≥0, ℝ × ℝ)) (k : ℝ≥0 → Ω → HField) : Run .half Ω where
  info := 𝒢
  sep t ω := sepP (q ω) t
  stop j ω := stopP (T ω) j
  tip _ _ := 0
  force t ω := (sepP (q ω) t : ℝ)
  map s t ω := tr (q ω) (min s (T ω)) (min t (T ω))
  chart t ω z := gG (lk (q ω) t, z)
  pos t ω := posP (a ω) (T ω) t
  field := k

/-- The field in the frame at the time `t`, with the constant fixed by `ρ` in the frame at the time zero. -/
def fieldI (γ : ℝ) (T : Ω → ℝ≥0) (q : Ω → C(ℝ≥0, ℝ × ℝ)) (ρ : Test hWin) (h : Ω → HField) (t : ℝ≥0) (ω : Ω) : HField :=
  chg γ hWin (tr (q ω) (min t (T ω)) (T ω)) (pinIn γ (tr (q ω) 0 (T ω)) ρ (h ω))

/-- The path is the reverse block of a good chord, or trivial. -/
def Fine (a : Stage) (T : ℝ≥0) (q : C(ℝ≥0, ℝ × ℝ)) : Prop := Blok a T q ∨ (T = 0 ∧ q = 0)

theorem sepP_zero (t : ℝ≥0) : sepP 0 t = 0 := by simp [sepP]

theorem Fine.blok {a : Stage} {T : ℝ≥0} {q : C(ℝ≥0, ℝ × ℝ)} (h : Fine a T q) {t : ℝ≥0} (ht : 0 < sepP q t) : Blok a T q :=
  h.resolve_right fun h1 => by rw [h1.2, sepP_zero] at ht; exact lt_irrefl _ ht

theorem stopP_mono (T : ℝ≥0) : Monotone (stopP T) := by
  refine monotone_nat_of_le_succ fun j => ?_
  cases j with
  | zero => exact zero_le
  | succ j => exact add_le_add_right (Nat.cast_le.2 (Nat.le_succ j)) T

section Geom

variable {𝒢 : Filtration ℝ≥0 mΩ} {a : Ω → Stage} {T : Ω → ℝ≥0} {q : Ω → C(ℝ≥0, ℝ × ℝ)} (hb : ∀ ω, Fine (a ω) (T ω) (q ω))
include hb

/-- The displacement between two times in one gap, in both orders. -/
theorem shift_eq (s t : ℝ≥0) (ω : Ω) :
    (if ∀ r ∈ uIcc s t, 0 < sepP (q ω) r then
      some (if s ≤ t then gJ (lk (q ω) t, t - s) else -gJ (lk (q ω) s, s - t)) else none) =
    if Together (fun t ω => sepP (q ω) t) (fun j ω => stopP (T ω) j) ω s t then some (posP (a ω) (T ω) t - posP (a ω) (T ω) s) else none := by
  by_cases h : ∀ r ∈ uIcc s t, 0 < sepP (q ω) r
  · have h' : Together (fun t ω => sepP (q ω) t) (fun j ω => stopP (T ω) j) ω s t := ⟨show (0 : ℝ≥0) ≤ min s t from zero_le, h⟩
    rw [ite_eq_left h, ite_eq_left h']
    have b := (hb ω).blok (h s left_mem_uIcc)
    congr 1
    rcases le_or_gt s t with hst | hst
    · rw [ite_eq_left hst]
      rw [uIcc_of_le hst] at h
      exact (b.displacement hst h).symm
    · rw [ite_eq_right hst.not_ge]
      rw [uIcc_of_ge hst.le] at h
      rw [← b.displacement hst.le h]; ring
  · have h' : ¬ Together (fun t ω => sepP (q ω) t) (fun j ω => stopP (T ω) j) ω s t := fun h1 => h h1.2
    rw [ite_eq_right h, ite_eq_right h']

/-- **The geometry of the reverse exploration of the chord.** -/
theorem run_geom (hq : ∀ t, Measurable[𝒢 t] fun ω => q ω t) (hT : ∀ t, MeasurableSet[𝒢 t] {ω | T ω ≤ t}) (k : ℝ≥0 → Ω → HField) :
    (runI 𝒢 a T q k).Geom where
  adapted t := @sep_aux Ω (𝒢 t) t q (fun r hr => (hq r).mono (𝒢.mono hr) le_rfl) t le_rfl
  cont ω := continuous_sepP (q ω)
  nonneg t ω := by
    show 0 ≤ sepP (q ω) t
    rcases hb ω with b | h
    · exact b.sep_nonneg t
    · rw [h.2, sepP_zero]
  stopping j t := by
    have e : {ω | ((stopP (T ω) j : ℝ≥0) : WithTop ℝ≥0) ≤ t} = {ω | stopP (T ω) j ≤ t} := by ext ω; exact WithTop.coe_le_coe
    show MeasurableSet[𝒢 t] {ω | ((stopP (T ω) j : ℝ≥0) : WithTop ℝ≥0) ≤ t}
    rw [e]
    cases j with
    | zero =>
      rw [show {ω : Ω | stopP (T ω) 0 ≤ t} = univ from eq_univ_of_forall fun ω => show (0 : ℝ≥0) ≤ t from zero_le]
      exact @MeasurableSet.univ _ (𝒢 t)
    | succ j => exact S08J.stop_add hT j t
  mono ω := stopP_mono (T ω)
  zero j ω := by
    show sepP (q ω) (stopP (T ω) j) = 0
    rcases hb ω with b | h
    · exact b.sep_stop j
    · rw [h.2, sepP_zero]
  exhaust ω t := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n + 1, hn.trans (show (n : ℝ≥0) ≤ T ω + n from le_add_self)⟩
  meas_tip t := @measurable_const _ _ _ (𝒢 t) _
  meas_force t := Complex.measurable_ofReal.comp (@sep_aux Ω (𝒢 t) t q (fun r hr => (hq r).mono (𝒢.mono hr) le_rfl) t le_rfl)
  conf ω s t _ := conf_tr (q ω) _ _
  map_self ω t z hz := tr_self (q ω) _ hz
  map_map ω s t u hst htu z hz := tr_comp (q ω) (min_le_min_right _ hst) (min_le_min_right _ htu) hz
  meas_map z hz U := @map_aux Ω (𝒢 U) U q T (fun r hr => (hq r).mono (𝒢.mono hr) le_rfl) (fun t ht => 𝒢.mono ht _ (hT t)) z hz
  free ω t h := ((hb ω).blok h.2).free_at h.2
  meas_chart z _ U := by
    refine (congrArg (@Measurable _ _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒢 U)) _) (funext fun p => ?_)).mp
      (@chart_aux Ω (𝒢 U) U q (fun r hr => (hq r).mono (𝒢.mono hr) le_rfl) z)
    show _ = if (runI 𝒢 a T q k).Active p.1 p.2 then (runI 𝒢 a T q k).chart p.1 p.2 z else 0
    by_cases h : 0 < sepP (q p.2) p.1
    · have h' : (runI 𝒢 a T q k).Active p.1 p.2 := ⟨show (0 : ℝ≥0) ≤ p.1 from zero_le, h⟩
      rw [ite_eq_left h, ite_eq_left h']; rfl
    · have h' : ¬ (runI 𝒢 a T q k).Active p.1 p.2 := fun h1 => h h1.2
      rw [ite_eq_right h, ite_eq_right h']
  move ω s t hst h z hz := by
    have h2 : ∀ r ∈ Icc s t, 0 < sepP (q ω) r := fun r hr => h.2 r (by rwa [uIcc_of_le hst])
    have b := (hb ω).blok (h2 s ⟨le_rfl, hst⟩)
    have h3 := b.move_chart hst h2 hz
    show gG (lk (q ω) t, z) = tr (q ω) (min s (T ω)) (min t (T ω)) _
    rw [min_eq_left (b.lt_end (h2 s ⟨le_rfl, hst⟩)).le, min_eq_left (b.lt_end (h2 t ⟨hst, le_rfl⟩)).le]
    exact h3
  cut ω g := by
    have h1 := g.2.1
    rcases hb ω with b | h
    · exact b.cut_at_gap h1
    · obtain ⟨r, hr⟩ := exists_between h1.lt
      exact absurd (show sepP (q ω) r = 0 by rw [h.2, sepP_zero]) (h1.empty r hr)
  shift U := by
    refine (congrArg (@Measurable _ _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒢 U)) _) (funext fun p => shift_eq hb _ _ _)).mp
      (@shift_aux Ω (𝒢 U) U q (fun r hr => (hq r).mono (𝒢.mono hr) le_rfl))
  apart ω s r t hsr hrt h0 h := by
    have b := (hb ω).blok h.2
    have h1 := b.apart_at hsr hrt h0 h.2
    have h2 := (b.lt_end h.2).le
    show Disjoint (tr (q ω) (min s (T ω)) (min t (T ω)) '' _) _
    rw [min_eq_left h2, min_eq_left ((hsr.trans hrt).trans h2)]
    exact h1

end Geom

section Field

variable {γ : ℝ} {T : Ω → ℝ≥0} {q : Ω → C(ℝ≥0, ℝ × ℝ)} {ρ : Test hWin} {h : Ω → HField}

theorem measurable_shiftBy {k : Ω → HField} {c : Ω → ℝ} (hk : Measurable k) (hc : Measurable c) : Measurable fun ω => shift (k ω) (c ω) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [S03F1.shift_eval]
  exact ((S03F1.measurable_eval φ).comp hk).add (hc.mul_const _)

section
attribute [local irreducible] tr chg

/-- A field in the frame at a random time is measurable. -/
theorem measurable_in (hq : ∀ r, Measurable fun ω => q ω r) (hT : Measurable T) {s : Ω → ℝ≥0} (hs : Measurable s) {k : Ω → HField} (hk : Measurable k) :
    Measurable fun ω => chg γ hWin (tr (q ω) (s ω) (T ω)) (k ω) := by
  have h1 : Measurable fun p : HField × Ω => chg γ hWin (tr (q p.2) (s p.2) (T p.2)) p.1 :=
    S05M6.measurable_chg_family γ (U := hWin) (V := hWin) (F := fun ω => tr (q ω) (s ω) (T ω)) (fun ω => conf_tr _ _ _) fun z hz =>
      measurable_tr (q := q) (s := s) (t := T) hs hT (fun r => S08F.measurable_at (p := q) (t := fun ω => T ω - r) hq (hT.sub_const r)) hz
  have h2 : Measurable fun ω => ((k ω, ω) : HField × Ω) := hk.prodMk measurable_id
  exact h1.comp h2

end

theorem measurable_fieldI (hq : ∀ r, Measurable fun ω => q ω r) (hT : Measurable T) (hh : Measurable h) (t : ℝ≥0) :
    Measurable (fieldI γ T q ρ h t) :=
  measurable_in hq hT (measurable_const.min hT)
    (measurable_shiftBy hh ((S03F1.measurable_eval ρ).comp (measurable_in hq hT measurable_const hh)).neg)

omit mΩ in
theorem fieldI_move {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    fieldI γ T q ρ h s ω = chg γ hWin (tr (q ω) (min s (T ω)) (min t (T ω))) (fieldI γ T q ρ h t ω) := by
  unfold fieldI
  rw [chg_comp γ (conf_tr _ _ _) (conf_tr _ _ _)]
  exact chg_congr γ (fun z hz => (tr_comp (q ω) (min_le_min_right _ hst) (min_le_right _ _) hz).symm) _

omit mΩ in
theorem fieldI_pin (hρ : ∫ z, ρ z = 1) (ω : Ω) : fieldI γ T q ρ h 0 ω ρ = 0 := by
  unfold fieldI
  rw [min_eq_left (show (0 : ℝ≥0) ≤ T ω from zero_le)]
  exact pinIn_spec (conf_tr _ _ _) ρ hρ (h ω)

end Field

end MoT.S08I
