import IGBlueprint.Lib.N53_4FinRdA
import IGBlueprint.Lib.N46_3FinSep
import IGBlueprint.Lib.N46_3FinVal

/-!
# Node 53.4: a continuous path from its values at the visits

`lmt D x`: the limit at `x` of the listed values `D`. `lmt_eq`: this is the value at `x` of a continuous path, if the listed times come close to `x`.
`Sur.earlier`: a variable of an earlier visit, on the event that there is one. `Sur.listed`: all of them together.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin

open scoped IGBlueprint.Lib.N46_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr meas_none meas_opt)
open IGBlueprint.Lib.N34_5Fin.Rea (rec_comp)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

section Lim
variable {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Inhabited Y]

/-- The first entry with a time close to `x`. -/
def fst (D : ℕ → Option (ℝ × Y)) (x : ℝ) (n : ℕ) : ℕ := sInf {k | D k ≠ none ∧ |((D k).getD default).1 - x| < 1 / ((n : ℝ) + 1)}

def lmt (D : ℕ → Option (ℝ × Y)) (x : ℝ) : Y := limUnder atTop fun n => ((D (fst D x n)).getD default).2

theorem meas_lmt : Measurable fun q : (ℕ → Option (ℝ × Y)) × ℝ => lmt q.1 q.2 := by
  have h0 : ∀ k, Measurable fun q : (ℕ → Option (ℝ × Y)) × ℝ => q.1 k := fun k => (measurable_pi_apply k).comp measurable_fst
  have hg : Measurable fun o : Option (ℝ × Y) => o.getD default := meas_opt measurable_id
  have h1 : ∀ n, Measurable fun q : (ℕ → Option (ℝ × Y)) × ℝ => fst q.1 q.2 n := fun n => by
    refine N46_3Fin.meas_first fun k => ?_
    have h2 : Measurable fun q : (ℕ → Option (ℝ × Y)) × ℝ => |((q.1 k).getD default).1 - q.2| :=
      ((measurable_fst.comp (hg.comp (h0 k))).sub measurable_snd).abs
    exact ((h0 k) meas_none).compl.inter (measurableSet_lt h2 measurable_const)
  refine (StronglyMeasurable.limUnder (l := atTop) fun n => ?_).measurable
  have h2 : Measurable fun q : ℕ × ((ℕ → Option (ℝ × Y)) × ℝ) => ((q.2.1 q.1).getD default).2 :=
    measurable_from_prod_countable_right fun k => measurable_snd.comp (hg.comp (h0 k))
  exact (h2.comp ((h1 n).prodMk measurable_id)).stronglyMeasurable

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem lmt_eq {D : ℕ → Option (ℝ × Y)} {f : ℝ → Y} {x : ℝ} (h1 : ∀ k y, D k = some y → y.2 = f y.1) (h2 : ContinuousAt f x)
    (h3 : ∀ ε > 0, ∃ k y, D k = some y ∧ |y.1 - x| < ε) : lmt D x = f x := by
  have key : ∀ n, ∃ y, D (fst D x n) = some y ∧ |y.1 - x| < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨k, y, e, hy⟩ := h3 (1 / ((n : ℝ) + 1)) (by positivity)
    have h4 := Nat.sInf_mem (s := {k | D k ≠ none ∧ |((D k).getD default).1 - x| < 1 / ((n : ℝ) + 1)}) ⟨k, by rw [e]; simp, by rw [e]; exact hy⟩
    obtain ⟨y', e'⟩ := Option.ne_none_iff_exists'.1 h4.1
    refine ⟨y', e', ?_⟩
    have h5 := h4.2
    change |((D (fst D x n)).getD default).1 - x| < _ at h5
    rw [show D (fst D x n) = some y' from e'] at h5; exact h5
  choose y e hy using key
  have h4 : Tendsto (fun n => (y n).1) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (Real.dist_eq _ _).trans_le (hy n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ((h2.tendsto.comp h4).congr fun n => ?_).limUnder_eq
  show f (y n).1 = ((D (fst D x n)).getD default).2
  rw [e n]; exact (h1 _ _ (e n)).symm

end Lim

/-- Countably many variables together. -/
theorem rec_pi {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {Q : Measure Ω} {F : Ω → X} {f : ℕ → Ω → Y}
    (h : ∀ j, Recovers Q F (f j)) : Recovers Q F fun x j => f j x := by
  choose h1 g hg he using h
  exact ⟨h1 0, fun x j => g j x, measurable_pi_iff.2 hg, (ae_all_iff.2 he).mono fun x h2 => funext h2⟩

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i j l : ℕ}

namespace Sur
variable (S : Sur K G p z)
include S

/-- **A variable of an earlier visit.** -/
theorem earlier {Y : Type} [MeasurableSpace Y] {f : WPField p.r → Y} (h : Recovers (nu K G p z i j) (rc K G p z i) f) :
    Recovers (Qi K G p z i) (rc K G p z i) fun h => if h ∈ Er K G p z i j then some (f h) else none := by
  have e : (Qi K G p z i).restrict (Er K G p z i j) = nu K G p z i j := Measure.restrict_restrict_of_subset fun _ h => h.1
  refine N46_3Fin.rec_if ((S.er_null i j).mono_ac Measure.restrict_le_self.absolutelyContinuous) (S.rec_aem i) (e ▸ h)
    ((meas_kept j) meas_none).compl ((S.at_ae i).mono fun g A => ?_)
  show g ∈ Er K G p z i j ↔ (rc K G p z i g).2.2.1 j ≠ none
  rw [kept_iff]; exact ⟨fun h => h.2, fun h => ⟨A.act, h⟩⟩

theorem listed {Y : Type} [MeasurableSpace Y] {f : ℕ → WPField p.r → Y} (h : ∀ j, Recovers (nu K G p z i j) (rc K G p z i) (f j)) :
    Recovers (Qi K G p z i) (rc K G p z i) fun h j => if h ∈ Er K G p z i j then some (f j h) else none := rec_pi fun j => S.earlier (h j)

end Sur

/-! ### The visits come close -/

theorem At.er {h : WPField p.r} (A : At K G p z i h) (hj : h ∈ (lowVisits K G p z).visited j) (hle : tm K G p z j h ≤ tm K G p z i h) : h ∈ Er K G p z i j :=
  ⟨A.act, (A.fil.prior_iff A.act hj).1 hle⟩

theorem At.near {h : WPField p.r} (A : At K G p z i h) {x : ℝ} (hx : x ≤ tm K G p z i h) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, h ∈ Er K G p z i j ∧ |tm K G p z j h - x| < ε := by
  obtain ⟨j, hj, h1, h2⟩ := A.fil.dense (hx.trans_lt (A.fil.tm_lt A.act)) (sub_lt_self x hε)
  exact ⟨j, A.er hj (h2.le.trans hx), abs_lt.2 ⟨by linarith, by linarith⟩⟩

theorem At.near_clk {h : WPField p.r} (A : At K G p z i h) {x : ℝ} (hx : x ≤ clk K G p z h (tm K G p z i h)) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, h ∈ Er K G p z i j ∧ |clk K G p z h (tm K G p z j h) - x| < ε := by
  obtain ⟨j, hj, h1, h2⟩ := A.fil.dense_clk (sub_lt_self x hε)
  refine ⟨j, A.er hj (not_lt.1 fun h3 => ?_), abs_lt.2 ⟨by linarith, by linarith⟩⟩
  exact absurd (h2.trans_le hx) (not_lt.2 (A.fil.clk_mono (A.fil.tm_lt A.act) (A.fil.tm_lt hj) h3.le))

end IGBlueprint.Lib.N53_4Fin
