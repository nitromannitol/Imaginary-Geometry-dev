import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.Lib.N72_7FinKsiFil
import MoT.SrfGroup
import MoT.SrfLaws

/-!
# The zipper for `4 < κ' < 8`, part 1: the setting and the actual cut

Text: Section 29, first page and "A change of field and the cut operation". `k = γ²`, `K = 16/k = κ'`, `p = 4/k = K/4`.

The chord is a `Curve`. In capacity time it is a `Stage` of the Imaginary Geometry library (`capOf`); there the centered inverse
map `g_t : ℍ → D_t` is `Stage.unzip` and the continuation from the tip, lifted to `ℍ`, is `Stage.liftedFuture`. The text:
"The remaining path in the chart of `f_t` always means the continuation, starting at the tip access … One cannot apply `f_t` as an
open conformal map to the part of the path in the removed hull."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

/-! ## Parameters -/

/-- `K = κ' = 16/γ²`. -/
def ctr (γ : ℝ) : ℝ := dual (γ ^ 2)

/-- `p = 4/k = K/4`, the index of the stable processes. -/
def pIdx (γ : ℝ) : ℝ := 4 / γ ^ 2

/-- `W_* = 3k/2 - 2`, the weight of the wedge. -/
def topW (γ : ℝ) : ℝ := 3 * γ ^ 2 / 2 - 2

/-- The range of Sections 29 to 35 and of DMS 1.18: `2 < k < 4`. -/
def Range (γ : ℝ) : Prop := γ ∈ Ioo (√2) 2

/-! ## The setting -/

/-- **The setting of Section 29**: `h` is the wedge of weight `3k/2 - 2` in its chart, `c` an independent ordinary chordal `SLE_K` from
`0` to `∞`. (Independence and both laws are the one equation of laws.) -/
structure Setting (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → HField) (c : Ω → Curve) : Prop where
  prob : IsProbabilityMeasure P
  law : HasLawOn P (fun ω => (h ω, c ω)) ((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0))

/-- The path-decorated quantum surface `(ℍ, h, c; 0, ∞)`, modulo dilations. -/
def deco (γ : ℝ) (x : HField × Curve) : DBead γ 1 := DBead.mk γ (x.1, fun _ => x.2)

theorem measurable_deco (γ : ℝ) : Measurable (deco γ) :=
  (DBead.measurable_mk γ 1).comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd))

/-! ## Capacity time -/

/-- `a` is the chord `c` in capacity time, with its driving function `a.W`. -/
structure Drives (a : Stage) (c : Curve) : Prop where
  gen : a.generated
  life : a.life = ⊤
  cont : Continuous a.W
  zero : a.W 0 = 0
  path : a.path = c

/-- The chord in capacity time. Trace and driver are unique, `Drives.unique`. -/
def capOf (c : Curve) : Stage := Classical.epsilon fun a => Drives a c

theorem Drives.unique {a b : Stage} {c : Curve} (ha : Drives a c) (hb : Drives b c) (t : ℝ≥0) :
    a.η = b.η ∧ a.W = b.W ∧ a.liftedFuture t = b.liftedFuture t :=
  Lib.N27_4.liftedFuture_eq_of_path ha.gen hb.gen ha.life hb.life ha.cont hb.cont ha.zero hb.zero
    (ha.path.trans hb.path.symm) t

theorem capOf_spec {c : Curve} (h : ∃ a, Drives a c) : Drives (capOf c) c := Classical.epsilon_spec h

/-! ## The cut -/

/-- `g_t^* h`: the field of the remaining unbounded domain in the centered chart. -/
def cutField (γ : ℝ) (h : HField) (a : Stage) (t : ℝ≥0) : HField := chg γ hWin (a.unzip t) h

/-- **The actual conformal cut** of `(h, c)` at capacity time `t`: `(g_t^* h, η_t)`. -/
def cutAt (γ : ℝ) (x : HField × Curve) (t : ℝ≥0) : HField × Curve :=
  (cutField γ x.1 (capOf x.2) t, (capOf x.2).liftedFuture t)

/-! ## Tests -/

theorem unzip_zero {a : Stage} {c : Curve} (h : Drives a c) {z : ℂ} (hz : z ∈ H) : a.unzip 0 z = z := by
  have h1 : Continuous a.toDrive.realDriver := h.cont.comp continuous_real_toNNReal
  have h2 : a.toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, h.zero]
  exact InteractingSLE.fwdMapInv_zero_time h1 h2 hz

theorem segment_zero {a : Stage} {c : Curve} (h : Drives a c) : a.segment 0 = c.part 0 0 := by
  have hcl : Lib.StrongMarkov.cl a 0 = 0 := by
    unfold Lib.StrongMarkov.cl
    rw [NNReal.coe_zero, zero_div]
    exact Lib.StrongMarkov.phr_zero (Lib.StrongMarkov.clock_raw_pos (Lib.PathMeasurable.good_of_generated h.gen) h.life h.gen.1.1)
  rw [Lib.StrongMarkov.segment_eq_part h.gen h.life 0, h.path, hcl]

theorem future_zero {a : Stage} {c : Curve} (h : Drives a c) : a.future 0 = c := by
  have hL : 0 < Lib.N1_1.Lc c := h.path ▸ Lib.StrongMarkov.Lc_path_pos h.gen h.life
  unfold Stage.future
  rw [h.path, segment_zero h, Lib.StrongMarkov.after_part hL ⟨le_rfl, zero_le_one⟩, Lib.N1_1.part_zero_one]

theorem zipChart_zero {a : Stage} {c : Curve} (h : Drives a c) {x : Sph} (hx : x ∈ closure half) : a.zipChart 0 x = x := by
  have hid : ∃ f : SphereMap, ContinuousOn f (closure half) ∧ ∀ z ∈ H, f (pt z) = pt (a.unzip 0 z) :=
    ⟨id, continuousOn_id, fun z hz => by rw [unzip_zero h hz]; rfl⟩
  obtain ⟨h1, h2⟩ := Classical.epsilon_spec hid
  have h3 : EqOn (a.zipChart 0) id half := by
    rintro _ ⟨z, hz, rfl⟩
    exact (h2 z hz).trans (congrArg pt (unzip_zero h hz))
  exact h3.of_subset_closure h1 continuousOn_id subset_closure Subset.rfl hx

theorem trace_subset {a : Stage} {c : Curve} (h : Drives a c) : c.trace ⊆ closure half := by
  rw [← h.path, Lib.PathMeasurable.path_eq_raw (Lib.PathMeasurable.good_of_generated h.gen)]
  exact Lib.N3_2.trace_raw h.gen

theorem start_eq {a : Stage} {c : Curve} (h : Drives a c) : c.start = pt 0 := by
  rw [← h.path, Lib.N4_3Start.path_start h.gen]; rfl

/-- The continuation at time zero is the whole chord. -/
theorem liftedFuture_zero {a : Stage} {c : Curve} (h : Drives a c) : a.liftedFuture 0 = c := by
  have key : ∀ d : Curve, d.trace ⊆ closure half → d.map (a.zipChart 0) = d := fun d hd => by
    exact (Lib.N9_3.map_congr_on (g := id) fun x hx => zipChart_zero h (hd hx)).trans (Lib.N1_1.map_id d)
  have hP : ∃ d : Curve, d.start = pt 0 ∧ d.trace ⊆ closure half ∧ d.map (a.zipChart 0) = a.future 0 :=
    ⟨c, start_eq h, trace_subset h, by rw [key c (trace_subset h), future_zero h]⟩
  obtain ⟨-, h2, h3⟩ := Classical.epsilon_spec hP
  exact (key _ h2).symm.trans (h3.trans (future_zero h))

/-- **Test.** The cut at time zero changes nothing. -/
theorem cutAt_zero (γ : ℝ) {x : HField × Curve} (h : ∃ a, Drives a x.2) : cutAt γ x 0 = x := by
  have hd := capOf_spec h
  refine Prod.ext ?_ (liftedFuture_zero hd)
  show chg γ hWin ((capOf x.2).unzip 0) x.1 = x.1
  conv_rhs => rw [← chg_id γ x.1]
  have he : EqOn ((capOf x.2).unzip 0) id (points hWin) := fun z hz => unzip_zero hd hz
  exact Lib.N21_2Fin.pullAdd_congr_window x.1 he fun z hz => by
    have := (he.deriv hWin.isOpen) hz
    simp only [corr, this]

/-- **Test.** Almost every `SLE_K`, `K > 4`, has a capacity time: the words of the cut are not empty. -/
theorem ae_drives {K : ℝ} (hK : 4 < K) : ∀ᵐ c ∂adjLaw K 0 0, ∃ a, Drives a c := by
  have hw : (Word.adjacent 0 0).legal := Lib.N7_1.legal_adj (by norm_num) (by norm_num)
  obtain ⟨hm, hl⟩ := Lib.N9_4Fin.field_chord (show 0 < K by linarith) hw.1
  unfold adjLaw
  rw [← hl]
  have := Lib.N15_8Fin.isProb_field K (.adjacent 0 0)
  refine Lib.AeFactor.ae_map_of_ae hm ?_
  filter_upwards [Lib.N72_7Fin.Ksi.chord_stage hK hw] with g ⟨a, h1, h2, h3, h4, h5⟩
  exact ⟨a, h1, h4, h2, h3, h5.symm⟩

end MoT.Zip
