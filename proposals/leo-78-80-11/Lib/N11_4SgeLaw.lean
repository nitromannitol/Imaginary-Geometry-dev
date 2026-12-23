import IGBlueprint.Lib.N7_4SideKernel
import IGBlueprint.Lib.N7_3

/-!
# Node 11.4, `EnvStep`: the second arc of one double pass, given the first

`upC k s w`: the law of one pass along the wall `w`, Borel in `w`. `secK k s (v, a)`: the law of the second arc given the first arc `a`:
one pass on the other side along the turned remaining wall, seen in the pocket beside `a`.
`given_direct`: this is the conditional law of the second arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sge

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N7_4

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

theorem h73 {k : ℝ} (hk : ordinary k) : N7_3At k := fun s u hu => N7_3.n7_3_strict k s u hk hu

/-- A kernel pushed by a map which is Borel in both variables is a kernel. -/
theorem meas_map_ker {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {K : X → Measure Y} (hK : Measurable K)
    (hp : ∀ x, IsProbabilityMeasure (K x)) {Ψ : X × Y → Z} (hΨ : Measurable Ψ) : Measurable fun x => (K x).map fun y => Ψ (x, y) := by
  let κ : Kernel X Y := ⟨K, hK⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have e : (fun x => (K x).map (fun y => Ψ (x, y)) E) = fun x => κ x (Prod.mk x ⁻¹' (Ψ ⁻¹' E)) :=
    funext fun x => Measure.map_apply (hΨ.comp measurable_prodMk_left) hE
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left (hΨ hE)

theorem prob_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

/-! ### One pass, Borel in the wall -/

/-- The field of the pass, for every word. -/
def fldC (k : ℝ) (hk : 0 < k) (s : Side) (w : Wall) : Measure HField :=
  if IsProbabilityMeasure ((N5_3.exists_word_field_kernel k hk).choose (passWordCode k s w)) then
    (N5_3.exists_word_field_kernel k hk).choose (passWordCode k s w) else Measure.dirac 0

theorem meas_fldC {k : ℝ} (hk : 0 < k) (s : Side) : Measurable (fldC k hk s) := by
  have h1 : Measurable fun w : Wall => (N5_3.exists_word_field_kernel k hk).choose (passWordCode k s w) :=
    (N5_3.exists_word_field_kernel k hk).choose_spec.1.comp (measurable_passWordCode k s)
  have h2 : MeasurableSet {w : Wall | IsProbabilityMeasure ((N5_3.exists_word_field_kernel k hk).choose (passWordCode k s w))} := by
    have e : {w : Wall | IsProbabilityMeasure ((N5_3.exists_word_field_kernel k hk).choose (passWordCode k s w))} =
        {w | (N5_3.exists_word_field_kernel k hk).choose (passWordCode k s w) univ = 1} := by
      ext w; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
    rw [e]; exact measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp h1) measurable_const
  exact Measurable.ite h2 h1 measurable_const

instance prob_fldC {k : ℝ} (hk : 0 < k) (s : Side) (w : Wall) : IsProbabilityMeasure (fldC k hk s w) := by
  unfold fldC; split_ifs with h
  · exact h
  · infer_instance

theorem fldC_eq {k : ℝ} (hk : ordinary k) {s : Side} {w : Wall} (hw : w.valid) : fldC k hk.1 s w = (passWord k s w).field k := by
  have e : (N5_3.exists_word_field_kernel k hk.1).choose (passWordCode k s w) = (passWord k s w).field k := by
    rw [passWordCode_eq k s hw]; exact (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 _ (passWord_ordered hw)
  unfold fldC; rw [e]; exact if_pos (h73 hk s w hw).2.1

/-- The law of one arc. -/
def upC (k : ℝ) (hk : 0 < k) (s : Side) (w : Wall) : Measure Curve := (fldC k hk s w).map fun h => upArcCode k s (w, h)

theorem meas_upC {k : ℝ} (hk : 0 < k) (s : Side) (S : Sampler sampleStage) : Measurable (upC k hk s) :=
  meas_map_ker (meas_fldC hk s) (prob_fldC hk s) (measurable_upArcCode s S)

theorem prob_upC {k : ℝ} (hk : 0 < k) (s : Side) (S : Sampler sampleStage) (w : Wall) : IsProbabilityMeasure (upC k hk s w) :=
  prob_map ((measurable_upArcCode s S).comp measurable_prodMk_left)

theorem upC_eq {k : ℝ} (hk : ordinary k) {s : Side} {w : Wall} (hw : w.valid) : upC k hk.1 s w = (directWalkLaw k s w).map Prod.fst := by
  obtain ⟨h1, -, -, h4⟩ := passes_aemeasurable (s := s) hk hw (h73 hk)
  unfold upC directWalkLaw
  rw [fldC_eq hk hw, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h4]
  exact Measure.map_congr h1

/-- Almost every arc is a simple chord of the half-plane. -/
theorem upC_chord {k : ℝ} (hk : ordinary k) {s : Side} {w : Wall} (hw : w.valid) : ∀ᵐ c ∂upC k hk.1 s w, halfChord c ∧ c.Simple := by
  obtain ⟨S, -, h3, -⟩ := h73 hk s w hw
  unfold upC
  rw [fldC_eq hk hw]
  refine (ae_map_iff ((measurable_upArcCode s S).comp measurable_prodMk_left).aemeasurable
    (measurableSet_isHalfChord.inter N4_5I.measurableSet_simple)).2 ?_
  filter_upwards [h3, (passes_aemeasurable (s := s) hk hw (h73 hk)).1] with h g e
  show halfChord (upArcCode k s (w, h)) ∧ (upArcCode k s (w, h)).Simple
  rw [e]; exact ⟨g.1.2.1, g.1.2.2.1⟩

/-! ### The second arc given the first -/

/-- The turned remaining wall. -/
def remF (s : Side) (q : Wall × Curve) : Wall := flipCode (remCode s q)

theorem meas_remF (s : Side) : Measurable (remF s) := measurable_flipCode.comp (measurable_remCode s)

/-- A curve seen in the pocket beside `a`. -/
def turnC (s : Side) (a c : Curve) : Curve := N42_1RecordOperations.mapCurve (wallChart s.opp a) (c.map exchange)

theorem meas_turnC (s : Side) : Measurable fun q : Curve × Curve => turnC s q.1 q.2 :=
  measurable_curry_comp (f := N42_1RecordOperations.mapCurve) N42_1RecordOperations.measurable_mapCurve
    ((measurable_wallChart s.opp).comp measurable_fst) (measurable_map_exchange.comp measurable_snd)

attribute [local irreducible] turnC upC remF

/-- The law of the second arc given the first. -/
def secK (k : ℝ) (hk : 0 < k) (s : Side) (q : Wall × Curve) : Measure Curve := (upC k hk s.opp (remF s q)).map (turnC s q.2)

theorem meas_secK {k : ℝ} (hk : 0 < k) (s : Side) (S : Sampler sampleStage) : Measurable (secK k hk s) := by
  have h1 : Measurable fun q : Wall × Curve => upC k hk s.opp (remF s q) := (meas_upC hk s.opp S).comp (meas_remF s)
  have h2 : ∀ q : Wall × Curve, IsProbabilityMeasure (upC k hk s.opp (remF s q)) := fun q => prob_upC hk s.opp S _
  have h3 : Measurable fun z : (Wall × Curve) × Curve => z.1.2 := measurable_fst.snd
  have h4 : Measurable fun z : (Wall × Curve) × Curve => turnC s z.1.2 z.2 := measurable_curry_comp (f := turnC s) (meas_turnC s) h3 measurable_snd
  have h5 := meas_map_ker (Ψ := fun z : (Wall × Curve) × Curve => turnC s z.1.2 z.2) h1 h2 h4
  exact h5

theorem meas_turnC' (s : Side) (a : Curve) : Measurable (turnC s a) := by
  have h := measurable_curry_comp (f := turnC s) (g := fun _ : Curve => a) (h := fun c : Curve => c) (meas_turnC s) measurable_const measurable_id
  exact h

theorem prob_secK {k : ℝ} (hk : 0 < k) (s : Side) (S : Sampler sampleStage) (q : Wall × Curve) : IsProbabilityMeasure (secK k hk s q) := by
  have h1 : IsProbabilityMeasure (upC k hk s.opp (remF s q)) := prob_upC hk s.opp S _
  unfold secK
  exact prob_map (meas_turnC' s q.2)

theorem describes_eq (k : ℝ) (s : Side) (v : Wall) (h : HField) : (upPass k s v h).describes = physDescribes s v (upPass k s v h).arc := rfl

theorem remaining_eq (k : ℝ) (s : Side) (v : Wall) (h : HField) : (upPass k s v h).remaining = physRemaining s v (upPass k s v h).arc := by
  unfold Pass.remaining physRemaining; rw [describes_eq]

/-- What a good pass says about its arc. -/
theorem good_arc {k : ℝ} {s : Side} {v : Wall} {h : HField} (g : (upPass k s v h).good) :
    FreeChord s.opp (upPass k s v h).arc ∧ physDescribes s v (upPass k s v h).arc (physRemaining s v (upPass k s v h).arc) := by
  obtain ⟨-, g1, g2, g3, -, -, g4, -⟩ := g
  rw [remaining_eq, describes_eq] at g4
  exact ⟨⟨g2, g1, disjoint_left.2 fun x hx hr => disjoint_left.1 g3 hx ⟨x, hr, rfl⟩⟩, g4⟩

/-- The wall which a good pass leaves is the coded one. -/
theorem rem_of_good {k : ℝ} {s : Side} {v : Wall} {h : HField} (g : (upPass k s v h).good) :
    remCode s (v, (upPass k s v h).arc) = (upPass k s v h).remaining := by
  obtain ⟨⟨g1, g2, g3⟩, g4⟩ := good_arc g
  rw [remaining_eq]; exact remCode_eq_physRemaining g1 g2 g3 g4

theorem rem_valid {k : ℝ} {s : Side} {v : Wall} {h : HField} (g : (upPass k s v h).good) : (upPass k s v h).remaining.valid := by
  obtain ⟨-, -, -, -, -, -, g4, -⟩ := g
  exact g4.1

/-- The law of the second arc from the noise. -/
theorem noise_law {k : ℝ} (hk : ordinary k) {s : Side} {v R : Wall} {a : Curve} (hR : R.valid) (e : remCode s (v, a) = R) :
    ((passWord k s R).field k).map (fun n => turnC s a (upArcCode k s.opp (flipCode R, turnedMap k s n))) = secK k hk.1 s (v, a) := by
  have S : Sampler sampleStage := (h73 hk s R hR).1
  have m1 : Measurable (turnC s a) := meas_turnC' s a
  have m2 : Measurable fun n => upArcCode k s.opp (R.flip, n) := (measurable_upArcCode s.opp S).comp measurable_prodMk_left
  unfold secK remF upC
  rw [e, flipCode_eq hR, fldC_eq hk (Wall.valid_flip hR), ← turnedField_law_eq_passWord hk.1 hR,
    Measure.map_map m2 (measurable_turnedMap k s), Measure.map_map m1 (m2.comp (measurable_turnedMap k s))]
  rfl

theorem given_direct {k : ℝ} (hk : ordinary k) {s : Side} {v : Wall} (hv : v.valid) :
    Given ((passWord k s v).field k) (fun h => (upPass k s v h).arc) (fun h => (upPass k s v h).downArc) (fun a => secK k hk.1 s (v, a)) := by
  obtain ⟨S, hP, hgood, hfresh, -, -⟩ := h73 hk s v hv
  have := hP
  obtain ⟨-, -, hdn, -⟩ := passes_aemeasurable (s := s) hk hv (h73 hk)
  let X := Unit × (ℕ → Curve × Word × Bool × SphereMap) × Side × Wall
  have mg : Measurable fun z : X => arcOfHistory z.2.1 := measurable_arcOfHistory.comp (measurable_fst.comp measurable_snd)
  have mr : Measurable fun z : X => z.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  let Ψ : X × HField → Curve := fun q => turnC s (arcOfHistory q.1.2.1) (upArcCode k s.opp (flipCode q.1.2.2.2, turnedMap k s q.2))
  have mΨ : Measurable Ψ := measurable_curry_comp (f := turnC s) (meas_turnC s) (mg.comp measurable_fst)
    (measurable_pair_comp (measurable_upArcCode s.opp S) (measurable_flipCode.comp (mr.comp measurable_fst))
      ((measurable_turnedMap k s).comp measurable_snd))
  have mL : Measurable fun a : Curve => secK k hk.1 s (v, a) := (meas_secK hk.1 s S).comp measurable_prodMk_left
  have h0 : ∀ᵐ h ∂(passWord k s v).field k, ((passWord k s (upPass k s v h).remaining).field k).map (fun n => turnC s (upPass k s v h).arc
      (upArcCode k s.opp (flipCode (upPass k s v h).remaining, turnedMap k s n))) = secK k hk.1 s (v, (upPass k s v h).arc) := by
    filter_upwards [hgood] with h hg
    exact noise_law hk (rem_valid hg.1) (rem_of_good hg.1)
  have h1 := given_transport hfresh.2 mΨ mg mL (fun a => prob_secK hk.1 s S (v, a)) h0
  refine RMk.given_congr h1 (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [hgood, hdn] with h hg hd
  have hfl : flipCode (upPass k s v h).remaining = (upPass k s v h).down.data := flipCode_eq (rem_valid hg.1)
  show turnC s (upPass k s v h).arc (upArcCode k s.opp (flipCode (upPass k s v h).remaining, (upPass k s v h).down.field)) = _
  unfold turnC
  rw [hfl, hd, downArc_code hg.1 hg.2.1.2.1.2.2]
  rfl

end IGBlueprint.Lib.N11_4Sge
