import IGBlueprint.LensFields
import IGBlueprint.Lib.N29_7Recover
import IGBlueprint.Lib.N29_5Link
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N29_1SideEvent
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N27_1RadCap

/-!
# Node 29.7: the walls reduced to the canonical ray

`RoomData` depends on the grounded ray alone, so it has to be proved on the canonical ray law.
This file proves every part of it except the boundary values of the surviving harmonic
functions, and carries the statement over to the ground of a sampled ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1

/-- The grounded sequence of a canonical ray. -/
def groundOf (e : PlaneRay) : Ray := (e.addIndex (-(e.index 0))).sequence

/-- The boundary values of the surviving harmonic functions in the lenses of one ray. -/
def WallValues (p : Seed) (u v : ℝ) (a : Ray) : Prop :=
  ∀ l : Lens, l.based p u a → ∀ m : ℂ → ℝ, Harmonic (Slit p u a) m → Survives p u a m →
    ∀ x : ℝ, x ≠ 0 →
      Tendsto (Pulled p v l m) (𝓝[H] (x : ℂ)) (𝓝 ((coneHeights p ((v - u) * p.σ)).value x))

/-- **All of `RoomData` but the wall values**, for a canonical ray whose log tip lies weakly
below its deck translate. -/
theorem roomData_of_wallValues {p : Seed} {u v : ℝ} {e : PlaneRay} (he : LogProps e)
    (hc : Continuous e.tipLog) (hab : Above e.tipLog (deck 1 ∘ e.tipLog))
    (hw : WallValues p u v (groundOf e)) : RoomData p u v (groundOf e) := by
  set n : ℤ := -(e.index 0) with hn
  set a := groundOf e with ha
  set b := sheets p u a with hb
  have hpos : ∀ j : ℤ, (b j).pos = deck (n + j) ∘ e.tipLog := fun j =>
    logLine_pos he.toTipProps n j ⊤ rfl p u
  have hline : (b 0).line := isLine_logLine he hc n 0 p u
  have hdk : (b 1).pos = N29_5.deckLine (b 0) 1 := by
    funext t
    rw [N29_5.deckLine, hpos 0, hpos 1]
    simp only [Function.comp, deck, fullTurn]
    push_cast
    ring
  have habv : Above (b 0).pos (b 1).pos := by
    have h := above_translate (2 * Real.pi * n) hab
    convert h using 1
    · funext t
      rw [hpos 0]
      simp only [Function.comp, deck, fullTurn]
      push_cast
      ring
    · funext t
      rw [hpos 1]
      simp only [Function.comp, deck, fullTurn]
      push_cast
      ring
  have hpair : N29_5.DeckPair (b 0) (b 1) := ⟨hline, hdk, habv⟩
  obtain ⟨hbij, hcomp⟩ := N29_5.projection_deck hpair
  have hopen : IsOpen (Slit p u a) := by
    show IsOpen (b 0).slitRegion
    rw [← hbij.image_eq, N29_5.gapRegion_eq hpair]
    exact isOpenMap_exp _ (N29_5.isOpen_deckGap hline 0)
  refine ⟨hopen, hbij, fun l hl => ⟨?_, hw l hl⟩⟩
  exact hcomp _ hl.1.2.1

/-- A proper line with continuous log tip. -/
theorem properLine_tipLog {e : PlaneRay} (he : LogProps e) (hc : Continuous e.tipLog) :
    ProperLine e.tipLog :=
  ⟨hc, injective_tipLog he hc, tendsto_re_tipLog_atBot he, tendsto_re_tipLog_atTop he⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

/-- The sampled canonical ray behind the first ray of a conic pair. -/
theorem exists_canonical_sample (hg : conicPair p P θ h γ) (hp : p.good) :
    ∃ e : Ω → PlaneRay, AEMeasurable e P ∧ P.map e = p.rayLaw ∧
      ∀ᵐ x ∂P, ∃ i : ℤ, γ x 0 = ((e x).addIndex i).sequence := by
  have hS := hg.2.2.2.1 0
  simp only [RaySample, Background.plane, ↓reduceIte] at hS
  obtain ⟨-, -, e, hlaw, hseq⟩ := hS
  have hm : AEMeasurable e P := measurable_fst.comp_aemeasurable hlaw.1
  refine ⟨e, hm, ?_, hseq.mono fun x ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  have h1 := AEMeasurable.map_map_of_aemeasurable (μ := P)
    (g := Prod.fst) measurable_fst.aemeasurable hlaw.1
  rw [hlaw.2, N24_5.map_fst_entrance hp] at h1
  exact h1.symm

/-- **The log tip lies weakly below its deck translate**, for almost every canonical ray. The
order is read off the sampled pair, where the second ray lies in the gap. -/
theorem ae_above_tipLog (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ e ∂p.rayLaw, Above e.tipLog (deck 1 ∘ e.tipLog) := by
  obtain ⟨ec, hm, hlaw, hseq⟩ := exists_canonical_sample hg hp
  have hcan : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog := by
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, ae_logProps hp hk, ae_continuous_tipLog hp hk]
      with e h1 h2 h3
    exact ⟨h1.1, h2, h3⟩
  have hcanP : ∀ᵐ x ∂P, (ec x).generated ∧ LogProps (ec x) ∧ Continuous (ec x).tipLog :=
    ae_of_ae_map hm (hlaw.symm ▸ hcan)
  choose M hM heM using N29_2.exists_measurable_tipLog_at
  set f : PlaneRay → ℝ → ℂ := fun e t => M t e with hf
  have hE : ∀ q : ℚ, ∃ E : Set PlaneRay, MeasurableSet E ∧ ∀ e, ProperLine (f e) →
      (e ∈ E ↔ M q e + (2 * Real.pi : ℝ) * I ∈ downSet (f e)) := fun q =>
    exists_measurableSet_mem_downSet (f := f) (fun r => hM r) ((hM q).add measurable_const)
  choose E hEm hE using hE
  have hfe : ∀ e : PlaneRay, e.generated → LogProps e → f e = e.tipLog := fun e h1 h2 =>
    funext fun t => heM t e h1 (h2.ne t)
  have hbad : p.rayLaw (⋃ q, E q) = 0 := by
    rw [← hlaw, Measure.map_apply_of_aemeasurable hm (MeasurableSet.iUnion hEm)]
    have : ∀ᵐ x ∂P, ec x ∉ ⋃ q, E q := by
      filter_upwards [hcanP, hseq, N29_5.sampled hp hk hg hd] with x hx hsq hs
      obtain ⟨i, hi⟩ := hsq
      obtain ⟨hgen, hlp, hc⟩ := hx
      have hL := properLine_tipLog hlp hc
      have hab := N29_5.above_ac hs
      have hpos : ∀ j : ℤ, (sheets p (θ 0) (γ x 0) j).pos = deck (i + j) ∘ (ec x).tipLog := by
        intro j
        rw [hi]
        exact logLine_pos hlp.toTipProps i j ⊤ rfl p (θ 0)
      rw [hpos 0, hpos 1] at hab
      have h1 := above_translate (-(2 * Real.pi * i)) hab
      have hA : Above (ec x).tipLog (deck 1 ∘ (ec x).tipLog) := by
        convert h1 using 1
        · funext t
          simp only [Function.comp, deck, fullTurn]
          push_cast
          ring
        · funext t
          simp only [Function.comp, deck, fullTurn]
          push_cast
          ring
      simp only [mem_iUnion, not_exists]
      intro q hq
      have hfx := hfe _ hgen hlp
      rw [hE q (ec x) (hfx ▸ hL), hfx, heM q (ec x) hgen (hlp.ne q)] at hq
      have h2 : (ec x).tipLog q + (2 * Real.pi : ℝ) * I ∈ closure (upSet (ec x).tipLog) := by
        refine hA ⟨q, ?_⟩
        simp only [Function.comp, deck, fullTurn]
        push_cast
        ring
      exact Set.disjoint_left.1 hL.disjoint_closure_up hq h2
    exact (by simpa only [not_not] using ae_iff.1 this : P {a | ec a ∈ ⋃ q, E q} = 0)
  have hnot : ∀ᵐ e ∂p.rayLaw, e ∉ ⋃ q, E q := measure_eq_zero_iff_ae_notMem.1 hbad
  filter_upwards [hcan, hnot] with e he hne
  obtain ⟨hgen, hlp, hc⟩ := he
  have hL := properLine_tipLog hlp hc
  have hfx := hfe _ hgen hlp
  have hq : ∀ q : ℚ, e.tipLog q + (2 * Real.pi : ℝ) * I ∈ closure (upSet e.tipLog) := by
    intro q
    have hnd : e.tipLog q + (2 * Real.pi : ℝ) * I ∉ downSet e.tipLog := by
      intro hmem
      refine hne (mem_iUnion.2 ⟨q, ?_⟩)
      rw [hE q e (hfx ▸ hL), hfx, heM q e hgen (hlp.ne q)]
      exact hmem
    by_cases hr : e.tipLog q + (2 * Real.pi : ℝ) * I ∈ range e.tipLog
    · exact (hL.subset_closure_sides hr).1
    · have h' : e.tipLog q + (2 * Real.pi : ℝ) * I ∈ upSet e.tipLog ∪ downSet e.tipLog := by
        rw [hL.sides.2.2.2.1]
        exact hr
      exact subset_closure (h'.resolve_right hnd)
  have hcont : Continuous (deck 1 ∘ e.tipLog) :=
    (by unfold deck; fun_prop : Continuous (deck 1)).comp hc
  refine (hcont.range_subset_closure_image_dense Rat.denseRange_cast).trans
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  have e1 : (deck 1 ∘ e.tipLog) (q : ℝ) = e.tipLog q + (2 * Real.pi : ℝ) * I := by
    simp only [Function.comp, deck, fullTurn]
    push_cast
    ring
  rw [e1]
  exact hq q

/-! ### Carrying a property of the grounded canonical ray to the ground of the sample -/

/-- Paths on the line form a Polish space. -/
instance polishPath (E : Type) [NormedAddCommGroup E] [CompleteSpace E]
    [SecondCountableTopology E] : PolishSpace C(ℝ, E) := by
  have h1 : SecondCountableTopology C(ℝ, E) := inferInstance
  letI := UniformSpace.metricSpace C(ℝ, E)
  have h2 : TopologicalSpace.IsCompletelyMetrizableSpace C(ℝ, E) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  exact inferInstance

/-- The three coordinate paths of a ray. -/
abbrev PathCode := C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℂ)

/-- The ray with the given coordinate paths. -/
def decodeRay (c : PathCode) : PlaneRay := ⟨c.1, c.2.1, c.2.2⟩

theorem decodeRay_good (c : PathCode) : decodeRay c ∈ N24_5.Good :=
  ⟨c.1.continuous, c.2.2.continuous, c.2.1.continuous⟩

theorem measurable_decodeRay : Measurable decodeRay := by
  have heval : ∀ {Y E : Type} [MeasurableSpace Y] [NormedAddCommGroup E] [MeasurableSpace E]
      [BorelSpace E] (F : Y → C(ℝ, E)), Measurable F → ∀ t, Measurable fun y => F y t :=
    fun F hF t => (continuous_eval_const t).measurable.comp hF
  refine N29_2Seq.measurable_planeRay_of (heval _ measurable_fst)
    (heval _ (measurable_fst.comp measurable_snd))
    (heval _ (measurable_snd.comp measurable_snd)) ?_ ?_
  · have : (fun c => decide (Continuous (decodeRay c).U ∧ Continuous (decodeRay c).η)) =
        fun _ => true :=
      funext fun c => decide_eq_true ⟨(decodeRay_good c).1, (decodeRay_good c).2.1⟩
    rw [this]
    exact measurable_const
  · have : (fun c => decide (Continuous (decodeRay c).X)) = fun _ => true :=
      funext fun c => decide_eq_true (decodeRay_good c).2.2
    rw [this]
    exact measurable_const

theorem exists_encodeRay : ∃ κ : PlaneRay → PathCode, Measurable κ ∧
    ∀ e ∈ N24_5.Good, decodeRay (κ e) = e := by
  obtain ⟨extR, hR, hR'⟩ := Recover.exists_continuous_ext ℝ
  obtain ⟨extC, hC, hC'⟩ := Recover.exists_continuous_ext ℂ
  have hU : ∀ t : ℝ, Measurable fun e : PlaneRay => e.U t := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp N24_5.measurable_obs)
  have hX : ∀ t : ℝ, Measurable fun e : PlaneRay => e.X t := fun t =>
    (measurable_pi_apply t).comp
      (measurable_fst.comp (measurable_snd.comp N24_5.measurable_obs))
  have hη : ∀ t : ℝ, Measurable fun e : PlaneRay => e.η t := fun t =>
    (measurable_pi_apply t).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp N24_5.measurable_obs)))
  refine ⟨fun e => (extR fun q => e.U q, extR fun q => e.X q, extC fun q => e.η q),
    (hR.comp (measurable_pi_iff.2 fun q => hU q)).prodMk
      ((hR.comp (measurable_pi_iff.2 fun q => hX q)).prodMk
        (hC.comp (measurable_pi_iff.2 fun q => hη q))), ?_⟩
  intro e he
  have h1 := hR' ⟨e.U, he.1⟩
  have h2 := hR' ⟨e.X, he.2.2⟩
  have h3 := hC' ⟨e.η, he.2.1⟩
  simp only [ContinuousMap.coe_mk] at h1 h2 h3
  unfold decodeRay
  dsimp only
  rw [h1, h2, h3]
  try rfl

/-- The sheets of the sampled ray ground to the grounded canonical ray. -/
theorem ground_of_sample {e : PlaneRay} (he : N29_1.TipProps e) {x : Ray} {i : ℤ}
    (hx : x = (e.addIndex i).sequence) : x.ground = groundOf e := by
  have habs : ∀ (a : PlaneRay) (T : ℝ), 0 ≤ T → (a.absolute T).index 0 = a.index 0 :=
    fun a T hT => by
      unfold PlaneRay.index
      simp only [PlaneRay.absolute, Function.comp, min_eq_right hT]
  have hat : (Ray.atClock ⊤ x 0).index 0 = e.index 0 + i := by
    rw [hx]
    set a := (e.addIndex i).sequence with ha
    set m := sInf {m | (0 : ℝ) ≤ Ray.endTime ⊤ a m} with hm
    have hne : {m | (0 : ℝ) ≤ Ray.endTime ⊤ a m}.Nonempty := by
      obtain ⟨m', hm'⟩ := N29_1.exists_lt_exitTime he 0
      exact ⟨m', by rw [mem_setOf_eq, ha, N29_1.endTime_sequence he]; exact hm'.le⟩
    have hmem : (0 : ℝ) ≤ Ray.endTime ⊤ a m := Nat.sInf_mem hne
    rw [ha, N29_1.endTime_sequence he] at hmem
    show ((((e.addIndex i).absolute
      ((e.addIndex i).exitTime (exhauster ⊤ m))).absolute 0).index 0) = e.index 0 + i
    rw [habs _ 0 le_rfl, habs _ _ (by exact hmem), N26_1.index_addIndex]
  unfold Ray.ground Ray.groundIndex groundOf
  rw [hat, hx, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex, show i + -(e.index 0 + i) = -(e.index 0) by ring]

/-- The grounded sequence of the decoded ray is measurable. -/
theorem measurable_groundOf_decode (n : ℕ) :
    Measurable fun c : PathCode => groundOf (decodeRay c) n := by
  have hidx : Measurable fun c : PathCode => (decodeRay c).index 0 := by
    have e1 : (fun c : PathCode => (decodeRay c).index 0) =
        fun c => ⌊(c.1 0 - fracTurn (c.1 0)) / fullTurn⌋ := by
      funext c
      have h1 := N22_1.index_spec (decodeRay c) 0
      change c.1 0 - fracTurn (c.1 0) = ((decodeRay c).index 0 : ℝ) * fullTurn at h1
      have h2 : (c.1 0 - fracTurn (c.1 0)) / fullTurn = ((decodeRay c).index 0 : ℝ) := by
        rw [div_eq_iff (by unfold fullTurn; positivity : (fullTurn : ℝ) ≠ 0)]
        exact h1
      rw [h2, Int.floor_intCast]
    rw [e1]
    have h0 : Measurable fun c : PathCode => c.1 0 :=
      (continuous_eval_const 0).measurable.comp measurable_fst
    have hfr : Measurable fracTurn := by
      unfold fracTurn cis
      exact Complex.measurable_arg.comp
        (by fun_prop : Continuous fun w : ℝ => Complex.exp ((w : ℂ) * I)).measurable
    exact Int.measurable_floor.comp ((h0.sub (hfr.comp h0)).div_const _)
  have hgood : ∀ c, (decodeRay c).addIndex (-((decodeRay c).index 0)) ∈ N24_5.Good := fun c =>
    ⟨(decodeRay_good c).1.add continuous_const, (decodeRay_good c).2.1,
      (decodeRay_good c).2.2⟩
  have hR : Measurable fun c => (decodeRay c).addIndex (-((decodeRay c).index 0)) := by
    have hcast : Measurable fun c : PathCode => ((-((decodeRay c).index 0) : ℤ) : ℝ) :=
      (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hidx.neg
    have heval : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
        (F : PathCode → C(ℝ, E)), Measurable F → ∀ t, Measurable fun c => F c t :=
      fun F hF t => (continuous_eval_const t).measurable.comp hF
    refine N29_2Seq.measurable_planeRay_of
      (fun t => (heval _ measurable_fst t).add (hcast.mul_const _))
      (heval _ (measurable_fst.comp measurable_snd))
      (heval _ (measurable_snd.comp measurable_snd)) ?_ ?_
    · have : (fun c => decide (Continuous ((decodeRay c).addIndex (-((decodeRay c).index 0))).U ∧
          Continuous ((decodeRay c).addIndex (-((decodeRay c).index 0))).η)) = fun _ => true :=
        funext fun c => decide_eq_true ⟨(hgood c).1, (hgood c).2.1⟩
      rw [this]
      exact measurable_const
    · have : (fun c => decide (Continuous
          ((decodeRay c).addIndex (-((decodeRay c).index 0))).X)) = fun _ => true :=
        funext fun c => decide_eq_true (hgood c).2.2
      rw [this]
      exact measurable_const
  exact (measurable_pi_apply n).comp
    (N29_2Seq.measurable_sequence.comp (hR.subtype_mk (h := hgood)))

theorem groundOf_good {e : PlaneRay} (he : e ∈ N24_5.Good) (n : ℕ) :
    groundOf e n ∈ N24_5.Good := by
  refine ⟨?_, ?_, ?_⟩
  · exact (he.1.add continuous_const).comp (continuous_const.min continuous_id)
  · exact he.2.1.comp (continuous_const.min continuous_id)
  · exact he.2.2.comp (continuous_const.min continuous_id)

/-- **A property of the grounded canonical ray holds for the ground of the sample**, although
the property need not be measurable. -/
theorem ae_ground_of_canonical (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    {Q : Ray → Prop} (hQ : ∀ᵐ e ∂p.rayLaw, Q (groundOf e)) :
    ∀ᵐ a ∂P.map (fun x => (γ x 0).ground), Q a := by
  have : IsProbabilityMeasure P := hg.2.1
  obtain ⟨ec, hm, hlaw, hseq⟩ := exists_canonical_sample hg hp
  obtain ⟨κ, hκ, hdec⟩ := exists_encodeRay
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ N24_5.Good ∧ LogProps e := by
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, ae_logProps hp hk] with e h1 h2
    exact ⟨N27_1.RadCap.good_of_generated h1.1 h1.2.1, h2⟩
  have hgoodP : ∀ᵐ x ∂P, ec x ∈ N24_5.Good ∧ LogProps (ec x) :=
    ae_of_ae_map hm (hlaw.symm ▸ hgood)
  set c : Ω → PathCode := fun x => κ (ec x) with hc
  have hcm : AEMeasurable c P := hκ.comp_aemeasurable hm
  set ν := P.map c with hν
  have hνlaw : ν.map decodeRay = p.rayLaw := by
    rw [hν, AEMeasurable.map_map_of_aemeasurable measurable_decodeRay.aemeasurable hcm, ← hlaw]
    exact Measure.map_congr (hgoodP.mono fun x hx => hdec _ hx.1)
  have hR : ∀ᵐ d ∂ν, Q (groundOf (decodeRay d)) :=
    ae_of_ae_map measurable_decodeRay.aemeasurable (hνlaw.symm ▸ hQ)
  set proj : PathCode → ℕ → PathCode := fun d n => κ (groundOf (decodeRay d) n) with hproj
  have hprojm : Measurable proj :=
    measurable_pi_iff.2 fun n => hκ.comp (measurable_groundOf_decode n)
  set ρ : (ℕ → PathCode) → Ray := fun d n => decodeRay (d n) with hρ
  set bad := toMeasurable ν {d | ¬ Q (groundOf (decodeRay d))} with hbad
  have hbad0 : ν bad = 0 := by
    rw [hbad, measure_toMeasurable]
    exact ae_iff.1 hR
  have hpush : ∀ᵐ d ∂ν.map proj, Q (ρ d) := by
    refine AeFactor.ae_map_of_image (p := fun d => Q (ρ d)) hprojm
      (measurableSet_toMeasurable _ _).compl (by rwa [compl_compl]) fun d hd => ?_
    have hq : Q (groundOf (decodeRay d)) := by
      by_contra hn
      exact hd (subset_toMeasurable _ _ hn)
    have : ρ (proj d) = groundOf (decodeRay d) :=
      funext fun n => hdec _ (groundOf_good (decodeRay_good d) n)
    rwa [this]
  set N := toMeasurable (ν.map proj) {d | ¬ Q (ρ d)} with hN
  have hN0 : (ν.map proj) N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hpush
  set K : Ray → ℕ → PathCode := fun a n => κ (a n) with hK
  have hKm : Measurable K := measurable_pi_iff.2 fun n => hκ.comp (measurable_pi_apply n)
  set G : Set Ray := {a | ∀ n, a n ∈ N24_5.Good} with hG
  have hGm : MeasurableSet G := by
    rw [hG, setOf_forall]
    exact MeasurableSet.iInter fun n => measurable_pi_apply n N24_5.measurableSet_good
  have hgr := (recover hp hk hg).2
  obtain ⟨f, hf, hfae⟩ := hgr
  have hgrm : AEMeasurable (fun x => (γ x 0).ground) P :=
    (hf.comp_aemeasurable (recover hp hk hg).1).congr hfae
  have hsample : ∀ᵐ x ∂P, (γ x 0).ground ∈ G ∧ K ((γ x 0).ground) = proj (c x) := by
    filter_upwards [hgoodP, hseq] with x hx hsq
    obtain ⟨i, hi⟩ := hsq
    have hgx := ground_of_sample hx.2.toTipProps hi
    refine ⟨fun n => hgx ▸ groundOf_good hx.1 n, ?_⟩
    funext n
    show κ ((γ x 0).ground n) = κ (groundOf (decodeRay (κ (ec x))) n)
    rw [hgx, hdec _ hx.1]
  have hnull : (P.map fun x => (γ x 0).ground) (K ⁻¹' N ∪ Gᶜ) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hgrm
      ((hKm (measurableSet_toMeasurable _ _)).union hGm.compl)]
    have h2 : P (c ⁻¹' (proj ⁻¹' N)) = 0 := by
      have h3 := hN0
      rw [Measure.map_apply hprojm (measurableSet_toMeasurable _ _), hν,
        Measure.map_apply_of_aemeasurable hcm (hprojm (measurableSet_toMeasurable _ _))] at h3
      exact h3
    refine measure_mono_null_ae ?_ h2
    filter_upwards [hsample] with x hx
    intro hmem
    change (γ x 0).ground ∈ K ⁻¹' N ∪ Gᶜ at hmem
    rcases hmem with h1 | h1
    · show proj (c x) ∈ N
      rw [← hx.2]
      exact h1
    · exact absurd hx.1 h1
  refine ae_iff.2 (measure_mono_null (fun a ha => ?_) hnull)
  by_cases haG : a ∈ G
  · left
    refine subset_toMeasurable _ _ ?_
    have : ρ (K a) = a := funext fun n => hdec _ (haG n)
    show ¬ Q (ρ (K a))
    rwa [this]
  · exact Or.inr haG

/-- **Node 29.7, walls**, reduced to the wall values on the canonical ray. -/
theorem walls_of_wallValues (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (hw : ∀ᵐ e ∂p.rayLaw, WallValues p (θ 0) (θ 1) (groundOf e)) :
    ∀ᵐ a ∂P.map (fun x => (γ x 0).ground), RoomData p (θ 0) (θ 1) a := by
  refine ae_ground_of_canonical hp hk hg ?_
  filter_upwards [ae_logProps hp hk, ae_continuous_tipLog hp hk, ae_above_tipLog hp hk hg hd, hw]
    with e h1 h2 h3 h4
  exact roomData_of_wallValues h1 h2 h3 h4

end IGBlueprint.Lib.N29_7
