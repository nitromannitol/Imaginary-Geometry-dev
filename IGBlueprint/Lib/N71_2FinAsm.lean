import IGBlueprint.Lib.N71_2FinRdg
import IGBlueprint.Lib.N71_2FinEdg
import IGBlueprint.Lib.N44_2FinDefs
import IGBlueprint.Lib.N68_3FinDefs

/-!
# Node 71.2: the assembly

`projVal` is the clock of the node: for a real target `u` the capacity is seen from `u` itself, by `targetMap (-u)`. The frozen
`projectionValue` has `targetMap u`, which sends `-u` (not `u`) to infinity.
`clock_of`: the text of 71.2 for a curve with the properties in `Filled`. `n71_2_of`: the text of 71.2 for the filling of 71.1, from
the clauses of 71.1 which are listed in `Open71_1`, node 35.3 and `TipStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv Open35_3)

/-- The clock: the logarithm of the inverse conformal radius at an interior target, the capacity seen from a boundary target. -/
def projVal (A : Curve) (u : Sph) :=
  if u ∈ half then
    -Real.log (Classical.epsilon fun r =>
      InteractingSLE.IsConformalRadius (pt ⁻¹' A.survivor half u 1) (value u) r)
  else
    let B := if u = pole then A else A.map (targetMap (-(value u).re))
    B.halfCut.cap 1

/-- The text of 71.2 for a filling `G`, with `projVal`. -/
def Clock (K : ℝ) (w : Word) (G : HGraph) (U : Window) (f : SphereMap) : Prop :=
    ∀ u ∈ closure half, u ≠ pt 0 → ∀ᵐ g ∂w.field K,
      let A := G g
      let T := sInf {t ∈ Icc 0 (areaLength U) | areaPath U (A.map f) t = f u}
      let C := fun t => projVal (areaPrefix U f A t) u
      (∀ t ∈ Ioo 0 T, ∃ F : StieltjesFunction ℝ, EqOn F C (Icc 0 t) ∧
        (F.measure.restrict (Ioo 0 t)).MutuallySingular volume) ∧
      (K = 8 → w = .bare → u = pole → StrictMonoOn C (Ioo 0 T))

/-- What 71.2 uses of the filling. -/
structure Filled (K : ℝ) (w : Word) (G : HGraph) (U : Window) (f : SphereMap) : Prop where
  shape : ∀ᵐ g ∂w.field K, (G g).start = pt 0 ∧ (G g).trace = closure half
  area : ∀ᵐ g ∂w.field K, ((G g).map f).fillsByArea U
  proj : ∀ v ∈ closure half, ∀ᵐ g ∂w.field K, (G g).projectsTo half v (N36_2Fin.targetBranch K w v g)
  chord : K = 8 → w = .bare → G =ᵐ[w.field K] graphPath K w

theorem projVal_pole : (fun A => projVal A pole) = capV := by
  funext A
  have h : pole ∉ half := by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e
  unfold projVal
  rw [ite_eq_right h, ite_eq_left rfl]; rfl

theorem projVal_half {u : ℂ} (hu : u ∈ H) : (fun A => projVal A (pt u)) = confV (pt u) := by
  funext A
  unfold projVal
  rw [ite_eq_left ⟨u, hu, rfl⟩]; rfl

theorem real_not_half (e : ℝ) : realPt e ∉ half := by
  rintro ⟨w, hw, h⟩
  have h1 : w = e := OnePoint.coe_injective h
  have h2 : (0 : ℝ) < w.im := hw
  rw [h1] at h2; simp at h2

theorem projVal_real (e : ℝ) : (fun A => projVal A (realPt e)) = fun A => capV (A.map (targetMap (-e))) := by
  funext A
  unfold projVal
  rw [ite_eq_right (real_not_half e), ite_eq_right (show realPt e ≠ pole from OnePoint.coe_ne_infty _)]; rfl

/-- The clock is the one of the statement. -/
theorem projVal_typed (A : Curve) (u : Sph) : projVal A u = projectionValue A u := rfl

/-- A target is the pole, an interior point or a real point. -/
theorem target_cases {u : Sph} (hu : u ∈ closure half) (hu0 : u ≠ pt 0) :
    u = pole ∨ (∃ z ∈ H, u = pt z) ∨ ∃ e : ℝ, e ≠ 0 ∧ u = realPt e := by
  by_cases hp : u = pole
  · exact .inl hp
  by_cases hh : u ∈ half
  · obtain ⟨z, hz, rfl⟩ := hh; exact .inr (.inl ⟨z, hz, rfl⟩)
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, u = pt z := (OnePoint.ne_infty_iff_exists.1 hp).imp fun _ h => h.symm
  have hz : z.im = 0 := le_antisymm (not_lt.1 fun h' => hh ⟨z, h', rfl⟩) (N6_3Fin.closure_half_coe hu)
  have ez : pt z = realPt z.re := congrArg pt (Complex.ext (by simp) (by simp [hz]))
  exact .inr (.inr ⟨z.re, fun h' => hu0 (by rw [ez, h']; simp [realPt]), ez⟩)

theorem branching_of {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.stoppedProfile K) : w.branching K :=
  ⟨hw.1, fun e r hr => (hw.2 e r hr).2.trans (by unfold avoid; linarith)⟩

/-- **The clock of the branch to any target.** -/
theorem ae_clk (hTip : TipStep.{0}) (h35 : Open35_3) {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.branching K) {u : Sph} (hu : u ∈ closure half)
    (hu0 : u ≠ pt 0) : ∀ᵐ g ∂w.field K, Clk (fun A => projVal A u) u (N36_2Fin.targetBranch K w u g) := by
  rcases target_cases hu hu0 with rfl | ⟨z, hz, rfl⟩ | ⟨e, he, rfl⟩
  · filter_upwards [ae_pole hTip hK hw.1] with g ⟨τ, h⟩
    have e1 : N36_2Fin.targetBranch K w pole g = graphPath K w g := by
      unfold N36_2Fin.targetBranch; rw [ite_eq_right hu0, ite_eq_left rfl]
    rw [e1, projVal_pole]; exact clk_of h
  · have h1 := ((h35 K w hK hw half (pt 0) pole id N17_2Close.stripChart_id).2.1 z hz).1
    filter_upwards [ae_inner hTip hK hz h1] with g ⟨τ, h⟩
    have e1 : N36_2Fin.targetBranch K w (pt z) g = N33_1Rep.interiorTarget K w z g := by
      unfold N36_2Fin.targetBranch
      rw [ite_eq_right hu0, ite_eq_right (show pt z ≠ pole from OnePoint.coe_ne_infty _), ite_eq_left (show pt z ∈ half from ⟨z, hz, rfl⟩)]; rfl
    rw [e1, projVal_half hz]; exact clk_of h
  · filter_upwards [ae_edge hTip hK hw he] with g ⟨τ, h⟩
    have e1 : N36_2Fin.targetBranch K w (realPt e) g = boundaryTarget K w e g := by
      unfold N36_2Fin.targetBranch
      rw [ite_eq_right hu0, ite_eq_right (show realPt e ≠ pole from OnePoint.coe_ne_infty _), ite_eq_right (real_not_half e)]; rfl
    rw [e1, projVal_real]; exact clk_of h

/-- The time of the curve is strictly increasing. -/
theorem Timed.strict {U : Window} {f : SphereMap} {A : Curve} {L : ℝ} {p : ℝ → Sph} {θ : ℝ → ℝ} (h : Timed U f A L p θ) :
    StrictMonoOn θ (Icc 0 L) := by
  intro s hs t ht hst
  refine lt_of_le_of_ne (h.mono hs ht hst.le) fun e => ?_
  have hc : ∀ r ∈ Icc s t, p r = p s := fun r hr => by
    have hr' : r ∈ Icc 0 L := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    have h1 : θ r = θ s := le_antisymm (e ▸ h.mono hr' ht hr.2) (h.mono hs hr' hr.1)
    rw [← h.run r hr', h1, h.run s hs]
  obtain ⟨r, hr, z, hz, hzr⟩ := h.visit s t hs.1 hst ht.2
  have h2 := measure_mono_null (show Icc s t ⊆ Icc 0 L ∩ p ⁻¹' (pt '' {z}) from fun x hx =>
    ⟨⟨hs.1.trans hx.1, hx.2.trans ht.2⟩, z, rfl, hzr.trans ((hc r hr).trans (hc x hx).symm)⟩)
    (h.null {z} (singleton_subset_iff.2 hz) (measure_singleton _))
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h2
  linarith

/-- **The capacity of a chord which fills by area is strictly increasing.** -/
theorem strict_clock {U : Window} {f : SphereMap} {A : Curve} {L : ℝ} {p : ℝ → Sph} {θ : ℝ → ℝ} {u : Sph} {V : Curve → ℝ} {τ : ℝ → ℝ} {m : ℝ}
    (h : Timed U f A L p θ) (h0 : A.start = pt 0) (hA : A.trace = closure half) (hu : u ∈ closure half) (hP : Par V u A τ m) :
    StrictMonoOn (fun t => V (areaPart U f A t)) (Ioo 0 (sInf {t ∈ Icc 0 (areaLength U) | areaPath U (A.map f) t = f u})) := by
  have key : ∀ t ∈ Ioo 0 (sInf {t ∈ Icc 0 (areaLength U) | areaPath U (A.map f) t = f u}),
      t ∈ Icc 0 L ∧ ∃ S, 0 ≤ S ∧ τ S = θ t ∧ V (areaPart U f A t) = S + m := fun t ht => by
    obtain ⟨h1, h2⟩ := h.before ht
    have htL : t ∈ Icc 0 L := ⟨ht.1.le, h1.le⟩
    have h3 : θ t ∈ Ico (0 : ℝ) 1 := by
      refine ⟨(h.maps htL).1, lt_of_le_of_ne (h.maps htL).2 fun e => h2 ?_⟩
      rw [← h.past t htL, e]; exact hA.ge hu
    obtain ⟨S, hS, e⟩ := hP.img.ge h3
    refine ⟨htL, S, hS, e, hP.val S hS _ (h.part_nc h0 htL) (by rw [h.part_trace ht.1.le]; exact h2) ?_⟩
    rw [h.part_trace ht.1.le, e, h.past t htL]
  intro s hs t ht hst
  obtain ⟨a1, S, a2, a3, a4⟩ := key s hs
  obtain ⟨b1, S', b2, b3, b4⟩ := key t ht
  show V _ < V _
  rw [a4, b4]
  have h1 := h.strict a1 b1 hst
  rw [← a3, ← b3] at h1
  have : S < S' := by
    by_contra hn
    exact absurd h1 (not_lt.2 (hP.mono b2 a2 (not_lt.1 hn)))
  linarith

/-- **The clocks of a filling.** -/
theorem clock_of (hTip : TipStep.{0}) (h35 : Open35_3) {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.stoppedProfile K) {U : Window}
    (hb : Bornology.IsBounded (points U)) {f : SphereMap} {a b : Sph} (hf : StripChart f (onSphere U) a b) {G : HGraph}
    (hG : Filled K w G U f) : Clock K w G U f := by
  intro u hu hu0
  have hw' := branching_of hK hw
  have hS : ∀ᵐ g ∂w.field K, K = 8 → w = .bare → u = pole → ∃ τ, Par capV pole (G g) τ 0 := by
    by_cases hc : K = 8 ∧ w = .bare
    · filter_upwards [ae_pole hTip hK hw'.1, hG.chord hc.1 hc.2] with g h1 h2 _ _ _
      rw [h2]; exact h1
    · exact Eventually.of_forall fun g h1 h2 => absurd ⟨h1, h2⟩ hc
  filter_upwards [hG.shape, hG.area, hG.proj u hu, ae_clk hTip h35 hK hw' hu hu0, hS] with g h1 h2 h3 h4 h5
  obtain ⟨L, p, θ, hT⟩ := exists_timed hb hf h1.2.subset h2
  refine ⟨singular_clock hT h1.1 hu hu0 (h1.2.ge hu) h3 h4, fun e1 e2 e3 => ?_⟩
  subst e3
  obtain ⟨τ, h6⟩ := h5 e1 e2 rfl
  have h7 := strict_clock hT h1.1 h1.2 hu h6
  rw [← projVal_pole] at h7
  exact h7

/-! ### The filling of 71.1 -/

/-- The filling of 71.1. -/
def fill (R : N68_3Fin.Rooting) (K : ℝ) (w : Word) : HGraph :=
  if K < 8 then N68_3Fin.treeFill R K w else N44_2Fin.highFill K w

/-- The clauses of **71.1** which 71.2 uses. -/
def Open71_1 (R : N68_3Fin.Rooting) : Prop :=
  ∀ K : ℝ, 4 < K → ∀ (w : Word) (U : Window) (f : SphereMap) (a b : Sph),
    w.stoppedProfile K → Bornology.IsBounded (points U) → StripChart f (onSphere U) a b →
      (K < 8 → N68_3Fin.stoppedFilling K w (N68_3Fin.treeFill R K w)) ∧
      (8 ≤ K → N44_2Fin.highProjections K w U f ∧ N44_2Fin.highConclusion K w U f ∧
        (w.filling K → N44_2Fin.highFill K w =ᵐ[w.field K] graphPath K w))

theorem filled_of {R : N68_3Fin.Rooting} (h : Open71_1 R) {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.stoppedProfile K) {U : Window}
    (hb : Bornology.IsBounded (points U)) {f : SphereMap} {a b : Sph} (hf : StripChart f (onSphere U) a b) :
    Filled K w (fill R K w) U f := by
  obtain ⟨h1, h2⟩ := h K hK w U f a b hw hb hf
  unfold fill
  by_cases hK8 : K < 8
  · rw [ite_eq_left hK8]
    obtain ⟨⟨a1, a2⟩, -⟩ := h1 hK8
    refine ⟨?_, (a2 U a b f hb hf).2.1, a1.2.2.2.1, fun e => absurd e hK8.ne⟩
    filter_upwards [a1.2.2.1] with g hg using ⟨hg.1, hg.2.2.2.1⟩
  · rw [ite_eq_right hK8]
    obtain ⟨a1, a2, a3⟩ := h2 (not_lt.1 hK8)
    refine ⟨?_, a1.1.2.1, a1.2.2.1, fun e1 e2 => a3 ?_⟩
    · filter_upwards [a2.1.2.2.1] with g hg using ⟨hg.1, hg.2.2⟩
    · subst e1 e2
      exact ⟨N36_2Fin.bare_legal, fun s r _ => by rw [N36_2Fin.bare_cum]; unfold crit; norm_num⟩

/-- **Node 71.2**, with the clock seen from the target, from 71.1, 35.3 and `TipStep`. -/
theorem n71_2_of' (hTip : TipStep.{0}) (R : N68_3Fin.Rooting) (h71 : Open71_1 R) (h35 : Open35_3) (K : ℝ) (w : Word) (U : Window)
    (f : SphereMap) (a b : Sph) (hK : 4 < K) (hw : w.stoppedProfile K) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) : Clock K w (fill R K w) U f :=
  clock_of hTip h35 hK hw hb hf (filled_of h71 hK hw hb hf)

/-- **Node 71.2 from 71.1 and 35.3.** No theorem of the literature is used. -/
theorem n71_2_of (R : N68_3Fin.Rooting) (h71 : Open71_1 R) (h35 : Open35_3) (K : ℝ) (w : Word) (U : Window)
    (f : SphereMap) (a b : Sph) (hK : 4 < K) (hw : w.stoppedProfile K) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) : Clock K w (fill R K w) U f :=
  n71_2_of' tipStep R h71 h35 K w U f a b hK hw hb hf

end IGBlueprint.Lib.N71_2Fin
