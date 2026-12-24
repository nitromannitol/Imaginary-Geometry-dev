import IGBlueprint.Lib.N11_4TrimChoiceFields
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N35_3Ends
import IGBlueprint.Lib.N11_3FinStp

/-! # Node 11.4: the countable family of `ExistsStep`, and the conditions of `Good` which are open

A member of the family is a simple curve inside a polygon with rational vertices, which starts on the real line
and goes on to the box side along a chart segment at a rational height.  `RoughPath` says what paths in open
sets have to do; `good_of_rough` replaces them by a member of the family.  A closing ray is crossed at most
once, on one short segment. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval ComplexConjugate

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

namespace Choice

/-! ### Polygons and arcs -/

def rc (p : ℚ × ℚ) : ℂ := ⟨p.1, p.2⟩

theorem denseRange_rc : DenseRange rc := by
  have h : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h Complex.equivRealProdCLM.symm.continuous

/-- The sides of the polygon `a, l, b`. -/
def sides : ℂ → List ℂ → ℂ → Set ℂ
  | a, [], b => segment ℝ a b
  | a, m :: l, b => segment ℝ a m ∪ sides m l b

theorem sides_append (a m b : ℂ) (l₁ l₂ : List ℂ) :
    sides a (l₁ ++ m :: l₂) b = sides a l₁ m ∪ sides m l₂ b := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons n l ih =>
    show segment ℝ a n ∪ sides n (l ++ m :: l₂) b = segment ℝ a n ∪ sides n l m ∪ sides m l₂ b
    rw [ih, union_assoc]

theorem sides_reverse (a b : ℂ) (l : List ℂ) : sides b l.reverse a = sides a l b := by
  induction l generalizing a with
  | nil => exact segment_symm ℝ b a
  | cons m l ih =>
    rw [List.reverse_cons, sides_append, ih]
    show sides m l b ∪ segment ℝ m a = segment ℝ a m ∪ sides m l b
    rw [segment_symm, union_comm]

theorem isCompact_seg (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem eventually_segment {U : Set ℂ} (hU : IsOpen U) {a b : ℂ} (h : segment ℝ a b ⊆ U) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (a, b), segment ℝ p.1 p.2 ⊆ U := by
  have cpt : IsCompact (segment ℝ a b) := isCompact_seg a b
  obtain ⟨δ, hδ, sub⟩ := cpt.exists_thickening_subset_open hU h
  filter_upwards [Metric.ball_mem_nhds (a, b) hδ] with p hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  rintro w ⟨s, t, hs, ht, st, rfl⟩
  refine sub (Metric.mem_thickening_iff.2 ⟨s • a + t • b, ⟨s, t, hs, ht, st, rfl⟩, ?_⟩)
  have m1 : p.1 - a ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    exact hp.1
  have m2 : p.2 - b ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    exact hp.2
  have m := convex_ball (0 : ℂ) δ m1 m2 hs ht st
  rw [mem_ball_zero_iff] at m
  rw [dist_eq_norm]
  have e : s • p.1 + t • p.2 - (s • a + t • b) = s • (p.1 - a) + t • (p.2 - b) := by
    rw [smul_sub, smul_sub]
    abel
  rw [e]
  exact m

theorem sides_eventually_right {U : Set ℂ} (hU : IsOpen U) {a b : ℂ} {l : List ℂ} (c : sides a l b ⊆ U) :
    ∀ᶠ b' in 𝓝 b, sides a l b' ⊆ U := by
  induction l generalizing a with
  | nil =>
    have t : Tendsto (fun b' : ℂ => (a, b')) (𝓝 b) (𝓝 (a, b)) := (Continuous.prodMk_right a).tendsto b
    exact t.eventually (eventually_segment hU c)
  | cons m l ih =>
    exact (ih (subset_union_right.trans c)).mono fun _ h => union_subset (subset_union_left.trans c) h

theorem sides_eventually_left {U : Set ℂ} (hU : IsOpen U) {a b : ℂ} {l : List ℂ} (c : sides a l b ⊆ U) :
    ∀ᶠ a' in 𝓝 a, sides a' l b ⊆ U := by
  rw [← sides_reverse] at c
  exact (sides_eventually_right hU c).mono fun a' h => by rwa [sides_reverse] at h

theorem sides_of_joined {U : Set ℂ} (hU : IsOpen U) {a b : ℂ} (h : JoinedIn U a b) :
    ∃ l : List (ℚ × ℚ), sides a (l.map rc) b ⊆ U := by
  obtain ⟨γ, hγ⟩ := h
  have sub : range γ ⊆ U := by
    rintro _ ⟨u, rfl⟩
    exact hγ u
  refine (isPreconnected_range γ.continuous).induction₂'
    (fun x y => ∃ l : List (ℚ × ℚ), sides x (l.map rc) y ⊆ U) ?_ ?_ ⟨0, γ.source⟩ ⟨1, γ.target⟩
  · intro x hx
    obtain ⟨ε, hε, k⟩ := Metric.isOpen_iff.1 hU x (sub hx)
    refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Metric.ball_mem_nhds x hε) fun y hy => ?_)
    have s : segment ℝ x y ⊆ U := ((convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hy).trans k
    refine ⟨⟨[], s⟩, ⟨[], ?_⟩⟩
    show segment ℝ y x ⊆ U
    rw [segment_symm]
    exact s
  · rintro x y z - - - ⟨l₁, h₁⟩ ⟨l₂, h₂⟩
    obtain ⟨O, hO, Ho, Om⟩ := mem_nhds_iff.1 ((sides_eventually_right hU h₁).and (sides_eventually_left hU h₂))
    obtain ⟨p, hp⟩ := denseRange_rc.exists_mem_open Ho ⟨y, Om⟩
    refine ⟨l₁ ++ p :: l₂, ?_⟩
    rw [List.map_append, List.map_cons, sides_append]
    exact union_subset (hO hp).1 (hO hp).2

/-- `a` and `b` are equal or the ends of a simple arc in `S`. -/
def Arcs (S : Set Sph) (a b : Sph) : Prop :=
  a = b ∨ ∃ f : ℝ → Sph, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧ f 0 = a ∧ f 1 = b ∧ MapsTo f (Icc 0 1) S

theorem Arcs.mono {S T : Set Sph} {a b : Sph} (h : Arcs S a b) (st : S ⊆ T) : Arcs T a b :=
  h.imp_right fun ⟨f, c, i, z, o, m⟩ => ⟨f, c, i, z, o, m.mono_right st⟩

theorem Arcs.trans {S : Set Sph} {a c d : Sph} (h₁ : Arcs S a c) (h₂ : Arcs S c d) : Arcs S a d := by
  by_cases had : a = d
  · exact Or.inl had
  rcases h₁ with rfl | ⟨sg, sgc, sgi, sg0, sg1, sgS⟩
  · exact h₂
  rcases h₂ with rfl | ⟨τ, τc, τi, τ0, τ1, τS⟩
  · exact Or.inr ⟨sg, sgc, sgi, sg0, sg1, sgS⟩
  set T := Icc (0 : ℝ) 1 ∩ τ ⁻¹' (sg '' Icc 0 1) with hT
  have Tc : IsCompact T := isCompact_Icc.of_isClosed_subset
    (τc.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_Icc.image_of_continuousOn sgc).isClosed)
    inter_subset_left
  have T0 : (0 : ℝ) ∈ T := ⟨left_mem_Icc.2 zero_le_one, 1, right_mem_Icc.2 zero_le_one, sg1.trans τ0.symm⟩
  obtain ⟨t, ⟨tI, s, sI, e⟩, top⟩ := Tc.exists_isGreatest ⟨0, T0⟩
  have mulI : ∀ u ∈ Icc (0 : ℝ) 1, u * s ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨mul_nonneg hu.1 sI.1, mul_le_one₀ hu.2 sI.1 sI.2⟩
  have affI : ∀ u ∈ Icc (0 : ℝ) 1, t + u * (1 - t) ∈ Icc (0 : ℝ) 1 := fun u hu => by
    have a1 := mul_nonneg hu.1 (sub_nonneg.2 tI.2)
    have a2 := mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.2 tI.2)
    exact ⟨by linarith [tI.1], by linarith⟩
  refine Or.inr ?_
  by_cases t1 : t = 1
  · have s0 : 0 < s := by
      refine lt_of_le_of_ne sI.1 fun h => had ?_
      rw [← sg0, h, e, t1, τ1]
    refine ⟨fun u => sg (u * s), sgc.comp (continuous_id.mul continuous_const).continuousOn mulI,
      fun u hu v hv k => ?_, by simpa using sg0, ?_, fun u hu => sgS (mulI u hu)⟩
    · exact mul_right_cancel₀ s0.ne' (sgi (mulI u hu) (mulI v hv) k)
    · simp only [one_mul]
      rw [e, t1, τ1]
  have tl : t < 1 := lt_of_le_of_ne tI.2 t1
  have tail : ContinuousOn (fun u => τ (t + u * (1 - t))) (Icc 0 1) :=
    τc.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn affI
  have tinj : InjOn (fun u => τ (t + u * (1 - t))) (Icc 0 1) := fun u hu v hv k => by
    have := τi (affI u hu) (affI v hv) k
    exact mul_right_cancel₀ (sub_pos.2 tl).ne' (add_left_cancel this)
  by_cases s0 : s = 0
  · refine ⟨_, tail, tinj, ?_, ?_, fun u hu => τS (affI u hu)⟩
    · simp only [zero_mul, add_zero]
      rw [← e, s0, sg0]
    · simp only [one_mul, add_sub_cancel]
      exact τ1
  have sp : 0 < s := lt_of_le_of_ne sI.1 (Ne.symm s0)
  set f : ℝ → Sph := fun u => if u ≤ 1 / 2 then sg (2 * u * s) else τ (t + (2 * u - 1) * (1 - t)) with hf
  have lo : ∀ u ∈ Icc (0 : ℝ) 1, u ≤ 1 / 2 → 2 * u ∈ Icc (0 : ℝ) 1 := fun u hu h =>
    ⟨by linarith [hu.1], by linarith⟩
  have hi : ∀ u ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ u → 2 * u - 1 ∈ Icc (0 : ℝ) 1 := fun u hu h =>
    ⟨by linarith, by linarith [hu.2]⟩
  have flo : ∀ u, u ≤ 1 / 2 → f u = sg (2 * u * s) := fun u h => if_pos h
  have fhi : ∀ u, ¬ u ≤ 1 / 2 → f u = τ (t + (2 * u - 1) * (1 - t)) := fun u h => if_neg h
  have mixed : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ 1 / 2 → ¬ v ≤ 1 / 2 → f u ≠ f v := by
    intro u hu v hv h h' k
    rw [flo u h, fhi v h'] at k
    have vI := hi v hv (le_of_not_ge h')
    have m : t + (2 * v - 1) * (1 - t) ∈ T :=
      ⟨affI _ vI, 2 * u * s, mulI _ (lo u hu h), k⟩
    have p : 0 < (2 * v - 1) * (1 - t) := mul_pos (by linarith [not_le.1 h']) (sub_pos.2 tl)
    have := top m
    linarith
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.if (fun u hu => ?_) ?_ ?_
    · have h : u = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const hu.2
      have a1 : (2 : ℝ) * u = 1 := by rw [h]; norm_num
      rw [a1, one_mul, sub_self, zero_mul, add_zero, e]
    · refine sgc.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn fun u hu => ?_
      have h : u ≤ 1 / 2 := closure_minimal (fun _ h => h) isClosed_Iic hu.2
      exact mulI _ (lo u hu.1 h)
    · refine τc.comp (continuous_const.add (((continuous_const.mul continuous_id).sub continuous_const).mul
        continuous_const)).continuousOn fun u hu => ?_
      have h : 1 / 2 ≤ u := by
        have := closure_mono (show {a : ℝ | ¬a ≤ 1 / 2} ⊆ Ici (1 / 2) from fun _ h => le_of_not_ge h) hu.2
        rwa [closure_Ici] at this
      exact affI _ (hi u hu.1 h)
  · intro u hu v hv k
    by_cases h : u ≤ 1 / 2 <;> by_cases h' : v ≤ 1 / 2
    · rw [flo u h, flo v h'] at k
      have := mul_right_cancel₀ sp.ne' (sgi (mulI _ (lo u hu h)) (mulI _ (lo v hv h')) k)
      linarith
    · exact absurd k (mixed u hu v hv h h')
    · exact absurd k.symm (mixed v hv u hu h' h)
    · rw [fhi u h, fhi v h'] at k
      have := tinj (hi u hu (le_of_not_ge h)) (hi v hv (le_of_not_ge h')) k
      linarith
  · rw [flo 0 (by norm_num), mul_zero, zero_mul, sg0]
  · rw [fhi 1 (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, one_mul, add_sub_cancel, τ1]
  · intro u hu
    by_cases h : u ≤ 1 / 2
    · rw [flo u h]
      exact sgS (mulI _ (lo u hu h))
    · rw [fhi u h]
      exact τS (affI _ (hi u hu (le_of_not_ge h)))

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem arcs_segment (a b : ℂ) : Arcs (pt '' segment ℝ a b) (pt a) (pt b) := by
  by_cases h : a = b
  · exact Or.inl (by rw [h])
  have c : Continuous fun u : ℝ => pt (AffineMap.lineMap a b u) :=
    continuous_pt.comp AffineMap.lineMap_continuous
  refine Or.inr ⟨_, c.continuousOn, fun u _ v _ k => ?_, by simp, by simp, fun u hu => ?_⟩
  · exact AffineMap.lineMap_injective ℝ h (OnePoint.coe_injective k)
  · rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩

theorem arcs_sides (a b : ℂ) (l : List ℂ) : Arcs (pt '' sides a l b) (pt a) (pt b) := by
  induction l generalizing a with
  | nil => exact arcs_segment a b
  | cons m l ih =>
    exact ((arcs_segment a m).mono (image_mono subset_union_left)).trans
      ((ih m).mono (image_mono subset_union_right))

/-! ### The family -/

/-- The chart segment of the box at the height `q`, between `r` and the side. -/
def tailArc (B : EndBox) (q r : ℝ) : Set Sph := (fun m : ℝ => B.F ⟨m, q⟩) '' uIcc r 0

/-- The polygon from the real point `x` through `l` to the chart segment, and that segment. -/
def famSet (B : EndBox) (k : ℚ × List (ℚ × ℚ) × ℚ × ℚ) : Set Sph :=
  pt '' sides (rc (k.1, 0)) (k.2.1.map rc) (value (B.F ⟨k.2.2.2, k.2.2.1⟩)) ∪ tailArc B k.2.2.1 k.2.2.2

/-- A simple curve in `famSet` from the real point to the side, where there is one. -/
def famCurve (B : EndBox) (k : ℚ × List (ℚ × ℚ) × ℚ × ℚ) : Curve :=
  Classical.epsilon fun R : Curve => R.start = pt (rc (k.1, 0)) ∧ R.finish = B.F ⟨0, k.2.2.1⟩ ∧ R.Simple ∧
    R.trace ⊆ famSet B k

theorem famCurve_spec {B : EndBox} {k : ℚ × List (ℚ × ℚ) × ℚ × ℚ}
    (h : Arcs (famSet B k) (pt (rc (k.1, 0))) (B.F ⟨0, k.2.2.1⟩)) (ne : pt (rc (k.1, 0)) ≠ B.F ⟨0, k.2.2.1⟩) :
    (famCurve B k).start = pt (rc (k.1, 0)) ∧ (famCurve B k).finish = B.F ⟨0, k.2.2.1⟩ ∧ (famCurve B k).Simple ∧
      (famCurve B k).trace ⊆ famSet B k := by
  obtain ⟨f, c, i, z, o, m⟩ := h.resolve_left ne
  refine Classical.epsilon_spec (p := fun R : Curve => R.start = pt (rc (k.1, 0)) ∧
    R.finish = B.F ⟨0, k.2.2.1⟩ ∧ R.Simple ∧ R.trace ⊆ famSet B k)
    ⟨Curve.ofFun f, (N4_3Rep.start_ofFun c).trans z, (N35_3.finish_ofFun' c).trans o,
      N11_3Fin.simple_ofFun c i, ?_⟩
  rw [N30_2Trace.trace_ofFun c]
  exact image_subset_iff.2 m

/-! ### What the path has to do -/
/-- The dilation from the box picture of the first end to the path. -/
def lift (J₀ : Junction) (κ : Shape) (z : MidRec) : Sph → Sph :=
  dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off)))

/-- The closed gates and the trimmed flanks. -/
def avoid (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph) (z : MidRec) : Set Sph :=
  (⋃ i, closure (W z i '' withRails)) ∪ ⋃ t, (z.2.1 t).trace

/-- Where a polygon may run, apart from the closings. -/
def roomSet (J₀ : Junction) (κ : Shape) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph) (z : MidRec) : Set ℂ :=
  {w | pt w ∈ J₀.e.near (-(5 * J₀.L)) ∧ lift J₀ κ z (pt w) ∉ avoid W z ∧ pt w ∉ z.2.2.trace ∧
    lift J₀ κ z (pt w) ∈ half ∪ J₀.e.near (z.1.1 + 8 * J₀.L)}

/-- Where it may run freely: off the closings too. -/
def openSet (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph)
    (z : MidRec) : Set ℂ :=
  roomSet J₀ κ W z ∩ {w | lift J₀ κ z (pt w) ∉ closings J₀ J₁ κ x₀ z}

/-- The piece of the box side from the height `y` to the start of the crossing. -/
def sidePiece (J₀ : Junction) (κ : Shape) (z : MidRec) (y : ℝ) : Set Sph :=
  vSeg (J₀.box κ).F.box y (vHeight (J₀.box κ).F.box z.2.2.start)

structure SideOK (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (z : MidRec) (y : ℝ) : Prop where
  flanks : Disjoint (lift J₀ κ z '' sidePiece J₀ κ z y ∩ half) (⋃ t, (z.2.1 t).trace)
  closings : Disjoint (lift J₀ κ z '' sidePiece J₀ κ z y ∩ half) (closings J₀ J₁ κ x₀ z)
  cross : sidePiece J₀ κ z y ∩ z.2.2.trace ⊆ {z.2.2.start}
  edge : lift J₀ κ z '' sidePiece J₀ κ z y ∩ halfᶜ ⊆ closure (J₀.e.near (z.1.1 + 8 * J₀.L))

/-- Where the path may run: freely, and off the piece of the box side. -/
def pathSet (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph) (z : MidRec)
    (y : ℝ) : Set ℂ :=
  openSet J₀ J₁ κ x₀ W z ∩ {w | pt w ∉ sidePiece J₀ κ z y}

/-- The closing rays of the flank that runs along the negative side. -/
def negRays (J₀ : Junction) (κ : Shape) (x₀ : MidChord) (z : MidRec) : Set Sph :=
  ⋃ t ∈ {t : Side | J₀.e.turn '' t.physicalRay = realPt '' Iio 0}, ⋃ P ∈ J₀.flank κ t,
    dilation (Real.exp (J₀.e.sign * (z.1.1 - x₀.D₀))) '' endRay J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish

theorem negRays_sub (J₀ : Junction) (κ : Shape) (x₀ : MidChord) (z : MidRec) :
    negRays J₀ κ x₀ z ⊆ closingRays J₀ κ x₀ z :=
  iUnion₂_subset fun t _ => subset_iUnion (fun t => ⋃ P ∈ J₀.flank κ t,
    dilation (Real.exp (J₀.e.sign * (z.1.1 - x₀.D₀))) '' endRay J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish) t

/-- A path from a point `x` of the real line, on the negative side of the launch, to the chart segment which
ends on the box side at the height `y`.  The point `x` itself may lie on a closing: only what has positive
imaginary part is asked to be off them.  The path is free of everything, except for at most one segment `s t` in a
convex set `D` where the closings are seen on one line through `0`, with `s` off the line; where there is such a segment, `x` lies on no flank with its closings. -/
def RoughPath (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph)
    (z : MidRec) : Prop :=
  ∃ y ∈ Icc (-1 : ℝ) 1, SideOK J₀ J₁ κ x₀ z y ∧ ∃ r : ℚ, r ≠ 0 ∧ |(r : ℝ)| ≤ 1 ∧
    (∀ m ∈ uIcc (r : ℝ) 0, (J₀.box κ).F.box.F ⟨m, y⟩ ∈ pt '' openSet J₀ J₁ κ x₀ W z) ∧
    ∃ (x : ℝ) (c b : ℂ), pt x ∈ J₀.e.turn '' (realPt '' Iio 0) ∧ pt b = (J₀.box κ).F.box.F ⟨r, y⟩ ∧
      (x : ℂ) ∈ roomSet J₀ κ W z ∧ pt (x : ℂ) ∉ sidePiece J₀ κ z y ∧
      (∃ d > 0, Metric.ball (x : ℂ) d ∩ {w | 0 < w.im} ⊆ pathSet J₀ J₁ κ x₀ W z y) ∧
      segment ℝ (x : ℂ) c ∩ {w | 0 < w.im} ⊆ pathSet J₀ J₁ κ x₀ W z y ∧
      (JoinedIn (pathSet J₀ J₁ κ x₀ W z y ∩ {w | 0 < w.im}) c b ∨
        (∀ t, lift J₀ κ z (pt (x : ℂ)) ∉ flankSet J₀ J₁ κ x₀ z t) ∧
        ∃ (s t u : ℂ) (D : Set ℂ), IsOpen D ∧ Convex ℝ D ∧
          D ⊆ roomSet J₀ κ W z ∩ {w | pt w ∉ sidePiece J₀ κ z y} ∩ {w | 0 < w.im} ∧
          (∀ w ∈ D, lift J₀ κ z (pt w) ∈ closings J₀ J₁ κ x₀ z →
            lift J₀ κ z (pt w) ∈ negRays J₀ κ x₀ z ∧ (w * conj u).im = 0) ∧
          s ∈ D ∧ t ∈ D ∧ (s * conj u).im ≠ 0 ∧
          JoinedIn (pathSet J₀ J₁ κ x₀ W z y ∩ {w | 0 < w.im}) c s ∧
          JoinedIn (pathSet J₀ J₁ κ x₀ W z y ∩ {w | 0 < w.im}) t b)

/-- The negative side of the launch, on the real line. -/
theorem isOpen_startSide (e : End) : IsOpen {x : ℝ | pt x ∈ e.turn '' (realPt '' Iio 0)} := by
  cases e with
  | bottom =>
    have h : {x : ℝ | pt x ∈ End.bottom.turn '' (realPt '' Iio 0)} = Iio 0 := by
      have t : End.turn .bottom = id := if_pos rfl
      ext x
      rw [mem_setOf_eq, t, image_id]
      constructor
      · rintro ⟨v, hv, k⟩
        have : (v : ℂ) = x := OnePoint.coe_injective k
        exact Complex.ofReal_injective this ▸ hv
      · exact fun h => ⟨x, h, rfl⟩
    rw [h]
    exact isOpen_Iio
  | top =>
    have h : {x : ℝ | pt x ∈ End.top.turn '' (realPt '' Iio 0)} = Ioi 0 := by
      have t : End.turn .top = exchange := if_neg (by decide)
      have ex : ∀ v : ℝ, v ≠ 0 → exchange (realPt v) = pt ((-v⁻¹ : ℝ) : ℂ) := by
        intro v hv
        have c : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv
        show dilation (-1) (invert (pt (v : ℂ))) = _
        have i : invert (pt (v : ℂ)) = pt (v : ℂ)⁻¹ := if_neg c
        rw [i]
        show pt (((-1 : ℝ) : ℂ) * (v : ℂ)⁻¹) = _
        congr 1
        push_cast
        ring
      ext x
      rw [mem_setOf_eq, t]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, k⟩
        rw [ex v (ne_of_lt hv)] at k
        have : -v⁻¹ = x := Complex.ofReal_injective (OnePoint.coe_injective k)
        rw [mem_Ioi, ← this, neg_pos]
        exact inv_lt_zero.2 hv
      · intro hx
        have hx' : -x⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 hx)
        refine ⟨_, ⟨-x⁻¹, hx', rfl⟩, ?_⟩
        rw [ex _ (ne_of_lt hx'), inv_neg, inv_inv, neg_neg]
    rw [h]
    exact isOpen_Ioi

theorem isOpen_roomSet (J₀ : Junction) (κ : Shape) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph) (z : MidRec) :
    IsOpen (roomSet J₀ κ W z) := by
  have : Finite Side :=
    Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  have gc : Continuous (lift J₀ κ z) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have ac : IsClosed (avoid W z) :=
    (isClosed_iUnion_of_finite fun _ => isClosed_closure).union
      (isClosed_iUnion_of_finite fun t => (isCompact_trace _).isClosed)
  exact ((isOpen_endNear J₀.e _).preimage continuous_pt).inter
    (((ac.isOpen_compl.preimage (gc.comp continuous_pt))).inter
      (((isCompact_trace z.2.2).isClosed.isOpen_compl.preimage continuous_pt).inter
        ((N17_2Far.isOpen_half.union (isOpen_endNear J₀.e _)).preimage (gc.comp continuous_pt))))

theorem isOpen_openSet {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ) (h₁ : FlankBoxes J₁ κ)
    (x₀ : MidChord) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph) (z : MidRec) :
    IsOpen (openSet J₀ J₁ κ x₀ W z) := by
  have gc : Continuous (lift J₀ κ z) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  exact (isOpen_roomSet J₀ κ W z).inter
    ((isCompact_closings h₀ h₁ x₀ z).isClosed.isOpen_compl.preimage (gc.comp continuous_pt))

/-- The side piece from a height near `y` is in the piece from `y`, except for a short part in `N`. -/
theorem sidePiece_near {B : EndBox} {y q h : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hq : q ∈ Icc (-1 : ℝ) 1)
    {N : Set Sph} (hN : ∀ m ∈ uIcc q y, B.F ⟨0, m⟩ ∈ N) : vSeg B q h ⊆ vSeg B y h ∪ N := by
  rintro _ ⟨u, hu, rfl⟩
  have m : (1 - u) * q + u * h ∈ uIcc q h := by
    rw [← segment_eq_uIcc]
    exact ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, rfl⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := y) m with k | k
  · refine Or.inr ?_
    have i : (1 - u) * q + u * h ∈ Icc (-1 : ℝ) 1 := uIcc_subset_Icc hq hy k
    have e : max (-4) (min 4 ((1 - u) * q + u * h)) = (1 - u) * q + u * h := by
      rw [min_eq_right (by linarith [i.2]), max_eq_right (by linarith [i.1])]
    unfold vPoint
    rw [e]
    exact hN _ k
  · refine Or.inl ?_
    rw [← segment_eq_uIcc] at k
    obtain ⟨s, t, hs, ht, st, e⟩ := k
    refine ⟨t, ⟨ht, by linarith⟩, ?_⟩
    have s1 : s = 1 - t := by linarith
    rw [s1, smul_eq_mul, smul_eq_mul] at e
    unfold vPoint
    rw [e]

theorem isCompact_vSeg {B : EndBox} (hB : B.valid) (a b : ℝ) : IsCompact (vSeg B a b) :=
  isCompact_Icc.image ((continuous_vPoint hB).comp (by fun_prop : Continuous fun u : ℝ => ((a, b), u)))

theorem continuousOn_height {B : EndBox} (hB : B.valid) (m : ℝ) (hm : |m| ≤ 1) :
    ContinuousOn (fun y : ℝ => B.F ⟨m, y⟩) (Icc (-4) 4) := by
  have i : Continuous fun y : ℝ => (⟨m, y⟩ : ℂ) := by
    have e : (fun y : ℝ => (⟨m, y⟩ : ℂ)) = fun y : ℝ => (m : ℂ) + (y : ℂ) * Complex.I := by
      funext y
      exact Complex.ext (by simp) (by simp)
    rw [e]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine hB.1.comp i.continuousOn fun y hy => ?_
  rw [abs_le] at hm
  exact ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, abs_le.2 hy⟩

/-- The chart is continuous at the points of the box where the heights and the widths are small. -/
theorem continuousOn_chart {B : EndBox} (hB : B.valid) :
    ContinuousOn (fun p : ℝ × ℝ => B.F ⟨p.1, p.2⟩) (Icc (-4) 4 ×ˢ Icc (-4) 4) := by
  have i : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous
  refine hB.1.comp i.continuousOn fun p hp => ?_
  exact ⟨⟨hp.1.1, hp.1.2.trans (by norm_num)⟩, abs_le.2 hp.2⟩

/-- **The path can be taken from the family.** -/
theorem good_of_rough {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ) (h₁ : FlankBoxes J₁ κ)
    (bv : (J₀.box κ).F.box.valid) {x₀ : MidChord} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {z : MidRec}
    (h : RoughPath J₀ J₁ κ x₀ W z) :
    ∃ k, Good J₀ J₁ κ x₀ W (famCurve (J₀.box κ).F.box k) z := by
  obtain ⟨y, hy, side, r, r0, r1, tailU, x, c, b, hx, hb, xR, xV, ⟨d, d0, disc⟩, seg, path⟩ := h
  set B := (J₀.box κ).F.box with hB
  set U := openSet J₀ J₁ κ x₀ W z with hU
  set P := pathSet J₀ J₁ κ x₀ W z y with hP
  set up : Set ℂ := {w | 0 < w.im} with hup
  have Uo : IsOpen U := isOpen_openSet h₀ h₁ x₀ W z
  have Po : IsOpen P := Uo.inter ((isCompact_vSeg bv _ _).isClosed.isOpen_compl.preimage continuous_pt)
  have upo : IsOpen up := isOpen_lt continuous_const Complex.continuous_im
  have PU : P ⊆ U := inter_subset_left
  have cup : c ∈ P ∩ up := by
    rcases path with p | ⟨-, _, _, _, _, _, _, _, _, _, _, _, p, -⟩
    exacts [p.source_mem, p.source_mem]
  have split : ∀ w ∈ segment ℝ (x : ℂ) c, w = x ∨ w ∈ up := by
    intro w hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rcases eq_or_lt_of_le hv.1 with v0 | v0
    · exact Or.inl (by rw [← v0, AffineMap.lineMap_apply_zero])
    · refine Or.inr (?_ : 0 < (AffineMap.lineMap (x : ℂ) c v).im)
      have im : (AffineMap.lineMap (x : ℂ) c v).im = v * c.im := by
        rw [AffineMap.lineMap_apply_module]
        simp
      rw [im]
      exact mul_pos v0 cup.2
  have segV : ∀ w ∈ segment ℝ (x : ℂ) c, pt w ∉ sidePiece J₀ κ z y := by
    intro w hw
    rcases split w hw with rfl | k
    exacts [xV, (seg ⟨hw, k⟩).2]
  -- what is crossed, and the compact set of the whole path
  have data : ∃ K : Set ℂ, IsCompact K ∧ segment ℝ (x : ℂ) c ⊆ K ∧ (∀ w ∈ K, pt w ∉ sidePiece J₀ κ z y) ∧
      ∀ O : Set ℂ, IsOpen O → (∀ w ∈ K, w ∈ O) →
        (JoinedIn (P ∩ up ∩ O) c b ∨ (∀ t, lift J₀ κ z (pt (x : ℂ)) ∉ flankSet J₀ J₁ κ x₀ z t) ∧
          ∃ (s t u : ℂ) (D : Set ℂ), IsOpen D ∧ Convex ℝ D ∧
          D ⊆ roomSet J₀ κ W z ∩ up ∩ {w | pt w ∉ sidePiece J₀ κ z y} ∧
          (∀ w ∈ D, lift J₀ κ z (pt w) ∈ closings J₀ J₁ κ x₀ z →
            lift J₀ κ z (pt w) ∈ negRays J₀ κ x₀ z ∧ (w * conj u).im = 0) ∧
          s ∈ D ∧ t ∈ D ∧ (s * conj u).im ≠ 0 ∧ segment ℝ s t ⊆ O ∧
          JoinedIn (P ∩ up ∩ O) c s ∧ JoinedIn (P ∩ up ∩ O) t b) := by
    have sc : IsCompact (segment ℝ (x : ℂ) c) := isCompact_seg _ _
    have inO : ∀ (O : Set ℂ) {a b : ℂ} (p : JoinedIn (P ∩ up) a b), range p.somePath ⊆ O →
        JoinedIn (P ∩ up ∩ O) a b := fun O a b p h =>
      ⟨p.somePath, fun u => ⟨p.somePath_mem u, h (mem_range_self u)⟩⟩
    have rP : ∀ {a b : ℂ} (p : JoinedIn (P ∩ up) a b), ∀ w ∈ range p.somePath, pt w ∉ sidePiece J₀ κ z y := by
      rintro a b p _ ⟨u, rfl⟩
      exact (p.somePath_mem u).1.2
    rcases path with p | ⟨xf, s, t, u, D, Do, Dc, Dr, Dray, sD, tD, su, p, p'⟩
    · refine ⟨segment ℝ (x : ℂ) c ∪ range p.somePath, sc.union (isCompact_range p.somePath.continuous),
        subset_union_left, ?_, fun O _ hO => Or.inl (inO O p fun w hw => hO w (Or.inr hw))⟩
      rintro w (hw | hw)
      exacts [segV w hw, rP p w hw]
    have stD : segment ℝ s t ⊆ D := Dc.segment_subset sD tD
    have stc : IsCompact (segment ℝ s t) := isCompact_seg _ _
    refine ⟨segment ℝ (x : ℂ) c ∪ range p.somePath ∪ range p'.somePath ∪ segment ℝ s t,
      ((sc.union (isCompact_range p.somePath.continuous)).union (isCompact_range p'.somePath.continuous)).union
        stc, subset_union_left.trans (subset_union_left.trans subset_union_left), ?_,
      fun O _ hO => Or.inr ⟨xf, s, t, u, D, Do, Dc, fun w hw => ⟨⟨(Dr hw).1.1, (Dr hw).2⟩, (Dr hw).1.2⟩, Dray, sD,
        tD, su, fun w hw => hO w (Or.inr hw), inO O p fun w hw => hO w (Or.inl (Or.inl (Or.inr hw))),
        inO O p' fun w hw => hO w (Or.inl (Or.inr hw))⟩⟩
    rintro w (((hw | hw) | hw) | hw)
    exacts [segV w hw, rP p w hw, rP p' w hw, (Dr (stD hw)).1.2]
  obtain ⟨K, Kc, segK, KV, joins⟩ := data
  -- the heights near `y`
  have yI : y ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have n4 : Icc (-4 : ℝ) 4 ∈ 𝓝 y := Icc_mem_nhds yI.1 yI.2
  have Fm : ∀ m : ℝ, |m| ≤ 1 → ContinuousAt (fun y' : ℝ => B.F ⟨m, y'⟩) y := fun m hm =>
    (continuousOn_height bv m hm).continuousAt n4
  have F0K : B.F ⟨0, y⟩ ∉ pt '' K := by
    rintro ⟨w, hw, e⟩
    refine KV w hw ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
    have i : max (-4) (min 4 y) = y := by rw [min_eq_right yI.2.le, max_eq_right yI.1.le]
    unfold vPoint
    rw [e]
    congr 1
    simp [i]
  have far : ∀ᶠ y' in 𝓝 y, B.F ⟨0, y'⟩ ∉ pt '' K :=
    (Fm 0 (by norm_num)).eventually
      ((Kc.image continuous_pt).isClosed.isOpen_compl.mem_nhds F0K)
  have rI : ∀ m ∈ uIcc (r : ℝ) 0, |m| ≤ 1 := fun m hm =>
    abs_le.2 (uIcc_subset_Icc (abs_le.1 r1) ⟨by norm_num, zero_le_one⟩ hm)
  have tails : ∀ᶠ y' in 𝓝 y, ∀ m ∈ uIcc (r : ℝ) 0, B.F ⟨m, y'⟩ ∈ pt '' U := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun m hm => ?_
    have mI : m ∈ Ioo (-4 : ℝ) 4 := by
      have := abs_le.1 (rI m hm)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have c2 : ContinuousAt (fun p : ℝ × ℝ => B.F ⟨p.2, p.1⟩) (y, m) := by
      have g : ContinuousAt (fun p : ℝ × ℝ => B.F ⟨p.1, p.2⟩) (m, y) := (continuousOn_chart bv).continuousAt
        (prod_mem_nhds (Icc_mem_nhds mI.1 mI.2) n4)
      exact g.comp_of_eq continuous_swap.continuousAt rfl
    exact c2.eventually ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Uo).mem_nhds (tailU m hm))
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.1 (far.and tails)
  set δ' := min δ 1 / 2 with hδ'
  have δ'0 : 0 < δ' := by have := lt_min hδ one_pos; positivity
  have δ'd : δ' < δ := by have := min_le_left δ 1; have := lt_min hδ one_pos; rw [hδ']; linarith
  have δ'1 : δ' < 1 := by have := min_le_right δ 1; rw [hδ']; linarith
  set Z : Set Sph := (fun y' : ℝ => B.F ⟨0, y'⟩) '' Icc (y - δ') (y + δ') with hZ
  have Z4 : Icc (y - δ') (y + δ') ⊆ Icc (-4) 4 := Icc_subset_Icc (by linarith [hy.1]) (by linarith [hy.2])
  have Zc : IsClosed Z := (isCompact_Icc.image_of_continuousOn
    ((continuousOn_height bv 0 (by norm_num)).mono Z4)).isClosed
  have nearZ : ∀ y' ∈ Icc (y - δ') (y + δ'), dist y' y < δ := fun y' h => by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  set O : Set ℂ := pt ⁻¹' Zᶜ with hO
  have Oo : IsOpen O := Zc.isOpen_compl.preimage continuous_pt
  have KO : ∀ w ∈ K, w ∈ O := by
    rintro w hw ⟨y', hy', e⟩
    exact (near (nearZ y' hy')).1 ⟨w, hw, e.symm⟩
  -- the point `b` and the rational height
  have bP : b ∈ P ∩ up ∩ O := by
    rcases joins O Oo KO with p | ⟨-, s, t, u, D, -, -, -, -, -, -, -, -, -, p⟩
    exacts [p.target_mem, p.target_mem]
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.1 ((Po.inter upo).inter Oo) b bP
  have Fq : ∀ᶠ y' in 𝓝 y, B.F ⟨r, y'⟩ ∈ pt '' Metric.ball b ε :=
    (Fm r r1).eventually ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
      (show B.F ⟨r, y⟩ ∈ pt '' Metric.ball b ε by rw [← hb]; exact mem_image_of_mem pt (Metric.mem_ball_self hε)))
  obtain ⟨η, hη, atb⟩ := Metric.eventually_nhds_iff.1 Fq
  set ρ := min δ' η with hρ
  have ρ0 : 0 < ρ := lt_min δ'0 hη
  obtain ⟨q, q1, q2⟩ : ∃ q : ℚ, max (-1) (y - ρ) < (q : ℝ) ∧ (q : ℝ) < min 1 (y + ρ) :=
    exists_rat_btwn (max_lt (lt_min (by norm_num) (by linarith [hy.1]))
      (lt_min (by linarith [hy.2]) (by linarith)))
  have qI : (q : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    ⟨((le_max_left _ _).trans_lt q1).le, (q2.trans_le (min_le_left _ _)).le⟩
  have qρ : (q : ℝ) ∈ Ioo (y - ρ) (y + ρ) :=
    ⟨(le_max_right _ _).trans_lt q1, q2.trans_le (min_le_right _ _)⟩
  have qδ : (q : ℝ) ∈ Icc (y - δ') (y + δ') := by
    have := min_le_left δ' η
    exact ⟨by linarith [qρ.1], by linarith [qρ.2]⟩
  have piece : uIcc (q : ℝ) y ⊆ Icc (y - δ') (y + δ') :=
    uIcc_subset_Icc qδ ⟨by linarith, by linarith⟩
  set b' := value (B.F ⟨r, q⟩) with hb'
  have qb : b' ∈ Metric.ball b ε ∧ pt b' = B.F ⟨r, q⟩ := by
    have d : dist (q : ℝ) y < η := by
      have := min_le_right δ' η
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [qρ.1], by linarith [qρ.2]⟩
    obtain ⟨w, hw, e⟩ := atb d
    have : b' = w := by rw [hb', ← e]; rfl
    exact this ▸ ⟨hw, e⟩
  have bb : JoinedIn (P ∩ up ∩ O) b b' := JoinedIn.of_segment_subset
    (((convex_ball b ε).segment_subset (Metric.mem_ball_self hε) qb.1).trans ball)
  have V'o : IsOpen (P ∩ up ∩ O) := (Po.inter upo).inter Oo
  have PO : IsOpen (P ∩ O) := Po.inter Oo
  -- the start
  set Nx : Set ℂ := Metric.ball (x : ℂ) d ∩ (roomSet J₀ κ W z ∩ pt ⁻¹' (sidePiece J₀ κ z y)ᶜ ∩ O) with hNx
  have Nxo : IsOpen Nx := Metric.isOpen_ball.inter (((isOpen_roomSet J₀ κ W z).inter
    ((isCompact_vSeg bv _ _).isClosed.isOpen_compl.preimage continuous_pt)).inter Oo)
  have xN : (x : ℂ) ∈ Nx :=
    ⟨Metric.mem_ball_self d0, ⟨xR, xV⟩, KO _ (segK (left_mem_segment ℝ (x : ℂ) c))⟩
  have startO : segment ℝ (x : ℂ) c ⊆ Nx ∪ (P ∩ up ∩ O) := fun w hw => by
    rcases split w hw with rfl | k
    exacts [Or.inl xN, Or.inr ⟨⟨seg ⟨hw, k⟩, k⟩, KO w (segK hw)⟩]
  have cV : c ∈ P ∩ up ∩ O := ⟨cup, KO c (segK (right_mem_segment ℝ (x : ℂ) c))⟩
  obtain ⟨p, p', px, pseg, pV, pc, pF⟩ : ∃ (p : ℚ) (p' : ℚ × ℚ),
      pt (rc (p, 0)) ∈ J₀.e.turn '' (realPt '' Iio 0) ∧ segment ℝ (rc (p, 0)) (rc p') ⊆ Nx ∪ (P ∩ up ∩ O) ∧
      rc p' ∈ P ∩ up ∩ O ∧ JoinedIn (P ∩ up ∩ O) (rc p') c ∧
      ((∀ t, lift J₀ κ z (pt (x : ℂ)) ∉ flankSet J₀ J₁ κ x₀ z t) →
        ∀ t, lift J₀ κ z (pt (rc (p, 0))) ∉ flankSet J₀ J₁ κ x₀ z t) := by
    obtain ⟨ε₁, hε₁, ball₁⟩ := Metric.isOpen_iff.1 V'o c cV
    have ev := eventually_segment (Nxo.union V'o) startO
    rw [nhds_prod_eq] at ev
    obtain ⟨A, hA, C, hC, AC⟩ := Filter.mem_prod_iff.1 ev
    have cx : Continuous fun v : ℝ => (v : ℂ) := Complex.continuous_ofReal
    have A' : (fun v : ℝ => (v : ℂ)) ⁻¹' A ∩ {v : ℝ | pt v ∈ J₀.e.turn '' (realPt '' Iio 0)} ∈ 𝓝 x :=
      Filter.inter_mem (cx.continuousAt.preimage_mem_nhds hA) ((isOpen_startSide J₀.e).mem_nhds hx)
    have F : {v : ℝ | (∀ t, lift J₀ κ z (pt (x : ℂ)) ∉ flankSet J₀ J₁ κ x₀ z t) →
        ∀ t, lift J₀ κ z (pt (v : ℂ)) ∉ flankSet J₀ J₁ κ x₀ z t} ∈ 𝓝 x := by
      by_cases k : ∀ t, lift J₀ κ z (pt (x : ℂ)) ∉ flankSet J₀ J₁ κ x₀ z t
      · have gc : Continuous (lift J₀ κ z) := N17_2Rev.continuous_dilation (Real.exp_pos _)
        have : ∀ t, ∀ᶠ v : ℝ in 𝓝 x, lift J₀ κ z (pt (v : ℂ)) ∉ flankSet J₀ J₁ κ x₀ z t := fun t =>
          (((((clump_trace (z.2.1 t)).compact.union
              (isCompact_closing h₀ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t))).union
              (isCompact_closing h₁ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t))).isClosed.isOpen_compl.preimage
            ((gc.comp continuous_pt).comp cx)).mem_nhds (k t))
        filter_upwards [eventually_all.2 this] with v hv _ using hv
      · exact Eventually.of_forall fun v k' => absurd k' k
    obtain ⟨A'', sub, Ao, xA⟩ := mem_nhds_iff.1 (inter_mem A' F)
    obtain ⟨p, pA⟩ := Rat.denseRange_cast.exists_mem_open Ao ⟨x, xA⟩
    obtain ⟨p', hp'⟩ := denseRange_rc.exists_mem_open (isOpen_interior.inter (Metric.isOpen_ball (x := c)
      (ε := ε₁))) ⟨c, mem_interior_iff_mem_nhds.2 hC, Metric.mem_ball_self hε₁⟩
    have rp : rc (p, 0) = ((p : ℝ) : ℂ) := Complex.ext (by simp [rc]) (by simp [rc])
    refine ⟨p, p', rp ▸ (sub pA).1.2, ?_, ball₁ hp'.2, ?_, rp ▸ (sub pA).2⟩
    · rw [rp]
      exact AC (mk_mem_prod (sub pA).1.1 (interior_subset hp'.1))
    · exact JoinedIn.of_segment_subset
        (((convex_ball c ε₁).segment_subset hp'.2 (Metric.mem_ball_self hε₁)).trans ball₁)
  -- the polygon after its first side
  have poly : ∃ (l : List (ℚ × ℚ)) (sg : Set ℂ), sides (rc p') (l.map rc) b' ⊆ (P ∩ up ∩ O) ∪ sg ∧
      sg ⊆ roomSet J₀ κ W z ∩ up ∩ O ∩ {w | pt w ∉ sidePiece J₀ κ z y} ∧
      (∀ w ∈ sg, lift J₀ κ z (pt w) ∈ closings J₀ J₁ κ x₀ z → lift J₀ κ z (pt w) ∈ negRays J₀ κ x₀ z) ∧
      (∀ w ∈ sg, ∀ w' ∈ sg, lift J₀ κ z (pt w) ∈ closings J₀ J₁ κ x₀ z →
        lift J₀ κ z (pt w') ∈ closings J₀ J₁ κ x₀ z → w = w') ∧
      (sg.Nonempty → ∀ t, lift J₀ κ z (pt (x : ℂ)) ∉ flankSet J₀ J₁ κ x₀ z t) := by
    rcases joins O Oo KO with cb | ⟨xf, s, t, u, D, Do, Dc, Dr, Dray, sD, tD, su, stO, cs, tb⟩
    · obtain ⟨l, k⟩ := sides_of_joined V'o ((pc.trans cb).trans bb)
      exact ⟨l, ∅, k.trans subset_union_left, empty_subset _, fun w hw => hw.elim, fun w hw => hw.elim,
        fun ne => absurd ne not_nonempty_empty⟩
    have off : IsOpen {w : ℂ | (w * conj u).im ≠ 0} :=
      isOpen_ne_fun (Complex.continuous_im.comp (continuous_id.mul continuous_const)) continuous_const
    have DO : IsOpen (D ∩ O) := Do.inter Oo
    have ev := eventually_segment DO (subset_inter (Dc.segment_subset sD tD) stO)
    rw [nhds_prod_eq] at ev
    obtain ⟨A, hA, C, hC, AC⟩ := Filter.mem_prod_iff.1 ev
    obtain ⟨εs, hεs, balls⟩ := Metric.isOpen_iff.1 (V'o.inter Do) s ⟨cs.target_mem, sD⟩
    obtain ⟨εt, hεt, ballt⟩ := Metric.isOpen_iff.1 (V'o.inter Do) t ⟨tb.source_mem, tD⟩
    obtain ⟨ps, sm⟩ := denseRange_rc.exists_mem_open
      ((isOpen_interior.inter (Metric.isOpen_ball (x := s) (ε := εs))).inter off)
      (show ((interior A ∩ Metric.ball s εs) ∩ {w : ℂ | (w * conj u).im ≠ 0}).Nonempty from
        ⟨s, ⟨mem_interior_iff_mem_nhds.2 hA, Metric.mem_ball_self hεs⟩, su⟩)
    obtain ⟨pt', tm⟩ := denseRange_rc.exists_mem_open
      (isOpen_interior.inter (Metric.isOpen_ball (x := t) (ε := εt)))
      ⟨t, mem_interior_iff_mem_nhds.2 hC, Metric.mem_ball_self hεt⟩
    have ss : JoinedIn (P ∩ up ∩ O) s (rc ps) := JoinedIn.of_segment_subset
      (((convex_ball s εs).segment_subset (Metric.mem_ball_self hεs) sm.1.2).trans
        (balls.trans inter_subset_left))
    have tt : JoinedIn (P ∩ up ∩ O) (rc pt') t := JoinedIn.of_segment_subset
      (((convex_ball t εt).segment_subset tm.2 (Metric.mem_ball_self hεt)).trans
        (ballt.trans inter_subset_left))
    obtain ⟨l₁, k₁⟩ := sides_of_joined V'o ((pc.trans cs).trans ss)
    obtain ⟨l₂, k₂⟩ := sides_of_joined V'o ((tt.trans tb).trans bb)
    have sgD : segment ℝ (rc ps) (rc pt') ⊆ D ∩ O := AC (mk_mem_prod (interior_subset sm.1.1)
      (interior_subset tm.1))
    refine ⟨l₁ ++ ps :: pt' :: l₂, segment ℝ (rc ps) (rc pt'), ?_,
      fun w hw => ⟨⟨(Dr (sgD hw).1).1, (sgD hw).2⟩, (Dr (sgD hw).1).2⟩, fun w hw k => (Dray w (sgD hw).1 k).1, ?_,
      fun _ => xf⟩
    · rw [List.map_append, List.map_cons, List.map_cons, sides_append]
      exact union_subset (k₁.trans subset_union_left)
        (union_subset subset_union_right (k₂.trans subset_union_left))
    intro w hw w' hw' k k'
    have z0 := (Dray w (sgD hw).1 k).2
    have z1 := (Dray w' (sgD hw').1 k').2
    rw [segment_eq_image_lineMap] at hw hw'
    obtain ⟨l, -, rfl⟩ := hw
    obtain ⟨l', -, rfl⟩ := hw'
    have aff : ∀ v : ℝ, (AffineMap.lineMap (rc ps) (rc pt') v * conj u).im =
        (1 - v) * (rc ps * conj u).im + v * (rc pt' * conj u).im := by
      intro v
      rw [AffineMap.lineMap_apply_module, add_mul, smul_mul_assoc, smul_mul_assoc, Complex.add_im,
        Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    rw [aff] at z0 z1
    have f0 : (rc ps * conj u).im ≠ 0 := sm.2
    have ll : l = l' := by
      have d : (rc pt' * conj u).im - (rc ps * conj u).im ≠ 0 := by
        intro d
        apply f0
        have e : (rc pt' * conj u).im = (rc ps * conj u).im := by linarith
        rw [e] at z0
        linear_combination z0
      have : (l - l') * ((rc pt' * conj u).im - (rc ps * conj u).im) = 0 := by
        linear_combination z0 - z1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right d)
    rw [ll]
  obtain ⟨l, sg, chain, sgr, sgray, sgone, sgc⟩ := poly
  set k : ℚ × List (ℚ × ℚ) × ℚ × ℚ := (p, p' :: l, q, r) with hk
  refine ⟨k, ?_⟩
  -- the curve
  have frame : ∀ m : ℝ, |m| ≤ 1 → (⟨m, q⟩ : ℂ) ∈ EndBox.frame := fun m hm => by
    rw [abs_le] at hm
    exact ⟨⟨by show (-4 : ℝ) ≤ m; linarith [hm.1], by show m ≤ 5; linarith [hm.2]⟩,
      abs_le.2 ⟨by linarith [qI.1], by linarith [qI.2]⟩⟩
  have inH : ∀ m : ℝ, |m| ≤ 1 → B.F ⟨m, q⟩ ∈ half := fun m hm => bv.2.2 ⟨_, frame m hm, rfl⟩
  have pH : ∀ v : ℚ, pt (rc (v, 0)) ∉ half := by
    rintro v ⟨w, hw, e⟩
    have : w = rc (v, 0) := OnePoint.coe_injective e
    have im : (0 : ℝ) < w.im := hw
    rw [this] at im
    simp [rc] at im
  have lH : ∀ v : ℚ, lift J₀ κ z (pt (rc (v, 0))) ∉ half := by
    rintro v ⟨w, hw, e⟩
    have : w = ((Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off)) : ℝ) : ℂ) * rc (v, 0) :=
      OnePoint.coe_injective e
    have im : (0 : ℝ) < w.im := hw
    rw [this, Complex.im_ofReal_mul, show (rc (v, 0)).im = 0 by simp [rc], mul_zero] at im
    exact lt_irrefl _ im
  have F0 := inH 0 (by norm_num)
  have ne : pt (rc (p, 0)) ≠ B.F ⟨0, q⟩ := fun e => pH p (e ▸ F0)
  have polyS : sides (rc (p, 0)) (k.2.1.map rc) b' =
      segment ℝ (rc (p, 0)) (rc p') ∪ sides (rc p') (l.map rc) b' := rfl
  have arcs : Arcs (famSet B k) (pt (rc (p, 0))) (B.F ⟨0, q⟩) := by
    have a1 : Arcs (famSet B k) (pt (rc (p, 0))) (pt b') :=
      (arcs_sides _ _ _).mono subset_union_left
    refine a1.trans ?_
    rw [qb.2]
    have cont : ContinuousOn (fun v : ℝ => B.F ⟨(1 - v) * r, q⟩) (Icc 0 1) := by
      have i : Continuous fun v : ℝ => (((1 - v) * (r : ℝ), (q : ℝ)) : ℝ × ℝ) := by fun_prop
      refine (continuousOn_chart bv).comp i.continuousOn fun v hv => ?_
      have : (1 - v) * (r : ℝ) ∈ uIcc (r : ℝ) 0 := by
        rw [← segment_eq_uIcc]
        exact ⟨1 - v, v, by linarith [hv.2], hv.1, by ring, by rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero]⟩
      have m := abs_le.1 (rI _ this)
      exact ⟨⟨by linarith [m.1], by linarith [m.2]⟩, ⟨by linarith [qI.1], by linarith [qI.2]⟩⟩
    have mem : ∀ v ∈ Icc (0 : ℝ) 1, (1 - v) * (r : ℝ) ∈ uIcc (r : ℝ) 0 := fun v hv => by
      rw [← segment_eq_uIcc]
      exact ⟨1 - v, v, by linarith [hv.2], hv.1, by ring, by rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero]⟩
    refine Or.inr ⟨_, cont, fun v hv v' hv' e => ?_, by simp, by simp, fun v hv => Or.inr ⟨_, mem v hv, rfl⟩⟩
    have := bv.2.1 (frame _ (rI _ (mem v hv))) (frame _ (rI _ (mem v' hv'))) e
    have re : (1 - v) * (r : ℝ) = (1 - v') * r := congrArg Complex.re this
    have := mul_right_cancel₀ (Rat.cast_ne_zero.2 r0) re
    linarith
  obtain ⟨start, finish, simple, tr⟩ := famCurve_spec (B := B) (k := k) arcs ne
  set R := famCurve B k with hR
  change R.start = pt (rc (p, 0)) at start
  change R.finish = B.F ⟨0, q⟩ at finish
  have qF : (⟨0, q⟩ : ℂ) ∈ EndBox.frame := frame 0 (by norm_num)
  have vh : vHeight B R.finish = q := by
    rw [finish, vHeight_mid bv qF]
  have Vq : sidePiece J₀ κ z q ⊆ sidePiece J₀ κ z y ∪ Z :=
    sidePiece_near hy qI fun m hm => ⟨m, piece hm, rfl⟩
  have ZU : Z ⊆ pt '' U := by
    rintro _ ⟨y', hy', rfl⟩
    exact (near (nearZ y' hy')).2 0 right_mem_uIcc
  have Vv : sidePiece J₀ κ z q ⊆ B.F '' {w | w ∈ EndBox.frame ∧ w.re = 0} := by
    rintro _ ⟨u, -, rfl⟩
    exact ⟨_, ⟨vPoint_mem_frame _ _ _, rfl⟩, rfl⟩
  -- the points of the curve
  have room : ∀ m ∈ R.trace, ∃ w, pt w = m ∧ w ∈ roomSet J₀ κ W z ∧
      (w ∈ U ∨ w ∈ sg ∨ lift J₀ κ z (pt w) ∉ half) ∧
      (m ∈ sidePiece J₀ κ z q → m = R.finish) ∧ (m ∉ half → m = pt (rc (p, 0))) := by
    intro m hm
    have offV : ∀ w, pt w ∉ sidePiece J₀ κ z y → pt w ∈ Zᶜ → pt w ∉ sidePiece J₀ κ z q :=
      fun w a b h => (Vq h).elim a b
    rcases tr hm with ⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [show k.2.2.2 = r from rfl, show k.2.2.1 = q from rfl, ← hb', polyS] at hw
      have upH : w ∈ up → pt w ∈ half := fun h => ⟨w, h, rfl⟩
      rcases hw with hw | hw
      · have im : w.im = 0 → w = rc (p, 0) := fun w0 => by
          rw [segment_eq_image_lineMap] at hw
          obtain ⟨v, hv, e⟩ := hw
          have im : w.im = v * (rc p').im := by
            rw [← e, AffineMap.lineMap_apply_module]
            simp [rc]
          rcases eq_or_lt_of_le hv.1 with v0 | v0
          · rw [← e, ← v0, AffineMap.lineMap_apply_zero]
          · rw [w0] at im
            exact absurd im (mul_pos v0 pV.1.2).ne
        have inP : w ∈ up → w ∈ P ∩ O := fun wu => by
          rcases pseg hw with m | m
          · exact ⟨disc ⟨m.1, wu⟩, m.2.2⟩
          · exact ⟨m.1.1, m.2⟩
        by_cases wu : w ∈ up
        · have m := inP wu
          exact ⟨w, rfl, m.1.1.1, Or.inl m.1.1, fun h => absurd h (offV w m.1.2 m.2),
            fun h => absurd (upH wu) h⟩
        have m : w ∈ Nx := (pseg hw).resolve_right fun m => wu m.1.2
        have w0 : w = rc (p, 0) := by
          rcases pseg hw with - | k
          · rw [segment_eq_image_lineMap] at hw
            obtain ⟨v, hv, e⟩ := hw
            refine im ?_
            have i : w.im = v * (rc p').im := by
              rw [← e, AffineMap.lineMap_apply_module]
              simp [rc]
            exact le_antisymm (not_lt.1 wu) (i ▸ mul_nonneg hv.1 pV.1.2.le)
          · exact absurd k.1.2 wu
        exact ⟨w, rfl, m.2.1.1, Or.inr (Or.inr (w0 ▸ lH p)), fun h => absurd h (offV w m.2.1.2 m.2.2),
          fun _ => by rw [w0]⟩
      · rcases chain hw with m | m
        · exact ⟨w, rfl, m.1.1.1.1, Or.inl m.1.1.1, fun h => absurd h (offV w m.1.1.2 m.2),
            fun h => absurd (upH m.1.2) h⟩
        · have m' := sgr m
          exact ⟨w, rfl, m'.1.1.1, Or.inr (Or.inl m), fun h => absurd h (offV w m'.2 m'.1.2),
            fun h => absurd (upH m'.1.1.2) h⟩
    · change s ∈ uIcc (r : ℝ) 0 at hs
      change B.F ⟨s, q⟩ ∈ R.trace at hm
      have qd : dist (q : ℝ) y < δ := nearZ q qδ
      obtain ⟨w, hw, e⟩ := (near qd).2 s hs
      refine ⟨w, e, hw.1, Or.inl hw, fun h => ?_, fun h => absurd (inH s (rI s hs)) h⟩
      obtain ⟨v, ⟨vf, v0⟩, ve⟩ := Vv h
      have : v = ⟨s, q⟩ := bv.2.1 vf (frame s (rI s hs)) ve
      have s0 : s = 0 := by rw [this] at v0; exact v0
      rw [finish]
      show B.F ⟨s, q⟩ = _
      rw [s0]
  have ce : compl J₀ κ R z = lift J₀ κ z '' R.trace ∪ lift J₀ κ z '' sidePiece J₀ κ z q := by
    unfold compl sidePiece lift
    rw [← hB, vh, image_union]
  have cases : ∀ m ∈ compl J₀ κ R z, (∃ w, lift J₀ κ z (pt w) = m ∧ w ∈ roomSet J₀ κ W z ∧
      (w ∈ U ∨ w ∈ sg ∨ lift J₀ κ z (pt w) ∉ half)) ∨
      m ∈ lift J₀ κ z '' sidePiece J₀ κ z y := by
    intro m hm
    rw [ce] at hm
    rcases hm with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · obtain ⟨w, rfl, hw, hw', -⟩ := room n hn
      exact Or.inl ⟨w, rfl, hw, hw'⟩
    · rcases Vq hn with k | k
      · exact Or.inr ⟨n, k, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := ZU k
        exact Or.inl ⟨w, rfl, hw.1, Or.inl hw⟩
  have met : ∀ m ∈ compl J₀ κ R z ∩ closings J₀ J₁ κ x₀ z ∩ half,
      ∃ w ∈ sg, lift J₀ κ z (pt w) = m := by
    rintro m ⟨⟨mc, mk⟩, mh⟩
    rcases cases m mc with ⟨w, rfl, -, k | k | k⟩ | k
    · exact absurd mk k.2
    · exact ⟨w, k, rfl⟩
    · exact absurd mh k
    · exact absurd mk (disjoint_left.1 side.closings ⟨k, mh⟩)
  refine
    { near := ?_, first := ?_, joinR := ?_, free := ?_, offFlanks := ?_, once := ?_, onRay := ?_,
      cross := ?_, edge := ?_, side := ?_, simple := simple, joint := ?_, bdry := ?_, negRay := ?_,
      start := ?_ }
  · intro m hm
    obtain ⟨w, rfl, hw, -⟩ := room m hm
    exact hw.1
  · rw [start]
    exact pH p
  · rw [finish]
    exact ⟨⟨0, q⟩, ⟨qF, rfl, abs_le.2 qI⟩, rfl⟩
  · intro i
    rw [disjoint_right]
    rintro m ⟨n, hn, rfl⟩ k
    obtain ⟨w, rfl, hw, -⟩ := room n hn
    exact hw.2.1 (Or.inl (mem_iUnion.2 ⟨i, subset_closure k⟩))
  · rw [disjoint_left]
    rintro m ⟨mc, mh⟩ mf
    rcases cases m mc with ⟨w, rfl, hw, -⟩ | k
    · exact hw.2.1 (Or.inr mf)
    · exact disjoint_left.1 side.flanks ⟨k, mh⟩ mf
  · intro m hm m' hm'
    obtain ⟨w, hw, e⟩ := met m hm
    obtain ⟨w', hw', e'⟩ := met m' hm'
    rw [← e, ← e', sgone w hw w' hw' (e ▸ hm.1.2) (e' ▸ hm'.1.2)]
  · intro m hm
    obtain ⟨w, hw, rfl⟩ := met m hm
    exact negRays_sub _ _ _ _ (sgray w hw hm.1.2)
  · rintro m ⟨hm | hm, mc⟩
    · obtain ⟨w, rfl, hw, -⟩ := room m hm
      exact absurd mc hw.2.2.1
    · rw [vh] at hm
      rcases Vq hm with k | k
      · exact side.cross ⟨k, mc⟩
      · obtain ⟨w, hw, rfl⟩ := ZU k
        exact absurd mc hw.1.2.2.1
  · rintro m ⟨mc, mh⟩
    rcases cases m mc with ⟨w, rfl, hw, -⟩ | k
    · exact subset_closure (hw.2.2.2.resolve_left mh)
    · exact side.edge ⟨k, mh⟩
  · rintro m ⟨mt, mh⟩
    obtain ⟨-, -, -, -, -, h⟩ := room m mt
    rw [h mh]
    exact px
  · rintro m ⟨mt, mv⟩
    rw [vh] at mv
    obtain ⟨-, -, -, -, h, -⟩ := room m mt
    exact h mv
  · rintro m ⟨mt, mh⟩
    obtain ⟨-, -, -, -, -, h⟩ := room m mt
    exact (h mh).trans start.symm
  · intro m hm
    obtain ⟨w, hw, rfl⟩ := met m hm
    exact sgray w hw hm.1.2
  · rintro ⟨m, ⟨mr, mk⟩, mh⟩ t
    have mc : m ∈ compl J₀ κ R z := by
      rw [ce]
      exact Or.inl mr
    obtain ⟨w, hw, -⟩ := met m ⟨⟨mc, mk⟩, mh⟩
    have rp : rc (p, 0) = ((p : ℝ) : ℂ) := Complex.ext (by simp [rc]) (by simp [rc])
    rw [start]
    exact pF (sgc ⟨w, hw⟩) t

/-! ### The step, from the path -/

/-- What remains of `ExistsStep`: the path at every chord. -/
def PathStep (κ : Shape) : Prop := Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ W _ x₀ =>
  ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → RoughPath J₀ J₁ κ x₀ W (trim J₀ J₁ κ x)

theorem existsStep_of_path (κ : Shape) (h : PathStep κ) : ExistsStep κ := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℚ × List (ℚ × ℚ) × ℚ × ℚ)
  refine ⟨fun n => famCurve (J₀.box κ).F.box (f n), fun x ok hs => ?_⟩
  obtain ⟨k, hk⟩ := good_of_rough (flankBoxes St.ends.ok₀ κ) (flankBoxes St.ends.ok₁ κ)
    (box_valid St.ends.ok₀ St.allows₀).1
    (h J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs)
  obtain ⟨n, rfl⟩ := hf k
  exact ⟨n, hk⟩

end Choice

end IGBlueprint.Lib.N11_4
