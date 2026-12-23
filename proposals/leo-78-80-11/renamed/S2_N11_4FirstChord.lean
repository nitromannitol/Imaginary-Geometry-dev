import IGBlueprint.Lib.N7_4SideKernel
import IGBlueprint.Lib.N7_4FinY2
import IGBlueprint.Lib.S2_N11_4Frames
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_4AmbientWord
import IGBlueprint.Lib.N7_4WallAlgebra
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_2Slit
import IGBlueprint.Lib.N7_3FinPiece
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4PocketCursor
import IGBlueprint.Lib.N7_4PocketConj

/-!
# 11.4: the departure chord of the first walk

The first walk of a side starts at stage `0`: its chord is the chart of the pocket beside the middle
with the word of the pass. For a middle this chart is a uniformization of the side of the middle
which runs from `0` to `∞`, with the middle as the bank facing it. These are the clauses `good`
(given a ready word), `launch`, `goal`, `region` and `banks` of `DepChord.OK`; the clauses about the
labels (`flanks`, `meets`, `readings`, `clean`) are not treated here.

The word is ready exactly when the wall is positive at the bottom (else the walk first runs along its
ray), and its length and weights are bounded by the wall alone, uniformly in the middle.

`first_chord_ok`: at the bottom end the chord, with the ray and the middle as flanks, satisfies
`DepChord.OK` as soon as it satisfies the four clauses about the labels.

`first_chord_readings` and `first_chord_clean`: two of the four follow from `p.clearEnds (D - 40L)`.
The listed marks of the word are the chart preimages of the wall steps, and those lie beyond the window.
The weights read in the window are `-2` plus the wall at the bottom on the side of the walk, and
`avoid k` on the side of the middle.

`first_chord_ok_of_clear` puts these together: with `p.clearEnds (D - 40L)` the departure chord is
`DepChord.OK` as soon as the middle passes its flank test (`hmid`) and the pocket meets the box
(`hmeets`).
-/

noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.ChartChoice

theorem first_chord {M : Curve} (hM : Middle M) (s : Side) (k : ℝ) (u : Wall) (h : HField) :
    let p := incident M s.sign
    let d := strokeData p.chart (Cursor.beginPass k s (u.inSide p) h)
    d.w = passWord k s (u.inSide p) ∧ d.f = p.chart ∧ d.launch = pt 0 ∧ d.goal = pole ∧
      Extended d.f half d.region ∧ d.region ⊆ half ∧
      IsComp (H \ M.finiteTrace) (points p.dom) ∧ d.region = onSphere p.dom ∧
      bank d.f s.opp = M.openTrace ∧ bank d.f s ⊆ s.physicalRay := by
  intro p d
  have hs : IncSpec M s.sign p := Lib.PocketExist.incident_spec_middle hM s
  obtain ⟨hof, hbase, -⟩ := hs
  have hends := ends_of_ofChord hof hM.2.2
  have hof' := hof
  obtain ⟨-, -, -, hcomp, hstrip, hray, -, hbank, -⟩ := hof
  have hside : p.side = s := by
    obtain ⟨x, hx, e⟩ := hray hbase
    have : x = s.sign := Complex.ofReal_injective (OnePoint.coe_injective e)
    subst this
    revert hx
    cases p.side <;> cases s <;> simp [Side.ray, Side.sign] <;> norm_num
  have hf : d.f = p.chart := rfl
  obtain ⟨⟨hext, h0, h1⟩, -⟩ := hstrip
  have hreg : d.region = onSphere p.dom := by
    change p.chart '' half = _
    exact hext.1.2.2.1.image_eq
  have h01 : M.run 0 = pt 0 ∧ M.run 1 = pole := ⟨hM.1.1, hM.1.2.1⟩
  refine ⟨rfl, hf, ?_, ?_, ?_, ?_, hcomp, hreg, ?_, ?_⟩
  · change p.chart (pt 0) = pt 0
    rw [h0, hends.1, h01.1]
  · change p.chart pole = pole
    rw [h1, hends.2, h01.2]
  · rw [hreg]
    exact hext
  · rw [hreg]
    exact image_mono (Lib.PocketExist.dom_subset_H (c := M) hof')
  · rw [hf, ← hside, hbank]
    unfold Pocket.arc
    rw [hends.1, hends.2, part_zero_one]
  · rw [hf, ← hside]
    exact hray

theorem first_chord_good {M : Curve} (hM : Middle M) (s : Side) {k : ℝ} (hk : ordinary k) {u : Wall}
    (hu : u.valid) (h : HField) (hb : 0 < u.bottom) :
    (strokeData (incident M s.sign).chart
      (Cursor.beginPass k s (u.inSide (incident M s.sign)) h)).good := by
  obtain ⟨hw, -, -, -, he, hsub, -⟩ := first_chord hM s k u h
  refine ⟨?_, he, hsub⟩
  rw [hw]
  exact (N7_4.passWord_ready_iff hk (N7_3.valid_inSide_of_middle hu hM)).2 hb

/-- The bound on the word of the departure chord depends only on the weight `avoid k` and the wall. -/
theorem first_chord_bounded (k : ℝ) (s : Side) (u : Wall) (hu : u.valid) :
    ∃ (N₀ : ℕ) (B₀ : ℝ), ∀ M : Curve, Middle M → ∀ (φ : SphereMap) (h : HField),
      (strokeData φ (Cursor.beginPass k s (u.inSide (incident M s.sign)) h)).bounded N₀ B₀ := by
  refine ⟨u.steps.length + 1, 2 + |u.bottom| + (∑ i, |u.diff i|) + |avoid k|, fun M hM φ h t => ?_⟩
  set v := u.inSide (incident M s.sign) with hv
  have hvv : v.valid := N7_3.valid_inSide_of_middle hu hM
  have hsum : ∀ g : ℝ → ℝ, (∑ i, |v.diff i|) = ∑ i, |u.diff i| := fun _ => by
    have e : ∀ w : Wall, (∑ i, |w.diff i|) = (w.steps.map fun m => |m.2|).sum := fun w => by
      rw [← Fin.sum_univ_fun_getElem w.steps fun m => |m.2|]
      rfl
    rw [e, e, hv]
    simp [Wall.inSide, Function.comp_def]
  have hval : ∀ r, |v.val r| ≤ |u.bottom| + ∑ i, |u.diff i| := fun r => by
    rw [← hsum id]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    split_ifs
    · exact le_rfl
    · simp
  have h0 : 0 ≤ ∑ i, |u.diff i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change ((passWord k s v).atSide t).length ≤ _ ∧
    ∀ r : ℝ, 0 ≤ r → |(passWord k s v).cum t r| ≤ _
  have ht : t = s ∨ t = s.opp := by cases t <;> cases s <;> simp [Side.opp]
  refine ⟨?_, fun r hr => ?_⟩
  · have hl : v.steps.length = u.steps.length := by simp [hv, Wall.inSide]
    rcases ht with rfl | rfl
    · have : (passWord k t v).atSide t = (v.change fun x => -2 + x).marks t := by
        cases t <;> rfl
      rw [this]
      simp [Wall.marks, Wall.change, hl]
    · have : (passWord k s v).atSide s.opp = [(0, avoid k)] := by cases s <;> rfl
      rw [this]
      simp
  · rcases ht with rfl | rfl
    · rw [N7_4.passWord_cum_side hvv hr]
      refine (abs_add_le _ _).trans ?_
      have := hval r
      have := abs_nonneg (avoid k)
      norm_num
      linarith
    · rw [N7_4.passWord_cum_opp k s v hr]
      have := abs_nonneg u.bottom
      linarith

/-- The ray of a side, as a curve, stays in the closure of the physical ray. -/
theorem ray_sub_closure (s : Side) : (alongRay s).trace ⊆ closure s.physicalRay := by
  rw [Lib.N7_3Fin.alongRay_trace]
  rintro q (rfl | ⟨x, hx, rfl⟩)
  · exact Lib.ChartChoice.pole_mem_closure_ray s
  · rcases eq_or_lt_of_le (show 0 ≤ s.sign * x from hx) with h0 | h0
    · have hx0 : x = 0 := by cases s <;> simp [Side.sign] at h0 <;> linarith
      subst hx0
      have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
      have h0c : (0 : ℝ) ∈ closure s.ray := by
        cases s
        · have : Side.left.ray = Iio 0 := by ext y; simp [Side.ray, Side.sign]
          rw [this, closure_Iio]
          exact self_mem_Iic
        · have : Side.right.ray = Ioi 0 := by ext y; simp [Side.ray, Side.sign]
          rw [this, closure_Ioi]
          exact self_mem_Ici
      exact image_closure_subset_closure_image hc (mem_image_of_mem _ h0c)
    · exact subset_closure ⟨x, h0, rfl⟩

/-- Components pass from the plane to the sphere. -/
theorem image_pt_connectedComponentIn {A : Set ℂ} {z : ℂ} (hz : z ∈ A) :
    pt '' connectedComponentIn A z = connectedComponentIn (pt '' A) (pt z) := by
  have hpt : Topology.IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
  refine Subset.antisymm ?_ fun y hy => ?_
  · exact (isPreconnected_connectedComponentIn.image pt hpt.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem pt (mem_connectedComponentIn hz)) (image_mono (connectedComponentIn_subset _ _))
  · set C := connectedComponentIn (pt '' A) (pt z) with hC
    have hsub : C ⊆ pt '' A := connectedComponentIn_subset _ _
    have hC' : C ⊆ range (pt : ℂ → Sph) := hsub.trans (image_subset_range _ _)
    have himg : pt '' (pt ⁻¹' C) = C := image_preimage_eq_of_subset hC'
    have hpre : IsPreconnected (pt ⁻¹' C) := by
      rw [← hpt.toIsInducing.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    have hzC : z ∈ pt ⁻¹' C := mem_connectedComponentIn (mem_image_of_mem pt hz)
    have hle : pt ⁻¹' C ⊆ connectedComponentIn A z := by
      refine hpre.subset_connectedComponentIn hzC fun w hw => ?_
      obtain ⟨v, hv, e⟩ := hsub hw
      exact OnePoint.coe_injective e ▸ hv
    exact (himg ▸ image_mono hle : C ⊆ _) hy

/-- Beside the ray of its side the pocket of a middle is a component of the complement of the two
flanks. -/
theorem first_region {M : Curve} (s : Side) {U : Set ℂ} (hU : IsComp (H \ M.finiteTrace) U) :
    IsComp (half \ ⋃ t : Side, ((if t = s then alongRay s else M) : Curve).trace) (pt '' U) := by
  have e : half \ (⋃ t : Side, ((if t = s then alongRay s else M) : Curve).trace) =
      pt '' (H \ M.finiteTrace) := by
    ext q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      refine ⟨z, ⟨hz, fun hM => hn (mem_iUnion.2 ⟨s.opp, ?_⟩)⟩, rfl⟩
      rw [if_neg (by cases s <;> simp [Side.opp])]
      exact hM
    · rintro ⟨z, ⟨hz, hM⟩, rfl⟩
      refine ⟨mem_image_of_mem pt hz, fun hu => ?_⟩
      obtain ⟨t, ht⟩ := mem_iUnion.1 hu
      split_ifs at ht
      · rw [Lib.N7_3Fin.alongRay_trace] at ht
        rcases ht with h | ⟨x, -, h⟩
        · exact OnePoint.coe_ne_infty z h
        · have h' : (x : ℂ) = z := OnePoint.coe_injective h
          have : 0 < z.im := hz
          rw [← h'] at this
          simp at this
      · exact hM ht
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨pt z, e ▸ mem_image_of_mem pt hz, by rw [e, image_pt_connectedComponentIn hz]⟩

/-- **The departure chord at the bottom is as `DepChord.OK` asks, up to the clauses about the
labels**: the middle flank (`hmid`, the test of the middle), the box (`meets`), the weights read near
the end (`readings`) and no listed mark there (`clean`). -/
theorem first_chord_ok {J : Junction} (he : J.e = .bottom) {M : Curve} (hM : Middle M) (s : Side)
    {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid) (h : HField) (hb : 0 < u.bottom) (D : ℝ)
    (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) :
    let x : DepChord := ⟨D, strokeData (incident M s.sign).chart
      (Cursor.beginPass k s (u.inSide (incident M s.sign)) h),
      fun t => if t = s then alongRay s else M⟩
    x.d.bounded N₀ B₀ →
    J.flankOK (some J.midPiece) s.opp x.D (x.height J (.walk s)) M →
    ((x.zoomed J (.walk s)).region ∩ (J.box (.walk s)).F.box.area).Nonempty →
    (∀ t, ∀ v ∈ t.ray, (x.zoomed J (.walk s)).f (realPt v) ∈ J.e.near (-(20 * J.L)) →
      x.d.w.cum t |v| = r t) →
    J.Clean (x.zoomed J (.walk s)) →
    x.OK J (.walk s) r N₀ B₀ := by
  intro x hbd hmid hmeets hread hclean
  obtain ⟨-, hf, hl, hg, hext, hsub, hcomp, hreg, hbo, hbs⟩ :=
    first_chord hM s k u h
  obtain ⟨hready, -, -⟩ := first_chord_good hM s hk hu h hb
  set a := Real.exp (-(J.e.sign * x.height J (.walk s))) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hzf : (x.zoomed J (.walk s)).f = dilation a ∘ x.d.f := rfl
  have hstrip : StripChart x.d.f x.d.region (pt 0) pole := by
    obtain ⟨⟨-, -, -, -, hof⟩, -⟩ := And.intro (Lib.PocketExist.incident_spec_middle hM s).1 trivial
    refine ⟨⟨hext, hl, hg⟩, ?_⟩
    exact hof.1.2
  have hpole : pole ∉ x.d.region := fun hp => by
    obtain ⟨z, -, e⟩ := hsub hp
    exact OnePoint.coe_ne_infty z e
  have hdiff : ∀ w : ℂ, (Lib.N14_2.dilationHomeo ha0) (pt w) ≠ pole →
      DifferentiableAt ℂ (value ∘ (Lib.N14_2.dilationHomeo ha0) ∘ pt) w := fun w _ => by
    have : (value ∘ (Lib.N14_2.dilationHomeo ha0) ∘ pt) = fun z => (a : ℂ) * z := rfl
    rw [this]
    exact differentiableAt_id.const_mul _
  have hz := Lib.N4_5E.stripChart_comp (Lib.N14_2.dilationHomeo ha0) hdiff hstrip hpole
  have hbank : ∀ t, bank x.d.f t ⊆
      ((x.c (departSide J.e t)).trace) := fun t => by
    have : departSide J.e t = t := by simp [departSide, he]
    rw [this]
    have ht : t = s ∨ t = s.opp := by cases t <;> cases s <;> simp [Side.opp]
    have hso : s.opp ≠ s := by cases s <;> simp [Side.opp]
    rcases ht with rfl | rfl
    · change bank x.d.f t ⊆ (if t = t then alongRay t else M).trace
      rw [if_pos rfl, Lib.N7_3Fin.alongRay_trace]
      refine hbs.trans fun q hq => ?_
      obtain ⟨y, hy, rfl⟩ := hq
      refine mem_insert_of_mem _ ⟨y, ?_, rfl⟩
      cases t <;> simp [Side.ray, Side.sign] at hy ⊢ <;> linarith
    · change bank x.d.f s.opp ⊆ (if s.opp = s then alongRay s else M).trace
      rw [ite_eq_right hso]
      exact (show bank (incident M s.sign).chart s.opp = M.openTrace from hbo).le.trans
        (image_mono Ioo_subset_Icc_self)
  refine
    { good := ⟨hready, ?_, ?_⟩
      bounded := hbd
      launch := ?_
      goal := ?_
      flanks := fun t => ?_
      region := ?_
      banks := hbank
      meets := hmeets
      readings := hread
      clean := hclean }
  · change Extended (dilation a ∘ x.d.f) half ((dilation a ∘ x.d.f) '' half)
    have : (dilation a ∘ x.d.f) '' half = (Lib.N14_2.dilationHomeo ha0) '' x.d.region := by
      rw [image_comp]
      rfl
    rw [this]
    exact hz.1.1
  · change (dilation a ∘ x.d.f) '' half ⊆ half
    rw [image_comp]
    exact (image_mono hsub).trans (Lib.PocketExist.image_dil_half ha0).subset
  · change dilation a (x.d.f (pt 0)) = J.e.turn (pt 0)
    rw [show x.d.f (pt 0) = pt 0 from hl, he, Lib.PocketExist.dilation_pt]
    simp [End.turn]
  · change dilation a (x.d.f pole) = J.e.turn pole
    rw [show x.d.f pole = pole from hg, he]
    simp [End.turn, Lib.PocketExist.dilation_pole]
  · by_cases ht : t = s
    · have e : J.flank (.walk s) t = none := if_pos ht
      rw [e]
      change (if t = s then alongRay s else M).trace ∩ _ ⊆ _
      rw [if_pos ht, ht]
      exact inter_subset_left.trans (ray_sub_closure s)
    · have e : J.flank (.walk s) t = some J.midPiece := if_neg ht
      have ht' : t = s.opp := by cases t <;> cases s <;> simp_all [Side.opp]
      rw [e]
      change J.flankOK (some J.midPiece) t x.D (x.height J (.walk s)) (if t = s then alongRay s else M)
      rw [if_neg ht, ht']
      exact hmid
  · change IsComp _ x.d.region
    rw [show x.d.region = pt '' points (incident M s.sign).dom from hreg]
    exact first_region s hcomp

/-! ### The window of the end -/

theorem freeChord_of_middle {M : Curve} (hM : Middle M) (s : Side) : Lib.N7_4.FreeChord s M := by
  refine ⟨hM.2.1, hM.1, Set.disjoint_left.2 fun x hx hxr => ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxr
  exact Lib.PocketExist.realPt_not_trace hM.1.1 hM.1.2.1 hM.2.2 hx0 hx

/-- A point of the line which the window of the bottom holds, after the zoom by `exp h`, lies closer
to `0` than any step of a wall with clear ends at `D - 40L`, when `D ≤ h`. -/
theorem near_abs_lt {D L h x m : ℝ} (hL : 0 < L) (hDh : D ≤ h) (hm : 0 < m)
    (hc : |Real.log m| < D - 40 * L)
    (hn : dilation (Real.exp h) (realPt x) ∈ End.near .bottom (-(20 * L))) : |x| < m := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hm
  have e : dilation (Real.exp h) (realPt x) = pt (((Real.exp h * x : ℝ)) : ℂ) := by
    change dilation (Real.exp h) (pt (x : ℂ)) = _
    rw [Lib.PocketExist.dilation_pt]
    push_cast
    rfl
  rw [e] at hn
  have hlow : low (20 * L) (pt (((Real.exp h * x : ℝ)) : ℂ)) := by
    have : -(-(20 * L)) = 20 * L := neg_neg _
    simpa [End.near, End.turn, this] using hn
  rcases hlow with h0 | ⟨-, hl⟩
  · have : ((Real.exp h * x : ℝ) : ℂ) = 0 := OnePoint.coe_injective h0
    exact absurd (Complex.ofReal_eq_zero.1 this) (mul_ne_zero (Real.exp_pos _).ne' hx)
  · have hlv : level (pt (((Real.exp h * x : ℝ)) : ℂ)) = h + Real.log |x| := by
      change Real.log ‖((Real.exp h * x : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.log_mul (Real.exp_pos _).ne' (abs_ne_zero.2 hx), Real.log_exp]
    rw [hlv] at hl
    have h1 := (abs_lt.1 hc).1
    have h2 : Real.log |x| < Real.log m := by linarith
    exact (Real.log_lt_log_iff (abs_pos.2 hx) hm).1 h2

/-- **No listed mark of the departure chord sits in the window**, and the weights read there are
constant. -/
theorem first_chord_readings {J : Junction} (he : J.e = .bottom) (hL : 0 < J.L) {p : Profile}
    {s : Side} (hu : (p.wall s).valid) {D : ℝ} (hc : p.clearEnds (D - 40 * J.L)) {M : Curve}
    (hM : Middle M) (k : ℝ) (h : HField) :
    let x : DepChord := ⟨D, strokeData (incident M s.sign).chart
      (Cursor.beginPass k s ((p.wall s).inSide (incident M s.sign)) h),
      fun t => if t = s then alongRay s else M⟩
    (∀ t, ∀ v ∈ t.ray, (x.zoomed J (.walk s)).f (realPt v) ∈ J.e.near (-(20 * J.L)) →
      x.d.w.cum t |v| = if t = s then -2 + (p.wall s).bottom else avoid k) ∧
    J.Clean (x.zoomed J (.walk s)) := by
  intro x
  set u := p.wall s with huu
  set q := incident M s.sign with hq
  have hF := freeChord_of_middle hM s
  have hw : x.d.w = passWord k s (u.inSide q) := rfl
  have hD : D ≤ x.height J (.walk s) := by
    change D ≤ D + ((max J.a J.b : ℕ) : ℝ) * J.L
    have : 0 ≤ ((max J.a J.b : ℕ) : ℝ) * J.L := mul_nonneg (Nat.cast_nonneg _) hL.le
    linarith
  have ha : Real.exp (-(J.e.sign * x.height J (.walk s))) = Real.exp (x.height J (.walk s)) := by
    rw [he]
    simp [End.sign]
  have hzf : ∀ z, (x.zoomed J (.walk s)).f z =
      dilation (Real.exp (x.height J (.walk s))) (q.chart z) := fun z => by
    rw [← ha]
    rfl
  have hstep : ∀ m ∈ u.steps, 0 < m.1 ∧ |Real.log m.1| < D - 40 * J.L := fun m hm => by
    obtain ⟨i, hi⟩ := List.get_of_mem hm
    have e : u.pos i = m.1 := by rw [Wall.pos, hi]
    exact ⟨e ▸ hu.2 i, e ▸ hc.2 s i⟩
  -- no step of the wall is reached by a point of the line shown in the window
  have hfar : ∀ y : ℝ, dilation (Real.exp (x.height J (.walk s))) (realPt y) ∈
      J.e.near (-(20 * J.L)) → ∀ m ∈ u.steps, |y| < m.1 := fun y hy m hm => by
    rw [he] at hy
    exact near_abs_lt hL hD (hstep m hm).1 (hstep m hm).2 hy
  refine ⟨fun t v hv hn => ?_, fun v hv hv0 hn => ?_⟩
  · rw [hw]
    by_cases ht : t = s
    · subst ht
      rw [ite_eq_left rfl]
      have hvv : (u.inSide q).valid := N7_3.valid_inSide_of_middle hu hM
      rw [N7_4.passWord_cum_side hvv (abs_nonneg v),
        (Lib.N7_4.inSide_valid_and_val_of_free hu hF.1 hF.2.1 hF.2.2).2 v hv]
      have hsp : q.side = t :=
        (Lib.PocketExist.incident_spec_middle hM t).1.2.2.2.2.2.1
          (Lib.PocketExist.incident_spec_middle hM t).2.1 |> fun ⟨y, hy, e⟩ => by
            have : y = t.sign := Complex.ofReal_injective (OnePoint.coe_injective e)
            subst this
            change t.sign ∈ q.side.ray at hy
            revert hy
            cases q.side <;> cases t <;> simp [Side.ray, Side.sign] <;> norm_num
      have hat : q.chart (realPt v) = realPt (q.atReal v) := by
        obtain ⟨y, -, e⟩ : q.chart (realPt v) ∈ q.side.physicalRay :=
          (Lib.PocketExist.incident_spec_middle hM t).1.2.2.2.2.2.1
            ⟨realPt v, ⟨v, by rw [hsp]; exact hv, rfl⟩, rfl⟩
        have : q.atReal v = y := by
          unfold Pocket.atReal
          rw [← e]
          rfl
        rw [this, e]
      have hfar' : ∀ m ∈ u.steps, |q.atReal v| < m.1 := hfar _ (by
        have := hn
        rwa [hzf, hat] at this)
      congr 1
      unfold Wall.val
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (not_le.2 ?_), add_zero]
      exact hfar' _ (List.get_mem u.steps i)
    · rw [ite_eq_right ht]
      have ht' : t = s.opp := by cases t <;> cases s <;> simp_all [Side.opp]
      rw [ht', N7_4.passWord_cum_opp k s _ (abs_nonneg v)]
  · change v ∈ x.d.w.marks at hv
    rw [hw, N7_4.passWord_mem_marks_iff k s _ hv0] at hv
    obtain ⟨m', hm', e⟩ := hv
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (show m' ∈ u.steps.map fun m =>
      (|q.realInv (q.side.sign * m.1)|, m.2) from hm')
    have hsp : q.side = s := by
      obtain ⟨y, hy, e'⟩ := (Lib.PocketExist.incident_spec_middle hM s).1.2.2.2.2.2.1
        (Lib.PocketExist.incident_spec_middle hM s).2.1
      have : y = s.sign := Complex.ofReal_injective (OnePoint.coe_injective e')
      subst this
      change s.sign ∈ q.side.ray at hy
      revert hy
      cases q.side <;> cases s <;> simp [Side.ray, Side.sign] <;> norm_num
    have hm0 := (hstep m hm).1
    have hxr : s.sign * m.1 ∈ s.ray := by
      cases s <;> simp [Side.ray, Side.sign, hm0]
    obtain ⟨hr, hch, -⟩ := Lib.N7_4.incident_realInv_spec hF hxr
    have hv' : v = q.realInv (s.sign * m.1) := by
      rw [← e, hsp]
      change s.sign * |q.realInv (s.sign * m.1)| = _
      generalize hz : q.realInv (s.sign * m.1) = z
      rw [show (incident M s.sign).realInv (s.sign * m.1) = z from hz] at hr
      cases s <;> simp [Side.ray, Side.sign] at hr ⊢
      · rw [abs_of_neg hr, neg_neg]
      · exact hr.le
    rw [hzf, hv', show q.chart (realPt (q.realInv (s.sign * m.1))) = realPt (s.sign * m.1) from hch]
      at hn
    have := hfar _ hn m hm
    have habs : |s.sign * m.1| = m.1 := by
      cases s <;> simp [Side.sign, abs_of_pos hm0]
    rw [habs] at this
    exact lt_irrefl _ this

/-- **The departure chord of the first walk at the bottom**: beyond the clear ends only the test of
the middle and the meeting with the box are left of `DepChord.OK`. -/
theorem first_chord_ok_of_clear {J : Junction} (he : J.e = .bottom) (hL : 0 < J.L) {p : Profile}
    {s : Side} (hu : (p.wall s).valid) (hb : 0 < (p.wall s).bottom) {k : ℝ} (hk : ordinary k) :
    ∃ (N₀ : ℕ) (B₀ : ℝ), ∀ D : ℝ, p.clearEnds (D - 40 * J.L) → ∀ M : Curve, Middle M →
      ∀ h : HField,
      let x : DepChord := ⟨D, strokeData (incident M s.sign).chart
        (Cursor.beginPass k s ((p.wall s).inSide (incident M s.sign)) h),
        fun t => if t = s then alongRay s else M⟩
      J.flankOK (some J.midPiece) s.opp x.D (x.height J (.walk s)) M →
      ((x.zoomed J (.walk s)).region ∩ (J.box (.walk s)).F.box.area).Nonempty →
      x.OK J (.walk s) (fun t => if t = s then -2 + (p.wall s).bottom else avoid k) N₀ B₀ := by
  obtain ⟨N₀, B₀, hbd⟩ := first_chord_bounded k s (p.wall s) hu
  refine ⟨N₀, B₀, fun D hc M hM h => ?_⟩
  intro x hmid hmeets
  obtain ⟨hread, hclean⟩ := first_chord_readings he hL hu hc hM k h
  exact first_chord_ok he hM s hk hu h hb D _ N₀ B₀ (hbd M hM _ h) hmid hmeets hread hclean

/-! ### The middle flank from the fit of the middle label -/

theorem half_zoom {c : Curve} (h : halfChord c) (e : End) (d : ℝ) : halfChord (zoomEnd e d c) := by
  have E := Lib.N7_4Fin.emb_dil (Real.exp_pos (-(e.sign * d)))
  obtain ⟨h1, h2, h3⟩ := Lib.N7_3Fin.map_facts (c := c) h.2.2 E.cont
  refine ⟨h1.trans (by
      rw [h.1]
      show pt (((Real.exp (-(e.sign * d)) : ℝ) : ℂ) * 0) = pt 0
      rw [mul_zero]),
    h2.trans (by rw [h.2.1]; rfl), ?_⟩
  show (c.map (dilation (Real.exp (-(e.sign * d))))).trace ⊆ _
  rw [h3]
  rintro _ ⟨p, hp, rfl⟩
  exact E.maps (h.2.2 hp)

theorem simple_zoom {c : Curve} (h : halfChord c) (hs : c.Simple) (e : End) (d : ℝ) :
    (zoomEnd e d c).Simple := by
  have E := Lib.N7_4Fin.emb_dil (Real.exp_pos (-(e.sign * d)))
  exact Lib.N7_4.simple_map_of_injOn E.cont h.2.2 (E.inj.mono h.2.2) hs

/-- A middle which fits the middle label of the junction, at the height of its box, is a flank on
either side. -/
theorem mid_flank {J : Junction} (hJ : J.OK) {M : Curve} (hM : Middle M) {D : ℝ}
    (hfit : (J.A.mid J.i).fits J.e (D + J.a * J.L) false M) (t : Side) (h : ℝ) :
    J.flankOK (some J.midPiece) t D h M := by
  have hU : Uses (J.A.mid J.i) J.e (zoomEnd J.e (D + J.a * J.L) M) :=
    ⟨half_zoom hM.1 _ _, simple_zoom hM.1 hM.2.1 _ _, hfit⟩
  exact ⟨hU, hJ.central.midArc J.i _ hU⟩

/-- Beyond the clear ends the departure chord of the first walk at the bottom is admissible as soon
as the middle fits its label and the zoomed pocket meets the box. -/
theorem first_chord_ok_of_fit {J : Junction} (hJ : J.OK) (he : J.e = .bottom) {p : Profile}
    {s : Side} (hu : (p.wall s).valid) (hb : 0 < (p.wall s).bottom) {k : ℝ} (hk : ordinary k) :
    ∃ (N₀ : ℕ) (B₀ : ℝ), ∀ D : ℝ, p.clearEnds (D - 40 * J.L) → ∀ M : Curve, Middle M →
      (J.A.mid J.i).fits J.e (D + J.a * J.L) false M → ∀ h : HField,
      let x : DepChord := ⟨D, strokeData (incident M s.sign).chart
        (Cursor.beginPass k s ((p.wall s).inSide (incident M s.sign)) h),
        fun t => if t = s then alongRay s else M⟩
      ((x.zoomed J (.walk s)).region ∩ (J.box (.walk s)).F.box.area).Nonempty →
      x.OK J (.walk s) (fun t => if t = s then -2 + (p.wall s).bottom else avoid k) N₀ B₀ := by
  obtain ⟨N₀, B₀, hbd⟩ := first_chord_ok_of_clear he hJ.pos hu hb hk
  refine ⟨N₀, B₀, fun D hc M hM hfit h => ?_⟩
  intro x hmeets
  exact hbd D hc M hM h (mid_flank hJ hM hfit _ _) hmeets

/-! ### The pocket meets the box of a fitting walk -/

theorem crossing_trace_sub (B : EndBox) (c : Curve) : (B.crossing c).trace ⊆ c.trace := by
  have h : ∀ (c : Curve) (A : Set Sph), (c.through A).trace ⊆ c.trace := fun c A =>
    (Lib.N4_1.trace_through_subset c A).trans <| by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ⟨ht.1, ht.2.trans (Lib.N4_1.firstTime_mem c A).2⟩, rfl⟩
  unfold EndBox.crossing EndBox.toW
  rw [Lib.N14_1.trace_rev_eq]
  refine (h _ _).trans ?_
  rw [Lib.N14_1.trace_rev_eq]
  exact h _ _

/-- A region whose closure holds a chord which uses the label meets the area of its box: the
crossing of the chord is a member of the box family, so it ends in an open patch of the area. -/
theorem box_meets {A : ArcLabel} {e : End} {N : ℕ} {H : ℝ} {F : BoxData}
    (hF : LabelBox A e N H F) (hI : Inner F) {c : Curve} (hh : halfChord c) (hs : c.Simple)
    (hu : A.uses e false c) {Ω : Set Sph} (hc : c.trace ⊆ closure Ω) :
    (Ω ∩ F.box.area).Nonempty := by
  have hK := hF.crossing c hh hs hu
  obtain ⟨η, hη, hn, hp, hfin⟩ := hI.corridor
  have ho : IsOpen (F.small.patch 0) := hF.valid.2.2.2.2.1.2 0 (by rw [hn]; norm_num)
  have hx : (F.box.crossing (e.outward c)).finish ∈ c.trace := by
    have hout : (e.outward c).trace = c.trace := by
      unfold End.outward
      split_ifs
      · rfl
      · exact Lib.N14_1.trace_rev_eq c
    rw [← hout]
    exact crossing_trace_sub F.box (e.outward c) ⟨1, unitInterval.one_mem, rfl⟩
  obtain ⟨y, hy, hyΩ⟩ := mem_closure_iff.1 (hc hx) _ ho (hfin _ hK)
  refine ⟨y, hyΩ, ?_⟩
  rw [hp] at hy
  refine image_mono (fun z (hz : z ∈ tipPatch η) => ?_) hy
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith [hη.1]⟩

/-- The departure chord of the first walk at the bottom is admissible as soon as the middle and the
walk fit their labels and the walk lies in the closure of the pocket. -/
theorem first_chord_ok_of_walk {J : Junction} (hJ : J.OK) (he : J.e = .bottom) {s : Side}
    (hu : (J.p.wall s).valid) (hb : 0 < (J.p.wall s).bottom) {k : ℝ} (hk : ordinary k) :
    ∃ (N₀ : ℕ) (B₀ : ℝ), ∀ D : ℝ, J.p.clearEnds (D - 40 * J.L) → ∀ M : Curve, Middle M →
      (J.A.mid J.i).fits J.e (D + J.a * J.L) false M → ∀ h : HField,
      let x : DepChord := ⟨D, strokeData (incident M s.sign).chart
        (Cursor.beginPass k s ((J.p.wall s).inSide (incident M s.sign)) h),
        fun t => if t = s then alongRay s else M⟩
      ∀ w : Curve, halfChord w → w.Simple →
      (J.A.edge J.h s).fits J.e (D + (J.edgePiece s).off) false w → w.trace ⊆ closure x.d.region →
      x.OK J (.walk s) (fun t => if t = s then -2 + (J.p.wall s).bottom else avoid k) N₀ B₀ := by
  obtain ⟨N₀, B₀, hbd⟩ := first_chord_ok_of_fit hJ he hu hb hk
  refine ⟨N₀, B₀, fun D hc M hM hfit h => ?_⟩
  intro x w hw hws hwfit hwc
  refine hbd D hc M hM hfit h ?_
  have hwall : J.e.wallValue (J.p.wall s) ≠ 0 := by
    rw [he]
    exact hb.ne'
  have E := Lib.N7_4Fin.emb_dil (Real.exp_pos (-(J.e.sign * (D + (J.edgePiece s).off))))
  refine box_meets (hJ.models.edgeBox J.h s hwall) (hJ.models.edgeInner J.h s hwall)
    (half_zoom hw _ _) (simple_zoom hw hws _ _) hwfit ?_
  have h3 := (Lib.N7_3Fin.map_facts (c := w) hw.2.2 E.cont).2.2
  show (w.map (dilation (Real.exp (-(J.e.sign * (D + (J.edgePiece s).off)))))).trace ⊆
    closure ((dilation (Real.exp (-(J.e.sign * (D + (J.edgePiece s).off)))) ∘ x.d.f) '' half)
  rw [h3, image_comp]
  exact (image_mono hwc).trans
    (image_closure_subset_closure_image (Lib.N17_2Rev.continuous_dilation (Real.exp_pos _)))

/-! ### The first walk on its law -/

/-- At the bottom, the first walk drawn beside a middle which fits its label lies, almost surely,
in the pocket of an admissible departure chord whenever it fits the label of its box. -/
theorem first_walk_departure {J : Junction} (hJ : J.OK) (he : J.e = .bottom) {s : Side}
    (hu : (J.p.wall s).valid) (hb : 0 < (J.p.wall s).bottom) {k : ℝ} (hk : ordinary k) :
    ∃ (N₀ : ℕ) (B₀ : ℝ), ∀ D : ℝ, J.p.clearEnds (D - 40 * J.L) → ∀ M : Curve, Middle M →
      (J.A.mid J.i).fits J.e (D + J.a * J.L) false M → ∀ h : HField,
      let x : DepChord := ⟨D, strokeData (incident M s.sign).chart
        (Cursor.beginPass k s ((J.p.wall s).inSide (incident M s.sign)) h),
        fun t => if t = s then alongRay s else M⟩
      ∀ᵐ W ∂bufferedWalks k s (J.p.wall s) M,
        (J.A.edge J.h s).fits J.e (D + (J.edgePiece s).off) false W.1 →
        x.OK J (.walk s) (fun t => if t = s then -2 + (J.p.wall s).bottom else avoid k) N₀ B₀ := by
  obtain ⟨N₀, B₀, hbd⟩ := first_chord_ok_of_walk hJ he hu hb hk
  refine ⟨N₀, B₀, fun D hc M hM hfit h => ?_⟩
  intro x
  have h73 : Lib.N7_4.N7_3At k := fun s u hu => Lib.N7_3.n7_3_strict k s u hk hu
  have hfree := freeChord_of_middle hM s
  filter_upwards [(Lib.N7_4.bufferedWalks_characterization hk hu h73 hfree.1 hfree.2.1
    hfree.2.2).2.1] with W hW hwfit
  refine hbd D hc M hM hfit h W.1 hW.1 hW.2.2.1 hwfit ?_
  have hr : x.d.region = onSphere (incident M s.sign).dom :=
    (first_chord hM s k (J.p.wall s) h).2.2.2.2.2.2.2.1
  rw [hr]
  exact hW.2.2.2.2.2.1

end IGBlueprint.Lib.N11_4
