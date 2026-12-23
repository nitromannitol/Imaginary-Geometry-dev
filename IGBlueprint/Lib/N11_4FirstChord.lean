import IGBlueprint.Lib.N11_4Frames
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_4AmbientWord
import IGBlueprint.Lib.N7_4WallAlgebra
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_2Slit
import IGBlueprint.Lib.N7_3FinPiece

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

end IGBlueprint.Lib.N11_4
