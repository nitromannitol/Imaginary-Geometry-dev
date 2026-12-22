import IGBlueprint.Lib.N34_3_WallsOfCode
import IGBlueprint.Lib.N34_3_GapPockets
import IGBlueprint.Lib.N34_4_MarkedLens
import IGBlueprint.Lib.N34_4_SampleWalls
import IGBlueprint.Lib.N34_4_MarkedSelect
import IGBlueprint.Lib.N29_1SideTranslate

/-! Node 34.3: the pair of walls and the chart code of the wide lens recover each other. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1

variable {Ω : Type} [MeasurableSpace Ω]

/-- A line with `exp` injective on it lies below its first deck translate. -/
theorem turn_above {f : ℝ → ℂ} (hf : N29_1.ProperLine f) (hi : InjOn Complex.exp (range f)) :
    range (turnLine f 1) ⊆ upSet f := by
  have hg := properLine_turn hf 1
  obtain ⟨hu, hd, hdis, hcov, -, -, ⟨Y, hY⟩, ⟨Y', hY'⟩⟩ := hf.sides
  have hsub : range (turnLine f 1) ⊆ upSet f ∪ downSet f := by
    rw [hcov]
    rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    have he : Complex.exp (f s) = Complex.exp (f t) := by
      rw [hs]; exact exp_turn (f t) 1
    have h1 : f s = f t := hi (mem_range_self s) (mem_range_self t) he
    have h2 : f t + ((1:ℤ):ℂ) * (fullTurn * Complex.I) = f t := hs.symm.trans h1
    have h3 : ((1:ℤ):ℂ) * ((fullTurn:ℂ) * Complex.I) = 0 := by
      linear_combination h2
    have h4 : (fullTurn:ℂ) ≠ 0 := by
      unfold fullTurn
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    simp [h4] at h3
  rcases (isPreconnected_range hg.cont).subset_or_subset hu hd hdis hsub with h | h
  · exact h
  exfalso
  have hstep := (lines_order' hf hg h).1
  have hshift : ∀ z ∈ downSet f, z + ((1:ℤ):ℂ) * (fullTurn * Complex.I) ∈ downSet f :=
    fun z hz => hstep ((sides_translate hf hg (range_turn f 1) z).2.2 hz)
  have hmany : ∀ n : ℕ, ∀ z ∈ downSet f, z + (n:ℂ) * (fullTurn * Complex.I) ∈ downSet f := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      have h1 := hshift _ (ih z hz)
      have e : z + (n:ℂ) * (fullTurn * Complex.I) + ((1:ℤ):ℂ) * (fullTurn * Complex.I)
          = z + ((n+1 : ℕ):ℂ) * (fullTurn * Complex.I) := by
        push_cast; ring
      rwa [e] at h1
  have hpos : (0:ℝ) < fullTurn := by
    unfold fullTurn; positivity
  obtain ⟨n, hn⟩ := exists_nat_ge ((Y - Y') / fullTurn)
  have h1 := hmany n _ (hY' Y' le_rfl)
  have h2 : Y ≤ Y' + n * fullTurn := by
    have := (div_le_iff₀ hpos).1 hn
    linarith
  have h3 := hY _ h2
  have e : (Y':ℂ) * Complex.I + (n:ℂ) * (fullTurn * Complex.I)
      = ((Y' + n * fullTurn : ℝ):ℂ) * Complex.I := by
    push_cast; ring
  rw [e] at h1
  exact disjoint_left.1 hdis h3 h1

theorem unpack_packed' (y : ℂ) : unpack (packed y) = y :=
  packed_injective (Classical.epsilon_spec (p := fun w => packed w = packed y) ⟨y, rfl⟩)

theorem expPacked_packed' (y : ℂ) : expPacked (packed y) = pt (Complex.exp y) := by
  have h1 : packed y ≠ pt (-1) := by simpa using packed_ne_pt y (s := -1) (by norm_num)
  have h2 : packed y ≠ pt 1 := by simpa using packed_ne_pt y (s := 1) (by norm_num)
  unfold expPacked
  rw [if_neg h1, if_neg h2, unpack_packed']

/-- The two walls of a wide lens satisfy the hypotheses of the measurable choice of the lens. -/
theorem wall_facts {l : Lens} {k : ℝ} {d : Walls} (hl : l.atWalls k d .right) {z : ℂ}
    {V : Window} (hs : StripChart (l.chartAt z) (onSphere V) (pt z) pole) (h1 : NiceRay d.1)
    (h2 : NiceRay d.2) :
    N34_4.WallLines k d .right ∧
      InjOn Complex.exp ((incidentPair k d .right).1.gapRegion (incidentPair k d .right).2) := by
  have eap : (incidentPair k d .right).1.pos = Ray.logPath ⊤ d.2 := by
    funext t
    change deck 0 (Ray.logPath ⊤ d.2 t) = _
    simp [deck]
  have ecp : (incidentPair k d .right).2.pos = Ray.logPath ⊤ d.1 := by
    funext t
    change deck 0 (Ray.logPath ⊤ d.1 t) = _
    simp [deck]
  have eaI : (incidentPair k d .right).1.I = univ :=
    eq_univ_of_forall fun t => h2.2.2.2.2.2.2 t
  have ecI : (incidentPair k d .right).2.I = univ :=
    eq_univ_of_forall fun t => h1.2.2.2.2.2.2 t
  have ha : N34_3.ProperLine (incidentPair k d .right).1 :=
    properLine_of (y := d.2) h2 0 fun t => rfl
  have hc : N34_3.ProperLine (incidentPair k d .right).2 :=
    properLine_of (y := d.1) h1 0 fun t => rfl
  obtain ⟨hcont, hR, hL⟩ := banks_of_lens hl hs ha hc
  have hv : l.valid := hl.1.1
  have hcomp : IsComp ((incidentPair k d .right).1.gapRegion (incidentPair k d .right).2)
      (points l.dom) := hl.1.2.1
  set a := (incidentPair k d .right).1 with hadef
  set c := (incidentPair k d .right).2 with hcdef
  have hfa : N29_1.ProperLine a.pos := ⟨ha.cont, ha.inj, ha.bot, ha.top⟩
  have hfc : N29_1.ProperLine c.pos := ⟨hc.cont, hc.inj, hc.bot, hc.top⟩
  obtain ⟨hunif, hmaps, -, -, -⟩ := hv
  -- the chart separates points with different exponentials
  have key : ∀ x ∈ closure half, ∀ y ∈ closure half, ∀ u v : ℂ, l.chart x = packed u →
      l.chart y = packed v → Complex.exp u = Complex.exp v → x = y := by
    intro x hx y hy u v hu hv he
    refine hs.2 hx hy ?_
    change translate z (expPacked (l.chart x)) = translate z (expPacked (l.chart y))
    rw [hu, hv, expPacked_packed', expPacked_packed', he]
  have hray : ∀ s : Side, s.physicalRay ⊆ closure half := by
    rintro s _ ⟨r, -, rfl⟩
    have h : (r:ℂ) ∈ closure {w : ℂ | 0 < w.im} := by
      rw [Complex.closure_setOfPred_lt_im]; simp
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)
  have hnot : ∀ s : Side, Disjoint s.physicalRay half := by
    intro s
    refine disjoint_left.2 ?_
    rintro _ ⟨r, -, rfl⟩ ⟨w, hw, he⟩
    have e : w = (r:ℂ) := OnePoint.coe_injective he
    have h : 0 < w.im := hw
    rw [e] at h
    simp at h
  have hsep : ∀ s t : ℝ, Complex.exp (a.pos s) ≠ Complex.exp (c.pos t) := by
    intro s t he
    obtain ⟨x, hx, hxs⟩ : packed (a.pos s) ∈ l.chart '' Side.right.physicalRay := by
      rw [hR]; exact mem_image_of_mem _ (mem_range_self s)
    obtain ⟨y, hy, hyt⟩ : packed (c.pos t) ∈ l.chart '' Side.left.physicalRay := by
      rw [hL]; exact mem_image_of_mem _ (mem_range_self t)
    have e := key x (hray _ hx) y (hray _ hy) _ _ hxs hyt he
    obtain ⟨r, hr, rfl⟩ := hx
    obtain ⟨q, hq, hqe⟩ := hy
    have e' : q = r := by
      have := OnePoint.coe_injective (hqe.trans e.symm)
      exact_mod_cast this
    subst e'
    have h1' : 0 < Side.right.sign * q := hr
    have h2' : 0 < Side.left.sign * q := hq
    simp [Side.sign] at h1' h2'
    linarith
  have hself : ∀ s t : ℝ, Complex.exp (a.pos s) = Complex.exp (a.pos t) → a.pos s = a.pos t := by
    intro s t he
    obtain ⟨x, hx, hxs⟩ : packed (a.pos s) ∈ l.chart '' Side.right.physicalRay := by
      rw [hR]; exact mem_image_of_mem _ (mem_range_self s)
    obtain ⟨y, hy, hyt⟩ : packed (a.pos t) ∈ l.chart '' Side.right.physicalRay := by
      rw [hR]; exact mem_image_of_mem _ (mem_range_self t)
    have e := key x (hray _ hx) y (hray _ hy) _ _ hxs hyt he
    exact packed_injective (by rw [← hxs, ← hyt, e])
  have hdom : ∀ w ∈ points l.dom, ∃ x ∈ half, l.chart x = packed w := by
    intro w hw
    obtain ⟨x, hx, he⟩ := hunif.2.2.1.surjOn
      (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
    obtain ⟨w', -, hc'⟩ := hmaps hx
    have e : unpack (l.chart x) = w := OnePoint.coe_injective he
    rw [← hc', unpack_packed'] at e
    exact ⟨x, hx, by rw [← hc', e]⟩
  have hclA : ∀ s : Side, ∀ q : Passage, l.chart '' s.physicalRay = packed '' range q.pos →
      ∀ t, q.pos t ∈ closure (points l.dom) := by
    intro s q hq t
    refine mem_closure_of_packed ?_
    have h3 : packed (q.pos t) ∈ l.chart '' closure half := by
      refine image_mono (hray s) ?_
      rw [hq]; exact mem_image_of_mem _ (mem_range_self t)
    exact closure_mono hmaps.image_subset (hcont.image_closure h3)
  refine ⟨?_, ?_⟩
  · have hsa := packedLine_simple ha
    have hsc := packedLine_simple hc
    have pin : ∀ x ∈ N29_5.Pins a c, x = pt (-1) ∨ x = pt 1 := by
      rintro x ⟨hxa, hxc⟩
      rcases packedLine_trace ha hxa with h | ⟨_, ⟨s, rfl⟩, rfl⟩
      · exact h
      rcases packedLine_trace hc hxc with h | ⟨_, ⟨t, rfl⟩, he⟩
      · exact h
      exact absurd (congrArg Complex.exp (packed_injective he)).symm (hsep s t)
    have a0 : a.packedLine.firstTime {pt (-1)} = 0 := by
      rw [← packedLine_start ha]; exact firstTime_start _
    have a1 : a.packedLine.firstTime {pt 1} = 1 := by
      rw [← packedLine_finish ha]; exact firstTime_finish hsa
    have c0 : c.packedLine.firstTime {pt (-1)} = 0 := by
      rw [← packedLine_start hc]; exact firstTime_start _
    have c1 : c.packedLine.firstTime {pt 1} = 1 := by
      rw [← packedLine_finish hc]; exact firstTime_finish hsc
    show a.line ∧ c.line ∧ a.packedLine.Simple ∧ c.packedLine.Simple ∧
      ∀ x ∈ N29_5.Pins a c, ∀ y ∈ N29_5.Pins a c,
        a.packedLine.precedes x y → c.packedLine.precedes x y
    refine ⟨⟨eaI, ha.cont, ha.inj, ha.bot, ha.top⟩, ⟨ecI, hc.cont, hc.inj, hc.bot, hc.top⟩,
      hsa, hsc, ?_⟩
    intro x hx y hy hxy
    refine ⟨hx.2, hy.2, ?_⟩
    have hle := hxy.2.2
    change a.packedLine.firstTime {x} ≤ a.packedLine.firstTime {y} at hle
    rcases pin x hx with rfl | rfl <;> rcases pin y hy with rfl | rfl
    · exact le_rfl
    · rw [c0, c1]; exact zero_le_one
    · rw [a0, a1] at hle
      exact absurd hle (by norm_num)
    · exact le_rfl
  · have hia : InjOn Complex.exp (range a.pos) := by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ he
      exact hself s t he
    have hgup := turn_above hfa hia
    have hg := properLine_turn hfa 1
    have hord := lines_order hfa hg hgup
    obtain ⟨hu, hd, hdis, hcov, -, -, -, -⟩ := hg.sides
    have hcg : range c.pos ⊆ upSet (turnLine a.pos 1) ∪ downSet (turnLine a.pos 1) := by
      rw [hcov]
      rintro _ ⟨t, rfl⟩ ⟨s, hse⟩
      exact hsep s t (by rw [← hse]; exact (exp_turn (a.pos s) 1).symm)
    rcases (isPreconnected_range hfc.cont).subset_or_subset hu hd hdis hcg with h | h
    · exfalso
      obtain ⟨z0, -, hz0⟩ := hcomp
      have hpre : IsPreconnected (points l.dom) := by
        rw [hz0]; exact isPreconnected_connectedComponentIn
      have hsub : points l.dom ⊆ upSet (turnLine a.pos 1) ∪ downSet (turnLine a.pos 1) := by
        rw [hcov]
        rintro w hw ⟨s, hse⟩
        obtain ⟨x, hx, hxw⟩ := hdom w hw
        obtain ⟨y, hy, hys⟩ : packed (a.pos s) ∈ l.chart '' Side.right.physicalRay := by
          rw [hR]; exact mem_image_of_mem _ (mem_range_self s)
        have e : x = y := key x (subset_closure hx) y (hray _ hy) _ _ hxw hys
          (by rw [← hse]; exact exp_turn (a.pos s) 1)
        exact disjoint_left.1 (hnot .right) hy (e ▸ hx)
      have m1 := mem_closure_iff.1 (hclA .right a hR 0) _ hd (hord.2.2 (mem_range_self 0))
      have m2 := mem_closure_iff.1 (hclA .left c hL 0) _ hu (h (mem_range_self 0))
      have hUu := hpre.subset_left_of_subset_union hu hd hdis hsub (by rwa [inter_comm])
      obtain ⟨w, hwd, hwU⟩ := m1
      exact disjoint_left.1 hdis (hUu hwU) hwd
    · have h' := (lines_order' hg hfc h).1
      refine InjOn.mono ?_ (injOn_exp_gap hfa hgup)
      intro w hw
      exact ⟨hw.1, h' hw.2⟩

/-- Both walls of two ordinary samples are regular rays. -/
theorem walls_nice (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, NiceRay (wallData L R x).1 ∧ NiceRay (wallData L R x).2 := by
  haveI := hp
  obtain ⟨hflow, -, hper, -, havoid, hm2, -⟩ := Parameters k hk hu
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hpq : p.q = k := rfl
  have hq : p.q < 4 := by rw [hpq]; linarith
  have hav : avoid p.q ≤ p.ρ := by
    show avoid k ≤ 2-k+fullTurn*0/lam k
    rw [mul_zero, zero_div, add_zero]; linarith
  have hsl : RaySample (.plane p.r) p P z (π/2) h L := by rw [hper]; exact hl.2.2
  have hsr : RaySample (.plane p.r) p P z (-π/2) h R := by rw [hper]; exact hr.2.2
  obtain ⟨G, Λ, -, -, hG1, hGae⟩ := exists_reader_all hgood hq hav
  filter_upwards [ae_sample hgood hsl hGae, ae_sample hgood hsr hGae] with x hS1 hS2
  obtain ⟨e1, G1, i1, hi1⟩ := hS1
  obtain ⟨e2, G2, i2, hi2⟩ := hS2
  obtain ⟨j, hj⟩ : ∃ j, Ray.groundIndex (L x) = j := ⟨_, rfl⟩
  have hd1 : (wallData L R x).1 = (e1.addIndex (i1 + j)).sequence := by
    change Ray.addIndex (L x) (Ray.groundIndex (L x)) = _
    rw [hj, hi1, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  have hd2 : (wallData L R x).2 = (e2.addIndex (i2 + j)).sequence := by
    change Ray.addIndex (R x) (Ray.groundIndex (L x)) = _
    rw [hj, hi2, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  rw [hd1, hd2]
  exact ⟨(hG1 _ (G1 _)).1, (hG1 _ (G2 _)).1⟩

theorem good_of_sample {γ : Ray} (hγ : N34_4.SampleRay γ) (n : ℕ) : γ n ∈ N24_5.Good := by
  obtain ⟨e, rfl, hg, -, hU, hX, -⟩ := hγ
  have hη : Continuous e.η := N24_5.continuous_η_of_generated hg
  have hm : ∀ T : ℝ, Continuous fun t : ℝ => min T t := fun T => continuous_const.min continuous_id
  exact ⟨hU.comp (hm _), hη.comp (hm _), hX.comp (hm _)⟩

/-- Rays of good plane rays are determined by their rational values. -/
theorem ray_eq_of_vals {γ δ : Ray} (hγ : ∀ n, γ n ∈ N24_5.Good) (hδ : ∀ n, δ n ∈ N24_5.Good)
    (h : rayVals γ = rayVals δ) : γ = δ := by
  funext n
  rw [← rayOfVals_valsOf (hγ n), ← rayOfVals_valsOf (hδ n)]
  exact congrArg rayOfVals (congrFun h n)

theorem measurableSet_goodWalls :
    MeasurableSet {d : Walls | (∀ n, d.1 n ∈ N24_5.Good) ∧ ∀ n, d.2 n ∈ N24_5.Good} := by
  have h1 : MeasurableSet {d : Walls | ∀ n, d.1 n ∈ N24_5.Good} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun n =>
      N24_5.measurableSet_good.preimage ((measurable_pi_apply n).comp measurable_fst)
  have h2 : MeasurableSet {d : Walls | ∀ n, d.2 n ∈ N24_5.Good} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun n =>
      N24_5.measurableSet_good.preimage ((measurable_pi_apply n).comp measurable_snd)
  exact h1.inter h2

theorem measurableSet_vals_eq {X : Type} [MeasurableSpace X] {f g : X → ℕ → Vals}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have e : {x | f x = g x} = ⋂ n, ⋂ q, {x | f x n q = g x n q} := by
    ext x; simp [funext_iff]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun q =>
    measurableSet_eq_fun ((measurable_pi_apply q).comp ((measurable_pi_apply n).comp hf))
      ((measurable_pi_apply q).comp ((measurable_pi_apply n).comp hg))

/-- The walls and the chart code of the wide lens recover each other, given a measurable choice
of the chart code from the walls. -/
theorem wideCode_of_select (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
    (L R : Ω → Ray) (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (w : ℂ)
    (hsel : (∀ᵐ x ∂P, N34_4.SampleRay (wallData L R x).1 ∧ N34_4.SampleRay (wallData L R x).2) →
      (∀ᵐ x ∂P, N34_4.WallLines k (wallData L R x) .right ∧
        InjOn Complex.exp ((incidentPair k (wallData L R x) .right).1.gapRegion
          (incidentPair k (wallData L R x) .right).2)) →
      ∃ β : Walls → Window × SphereMap × ℝ, Measurable β ∧
        ∀ᵐ x ∂P, (diskAt k (wallData L R x) .right (w-z)).chartCode = β (wallData L R x)) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let B := fun x => (l x).chartCode
    Recovers J d B ∧ Recovers J B d := by
  intro c d J l B
  haveI := hp
  have hd : AEMeasurable d P := walls_ae k P z h L R hk hu hp hl hr
  have hsm : ∀ᵐ x ∂P, N34_4.SampleRay (d x).1 ∧ N34_4.SampleRay (d x).2 :=
    N34_4.walls_sample k P z h L R hk (by linarith) hp hl hr
  have hfacts : ∀ᵐ x ∂P, N34_4.WallLines k (d x) .right ∧
      InjOn Complex.exp ((incidentPair k (d x) .right).1.gapRegion
        (incidentPair k (d x) .right).2) := by
    filter_upwards [hg, walls_nice k P z h L R hk hu hp hl hr] with x hx hn
    obtain ⟨⟨l0, hl0, -⟩, hall⟩ := hx
    obtain ⟨-, hs, -⟩ := hall l0 hl0
    exact wall_facts hl0 hs hn.1 hn.2
  obtain ⟨β, hβ, hBe⟩ := hsel hsm hfacts
  obtain ⟨Φ, hΦ, hΦe⟩ := wallsOfCode k P z h L R hk hu hp hl hr hg w
  have hdJ : AEMeasurable d J := hd.restrict
  have hBJ : ∀ᵐ x ∂J, β (d x) = B x := (ae_restrict_of_ae hBe).mono fun x hx => hx.symm
  refine ⟨⟨hdJ, β, hβ, hBJ⟩, (hβ.comp_aemeasurable hdJ).congr hBJ, Φ, hΦ, ?_⟩
  -- the event of recovery is measurable, though the event of the image of `w` need not be
  set d' := hd.mk d with hd'
  have hdm : Measurable d' := hd.measurable_mk
  set Ψ : Ω → Walls := fun x => Φ (β (d' x)) with hΨ
  have hΨm : Measurable Ψ := hΦ.comp (hβ.comp hdm)
  set G : Set Ω := {x | (∀ n, (d' x).1 n ∈ N24_5.Good) ∧ ∀ n, (d' x).2 n ∈ N24_5.Good} ∩
    {x | (∀ n, (Ψ x).1 n ∈ N24_5.Good) ∧ ∀ n, (Ψ x).2 n ∈ N24_5.Good} ∩
    {x | rayVals (d' x).1 = rayVals (Ψ x).1} ∩ {x | rayVals (d' x).2 = rayVals (Ψ x).2} with hG
  have hGm : MeasurableSet G :=
    (((measurableSet_goodWalls.preimage hdm).inter
      (measurableSet_goodWalls.preimage hΨm)).inter
      (measurableSet_vals_eq (measurable_rayVals.comp (measurable_fst.comp hdm))
        (measurable_rayVals.comp (measurable_fst.comp hΨm)))).inter
      (measurableSet_vals_eq (measurable_rayVals.comp (measurable_snd.comp hdm))
        (measurable_rayVals.comp (measurable_snd.comp hΨm)))
  have hin : ∀ᵐ x ∂P, x ∈ {x | w ∈ points ((c x).openSide z .right)} → x ∈ G := by
    filter_upwards [hΦe, hBe, hd.ae_eq_mk, hsm] with x h1 h2 h3 h4 hxS
    have h3' : d' x = d x := h3.symm
    have hΨx : Ψ x = d x := by
      calc Ψ x = Φ (β (d x)) := by rw [← h3']
        _ = Φ (B x) := congrArg Φ h2.symm
        _ = d x := h1 hxS
    have g1 := good_of_sample h4.1
    have g2 := good_of_sample h4.2
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show (∀ n, (d' x).1 n ∈ N24_5.Good) ∧ ∀ n, (d' x).2 n ∈ N24_5.Good
      rw [h3']; exact ⟨g1, g2⟩
    · show (∀ n, (Ψ x).1 n ∈ N24_5.Good) ∧ ∀ n, (Ψ x).2 n ∈ N24_5.Good
      rw [hΨx]; exact ⟨g1, g2⟩
    · show rayVals (d' x).1 = rayVals (Ψ x).1
      rw [h3', hΨx]
    · show rayVals (d' x).2 = rayVals (Ψ x).2
      rw [h3', hΨx]
  have hJG : ∀ᵐ x ∂J, x ∈ G := by
    rw [ae_iff]
    change J Gᶜ = 0
    rw [Measure.restrict_apply hGm.compl]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hin)
    exact fun hc => hx.1 (hc hx.2)
  filter_upwards [hJG, ae_restrict_of_ae hBe, ae_restrict_of_ae hd.ae_eq_mk] with x hx h2 h3
  have hdx : d' x = d x := h3.symm
  have e : Ψ x = d' x := by
    obtain ⟨⟨⟨gd, gΨ⟩, e1⟩, e2⟩ := hx
    exact (Prod.ext (ray_eq_of_vals gd.1 gΨ.1 e1) (ray_eq_of_vals gd.2 gΨ.2 e2)).symm
  calc Φ (B x) = Φ (β (d x)) := congrArg Φ h2
    _ = Ψ x := by rw [← hdx]
    _ = d x := e.trans hdx

/-- `wideCode`: almost surely on the event that `w` lies to the right of `z`, the walls
determine the chart code of the wide lens and the chart code determines the walls. -/
theorem wideCode (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (w : ℂ) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let B := fun x => (l x).chartCode
    Recovers J d B ∧ Recovers J B d := by
  refine wideCode_of_select k P z h L R hk hu hp hl hr hg w fun hs hn => ?_
  have := hp
  exact N34_4.markedSelect k hk (by linarith) .right (w-z) P (wallData L R)
    (walls_ae k P z h L R hk hu hp hl hr) hs hn

end IGBlueprint.Lib.N34_3
