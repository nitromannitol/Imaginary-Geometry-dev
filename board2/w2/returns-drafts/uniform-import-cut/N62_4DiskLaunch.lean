import IGBlueprint.Lib.N62_4GraphCarrier
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N26_2Base

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N62_4
open N4_1 N6_3Nest

/-- The spherical realization of a finite analytic coordinate. -/
def diskLaunch (w : Word) (F : ℂ → ℂ) (arg : ℂ → ℝ) : Launch :=
  ⟨w,pt ∘ F ∘ value,arg⟩

theorem diskLaunch_coord (w : Word) (F : ℂ → ℂ) (arg : ℂ → ℝ) :
    localCoord (diskLaunch w F arg).embed=F := by rfl

/-- A regular symmetric disk coordinate restricts to the exact valid
concentric launch, including limits at the full closed outer half-disk. -/
theorem diskLaunch_valid {a b c : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) (hc : c<1)
    {w : Word} (hw : w.ready) {F : ℂ → ℂ} {arg : ℂ → ℝ}
    (h0 : F 0=0) (hF : ContinuousOn F (Metric.ball 0 1))
    (hI : InjOn F (Metric.ball 0 1)) (hd : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hH : MapsTo F (halfDisk 1) QuantumZipper.H) (harg : Lift (halfDisk 1) F arg)
    (hreal : ∀ x ∈ Icc (-c) c,(F (x:ℂ)).im=0)
    (hmono : StrictMonoOn (fun x : ℝ=>(F (x:ℂ)).re) (Icc (-c) c)) :
    let N := diskNest a b c
    let L := diskLaunch w F arg
    L.valid N ∧
    (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ QuantumZipper.Hbar ∧
      Tendsto (fun u=>pt (F u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) := by
  let N := diskNest a b c
  let L := diskLaunch w F arg
  have hc0 := ha.trans (hab.trans hbc)
  have hK : closure (onSphere N.outer.inside)=pt '' cdisk c := by
    change closure (onSphere (hCap c))=_
    rw [onSphere_hCap,closure_semi hc0]
  have hval : MapsTo value (closure (onSphere N.outer.inside)) (Metric.ball (0:ℂ) 1) := by
    rw [hK]
    rintro z ⟨x,hx,rfl⟩
    change x ∈ Metric.ball (0:ℂ) 1
    simpa [Metric.mem_ball,dist_zero_right] using hx.2.trans_lt hc
  have hfin : ∀ z∈closure (onSphere N.outer.inside),z≠pole := by
    rw [hK]
    rintro z ⟨x,hx,rfl⟩
    exact OnePoint.coe_ne_infty x
  have hV : ContinuousOn value (closure (onSphere N.outer.inside)) :=
    fun z hz=>(N4_5.continuousAt_value (hfin z hz)).continuousWithinAt
  have hD : points N.outer.inside=halfDisk c := (N26_2.isOpen_halfDisk c).interior_eq
  have hsub : halfDisk c ⊆ halfDisk 1 := fun z hz=>⟨hz.1,Metric.ball_subset_ball hc.le hz.2⟩
  have hsub' : halfDisk 1⊆Metric.ball (0:ℂ) 1 := fun z hz=>hz.2
  have hL : L.valid N := by
    refine ⟨hw,?_,?_,?_,?_,?_,?_,?_,hmono,?_⟩
    · change pt (F 0)=pt 0
      rw [h0]
    · exact OnePoint.continuous_coe.comp_continuousOn (hF.comp hV hval)
    · rw [hK]
      rintro z ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩ he
      apply congrArg pt
      apply hI
      · simpa [Metric.mem_ball,dist_zero_right] using hu.2.trans_lt hc
      · simpa [Metric.mem_ball,dist_zero_right] using hv.2.trans_lt hc
      · exact OnePoint.coe_injective he
    · change MapsTo L.embed (onSphere (hCap c)) half
      rw [onSphere_hCap]
      rintro z ⟨u,hu,rfl⟩
      exact ⟨F u,hH (hsub hu),rfl⟩
    · rintro ⟨z,hz,he⟩
      exact OnePoint.coe_ne_infty _ he
    · rw [diskLaunch_coord,hD]
      exact hd.mono (hsub.trans hsub')
    · rw [diskLaunch_coord,hD]
      exact ⟨harg.1.mono hsub,fun z hz=>harg.2 z (hsub hz)⟩
    · intro x hx
      change pt (F (x:ℂ))=pt (((F (x:ℂ)).re:ℝ):ℂ)
      congr 1
      apply Complex.ext <;> simp [hreal x hx]
  refine ⟨hL,?_⟩
  intro z hz
  have hz' := hval hz
  rw [hK] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  refine ⟨hu.1,?_⟩
  exact OnePoint.continuous_coe.continuousAt.tendsto.comp
    ((hF.continuousAt (Metric.isOpen_ball.mem_nhds hz')).tendsto.mono_left nhdsWithin_le_nhds)

/-- Mark clearance is Borel even as the original finite word varies. -/
theorem measurableSet_diskClear {X : Type} [MeasurableSpace X] {F : X → ℂ → ℂ}
    (hF : Measurable fun p : X × ℂ => F p.1 p.2) (c : ℝ) :
    MeasurableSet {p : Word × X | ∀ s,∀ y∈p.1.sites s,
      y∈Icc (F p.2 (-c:ℝ)).re (F p.2 (c:ℝ)).re → y=0} := by
  classical
  let E (s : Side) (i : ℕ) := {p : Word × X |
    let y := ((p.1.atSide s).getD i (0,0)).1
    y ∈ Icc (F p.2 (-c:ℝ)).re (F p.2 (c:ℝ)).re → y=0}
  have hE (s : Side) (i : ℕ) : MeasurableSet (E s i) := by
    have hy := (N42_1WordReads.measurable_getD s i).fst.comp (measurable_fst : Measurable (Prod.fst : Word × X → Word))
    have hL : Measurable fun p : Word × X => (F p.2 (-c:ℝ)).re := Complex.continuous_re.measurable.comp (hF.comp (measurable_snd.prodMk (measurable_const (a := ((-c:ℝ):ℂ)))))
    have hR : Measurable fun p : Word × X => (F p.2 (c:ℝ)).re := Complex.continuous_re.measurable.comp (hF.comp (measurable_snd.prodMk (measurable_const (a := ((c:ℝ):ℂ)))))
    have he : E s i={p | ¬(F p.2 (-c:ℝ)).re≤((p.1.atSide s).getD i (0,0)).1 ∨
      ¬((p.1.atSide s).getD i (0,0)).1≤(F p.2 (c:ℝ)).re ∨ ((p.1.atSide s).getD i (0,0)).1=0} := by
      ext p
      simp [E,imp_iff_not_or,not_and_or,or_assoc]
    rw [he]
    exact (measurableSet_le hL hy).compl.union ((measurableSet_le hy hR).compl.union (measurableSet_eq_fun hy measurable_const))
  have he : {p : Word × X | ∀ s,∀ y∈p.1.sites s,
      y∈Icc (F p.2 (-c:ℝ)).re (F p.2 (c:ℝ)).re → y=0}= (⋂ i,E .left i) ∩ (⋂ i,E .right i) := by
    ext p
    change (∀ s,∀ y∈p.1.sites s, _ → y=0) ↔ _
    have h (s : Side) : (∀ y∈p.1.sites s,y∈Icc (F p.2 (-c:ℝ)).re (F p.2 (c:ℝ)).re → y=0) ↔ ∀ i,p∈E s i := by
      constructor
      · intro h i
        change _ → _
        by_cases hi : i<(p.1.atSide s).length
        · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
          simp only [Option.getD_some]
          exact h _ ⟨_,List.getElem_mem hi⟩
        · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
          simp
      · intro h y hy hmem
        obtain ⟨r,hr⟩ := hy
        obtain ⟨i,hi⟩ := List.mem_iff_get.1 hr
        have h₁ := h i.val
        change _ → _ at h₁
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.2] at h₁
        simp only [Option.getD_some] at h₁
        rw [←List.get_eq_getElem,hi] at h₁
        exact h₁ hmem
    simp only [mem_inter_iff,mem_iInter,←h]
    exact ⟨fun ht=>⟨ht .left,ht .right⟩,fun ht s=>by cases s; exact ht.1; exact ht.2⟩
  rw [he]
  exact (MeasurableSet.iInter (hE .left)).inter (MeasurableSet.iInter (hE .right))

end IGBlueprint.Lib.N62_4
