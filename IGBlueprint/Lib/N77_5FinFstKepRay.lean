import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.N77_2FinPth
import IGBlueprint.Lib.N27_1HullRead

/-!
# Node 77.5, `KeepStep`: a change of a line after a time leaves the ray before this time unchanged

`follow`: if the line `f` is on the line `g` up to the time `T`, then it runs along `g`, without a change of the order.
`Rd A f c κ`: the capacity ray of `A` is the projection of the lift `f` in the clock `c`, and `κ` is the time of a level on `A`.
`Rd.keep`: two curves whose lifts agree up to a tip have the same initial piece at the level of this tip.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N77_5FinFst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N77_2Fin

/-- **A line which is on another line up to the time `T` runs along it.** -/
theorem follow {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {T : ℝ} (h : f '' Iic T ⊆ range g) :
    ∃ φ : ℝ → ℝ, ∀ t ≤ T, f t = g (φ t) ∧ f '' Iic t = g '' Iic (φ t) := by
  choose! φ hφ using fun t (ht : t ≤ T) => h (mem_image_of_mem f ht)
  have hfar : ∀ M : ℝ, ∃ m : ℝ, ∀ x, M ≤ x → m ≤ (g x).re := by
    intro M
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hg.hi.eventually_ge_atTop 0)
    obtain ⟨m,hm⟩ := (isCompact_Icc (a := M) (b := max M N)).bddBelow_image
      (f := fun x => (g x).re) (Complex.continuous_re.comp hg.cont).continuousOn
    refine ⟨min m 0,fun x hx => ?_⟩
    rcases le_total x (max M N) with h1 | h1
    · exact (min_le_left _ _).trans (hm ⟨x,⟨hx,h1⟩,rfl⟩)
    · exact (min_le_right _ _).trans (hN x ((le_max_right _ _).trans h1))
  have hfar' : ∀ M : ℝ, ∃ m : ℝ, ∀ x, x ≤ M → (g x).re ≤ m := by
    intro M
    obtain ⟨N,hN⟩ := eventually_atBot.1 (hg.lo.eventually_le_atBot 0)
    obtain ⟨m,hm⟩ := (isCompact_Icc (a := min M N) (b := M)).bddAbove_image
      (f := fun x => (g x).re) (Complex.continuous_re.comp hg.cont).continuousOn
    refine ⟨max m 0,fun x hx => ?_⟩
    rcases le_total (min M N) x with h1 | h1
    · exact (hm ⟨x,⟨h1,hx⟩,rfl⟩).trans (le_max_left _ _)
    · exact (hN x (h1.trans (min_le_right _ _))).trans (le_max_right _ _)
  -- the time runs to minus infinity
  have hlow : ∀ (M t : ℝ), t ≤ T → ∃ r ≤ t, φ r < M := by
    intro M t ht
    obtain ⟨m,hm⟩ := hfar M
    obtain ⟨r,h1,h2⟩ := ((hf.lo.eventually_lt_atBot m).and (eventually_le_atBot t)).exists
    refine ⟨r,h2,not_le.1 fun h3 => ?_⟩
    have h4 := hm _ h3
    rw [hφ r (h2.trans ht)] at h4
    exact absurd h1 (not_lt.2 h4)
  -- the time is continuous
  have hcont : ∀ a b, b ≤ T → ContinuousOn φ (Icc a b) := by
    intro a b hb
    obtain ⟨m,hm⟩ := (isCompact_Icc (a := a) (b := b)).bddBelow_image
      (f := fun x => (f x).re) (Complex.continuous_re.comp hf.cont).continuousOn
    obtain ⟨m',hm'⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
      (f := fun x => (f x).re) (Complex.continuous_re.comp hf.cont).continuousOn
    obtain ⟨p,hp⟩ := eventually_atBot.1 (hg.lo.eventually_lt_atBot m)
    obtain ⟨q,hq⟩ := eventually_atTop.1 (hg.hi.eventually_gt_atTop m')
    have hK : MapsTo φ (Icc a b) (Icc p q) := by
      intro t ht
      have e := hφ t (ht.2.trans hb)
      constructor
      · by_contra hn
        have h1 := hp _ (not_le.1 hn).le
        have h2 := hm ⟨t,ht,rfl⟩
        simp only [Function.comp_apply,e] at h1
        exact absurd h1 (not_lt.2 h2)
      · by_contra hn
        have h1 := hq _ (not_le.1 hn).le
        have h2 := hm' ⟨t,ht,rfl⟩
        simp only [Function.comp_apply,e] at h1
        exact absurd h1 (not_lt.2 h2)
    refine continuousOn_iff_isClosed.2 fun S hS => ⟨Icc a b ∩ f ⁻¹' (g '' (S ∩ Icc p q)),?_,?_⟩
    · exact isClosed_Icc.inter (((isCompact_Icc.inter_left hS).image hg.cont).isClosed.preimage hf.cont)
    · ext t
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨⟨h2,_,⟨h1,hK h2⟩,hφ t (h2.2.trans hb)⟩,h2⟩
      · rintro ⟨⟨-,x,hx,he⟩,h2⟩
        have : x = φ t := hg.inj (he.trans (hφ t (h2.2.trans hb)).symm)
        exact ⟨show φ t ∈ S from this ▸ hx.1,h2⟩
  have hinj : ∀ r ≤ T, ∀ t ≤ T, φ r = φ t → r = t := fun r hr t ht e =>
    hf.inj ((hφ r hr).symm.trans ((congrArg g e).trans (hφ t ht)))
  refine ⟨φ,fun t ht => ⟨(hφ t ht).symm,Subset.antisymm ?_ ?_⟩⟩
  · rintro _ ⟨r,hr,rfl⟩
    refine ⟨φ r,show φ r ≤ φ t from not_lt.1 fun hlt => ?_,hφ r (le_trans hr ht)⟩
    obtain ⟨r',h1,h2⟩ := hlow (φ t) r (le_trans hr ht)
    obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc h1 (hcont r' r (le_trans hr ht)) ⟨h2.le,hlt.le⟩
    have h3 := hinj x (hx.2.trans (le_trans hr ht)) t ht hxe
    have h4 : r = t := le_antisymm hr (h3 ▸ hx.2)
    rw [h4] at hlt
    exact lt_irrefl _ hlt
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨r',h1,h2⟩ := hlow x t ht
    obtain ⟨y,hy,rfl⟩ := intermediate_value_Icc h1 (hcont r' t ht) ⟨h2.le,hx⟩
    exact ⟨y,hy.2,(hφ y (hy.2.trans ht)).symm⟩

/-- The capacity of a trace is unique. -/
theorem cap_unique {e e' : PlaneRay} (h : e.generated) (h' : e'.generated) {s s' : ℝ} (ht : e.trace s = e'.trace s') : s = s' := by
  have h1 := (N24_5Ray.atTip_of_generated h s).1
  have h2 := (N24_5Ray.atTip_of_generated h' s').1
  rw [←ht] at h2
  exact N27_1.capacity_eq_of_reciprocalDisk h1 h2 (mem_insert _ _)

/-- **Two rays with the same path are equal.** -/
theorem ray_unique {e e' : PlaneRay} (h : e.generated) (h' : e'.generated) {κ κ' : ℝ → ℝ} (k : Kap e κ) (k' : Kap e' κ')
    (hp : e.path = e'.path) : e.η = e'.η := by
  funext s
  obtain ⟨s',hs⟩ := k'.onto _ (k.mem s)
  have h1 := k.part_eq s
  rw [hp,←hs,k'.part_eq] at h1
  have h2 := congrArg Curve.trace h1
  rw [trace_prefix h,trace_prefix h'] at h2
  have h3 := cap_unique h' h ((image_injective.2 OnePoint.coe_injective) h2)
  subst h3
  have h4 := k.run s'
  rw [hp,←hs,k'.run] at h4
  exact (OnePoint.coe_injective h4).symm

/-- The capacity ray of `A` over the lift `f`, its clock `c`, and the times `κ` of the levels on `A`. -/
structure Rd (A : Curve) (f : ℝ → ℂ) (c : ℝ ≃o ℝ) (κ : ℝ → ℝ) : Prop where
  gen : (coordinateRay A).generated
  kap : Kap (coordinateRay A) κ
  path : (coordinateRay A).path = A
  eta : ∀ t, (coordinateRay A).η t = Complex.exp (f (c t))

theorem exists_rd {a : Passage} {A : Curve} (h : Cuts a.pos) (hA : a.lifts A) : ∃ c κ, Rd A a.pos c κ := by
  obtain ⟨e,c,hB,-,hη,hp⟩ := stub_of_lift h hA
  obtain ⟨h1,h2,h3,-⟩ := hB.chosen hp
  obtain ⟨κ,hκ⟩ := exists_kap h1 h2
  obtain ⟨κ',hκ'⟩ := exists_kap hB.gen hB.top
  have e1 := ray_unique h1 hB.gen hκ hκ' (h3.trans hp.symm)
  exact ⟨c,κ,h1,hκ,h3,fun t => (congrFun e1 t).trans (hη t)⟩

namespace Rd
variable {A A' : Curve} {f f' : ℝ → ℂ} {c c' : ℝ ≃o ℝ} {κ κ' : ℝ → ℝ}

theorem cap (R : Rd A f c κ) (s : ℝ) : (coordinateRay A).capTime A s = κ s := by
  have := R.kap.capTime_eq s
  rwa [R.path] at this

theorem run (R : Rd A f c κ) (s : ℝ) : A.run (κ s) = pt (Complex.exp (f (c s))) := by
  have := R.kap.run s
  rwa [R.path,R.eta] at this

theorem run0 (R : Rd A f c κ) : A.run 0 = pt 0 := by have := R.kap.run0; rwa [R.path] at this

theorem run1 (R : Rd A f c κ) : A.run 1 = pole := by have := R.kap.run1; rwa [R.path] at this

theorem trace (R : Rd A f c κ) (s : ℝ) : (coordinateRay A).trace s = insert 0 (Complex.exp '' (f '' Iic (c s))) := by
  unfold PlaneRay.trace
  congr 1
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,⟨c t,c.monotone ht,rfl⟩,(R.eta t).symm⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨c.symm t,(c.symm_apply_le).2 ht,by rw [R.eta,c.apply_symm_apply]⟩

theorem finish (R : Rd A f c κ) (s : ℝ) : (orderedPrefix A s).finish = pt (Complex.exp (f (c s))) := by
  rw [←R.eta]; exact N27_1.PrefixState.finish_prefixTo R.gen s

/-- Every point of the lift up to the tip is on the stub. -/
theorem mem_stub (R : Rd A f c κ) {s t : ℝ} (ht : t ≤ c s) : pt (Complex.exp (f t)) ∈ (orderedPrefix A s).trace := by
  show _ ∈ ((coordinateRay A).prefixTo s).trace
  rw [trace_prefix R.gen,R.trace]
  exact ⟨_,Or.inr ⟨_,⟨t,ht,rfl⟩,rfl⟩,rfl⟩

/-- A visit of a point of the lift has a time of the lift. -/
theorem visit (R : Rd A f c κ) {x : ℝ} (hx : x ∈ unitInterval) {w : ℂ} (h : A.run x = pt (Complex.exp w)) :
    ∃ s, κ s = x ∧ Complex.exp (f (c s)) = Complex.exp w := by
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [R.run0] at h
    exact Complex.exp_ne_zero w (OnePoint.coe_injective h).symm
  have h1 : x ≠ 1 := by
    rintro rfl
    rw [R.run1] at h
    exact OnePoint.coe_ne_infty _ h.symm
  obtain ⟨s,rfl⟩ := R.kap.onto x ⟨lt_of_le_of_ne hx.1 (Ne.symm h0),lt_of_le_of_ne hx.2 h1⟩
  exact ⟨s,rfl,OnePoint.coe_injective ((R.run s).symm.trans h)⟩

/-- A tip whose lift is visited once is visited once. -/
theorem single (R : Rd A f c κ) {s : ℝ} (h : ∀ t, Complex.exp (f t) = Complex.exp (f (c s)) → t = c s) :
    A.times (pt (Complex.exp (f (c s)))) = {κ s} := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨s',rfl,h2⟩ := R.visit hx he
    rw [mem_singleton_iff,c.injective (h _ h2)]
  · rintro rfl
    exact ⟨⟨(R.kap.mem s).1.le,(R.kap.mem s).2.le⟩,R.run s⟩

theorem singleTip (R : Rd A f c κ) {s : ℝ} (h : ∀ t, Complex.exp (f t) = Complex.exp (f (c s)) → t = c s) :
    IGBlueprint.singleTip A s := by
  show A.times (pt ((coordinateRay A).η s)) = {(coordinateRay A).capTime A s}
  rw [R.eta,R.cap]
  exact R.single h

/-- **Two lifts which agree up to a tip have the same initial piece at the level of the tip.** -/
theorem keep (R : Rd A f c κ) (R' : Rd A' f' c' κ') (hf : ProperLine f) (hf' : ProperLine f') {s : ℝ}
    (h : f '' Iic (c s) ⊆ range f') : orderedPrefix A' s = orderedPrefix A s ∧ f' (c' s) = f (c s) ∧
      f '' Iic (c s) = f' '' Iic (c' s) := by
  obtain ⟨φ,hφ⟩ := follow hf hf' h
  have key : ∀ r ≤ s, c' r = φ (c r) := by
    intro r hr
    obtain ⟨h1,h2⟩ := hφ (c r) (c.monotone hr)
    have h3 : (coordinateRay A).trace r = (coordinateRay A').trace (c'.symm (φ (c r))) := by
      rw [R.trace,R'.trace,h2,c'.apply_symm_apply]
    have h4 := cap_unique R.gen R'.gen h3
    exact (c'.symm_apply_eq.1 h4.symm).symm
  refine ⟨?_,by rw [key s le_rfl]; exact (hφ _ le_rfl).1.symm,by rw [key s le_rfl]; exact (hφ _ le_rfl).2⟩
  show (coordinateRay A').prefixTo s = (coordinateRay A).prefixTo s
  refine N5_2.ofFun_congr fun x hx => ?_
  rcases hx.1.eq_or_lt with h2 | h2
  · simp [←h2]
  · have h3 : s+Real.log x ≤ s := by linarith [Real.log_nonpos hx.1 hx.2]
    simp only [not_le.2 h2,ite_false]
    rw [R.eta,R'.eta,key _ h3,(hφ _ (c.monotone h3)).1]

end Rd

end IGBlueprint.Lib.N77_5FinFst
