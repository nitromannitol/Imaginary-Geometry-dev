import IGBlueprint.Lib.N77_5FinFstKepLen
import IGBlueprint.Lib.N77_5FinFstKepTim
import IGBlueprint.Lib.N77_5FinFstSwp

/-!
# Node 77.5, `KeepStep`: a change of the chords between cuts off the stubs keeps the retained data

The lifts `b`, `b₁` of the two curves agree up to the first tip and from the second tip on (`sides`): in a lens without a cut the chords are
equal, and in a lens with a cut the cut is not on the stubs, so it comes after all points of the first stub and before all points of the
second one. The rays, the tips, the outer times and the number of turns are then read on the lifts (`N77_5FinFstKepRay`, `N77_5FinFstKepTim`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin

/-- **The two lifts agree on both stubs.** -/
theorem sides {Y : Curve} {ι : Type} {L : ι → Lens} (hF : Fam Y L) {X X₁ : Curve} (hX : Ordered (X,Y)) (hX₁ : Ordered (X₁,Y))
    {w : Data} {F : Finset ι} {c : ι → Disc × Disc} (hout : ∀ i ∉ F, ch Y (L i) X₁ = ch Y (L i) X)
    (hin : ∀ i ∈ F, isCut (c i) (ch Y (L i) X) ∧ isCut (c i) (ch Y (L i) X₁) ∧ ends (c i) (ch Y (L i) X₁) = ends (c i) (ch Y (L i) X) ∧
      offStubs (L i) w (ch Y (L i) X) ((ch Y (L i) X).firstTime (c i).1.set) (lastT (ch Y (L i) X) (c i).2.set)) {T T' : ℝ}
    (hT : ∀ t ≤ T, pt (Complex.exp ((relativeLift (heldLift Y) X).pos t)) ∈ w.1.trace)
    (hT' : ∀ t, T' ≤ t → pt (Complex.exp ((relativeLift (heldLift Y) X).pos t)) ∈ (outS w).trace) :
    (relativeLift (heldLift Y) X).pos '' Iic T ⊆ range (relativeLift (heldLift Y) X₁).pos ∧
      (relativeLift (heldLift Y) X).pos '' Ici T' ⊆ range (relativeLift (heldLift Y) X₁).pos := by
  have ho := ord_lifts hX
  have hc := core_of_ordered ho
  have hc₁ := core_of_ordered (ord_lifts hX₁)
  have tr := (N77_5Second.triple_of ho).1
  choose τ hτ using fun i => exists_cl hc (hF.inc i).1
  choose τ₁ hτ₁ using fun i => exists_cl hc₁ (hF.inc i).1
  have cut : ∀ i ∈ F, let Z := ch Y (L i) X
      Z.firstTime (c i).1.set ∈ Icc (0 : ℝ) 1 ∧ lastT Z (c i).2.set ∈ Icc (0 : ℝ) 1 ∧
      Z.run (Z.firstTime (c i).1.set) ∈ half ∧ Z.run (lastT Z (c i).2.set) ∈ half ∧
      expPacked ((L i).chart (Z.run (Z.firstTime (c i).1.set))) ∉ w.1.trace ∧
      expPacked ((L i).chart (Z.run (lastT Z (c i).2.set))) ∉ (outS w).trace := by
    intro i hi Z
    obtain ⟨⟨h1,h2,h3⟩,-,-,h4⟩ := hin i hi
    have c1 := (disc_compact (c i).1).isClosed
    have c2 := (disc_compact (c i).2).isClosed
    have m1 : Z.firstTime (c i).1.set ∈ Icc (0 : ℝ) 1 := N15_4Fin.ft_mem _ Z
    have m2 : lastT Z (c i).2.set ∈ Icc (0 : ℝ) 1 := ⟨lastT_nonneg _ _,lastT_le _ _⟩
    have r1 := disc_half _ (N27_4.run_firstTime_mem c1 (h3.trans_le m2.2))
    have r2 := disc_half _ (lastT_mem c2 h2)
    exact ⟨m1,m2,r1,r2,fun h => Set.disjoint_left.1 h4 ⟨_,⟨⟨_,⟨le_rfl,h3.le⟩,rfl⟩,r1⟩,rfl⟩ (Or.inl h),
      fun h => Set.disjoint_left.1 h4 ⟨_,⟨⟨_,⟨h3.le,le_rfl⟩,rfl⟩,r2⟩,rfl⟩ (Or.inr h)⟩
  have m₁ : ∀ i, (ch Y (L i) X₁).firstTime (c i).1.set ∈ Icc (0 : ℝ) 1 := fun i => N15_4Fin.ft_mem _ _
  have m₂ : ∀ i, lastT (ch Y (L i) X₁) (c i).2.set ∈ Icc (0 : ℝ) 1 := fun i => ⟨lastT_nonneg _ _,lastT_le _ _⟩
  refine ⟨agree tr hc₁.lg hF.all (by rw [interior_Iic,closure_Iio]) fun t ht i hti => ?_,
    agree tr hc₁.lg hF.all (by rw [interior_Ici,closure_Ioi]) fun t ht i hti => ?_⟩
  · by_cases hi : i ∈ F
    · obtain ⟨h1,-,h3,-,h5,-⟩ := cut i hi
      exact key_low (hτ i) (hτ₁ i) (Lin.lift_ok hc (hF.inc i).1) hT h1 (m₁ i) h3 h5 (congrArg Prod.fst (hin i hi).2.2.1) ht hti
    · exact key_eq (hτ i) (hτ₁ i) (hout i hi) hti
  · by_cases hi : i ∈ F
    · obtain ⟨-,h2,-,h4,-,h6⟩ := cut i hi
      exact key_high (hτ i) (hτ₁ i) (Lin.lift_ok hc (hF.inc i).1) hT' h2 (m₂ i) h4 h6 (congrArg Prod.snd (hin i hi).2.2.1) ht hti
    · exact key_eq (hτ i) (hτ₁ i) (hout i hi) hti

/-- **A change of the chords between cuts off the stubs keeps the retained data.** -/
theorem keepStep : KeepStep := by
  intro Y ι _ L hF X X₁ s t hX hX₁ hs h1 h2 F c hout hin
  have ho := ord_lifts hX.ord
  have ho₁ := ord_lifts hX₁.ord
  have hc := core_of_ordered ho
  have hc₁ := core_of_ordered ho₁
  obtain ⟨u,κ,R⟩ := exists_rd (Lin.cuts_right hc) ho.2.1
  obtain ⟨u₁,κ₁,R₁⟩ := exists_rd (Lin.cuts_right hc₁) ho₁.2.1
  obtain ⟨v,δ,N⟩ := exists_rd (a := ng (relativeLift (heldLift Y) X)) (cuts_neg hc) (ng_lifts ho.2.1)
  obtain ⟨v₁,δ₁,N₁⟩ := exists_rd (a := ng (relativeLift (heldLift Y) X₁)) (cuts_neg hc₁) (ng_lifts ho₁.2.1)
  obtain ⟨y,κY,RY⟩ := exists_rd (cuts_left hc) ho.1
  obtain ⟨S1,S2⟩ := sides hF hX.ord hX₁.ord (T := u s) (T' := -(v t)) hout hin (fun r hr => R.mem_stub hr) fun r hr => by
    show _ ∈ (invertedReverse (orderedPrefix (invertedReverse X) t)).trace
    rw [trace_inv]
    refine ⟨_,N.mem_stub (t := -r) (by linarith),?_⟩
    rw [invert_exp]
    simp only [ng,ngl,neg_neg]
  have S2' : ngl (relativeLift (heldLift Y) X).pos '' Iic (v t) ⊆ range (ngl (relativeLift (heldLift Y) X₁).pos) := by
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨q,hq⟩ := S2 ⟨-r,show -(v t) ≤ -r from neg_le_neg hr,rfl⟩
    exact ⟨-q,by simp only [ngl,neg_neg,hq]⟩
  obtain ⟨P1,E1,-⟩ := R.keep R₁ hc.lg hc₁.lg S1
  obtain ⟨P2,E2,I2⟩ := N.keep N₁ (proper_ngl hc.lg) (proper_ngl hc₁.lg) S2'
  have E2' : (relativeLift (heldLift Y) X₁).pos (-(v₁ t)) = (relativeLift (heldLift Y) X).pos (-(v t)) := neg_injective E2
  -- the tips are not on the second path
  have offY : ∀ {z : ℂ}, pt (Complex.exp z) ∉ Y.trace → ∀ r, Complex.exp z ≠ Complex.exp ((heldLift Y).pos r) := by
    rintro z hz r he
    refine hz ⟨κY (y.symm r),⟨(RY.kap.mem _).1.le,(RY.kap.mem _).2.le⟩,?_⟩
    rw [RY.run,y.apply_symm_apply,he]
  have o1 := offY (z := (relativeLift (heldLift Y) X).pos (u s)) (R.finish s ▸ h1)
  have o2 := offY (z := (relativeLift (heldLift Y) X).pos (-(v t))) (by
    have h3 : (outS (retainedPair X s t)).start = pt (Complex.exp ((relativeLift (heldLift Y) X).pos (-(v t)))) := by
      show (invertedReverse (orderedPrefix (invertedReverse X) t)).start = _
      rw [start_inv,N.finish,invert_exp]
      simp only [ng,ngl,neg_neg]
    exact h3 ▸ h2)
  have a1 := fun x => once hc₁ (t := u₁ s) (t' := x) (by rw [E1]; exact o1)
  have a2 := fun x => once hc₁ (t := -(v₁ t)) (t' := x) (by rw [E2']; exact o2)
  -- the outer times
  have O := R.outer N (t := t) fun x => once hc o2
  have O₁ := R₁.outer N₁ (t := t) a2
  have lt : u s < -(v t) := by
    have h3 := hs.2.2
    rw [R.cap,O,R.kap.mono.lt_iff_lt] at h3
    exact (OrderIso.lt_symm_apply u).1 h3
  -- the first tip of the new curve is before the second one
  have lt₁ : u₁ s < -(v₁ t) := by
    by_contra hn
    have h3 : ngl (relativeLift (heldLift Y) X₁).pos (-(u₁ s)) ∈ ngl (relativeLift (heldLift Y) X₁).pos '' Iic (v₁ t) :=
      ⟨_,show -(u₁ s) ≤ v₁ t by linarith [not_lt.1 hn],rfl⟩
    obtain ⟨q,hq,he⟩ := (show _ = _ from I2).symm ▸ h3
    have h4 : (relativeLift (heldLift Y) X).pos (-q) = (relativeLift (heldLift Y) X).pos (u s) := by
      have h5 := neg_injective he
      rw [neg_neg] at h5
      exact h5.trans E1
    have h5 := hc.lg.inj h4
    have h6 : q ≤ v t := hq
    linarith
  refine ⟨⟨R₁.singleTip a1,N₁.singleTip fun x hx => ?_,?_⟩,?_⟩
  · have h3 : Complex.exp ((relativeLift (heldLift Y) X₁).pos (-x)) = Complex.exp ((relativeLift (heldLift Y) X₁).pos (-(v₁ t))) := by
      have h4 : Complex.exp (-(relativeLift (heldLift Y) X₁).pos (-x)) = Complex.exp (-(relativeLift (heldLift Y) X₁).pos (-(v₁ t))) := hx
      rwa [Complex.exp_neg,Complex.exp_neg,inv_inj] at h4
    exact neg_injective (a2 _ h3)
  · rw [R₁.cap,O₁]
    exact R₁.kap.mono ((OrderIso.lt_symm_apply u₁).2 lt₁)
  · show (orderedPrefix X₁ s,orderedPrefix (invertedReverse X₁) t,middleTurns X₁ ((coordinateRay X₁).capTime X₁ s) (outerTime X₁ t)) =
      (orderedPrefix X s,orderedPrefix (invertedReverse X) t,middleTurns X ((coordinateRay X).capTime X s) (outerTime X t))
    rw [P1,P2,R.cap,R₁.cap,O,O₁,R.turns hc.lg.cont,R₁.turns hc₁.lg.cont,u.apply_symm_apply,u₁.apply_symm_apply,E1,E2']

end IGBlueprint.Lib.N77_5FinFst
