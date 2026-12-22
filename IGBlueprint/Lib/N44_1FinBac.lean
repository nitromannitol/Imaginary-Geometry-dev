import IGBlueprint.Lib.N44_1FinDefs
import IGBlueprint.Lib.N9_4FinCnjA
import IGBlueprint.Lib.N9_8D

/-!
# Node 44.1: the past at a seed gives the two arms

`backStep`. The two arms of a seed form one arc through the seed. The frontier of the past gives the part of the arc in the
half-plane, and its closure is the whole arc (`arm_closure`: an arm has no interval on the line, because it misses the rational
points). An arc with a marked interior point has only two arms from that point (`arms_unique`), and their ends on the two rays
give the colours.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N44_1Fin

namespace BacAux

open IGBlueprint

local notation "𝕀" => unitInterval

/-- Two simple curves with one trace and one start have one end. -/
theorem arc_end {c d : Curve} (hc : c.Simple) (hd : d.Simple) (ht : c.trace = d.trace) (h0 : c.start = d.start) :
    c.finish = d.finish := by
  have hci := N7_1C.injective_rep hc
  have hdi := N7_1C.injective_rep hd
  have hr : range c.rep = range d.rep := by rw [← N7_1C.trace_eq_range, ← N7_1C.trace_eq_range, ht]
  have hex : ∀ u, ∃ v, d.rep v = c.rep u := fun u => by
    have : c.rep u ∈ range d.rep := hr ▸ mem_range_self u
    exact this
  choose φ hφ using hex
  have hφc : Continuous φ := by
    rw [(d.rep.continuous.isClosedEmbedding hdi).isEmbedding.continuous_iff, show d.rep ∘ φ = c.rep from funext hφ]
    exact c.rep.continuous
  have hφi : Function.Injective φ := fun a b hab => hci (by rw [← hφ a, ← hφ b, hab])
  have hφ0 : φ 0 = 0 := hdi (by rw [hφ, N7_1C.rep_zero, N7_1C.rep_zero]; exact h0)
  have hm : StrictMono φ := Continuous.strictMono_of_inj_boundedOrder hφc (by
    show φ 0 ≤ φ 1
    rw [hφ0]; exact unitInterval.nonneg') hφi
  have hφ1 : φ 1 = 1 := by
    have : d.rep 1 ∈ range c.rep := hr ▸ mem_range_self 1
    obtain ⟨a, ha⟩ := this
    have h1 : φ a = 1 := hdi (by rw [hφ, ha])
    exact le_antisymm unitInterval.le_one' (h1.symm.le.trans (hm.monotone unitInterval.le_one'))
  show c.run 1 = d.run 1
  rw [← N7_1C.rep_one, ← N7_1C.rep_one, ← hφ, hφ1]

theorem simple_same {c d : Curve} (hc : c.Simple) (hd : d.Simple) (ht : c.trace = d.trace) (h0 : c.start = d.start) : c = d :=
  N9_4Fin.simple_eq hc hd ht h0 (arc_end hc hd ht h0)

/-- A simple curve from the common point of two closed sets which meet only there stays in one of them. -/
theorem one_side {c : Curve} (hc : c.Simple) {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∩ B = {c.start})
    (h : c.trace ⊆ A ∪ B) : c.trace ⊆ A ∨ c.trace ⊆ B := by
  have hp : c.start ∈ A ∩ B := hAB ▸ mem_singleton _
  have hS : IsPreconnected (c.run '' Ioc 0 1) := isPreconnected_Ioc.image _ (N17_2Window.continuous_run c).continuousOn
  have hsub : c.run '' Ioc 0 1 ⊆ A ∪ B := (image_mono Ioc_subset_Icc_self).trans h
  have hins : ∀ C : Set Sph, c.start ∈ C → c.run '' Ioc 0 1 ⊆ C → c.trace ⊆ C := by
    rintro C h1 h2 _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h3 | h3
    · rw [← h3]; exact h1
    · exact h2 ⟨t, ⟨h3, ht.2⟩, rfl⟩
  by_cases h1 : (c.run '' Ioc 0 1 ∩ A).Nonempty
  · by_cases h2 : (c.run '' Ioc 0 1 ∩ B).Nonempty
    · obtain ⟨x, ⟨t, ht, rfl⟩, hx⟩ := isPreconnected_closed_iff.1 hS A B hA hB hsub h1 h2
      rw [hAB] at hx
      exact absurd (hc ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ hx) ht.1.ne'
    · exact Or.inl (hins A hp.1 fun x hx => (hsub hx).resolve_right fun h3 => h2 ⟨x, hx, h3⟩)
  · exact Or.inr (hins B hp.2 fun x hx => (hsub hx).resolve_left fun h3 => h1 ⟨x, hx, h3⟩)

/-- **The two arms of an arc from a marked point.** -/
theorem arms_unique {l r l' r' : Curve} (hl : l.Simple) (hr : r.Simple) (hl' : l'.Simple) (hr' : r'.Simple) {p : Sph}
    (el : l.start = p) (er : r.start = p) (el' : l'.start = p) (er' : r'.start = p) (h : l.trace ∩ r.trace = {p})
    (h' : l'.trace ∩ r'.trace = {p}) (hu : l.trace ∪ r.trace = l'.trace ∪ r'.trace) (hne : l'.finish ≠ r.finish) :
    l = l' ∧ r = r' := by
  have tr : ∀ c : Curve, c.finish ∈ c.trace := fun c => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have fin : ∀ c : Curve, c.Simple → c.start = p → ¬ c.trace ⊆ {p} := fun c hc hs h1 => by
    have h2 : c.finish = p := h1 (tr c)
    exact zero_ne_one (hc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (hs.trans h2.symm))
  have hpl' : p ∈ l'.trace := (h'.symm ▸ mem_singleton p : p ∈ l'.trace ∩ r'.trace).1
  have hpr' : p ∈ r'.trace := (h'.symm ▸ mem_singleton p : p ∈ l'.trace ∩ r'.trace).2
  have s1 := one_side hl' (N9_8.isClosed_trace l) (N9_8.isClosed_trace r) (by rw [h, el']) (hu ▸ subset_union_left)
  have s2 := one_side hr' (N9_8.isClosed_trace l) (N9_8.isClosed_trace r) (by rw [h, er']) (hu ▸ subset_union_right)
  have hl0 : l.trace ⊆ l'.trace ∪ r'.trace := hu ▸ subset_union_left
  have hr0 : r.trace ⊆ l'.trace ∪ r'.trace := hu ▸ subset_union_right
  rcases s1 with s1 | s1
  · have s3 : r'.trace ⊆ r.trace := s2.resolve_left fun s2 => fin r hr er (h ▸ subset_inter (hr0.trans (union_subset s1 s2)) Subset.rfl)
    have e1 : l.trace = l'.trace := Subset.antisymm (fun x hx => (hl0 hx).elim id fun h1 => by
      have : x ∈ l.trace ∩ r.trace := ⟨hx, s3 h1⟩
      rw [h] at this
      rw [mem_singleton_iff.1 this]; exact hpl') s1
    have e2 : r.trace = r'.trace := Subset.antisymm (fun x hx => (hr0 hx).elim (fun h1 => by
      have : x ∈ l.trace ∩ r.trace := ⟨s1 h1, hx⟩
      rw [h] at this
      rw [mem_singleton_iff.1 this]; exact hpr') id) s3
    exact ⟨simple_same hl hl' e1 (el.trans el'.symm), simple_same hr hr' e2 (er.trans er'.symm)⟩
  · have s3 : r'.trace ⊆ l.trace := s2.resolve_right fun s2 => fin l hl el (h ▸ subset_inter Subset.rfl (hl0.trans (union_subset s1 s2)))
    have e1 : r.trace = l'.trace := Subset.antisymm (fun x hx => (hr0 hx).elim id fun h1 => by
      have : x ∈ l.trace ∩ r.trace := ⟨s3 h1, hx⟩
      rw [h] at this
      rw [mem_singleton_iff.1 this]; exact hpl') s1
    exact absurd (arc_end hr hl' e1 (er.trans el'.symm)).symm hne

/-- A curve which misses the rational points of the line has no interval on the line. -/
theorem no_interval {c : Curve} (hc : c.Simple) (hq : ∀ q : ℚ, realPt q ∉ c.trace) {A : Set ℝ} (h : c.openTrace ⊆ half ∪ realPt '' A)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : ∃ t ∈ Ioo u v, c.run t ∈ half := by
  by_contra hno
  push Not at hno
  obtain ⟨s, hs1, hs2⟩ := exists_between huv
  obtain ⟨t, ht1, ht2⟩ := exists_between hs2
  have hI : ∀ w ∈ Icc s t, w ∈ Ioo u v := fun w hw => ⟨hs1.trans_le hw.1, hw.2.trans_lt ht2⟩
  have hR : ∀ w ∈ Icc s t, ∃ x : ℝ, realPt x = c.run w := fun w hw => by
    have h1 := hI w hw
    obtain ⟨x, -, hx⟩ := (h ⟨w, ⟨hu.trans_lt h1.1, h1.2.trans_le hv⟩, rfl⟩).resolve_left (hno w h1)
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hR s ⟨le_rfl, ht1.le⟩
  obtain ⟨y, hy⟩ := hR t ⟨ht1.le, le_rfl⟩
  have hin : ∀ w ∈ Icc s t, w ∈ unitInterval := fun w hw => ⟨hu.trans (hI w hw).1.le, (hI w hw).2.le.trans hv⟩
  have hxy : x ≠ y := fun e => ht1.ne (hc (hin s ⟨le_rfl, ht1.le⟩) (hin t ⟨ht1.le, le_rfl⟩) (by rw [← hx, ← hy, e]))
  -- a rational point between them
  have key : ∀ q : ℚ, ∀ a b : ℝ, realPt a ∈ c.run '' Icc s t → realPt b ∈ c.run '' Icc s t → a < q → (q : ℝ) < b → False := by
    intro q a b ha hb haq hqb
    have hS : IsPreconnected (c.run '' Icc s t) := isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn
    have o1 : IsOpen (pt '' {z : ℂ | z.re < q}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_re continuous_const)
    have o2 : IsOpen (pt '' {z : ℂ | (q : ℝ) < z.re}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
    obtain ⟨_, -, ⟨z, hz, rfl⟩, ⟨w, hw, e⟩⟩ := hS _ _ o1 o2 (by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨m, hm⟩ := hR w hw
      rcases lt_trichotomy m q with h1 | h1 | h1
      · exact Or.inl ⟨m, by simpa using h1, hm⟩
      · exact absurd ⟨w, hin w hw, by rw [← hm, h1]⟩ (hq q)
      · exact Or.inr ⟨m, by simpa using h1, hm⟩) ⟨_, ha, a, by simpa using haq, rfl⟩ ⟨_, hb, b, by simpa using hqb, rfl⟩
    have : w = z := OnePoint.coe_injective e
    subst this
    exact lt_asymm (show w.re < q from hz) hw
  have m1 : realPt x ∈ c.run '' Icc s t := hx ▸ ⟨s, ⟨le_rfl, ht1.le⟩, rfl⟩
  have m2 : realPt y ∈ c.run '' Icc s t := hy ▸ ⟨t, ⟨ht1.le, le_rfl⟩, rfl⟩
  rcases hxy.lt_or_gt with h1 | h1
  · obtain ⟨q, h2, h3⟩ := exists_rat_btwn h1
    exact key q x y m1 m2 h2 h3
  · obtain ⟨q, h2, h3⟩ := exists_rat_btwn h1
    exact key q y x m2 m1 h2 h3

/-- **An arm is the closure of its part in the half-plane.** -/
theorem arm_closure {c : Curve} (hc : c.Simple) (hq : ∀ q : ℚ, realPt q ∉ c.trace) {A : Set ℝ}
    (h : c.openTrace ⊆ half ∪ realPt '' A) : closure (half ∩ c.trace) = c.trace := by
  refine Subset.antisymm (closure_minimal inter_subset_right (N9_8.isClosed_trace c)) ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_closure_iff_nhds]
  intro O hO
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run c).continuousAt.preimage_mem_nhds hO)
  have h2 : max 0 (t - δ) < min 1 (t + δ) :=
    max_lt (lt_min one_pos (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  obtain ⟨s, hs, h3⟩ := no_interval hc hq h (le_max_left _ _) h2 (min_le_left _ _)
  have h4 := (max_lt_iff.1 hs.1)
  have h5 := (lt_min_iff.1 hs.2)
  refine ⟨c.run s, h1 ?_, h3, ⟨s, ⟨h4.1.le, h5.1.le⟩, rfl⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [h4.2, h5.2]

theorem ray_disj {x y : Sph} (hx : x ∈ Side.left.physicalRay) (hy : y ∈ Side.right.physicalRay) : x ≠ y := by
  rintro rfl
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, e⟩ := hy
  have e' : b = a := Complex.ofReal_injective (OnePoint.coe_injective e)
  subst e'
  have h1 : 0 < (-1 : ℝ) * b := ha
  have h2 : 0 < (1 : ℝ) * b := hb
  linarith

/-- The two arms of a seed as one closed set. -/
theorem legs_cut {z : SeedList} {a : Side → ℕ → Curve} (h : Legs z a) (i : ℕ) :
    closure (half ∩ ((a .left i).trace ∪ (a .right i).trace)) = (a .left i).trace ∪ (a .right i).trace := by
  rw [inter_union_distrib_left, closure_union]
  rw [arm_closure (h.simple _ _) (h.rough _ _) (h.inside _ _), arm_closure (h.simple _ _) (h.rough _ _) (h.inside _ _)]

theorem legs_cross {z : SeedList} {a : Side → ℕ → Curve} (h : Legs z a) (i : ℕ) :
    (a .left i).trace ∩ (a .right i).trace = {pt (z i)} := by
  have := h.cross .left i i
  rwa [ite_eq_left rfl] at this

end BacAux

open BacAux in
/-- **The past at a seed gives the arms.** -/
theorem backStep : BackStep := by
  intro z a a' c ha ha' hf hf'
  have key : ∀ i, a .left i = a' .left i ∧ a .right i = a' .right i := fun i => by
    have h1 := (hf.past i).2.2
    have h2 := (hf'.past i).2.2
    refine arms_unique (ha.simple _ _) (ha.simple _ _) (ha'.simple _ _) (ha'.simple _ _) (ha.start _ _) (ha.start _ _)
      (ha'.start _ _) (ha'.start _ _) (legs_cross ha i) (legs_cross ha' i) ?_ (ray_disj (ha'.finish _ _) (ha.finish _ _))
    rw [← legs_cut ha, ← legs_cut ha', ← h1, ← h2]
  funext s i
  cases s
  exacts [(key i).1, (key i).2]

end IGBlueprint.Lib.N44_1Fin
