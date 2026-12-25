import IGBlueprint.Lib.N76_4Index
import IGBlueprint.Lib.N76_4Totals
import IGBlueprint.Lib.N76_4Reverse

/-! Node 76.4: the two wedges agree conformally on the common bead and across its seam.

A clock value strictly inside the two shore intervals of a bead is alone in its class of the seam
relation, and only that bead reaches it. So the bead, together with its seam arc there, is an open
set of the sphere (`overlap_open`), and `q ↦ -q⁻¹` in the bead coordinate, continued by the
reflection `u ↦ ℓ - u` of the clock, maps it to the same set of the other wedge. It is holomorphic
off the seam, hence everywhere, the seam being removable. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4Tr

open IGBlueprint.Lib.N76_4 IGBlueprint.Lib.N76_4Rigid IGBlueprint.Lib.N76_4Poisson

theorem clock_reach {c : ℝ → ℝ} (hc : ContinuousOn c (Ico 0 1)) (h0 : c 0 = 0)
    (htop : Tendsto c (𝓝[<] 1) atTop) {u : ℝ} (hu : 0 ≤ u) :
    ∃ v : unitInterval, v < 1 ∧ c v = u := by
  have h1 : ∀ᶠ b in 𝓝[<] (1:ℝ), u ≤ c b ∧ b ∈ Ioo (0:ℝ) 1 :=
    (htop.eventually_ge_atTop u).and (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨b, hub, hb⟩ := h1.exists
  obtain ⟨v, hv, e⟩ := intermediate_value_Icc hb.1.le
    (hc.mono fun y hy => ⟨hy.1, lt_of_le_of_lt hy.2 hb.2⟩) ⟨h0.symm ▸ hu, hub⟩
  have hv1 : v < 1 := lt_of_le_of_lt hv.2 hb.2
  exact ⟨⟨v, hv.1, hv1.le⟩, hv1, e⟩

/-! ## The shore lengths below and above one bead -/

section mass

variable {γ : ℝ} {D : BeadSequence}

theorem sideMass_le (s : Side) {S S' : Set ℝ} (h : S ⊆ S') :
    sideMass γ D s S ≤ sideMass γ D s S' := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : (D k).1 ∈ S
  · rw [if_pos hk, if_pos (h hk)]
  · rw [if_neg hk]; exact zero_le

theorem sideMass_add_bead (hd : WedgeData γ D) (s : Side) {S : Set ℝ} (n : ℕ)
    (h1 : Ioo 0 (D n).1 ⊆ S) (h2 : (D n).1 ∈ S) :
    sideMass γ D s (Ioo 0 (D n).1) + (D n).2.length γ s univ ≤ sideMass γ D s S := by
  unfold sideMass
  rw [← tsum_ite_eq n (fun _ => (D n).2.length γ s univ), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = n
  · subst hk
    rw [if_neg (fun h => lt_irrefl _ h.2), if_pos h2]
    simp
  · rw [if_neg hk, add_zero]
    by_cases h : (D k).1 ∈ Ioo 0 (D n).1
    · rw [if_pos h, if_pos (h1 h)]
    · rw [if_neg h]; exact zero_le

theorem sideMass_Ioc_ne_top (hd : WedgeData γ D) (s : Side) {t : ℝ} (ht : 0 < t) :
    sideMass γ D s (Ioc 0 t) ≠ ⊤ :=
  ne_top_of_le_ne_top (hd.finite (t+1) (by linarith) s).ne
    (sideMass_le s fun x hx => ⟨hx.1, by linarith [hx.2]⟩)

theorem massOn_le (hd : WedgeData γ D) (m : ℕ) (s : Side) (x : ℝ) :
    massOn γ D (Ioi 0) m s x ≤ sideMass γ D s (Ioc 0 (D m).1) := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [if_pos (show (D k).1 ∈ Ioi 0 from hd.pos k)]
  by_cases hk : k = m
  · subst hk
    rw [if_pos rfl, if_pos (show (D k).1 ∈ Ioc 0 (D k).1 from ⟨hd.pos k, le_rfl⟩)]
    exact measure_mono (subset_univ _)
  · rw [if_neg hk]
    by_cases h : (D k).1 < (D m).1
    · rw [if_pos h, if_pos (show (D k).1 ∈ Ioc 0 (D m).1 from ⟨hd.pos k, h.le⟩)]
    · rw [if_neg h, measure_empty]; exact zero_le

theorem le_massOn (hd : WedgeData γ D) (m : ℕ) (s : Side) (x : ℝ) :
    sideMass γ D s (Ioo 0 (D m).1) ≤ massOn γ D (Ioi 0) m s x := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases h : (D k).1 ∈ Ioo 0 (D m).1
  · have hk : k ≠ m := fun e => (e ▸ h.2).false
    rw [if_pos h, if_pos (show (D k).1 ∈ Ioi 0 from h.1), if_neg hk, if_pos h.2]
  · rw [if_neg h]; exact zero_le

theorem massOn_mono (m : ℕ) (s : Side) {x x' : ℝ} (h : x ≤ x') :
    massOn γ D (Ioi 0) m s x ≤ massOn γ D (Ioi 0) m s x' := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  split_ifs
  · exact measure_mono fun y (hy : sgn s y ≤ x) => le_trans hy h
  all_goals exact le_rfl

theorem massOn_ne_top (hd : WedgeData γ D) (m : ℕ) (s : Side) (x : ℝ) :
    massOn γ D (Ioi 0) m s x ≠ ⊤ :=
  ne_top_of_le_ne_top (sideMass_Ioc_ne_top hd s (hd.pos m)) (massOn_le hd m s x)

/-- The open shore interval of the bead `n` on the side `s`. -/
def shoreInt (γ : ℝ) (D : BeadSequence) (n : ℕ) (s : Side) : Set ℝ :=
  Ioo (sideMass γ D s (Ioo 0 (D n).1)).toReal
    ((sideMass γ D s (Ioo 0 (D n).1)).toReal + ((D n).2.length γ s univ).toReal)

theorem mem_span {n : ℕ} {u : ℝ} : u ∈ span γ D n ↔ ∀ s, u ∈ shoreInt γ D n s := Iff.rfl

theorem span_eq (γ : ℝ) (D : BeadSequence) (n : ℕ) :
    span γ D n = shoreInt γ D n .left ∩ shoreInt γ D n .right := by
  ext u
  exact ⟨fun h => ⟨h .left, h .right⟩, fun h s => by cases s; exacts [h.1, h.2]⟩

theorem span_open (γ : ℝ) (D : BeadSequence) (n : ℕ) : IsOpen (span γ D n) :=
  span_eq γ D n ▸ isOpen_Ioo.inter isOpen_Ioo

theorem span_pos {n : ℕ} {u : ℝ} (hu : u ∈ span γ D n) : 0 < u :=
  lt_of_le_of_lt ENNReal.toReal_nonneg (hu .left).1

theorem shore_top (hd : WedgeData γ D) (n : ℕ) (s : Side) :
    sideMass γ D s (Ioo 0 (D n).1) ≠ ⊤ ∧ (D n).2.length γ s univ ≠ ⊤ := by
  have h := ne_top_of_le_ne_top (sideMass_Ioc_ne_top hd s (hd.pos n))
    (sideMass_add_bead (γ := γ) hd s n Ioo_subset_Ioc_self ⟨hd.pos n, le_rfl⟩)
  exact ENNReal.add_ne_top.1 h

/-- A shore mass up to a time does not fall inside the shore interval of a bead. -/
theorem total_not_mem (hd : WedgeData γ D) (n m : ℕ) (s : Side) {K : Set ℝ}
    (hK : K = Ioo 0 (D m).1 ∨ K = Ioc 0 (D m).1) :
    (sideMass γ D s K).toReal ∉ shoreInt γ D n s := by
  intro hu
  have hdich : K ⊆ Ioo 0 (D n).1 ∨ (Ioo 0 (D n).1 ⊆ K ∧ (D n).1 ∈ K) := by
    rcases lt_trichotomy (D m).1 (D n).1 with h | h | h
    · left
      rcases hK with rfl | rfl
      · exact Ioo_subset_Ioo_right h.le
      · exact fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 h⟩
    · rcases hK with rfl | rfl
      · exact Or.inl (h ▸ Subset.rfl)
      · exact Or.inr (h ▸ ⟨Ioo_subset_Ioc_self, hd.pos m, le_rfl⟩)
    · right
      rcases hK with rfl | rfl
      · exact ⟨Ioo_subset_Ioo_right h.le, hd.pos n, h⟩
      · exact ⟨fun x hx => ⟨hx.1, (hx.2.trans h).le⟩, hd.pos n, h.le⟩
  have hKm : K ⊆ Ioc 0 (D m).1 := by
    rcases hK with rfl | rfl
    exacts [Ioo_subset_Ioc_self, Subset.rfl]
  have hKt := ne_top_of_le_ne_top (sideMass_Ioc_ne_top hd s (hd.pos m)) (sideMass_le (γ := γ) s hKm)
  obtain ⟨t1, t2⟩ := shore_top (γ := γ) hd n s
  rcases hdich with h | ⟨h1, h2⟩
  · exact absurd hu.1 (not_lt.2 (ENNReal.toReal_mono t1 (sideMass_le s h)))
  · have := ENNReal.toReal_mono hKt (sideMass_add_bead (γ := γ) hd s n h1 h2)
    rw [ENNReal.toReal_add t1 t2] at this
    exact absurd hu.2 (not_lt.2 this)

/-- Only the bead `n` reaches a clock value of its overlap. -/
theorem massOn_only (hd : WedgeData γ D) {n m : ℕ} {s : Side} {x u : ℝ} (hu : u ∈ span γ D n)
    (h : (massOn γ D (Ioi 0) m s x).toReal = u) : m = n := by
  by_contra hmn
  obtain ⟨t1, t2⟩ := shore_top (γ := γ) hd n s
  rcases lt_or_gt_of_ne (fun e => hmn (hd.times e)) with hlt | hlt
  · have h1 := (massOn_le hd m s x).trans
      (sideMass_le (γ := γ) (D := D) s (S' := Ioo 0 (D n).1)
        fun y hy => ⟨hy.1, lt_of_le_of_lt hy.2 hlt⟩)
    have := ENNReal.toReal_mono t1 h1
    exact absurd (hu s).1 (not_lt.2 (h ▸ this))
  · have h1 := (sideMass_add_bead (γ := γ) hd s n (S := Ioo 0 (D m).1)
      (Ioo_subset_Ioo_right hlt.le) ⟨hd.pos n, hlt⟩).trans (le_massOn hd m s x)
    have := ENNReal.toReal_mono (massOn_ne_top hd m s x) h1
    rw [ENNReal.toReal_add t1 t2] at this
    exact absurd (hu s).2 (not_lt.2 (h ▸ this))

end mass

/-! ## The bead and its seam arc as an open set -/

section chart

variable {γ : ℝ} {D : BeadSequence} {α : unitInterval → Sph} {c : ℝ → ℝ} {G : ℕ → Sph → Sph}

/-- A seam point with clock in the overlap is visited once. -/
theorem seam_alone (hd : WedgeData γ D) (h : WedgeChart γ D α c G) {n : ℕ} {s v : unitInterval}
    (hv : v < 1) (hc : c v ∈ span γ D n) (e : α s = α v) : s = v := by
  have hs : s < 1 := by
    refine lt_of_le_of_ne unitInterval.le_one' fun h1 => ?_
    rw [h1, (h.finish 1).2 rfl] at e
    exact hv.ne ((h.finish v).1 e.symm)
  have hrel : ∀ x y, seamRelation γ D (Ioi 0) x y → x ∉ span γ D n ∧ y ∉ span γ D n := by
    intro x y hxy
    have hC : IsClosed {z : ℝ × ℝ | z.1 ∉ shoreInt γ D n .left ∧ z.2 ∉ shoreInt γ D n .right} :=
      (isOpen_Ioo.isClosed_compl.preimage continuous_fst).inter
        (isOpen_Ioo.isClosed_compl.preimage continuous_snd)
    have h2 : (x, y) ∈ {z : ℝ × ℝ | z.1 ∉ shoreInt γ D n .left ∧ z.2 ∉ shoreInt γ D n .right} := by
      refine closure_minimal ?_ hC hxy
      rintro z ⟨m, _, rfl | rfl⟩
      · exact ⟨total_not_mem hd n m .left (Or.inl rfl), total_not_mem hd n m .right (Or.inl rfl)⟩
      · exact ⟨total_not_mem hd n m .left (Or.inr rfl), total_not_mem hd n m .right (Or.inr rfl)⟩
    exact ⟨fun hx => h2.1 (hx .left), fun hy => h2.2 (hy .right)⟩
  have heq : ∀ x y, Relation.EqvGen (seamRelation γ D (Ioi 0)) x y →
      x ∈ span γ D n ∨ y ∈ span γ D n → x = y := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      rintro (ha | hb)
      exacts [absurd ha (hrel a b hab).1, absurd hb (hrel a b hab).2]
    | refl a => exact fun _ => rfl
    | symm a b _ ih => exact fun h' => (ih h'.symm).symm
    | trans a b d _ _ ih1 ih2 =>
      rintro (ha | hd')
      · have e1 := ih1 (Or.inl ha)
        exact e1.trans (ih2 (Or.inl (e1 ▸ ha)))
      · have e2 := ih2 (Or.inr hd')
        exact (ih1 (Or.inr (e2.symm ▸ hd'))).trans e2
  have hcs := heq _ _ ((h.quot s v hs hv).1 e) (Or.inr hc)
  exact Subtype.ext (h.clock_mono.injOn ⟨s.2.1, hs⟩ ⟨v.2.1, hv⟩ hcs)

theorem overlap_open (hd : WedgeData γ D) (h : WedgeChart γ D α c G) (n : ℕ) :
    IsOpen (overlapNbhd (span γ D n) c α G n) := by
  have hpos : ∀ m, m ∈ {n | 0 < (D n).1} := hd.pos
  rw [isOpen_iff_mem_nhds]
  rintro z (hz | ⟨v, ⟨hv, hcv⟩, rfl⟩)
  · exact mem_of_superset ((h.pearls.opn n (hpos n)).mem_nhds hz) subset_union_left
  set B : Set unitInterval := {w | w < 1 ∧ c w ∈ span γ D n}ᶜ with hB
  have hBc : IsClosed B := by
    refine IsOpen.isClosed_compl ?_
    have h1 : ContinuousOn (fun w : unitInterval => c w) (Iio 1) :=
      h.clock_cont.comp continuous_subtype_val.continuousOn fun w hw => ⟨w.2.1, hw⟩
    exact h1.isOpen_inter_preimage isOpen_Iio (span_open γ D n)
  have hαB : IsClosed (α '' B) := (hBc.isCompact.image h.pearls.curve).isClosed
  have hvB : α v ∉ α '' B := by
    rintro ⟨w, hw, e⟩
    have := seam_alone hd h hv hcv e
    exact hw (this ▸ ⟨hv, hcv⟩)
  obtain ⟨z0, hz0⟩ : ∃ z0, pt z0 = α v := by
    have : α v ≠ pole := fun e => hv.ne ((h.finish v).1 e)
    exact OnePoint.ne_infty_iff_exists.1 this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hαB.isOpen_compl.preimage pt_continuous) z0
    (show pt z0 ∈ (α '' B)ᶜ from hz0.symm ▸ hvB)
  set V := pt '' Metric.ball z0 r with hV
  have hVo : IsOpen V := OnePoint.isOpen_image_coe.2 Metric.isOpen_ball
  have hVc : IsPreconnected V :=
    (convex_ball z0 r).isPreconnected.image pt pt_continuous.continuousOn
  have hvV : α v ∈ V := ⟨z0, Metric.mem_ball_self hr, hz0⟩
  have hVB : ∀ w, α w ∈ V → w < 1 ∧ c w ∈ span γ D n := by
    intro w ⟨y, hy, e⟩
    by_contra hw
    exact hball hy (e.symm ▸ mem_image_of_mem α hw)
  refine mem_of_superset (hVo.mem_nhds hvV) fun y hy => ?_
  by_cases hyα : y ∈ range α
  · obtain ⟨w, rfl⟩ := hyα
    exact Or.inr ⟨w, hVB w hy, rfl⟩
  obtain ⟨m, _, hm⟩ := h.pearls.cov y hyα
  suffices m = n from Or.inl (this ▸ hm)
  obtain ⟨q, hq, hqh, hqV⟩ : ∃ q ∈ closure half, q ∉ half ∧ G m q ∈ V := by
    by_cases hsub : V ⊆ G m '' closure half
    · obtain ⟨q, hq, e⟩ := hsub hvV
      exact ⟨q, hq, fun hqh => h.pearls.off m (hpos m) q hqh ⟨v, e.symm⟩, e.symm ▸ hvV⟩
    · obtain ⟨y', hy', hn'⟩ := not_subset.1 hsub
      exact near_bdry h.pearls hVc (hpos m) ⟨y, hy, hm⟩ ⟨y', hy', hn'⟩
  obtain ⟨U, hUo, hqU, hU⟩ := mem_nhdsWithin.1
    ((h.pearls.cont m (hpos m) q hq).preimage_mem_nhdsWithin (hVo.mem_nhds hqV))
  obtain ⟨_, hxU, x, hx, rfl⟩ := mem_closure_iff.1 (bdry_dense ⟨hq, hqh⟩) U hUo hqU
  have hxV : G m (pt (x:ℂ)) ∈ V := hU ⟨hxU, pt_closure_half (by simp)⟩
  obtain ⟨s, y', e⟩ := edge_surj (show x ≠ 0 from hx)
  obtain ⟨w, _, hw, hcw⟩ := h.bdry m s y'
  rw [e] at hw
  exact massOn_only hd (hVB w (hw ▸ hxV)).2 hcw.symm

/-- The two ends of a bead are not on the seam arc of its overlap. -/
theorem bead_end (hd : WedgeData γ D) (h : WedgeChart γ D α c G) (n : ℕ) {q : Sph}
    (hq : q = pt 0 ∨ q = pole) {v : unitInterval} (hv : v < 1) (hcv : c v ∈ span γ D n) :
    G n q ≠ α v := by
  intro heq
  have hpos : n ∈ {n | 0 < (D n).1} := hd.pos n
  have hcq : q ∈ closure half := by
    rcases hq with rfl | rfl
    exacts [pt_closure_half (by simp), pole_closure_half]
  have hcl : ∀ x : ℝ, pt (x:ℂ) ∈ closure half := fun x => pt_closure_half (by simp)
  -- points of the real line tending to `q` whose seam times stay away from `v`
  have key : ∀ (l : Filter ℝ) [l.NeBot] (p : ℝ → ℝ) (A : Set unitInterval), IsClosed A → v ∉ A →
      Tendsto (fun y => pt (p y : ℂ)) l (𝓝 q) → (∀ᶠ y in l, G n (pt (p y : ℂ)) ∈ α '' A) →
      False := by
    intro l _ p A hA hvA hlim hmem
    have h1 : Tendsto (fun y => G n (pt (p y : ℂ))) l (𝓝 (G n q)) :=
      (h.pearls.cont n hpos q hcq).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun y => hcl _⟩)
    obtain ⟨w, hw, e⟩ := (hA.isCompact.image h.pearls.curve).isClosed.mem_of_tendsto h1 hmem
    exact hvA (seam_alone hd h hv hcv (e.trans heq) ▸ hw)
  have hopen := span_open γ D n
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen _ hcv
  have hmem : ∀ u', |u' - c v| < δ → u' ∈ span γ D n := fun u' hu' =>
    hball (by rwa [Metric.mem_ball, Real.dist_eq])
  rcases hq with rfl | rfl
  · have hu' : c v - δ/2 ∈ span γ D n := hmem _ (by
      rw [show c v - δ/2 - c v = -(δ/2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    obtain ⟨y1, hy1⟩ := massOn_surj γ D hd n hu' .left
    obtain ⟨v1, hv1, hc1⟩ := clock_reach h.clock_cont h.clock_zero h.clock_top (span_pos hu').le
    have hlt : v1 < v := by
      refine lt_of_not_ge fun hle => ?_
      have := h.clock_mono.monotoneOn ⟨v.2.1, hv⟩ ⟨v1.2.1, hv1⟩ (show (v:ℝ) ≤ v1 from hle)
      rw [hc1] at this
      linarith
    refine key atBot (fun y => edge .left y) (Iic v1) isClosed_Iic (not_le.2 hlt) ?_ ?_
    · refine (pt_continuous.tendsto _).comp ?_
      have h0 := (Complex.continuous_ofReal.tendsto 0).comp
        ((by simpa using Real.tendsto_exp_atBot.neg) :
          Tendsto (fun y => -Real.exp y) atBot (𝓝 0))
      simpa [edge, sgn, Function.comp_def] using h0
    · filter_upwards [eventually_le_atBot y1] with y hy
      obtain ⟨w, hw1, hw, hcw⟩ := h.bdry n .left y
      refine ⟨w, ?_, hw.symm⟩
      have h2 := ENNReal.toReal_mono (massOn_ne_top hd n .left y1) (massOn_mono (γ := γ)
        (D := D) n .left hy)
      rw [← hcw, hy1, ENNReal.toReal_ofReal (span_pos hu').le] at h2
      refine (le_of_not_gt fun hlt' => ?_ : w ≤ v1)
      have := h.clock_mono ⟨v1.2.1, hv1⟩ ⟨w.2.1, hw1⟩ hlt'
      linarith
  · have hu' : c v + δ/2 ∈ span γ D n := hmem _ (by
      rw [show c v + δ/2 - c v = δ/2 by ring, abs_of_pos (by linarith)]
      linarith)
    obtain ⟨y1, hy1⟩ := massOn_surj γ D hd n hu' .right
    obtain ⟨v1, hv1, hc1⟩ := clock_reach h.clock_cont h.clock_zero h.clock_top (span_pos hu').le
    have hlt : v < v1 := by
      refine lt_of_not_ge fun hle => ?_
      have := h.clock_mono.monotoneOn ⟨v1.2.1, hv1⟩ ⟨v.2.1, hv⟩ (show (v1:ℝ) ≤ v from hle)
      rw [hc1] at this
      linarith
    refine key atTop (fun y => edge .right y) (Ici v1) isClosed_Ici (not_le.2 hlt) ?_ ?_
    · refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      simpa [edge, sgn, Complex.norm_exp_ofReal] using Real.tendsto_exp_atTop
    · filter_upwards [eventually_ge_atTop y1] with y hy
      obtain ⟨w, hw1, hw, hcw⟩ := h.bdry n .right y
      refine ⟨w, ?_, hw.symm⟩
      have h2 := ENNReal.toReal_mono (massOn_ne_top hd n .right y) (massOn_mono (γ := γ)
        (D := D) n .right hy)
      rw [← hcw, hy1, ENNReal.toReal_ofReal (span_pos hu').le] at h2
      refine (le_of_not_gt fun hlt' => ?_ : v1 ≤ w)
      have := h.clock_mono ⟨w.2.1, hw1⟩ ⟨v1.2.1, hv1⟩ hlt'
      linarith

/-- The overlap lies in the closed bead. -/
theorem overlap_sub (hd : WedgeData γ D) (h : WedgeChart γ D α c G) (n : ℕ) :
    overlapNbhd (span γ D n) c α G n ⊆ G n '' closure half := by
  rintro z (hz | ⟨v, ⟨hv, hcv⟩, rfl⟩)
  · exact image_mono subset_closure hz
  obtain ⟨x, hx⟩ := massOn_surj γ D hd n hcv .left
  obtain ⟨w, hw1, hw, hcw⟩ := h.bdry n .left x
  rw [hx, ENNReal.toReal_ofReal (span_pos hcv).le] at hcw
  have : w = v := Subtype.ext (h.clock_mono.injOn ⟨w.2.1, hw1⟩ ⟨v.2.1, hv⟩ hcw)
  exact ⟨_, pt_closure_half (by simp), this ▸ hw⟩

end chart

section ends

variable {γ : ℝ} {D : BeadSequence} {α : unitInterval → Sph} {c : ℝ → ℝ} {G : ℕ → Sph → Sph}

theorem ends_not_mem (hd : WedgeData γ D) (h : WedgeChart γ D α c G) (n : ℕ) {J : Set ℝ}
    (hJ : ∀ u ∈ J, 0 < u) :
    pt 0 ∉ overlapNbhd J c α G n ∧ pole ∉ overlapNbhd J c α G n := by
  have hn : n ∈ {n | 0 < (D n).1} := hd.pos n
  have off : ∀ q ∈ half, G n q ∉ range α := h.pearls.off n hn
  have h1 : α 1 = pole := (h.finish 1).2 rfl
  constructor
  · rintro (⟨q, hq, e⟩ | ⟨v, ⟨hv1, hvJ⟩, e⟩)
    · exact off q hq ⟨0, by rw [e, h.start]⟩
    · have hv0 : (0:ℝ) < v := by
        refine lt_of_le_of_ne v.2.1 fun e0 => ?_
        have h2 := hJ _ hvJ
        rw [← e0, h.clock_zero] at h2
        exact lt_irrefl 0 h2
      obtain ⟨p, _, _, hp, _⟩ := h.lift
      rw [hp v ⟨hv0, hv1⟩] at e
      exact Complex.exp_ne_zero _ (pt_injective e)
  · rintro (⟨q, hq, e⟩ | ⟨v, ⟨hv1, _⟩, e⟩)
    · exact off q hq ⟨1, by rw [e, h1]⟩
    · exact hv1.ne ((h.finish v).1 e)

end ends

/-- The image of an open set by an injective holomorphic function is open, and the inverse is
holomorphic there. -/
theorem inverse_holo {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) : IsOpen (g '' s) ∧ DifferentiableOn ℂ (Function.invFunOn g s) (g '' s) := by
  have key : ∀ w ∈ s, g '' s ∈ 𝓝 (g w) ∧
      DifferentiableAt ℂ (Function.invFunOn g s) (g w) := by
    intro w hw
    have hd : HasStrictDerivAt g (deriv g w) w := (hg.analyticAt (hs.mem_nhds hw)).hasStrictDerivAt
    have hne : deriv g w ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hs hg hi hw
    have hrw : Function.invFunOn g s (g w) = w := hi.leftInvOn_invFunOn hw
    have hU : g '' s ∈ 𝓝 (g w) := by
      rw [← hd.map_nhds_eq hne]; exact image_mem_map (hs.mem_nhds hw)
    refine ⟨hU, ?_⟩
    have hc : ContinuousAt (Function.invFunOn g s) (g w) := by
      rw [ContinuousAt, hrw, ← hd.map_nhds_eq hne, tendsto_map'_iff]
      refine tendsto_id.congr' ?_
      filter_upwards [hs.mem_nhds hw] with a ha using (hi.leftInvOn_invFunOn ha).symm
    refine (HasDerivAt.of_local_left_inverse (f := g) (f' := deriv g w) hc ?_ hne ?_).differentiableAt
    · rw [hrw]; exact hd.hasDerivAt
    · filter_upwards [hU] with a ha using Function.invFunOn_eq ha
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (key w hw).1
  · rintro _ ⟨w, hw, rfl⟩
    exact (key w hw).2.differentiableWithinAt

theorem exchange_twice (q : Sph) : exchange (exchange q) = q :=
  IGBlueprint.Lib.N3_2.exchange_exchange q

end IGBlueprint.Lib.N76_4Tr

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Rigid IGBlueprint.Lib.N76_4Poisson IGBlueprint.Lib.N76_4Tr

theorem transition (γ ℓ : ℝ)
    (D1 : BeadSequence) (hd1 : WedgeData γ D1) (α1 : unitInterval → Sph) (c1 : ℝ → ℝ)
    (G1 : ℕ → Sph → Sph) (h1 : WedgeChart γ D1 α1 c1 G1) (hl1 : LocRem (pt ⁻¹' range α1))
    (D2 : BeadSequence) (hd2 : WedgeData γ D2) (α2 : unitInterval → Sph) (c2 : ℝ → ℝ)
    (G2 : ℕ → Sph → Sph) (h2 : WedgeChart γ D2 α2 c2 G2) (n1 n2 : ℕ)
    (hrefl : ∀ s x, massOn γ D2 (Ioi 0) n2 s.opp (-x) =
      ENNReal.ofReal ℓ - massOn γ D1 (Ioi 0) n1 s x)
    (hspan : span γ D2 n2 = (fun u => ℓ - u) ⁻¹' span γ D1 n1) :
    ∃ T : Sph → Sph, Transition ℓ (span γ D1 n1) c1 α1 G1 n1 (span γ D2 n2) c2 α2 G2 n2 T := by
  have hp1 : n1 ∈ {n | 0 < (D1 n).1} := hd1.pos n1
  have hp2 : n2 ∈ {n | 0 < (D2 n).1} := hd2.pos n2
  set J := span γ D1 n1 with hJ
  set J' := span γ D2 n2 with hJ'
  set O1 := overlapNbhd J c1 α1 G1 n1 with hO1
  have hmemJ' : ∀ u, u ∈ J → ℓ - u ∈ J' := fun u hu => by
    rw [hspan, mem_preimage, sub_sub_cancel]; exact hu
  have hmemJ : ∀ u, u ∈ J' → ℓ - u ∈ J := fun u hu => by rwa [hspan] at hu
  have hW : ∀ v : unitInterval, ∃ w : unitInterval, c1 v ∈ J → w < 1 ∧ c2 w = ℓ - c1 v := by
    intro v
    by_cases hv : c1 v ∈ J
    · obtain ⟨w, hw⟩ := clock_reach h2.clock_cont h2.clock_zero h2.clock_top
        (span_pos (hmemJ' _ hv)).le
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose W hW using hW
  let T : Sph → Sph := fun z =>
    if h : ∃ q ∈ half, G1 n1 q = z then G2 n2 (exchange h.choose)
    else if h' : ∃ v : unitInterval, v < 1 ∧ c1 v ∈ J ∧ α1 v = z then α2 (W h'.choose) else z
  have bead : ∀ q ∈ half, T (G1 n1 q) = G2 n2 (exchange q) := by
    intro q hq
    have h : ∃ q' ∈ half, G1 n1 q' = G1 n1 q := ⟨q, hq, rfl⟩
    simp only [T, dif_pos h]
    rw [h1.pearls.inj n1 hp1 h.choose_spec.1 hq h.choose_spec.2]
  have seam : ∀ v w : unitInterval, v < 1 → w < 1 → c1 v ∈ J → c2 w = ℓ - c1 v →
      T (α1 v) = α2 w := by
    intro v w hv hw hcv hcw
    have hn : ¬ ∃ q ∈ half, G1 n1 q = α1 v := fun ⟨q, hq, e⟩ =>
      h1.pearls.off n1 hp1 q hq ⟨v, e.symm⟩
    have h : ∃ v' : unitInterval, v' < 1 ∧ c1 v' ∈ J ∧ α1 v' = α1 v := ⟨v, hv, hcv, rfl⟩
    simp only [T, dif_neg hn, dif_pos h]
    have e := seam_alone hd1 h1 hv hcv h.choose_spec.2.2
    rw [e]
    congr 1
    obtain ⟨hw1, hw2⟩ := hW v hcv
    exact Subtype.ext (h2.clock_mono.injOn ⟨(W v).2.1, hw1⟩ ⟨w.2.1, hw⟩ (hw2.trans hcw.symm))
  -- on the closed bead `T` is the map of the other bead
  have closed : ∀ q ∈ closure half, G1 n1 q ∈ O1 → T (G1 n1 q) = G2 n2 (exchange q) := by
    intro q hq hO
    by_cases hqh : q ∈ half
    · exact bead q hqh
    obtain ⟨v, ⟨hv, hcv⟩, e⟩ : G1 n1 q ∈ α1 '' {v | v < 1 ∧ c1 v ∈ J} := by
      rcases hO with ⟨q', hq', e⟩ | h
      · exact absurd (h1.pearls.bdry n1 hp1 q hq hqh) (e ▸ h1.pearls.off n1 hp1 q' hq')
      · exact h
    rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
    · exact absurd e.symm (bead_end hd1 h1 n1 (Or.inr rfl) hv hcv)
    have hx : x ≠ 0 := fun hx => bead_end hd1 h1 n1 (q := pt (x:ℂ)) (Or.inl (by simp [hx]))
      hv hcv e.symm
    obtain ⟨s, y, ey⟩ := edge_surj hx
    obtain ⟨v', hv', hb, hcb⟩ := h1.bdry n1 s y
    rw [ey] at hb
    have ev : v' = v := seam_alone hd1 h1 hv hcv (hb.symm.trans e.symm)
    rw [ev] at hcb
    obtain ⟨w, hw, hb2, hcb2⟩ := h2.bdry n2 s.opp (-y)
    have hle : 0 ≤ ℓ - c1 v := (span_pos (hmemJ' _ hcv)).le
    rw [hrefl, ENNReal.toReal_sub_of_le, ENNReal.toReal_ofReal, ← hcb] at hcb2
    rotate_left
    · exact le_of_lt (by linarith [span_pos hcv])
    · rw [← ENNReal.ofReal_toReal (massOn_ne_top hd1 n1 s y), ← hcb]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · exact ENNReal.ofReal_ne_top
    have hexq : exchange (pt (x:ℂ)) = pt ((edge s.opp (-y) : ℝ) : ℂ) := by
      rw [exchange_pt_ne (by exact_mod_cast hx)]
      congr 1
      have : edge s.opp (-y) = -x⁻¹ := by
        rw [← ey]; cases s <;> simp [edge, sgn, Side.opp, Real.exp_neg]
      rw [this]; push_cast; rfl
    rw [← e, hexq, hb2]
    exact seam v w hv hw hcv hcb2
  have maps : MapsTo T O1 (overlapNbhd J' c2 α2 G2 n2) := by
    rintro z (⟨q, hq, rfl⟩ | ⟨v, ⟨hv, hcv⟩, rfl⟩)
    · rw [bead q hq]
      exact Or.inl ⟨_, IGBlueprint.Lib.N17_2Raw.mapsTo_exchange_half hq, rfl⟩
    · obtain ⟨hw1, hw2⟩ := hW v hcv
      rw [seam v (W v) hv hw1 hcv hw2]
      exact Or.inr ⟨_, ⟨hw1, hw2 ▸ hmemJ' _ hcv⟩, rfl⟩
  have inj : InjOn T O1 := by
    have mixed : ∀ q ∈ half, ∀ v : unitInterval, v < 1 → c1 v ∈ J → T (G1 n1 q) ≠ T (α1 v) := by
      intro q hq v hv hcv e
      obtain ⟨hw1, hw2⟩ := hW v hcv
      rw [bead q hq, seam v (W v) hv hw1 hcv hw2] at e
      exact h2.pearls.off n2 hp2 _ (IGBlueprint.Lib.N17_2Raw.mapsTo_exchange_half hq) ⟨_, e.symm⟩
    rintro a (⟨q, hq, rfl⟩ | ⟨v, ⟨hv, hcv⟩, rfl⟩) b (⟨q', hq', rfl⟩ | ⟨v', ⟨hv', hcv'⟩, rfl⟩) e
    · rw [bead q hq, bead q' hq'] at e
      have := h2.pearls.inj n2 hp2 (IGBlueprint.Lib.N17_2Raw.mapsTo_exchange_half hq)
        (IGBlueprint.Lib.N17_2Raw.mapsTo_exchange_half hq') e
      rw [← exchange_twice q, this, exchange_twice]
    · exact absurd e (mixed q hq v' hv' hcv')
    · exact absurd e.symm (mixed q' hq' v hv hcv)
    · obtain ⟨hw1, hw2⟩ := hW v hcv
      obtain ⟨hw1', hw2'⟩ := hW v' hcv'
      rw [seam v (W v) hv hw1 hcv hw2, seam v' (W v') hv' hw1' hcv' hw2'] at e
      have eW : W v = W v' :=
        (seam_alone hd2 h2 hw1' (hw2' ▸ hmemJ' _ hcv') e)
      have : c1 v = c1 v' := by
        have := congrArg (fun w : unitInterval => c2 w) eW
        simp only [hw2, hw2'] at this
        linarith
      rw [show v = v' from Subtype.ext
        (h1.clock_mono.injOn ⟨v.2.1, hv⟩ ⟨v'.2.1, hv'⟩ this)]
  have surj : SurjOn T O1 (overlapNbhd J' c2 α2 G2 n2) := by
    rintro z (⟨q, hq, rfl⟩ | ⟨w, ⟨hw, hcw⟩, rfl⟩)
    · have hq' := IGBlueprint.Lib.N17_2Raw.mapsTo_exchange_half hq
      refine ⟨G1 n1 (exchange q), Or.inl ⟨_, hq', rfl⟩, ?_⟩
      rw [bead _ hq', exchange_twice]
    · have hcv := hmemJ _ hcw
      obtain ⟨v, hv, e⟩ := clock_reach h1.clock_cont h1.clock_zero h1.clock_top (span_pos hcv).le
      rw [← e] at hcv
      refine ⟨α1 v, Or.inr ⟨v, ⟨hv, hcv⟩, rfl⟩, seam v w hv hw hcv ?_⟩
      rw [e, sub_sub_cancel]
  have open1 : IsOpen O1 := overlap_open hd1 h1 n1
  have cont : ContinuousOn T O1 := by
    refine fun z hz => ContinuousAt.continuousWithinAt ?_
    obtain ⟨N, hN, hNc, hNO⟩ := exists_mem_nhds_isClosed_subset (open1.mem_nhds hz)
    set K := closure half ∩ G1 n1 ⁻¹' N with hK
    have hKc : IsCompact K :=
      ((h1.pearls.cont n1 hp1).preimage_isClosed_of_isClosed isClosed_closure hNc).isCompact
    have himg : G1 n1 '' K = N := by
      refine Subset.antisymm (image_subset_iff.2 inter_subset_right) fun y hy => ?_
      obtain ⟨q, hq, e⟩ := overlap_sub hd1 h1 n1 (hNO hy)
      exact ⟨q, ⟨hq, show G1 n1 q ∈ N from e.symm ▸ hy⟩, e⟩
    have hcomp : ContinuousOn (T ∘ G1 n1) K := by
      have h3 : ContinuousOn (G2 n2 ∘ exchange) K :=
        (h2.pearls.cont n2 hp2).comp IGBlueprint.Lib.N17_2Rev.continuous_exchange.continuousOn
          fun q hq => IGBlueprint.Lib.N17_2Raw.mapsTo_exchange hq.1
      exact h3.congr fun q hq => closed q hq.1 (hNO hq.2)
    have := contOn_image hKc ((h1.pearls.cont n1 hp1).mono inter_subset_left) hcomp
    rw [himg] at this
    exact this.continuousAt hN
  have notpole : ∀ z ∈ O1, T z ≠ pole := by
    intro z hz e
    have h3 := maps hz
    rw [e] at h3
    exact (ends_not_mem hd2 h2 n2 fun u hu => span_pos hu).2 h3
  refine ⟨T, open1, overlap_open hd2 h2 n2, ⟨maps, inj, surj⟩, cont, bead, seam, fun z hz =>
    ⟨notpole _ hz, ?_⟩⟩
  set O := pt ⁻¹' O1 with hO
  have hOo : IsOpen O := open1.preimage pt_continuous
  set f : ℂ → ℂ := fun z => value (T (pt z)) with hf
  have hpt : ∀ y ∈ O, pt (f y) = T (pt y) := by
    intro y hy
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (notpole _ hy)
    show pt (value (T (pt y))) = T (pt y)
    rw [← hw]; rfl
  have hfc : ContinuousOn f O := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    have h3 : ContinuousAt (fun y => T (pt y)) y :=
      (cont.continuousAt (open1.mem_nhds hy)).comp (f := pt) pt_continuous.continuousAt
    have h4 : ContinuousAt value (T (pt y)) := by
      rw [← hpt y hy, show pt (f y) = ((f y : ℂ) : Sph) from rfl, OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact ContinuousAt.comp (g := value) (f := fun y => T (pt y)) h4 h3
  have hfi : InjOn f O := by
    intro a ha b hb e
    refine pt_injective (inj ha hb ?_)
    rw [← hpt a ha, ← hpt b hb, e]
  have han : ∀ y ∈ O, y ∉ pt ⁻¹' range α1 → AnalyticAt ℂ f y := by
    intro y hy hyα
    obtain ⟨g1, hg1, e1⟩ := h1.holo n1
    obtain ⟨g2, hg2, e2⟩ := h2.holo n2
    have hmem : ∀ w ∈ QuantumZipper.H, pt w ∈ half := fun w hw => pt_half.2 hw
    have hgi : InjOn g1 QuantumZipper.H := by
      intro a ha b hb e
      refine pt_injective (h1.pearls.inj n1 hp1 (hmem a ha) (hmem b hb) ?_)
      rw [e1 a ha, e1 b hb, e]
    have hHo : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
    obtain ⟨hUo, hrd⟩ := inverse_holo hHo hg1 hgi
    have hyU : y ∈ g1 '' QuantumZipper.H := by
      rcases hy with ⟨q, hq, e⟩ | ⟨v, _, e⟩
      · obtain ⟨w, hw, rfl⟩ := hq
        exact ⟨w, hw, pt_injective ((e1 w hw).symm.trans e)⟩
      · exact absurd ⟨v, e⟩ hyα
    set r := Function.invFunOn g1 QuantumZipper.H with hr
    have hrH : MapsTo r (g1 '' QuantumZipper.H) QuantumZipper.H :=
      fun a ha => Function.invFunOn_mem ha
    have hex : ∀ w ∈ QuantumZipper.H, -w⁻¹ ∈ QuantumZipper.H := by
      intro w hw
      have h0 : 0 < w.im := hw
      show 0 < (-w⁻¹).im
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos h0 (Complex.normSq_pos.2 fun h => by simp [h] at h0)
    have hgd : DifferentiableOn ℂ (fun a => g2 (-(r a)⁻¹)) (g1 '' QuantumZipper.H) := by
      refine hg2.comp ?_ fun a ha => hex _ (hrH ha)
      refine (hrd.inv fun a ha => ?_).neg
      intro h0
      have h3 : 0 < (r a).im := hrH ha
      simp [h0] at h3
    refine (hgd.analyticAt (hUo.mem_nhds hyU)).congr ?_
    filter_upwards [hUo.mem_nhds hyU] with a ha
    have h3 : g1 (r a) = a := Function.invFunOn_eq ha
    have h4 : r a ∈ QuantumZipper.H := hrH ha
    have h5 : (r a) ≠ 0 := fun h0 => by
      have h6 : 0 < (r a).im := h4
      simp [h0] at h6
    show g2 (-(r a)⁻¹) = value (T (pt a))
    conv_rhs => rw [← h3, ← e1 _ h4, bead _ (hmem _ h4), exchange_pt_ne h5, e2 _ (hex _ h4)]
    rfl
  exact (hl1 O f hOo hfc hfi han).differentiableAt (hOo.mem_nhds hz)

end IGBlueprint.Lib.N76_4
