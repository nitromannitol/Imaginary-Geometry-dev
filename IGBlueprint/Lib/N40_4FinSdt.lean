import IGBlueprint.Lib.N40_4FinRdt
import IGBlueprint.Lib.N42_4FinFlw
import IGBlueprint.Lib.N40_4FinQAsm

/-!
# Node 40.4: the past determines the step

`Eqs c c'`: two states agree up to the field. `step_det`: if two such states, each with a sound strand, do a step which does not end
the program, and the pasts after the step have the same trace, then the cut times are the same and the states after the step agree up to the
field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg Geo)
open IGBlueprint.Lib.N42_4Fin (Sound pnt cta live_step strand_int point_new)

/-- Two injective curves with the same image and start have the same end. -/
theorem ends_same {f g : ℝ≥0 → ℂ} {t t' : ℝ≥0} (hf : ContinuousOn f (Icc 0 t)) (hg : ContinuousOn g (Icc 0 t'))
    (hi : InjOn f (Icc 0 t)) (hi' : InjOn g (Icc 0 t')) (h : f '' Icc 0 t = g '' Icc 0 t') (h0 : f 0 = g 0) : f t = g t' := by
  have hm : ∀ r ∈ Icc 0 t, ∃ s ∈ Icc 0 t', g s = f r := fun r hr => by
    have : f r ∈ g '' Icc 0 t' := h ▸ mem_image_of_mem f hr
    exact this
  choose! φ h1 h2 using hm
  have hc : ContinuousOn φ (Icc 0 t) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨f ⁻¹' (g '' (Icc 0 t' ∩ C)) ∩ Icc 0 t, ?_, ?_⟩
    · exact hf.preimage_isClosed_of_isClosed isClosed_Icc ((isCompact_Icc.inter_right hC).image_of_continuousOn (hg.mono inter_subset_left)).isClosed |>
        fun h => by rwa [inter_comm]
    · ext r
      constructor
      · rintro ⟨a, b⟩
        exact ⟨⟨⟨φ r, ⟨h1 r b, a⟩, h2 r b⟩, b⟩, b⟩
      · rintro ⟨⟨⟨s, ⟨a, a'⟩, b⟩, -⟩, c⟩
        refine ⟨?_, c⟩
        show φ r ∈ C
        rwa [hi' (h1 r c) a ((h2 r c).trans b.symm)]
  have hj : InjOn φ (Icc 0 t) := fun r hr s hs e => hi hr hs (by rw [← h2 r hr, ← h2 s hs, e])
  have z : (0 : ℝ≥0) ∈ Icc 0 t := ⟨le_rfl, zero_le⟩
  have z' : t ∈ Icc 0 t := ⟨zero_le, le_rfl⟩
  have φ0 : φ 0 = 0 := hi' (h1 0 z) ⟨le_rfl, zero_le⟩ ((h2 0 z).trans h0)
  obtain ⟨s, hs, e⟩ : g t' ∈ f '' Icc 0 t := h ▸ mem_image_of_mem g ⟨zero_le, le_rfl⟩
  have e1 : φ s = t' := hi' (h1 s hs) ⟨zero_le, le_rfl⟩ ((h2 s hs).trans e)
  have hmo : MonotoneOn φ (Icc 0 t) := by
    rcases hc.strictMonoOn_of_injOn_Icc' zero_le hj with h | h
    · exact h.monotoneOn
    · intro x hx y hy hxy
      have : ∀ x ∈ Icc 0 t, φ x = 0 := fun x hx => le_antisymm (by rw [← φ0]; exact h.antitoneOn z hx hx.1) zero_le
      rw [this x hx, this y hy]
  have e2 : φ t = t' := le_antisymm (h1 t z').2 (by rw [← e1]; exact hmo hs z' hs.2)
  rw [← h2 t z', e2]

structure Eqs (c c' : SwitchState) : Prop where
  chart : c.chart = c'.chart
  w : c.w = c'.w
  past : c.past = c'.past
  last : c.last = c'.last
  record : c.record = c'.record

variable {k : ℝ} {c c' : SwitchState} {i : Switch}

theorem Eqs.turn (E : Eqs c c') (θ : ℝ) : c.turn k θ = c'.turn k θ := by
  unfold SwitchState.turn; rw [E.w, E.last]

theorem chart_back {f : SphereMap} {q : Curve} (S : Geo f q) {z y : ℂ} (hz : z ∈ H) (hy : 0 ≤ y.im) (e : f (pt y) = f (pt z)) : y = z := by
  have hn := S.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rcases eq_or_lt_of_le hy with h | h
  · exfalso
    have hy' : y = (y.re : ℂ) := Complex.ext rfl (by simpa using h.symm)
    rw [← e] at hn
    by_cases h0 : y.re = 0
    · rw [hy', h0, Complex.ofReal_zero, S.tip] at hn
      exact hn.2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · have : ∃ s : Side, y.re ∈ s.ray := by
        rcases lt_or_gt_of_ne h0 with h | h
        · exact ⟨.left, by show 0 < Side.sign .left * y.re; simp only [Side.sign]; linarith⟩
        · exact ⟨.right, by show 0 < Side.sign .right * y.re; simp only [Side.sign]; linarith⟩
      obtain ⟨s, hs⟩ := this
      rw [hy'] at hn
      rcases S.bd s _ hs with h1 | ⟨v, -, h1⟩
      · exact hn.2 h1
      · have h2 := hn.1
        rw [show f (pt ((y.re : ℝ) : ℂ)) = realPt v from h1] at h2
        obtain ⟨u, hu, hu'⟩ := h2
        have : u = (v : ℂ) := OnePoint.coe_injective hu'
        rw [this] at hu
        exact absurd hu (by simp [H, QuantumZipper.H])
  · have h1 := S.inj ⟨y, h, rfl⟩ ⟨z, hz, rfl⟩ e
    exact OnePoint.coe_injective h1

theorem pts_sub (E : Eqs c c') {w w' : Word} {a a' : Stage} (S : Geo c.chart c.past) (ha : Reg w a) (ha' : Reg w' a')
    {t t' : ℝ≥0} (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (ht' : (t' : ℝ≥0∞) ≤ a'.life)
    (h : c.past.trace ∪ (fun r => c.chart (pt (a.η r))) '' Iic t ⊆ c'.past.trace ∪ (fun r => c'.chart (pt (a'.η r))) '' Iic t') :
    a.η '' Icc 0 t ⊆ a'.η '' Icc 0 t' := by
  have hcl : IsClosed (a'.η '' Icc 0 t') := (isCompact_Icc.image_of_continuousOn ha'.cont.continuousOn).isClosed
  have h1 : {r | r ∈ Icc 0 t ∧ a.η r ∈ H} ⊆ a.η ⁻¹' (a'.η '' Icc 0 t') := by
    rintro r ⟨hr, hH⟩
    have hn := point_new S hH
    rcases h (Or.inr ⟨r, hr.2, rfl⟩) with h2 | ⟨r', hr', e⟩
    · rw [← E.past] at h2; exact absurd h2 hn.2
    · refine ⟨r', ⟨zero_le, hr'⟩, ?_⟩
      have e : c.chart (pt (a'.η r')) = c.chart (pt (a.η r)) := by
        have e' : c'.chart (pt (a'.η r')) = c.chart (pt (a.η r)) := e
        rwa [← E.chart] at e'
      exact chart_back S hH (ha'.gen.2.1 r' ((ENNReal.coe_le_coe.2 hr').trans ht')) e
  have h2 : Icc 0 t ⊆ closure {r | r ∈ Icc 0 t ∧ a.η r ∈ H} := by
    intro r hr
    refine mem_closure_iff.2 fun U hU hrU => ?_
    have h3 : r ∈ closure (Ioo 0 t) := by rw [closure_Ioo h0.ne]; exact hr
    obtain ⟨s, hs, hs'⟩ := mem_closure_iff.1 h3 U hU hrU
    obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds ((hU.inter isOpen_Ioo).mem_nhds ⟨hs, hs'⟩) ⟨0, hs'.1⟩
    obtain ⟨v, hv, hv'⟩ := strand_int ha hl ((ENNReal.coe_le_coe.2 hs'.2.le).trans ht)
    have h4 := hl' ⟨hv.1, hv.2.le⟩
    exact ⟨v, h4.1, ⟨h4.2.1.le, h4.2.2.le⟩, hv'⟩
  rintro _ ⟨r, hr, rfl⟩
  exact closure_minimal h1 (hcl.preimage ha.cont) (h2 hr)

/-- Equal readings give equal cuts. -/
theorem cut_same (E : Eqs c c') {w : Word} (g : Reg w (c.strand k i.1)) (g' : Reg w (c'.strand k i.1)) {t : ℝ≥0}
    (h6 : (c.strand k i.1).readAt t = (c'.strand k i.1).readAt t) (t1 : N40_1Fin.tm c k i = t) (t2 : N40_1Fin.tm c' k i = t) :
    Eqs (N40_1Fin.cut c k i) (N40_1Fin.cut c' k i) := by
  have s1 := stopped_same h6
  obtain ⟨-, s2, s3⟩ := kd_stop g.cont g'.cont g.fr.1 g'.fr.1 (s := t) (t := t) (by rw [s1])
  have s4 : ∀ θ, (c.strand k i.1).reword θ t = (c'.strand k i.1).reword θ t := fun θ => by
    unfold Stage.readAt at h6
    simp only [Prod.mk.injEq] at h6
    have q1 : (c.strand k i.1).W t = (c'.strand k i.1).W t := by
      have := congrFun h6.1 t
      simpa only [Function.comp_apply, min_self] using this
    have q2 : ∀ s i', (c.strand k i.1).V s i' t = (c'.strand k i.1).V s i' t := fun s i' => by
      have := congrFun (congrFun (congrFun h6.2.1 s) i') t
      simpa only [Function.comp_apply, min_self] using this
    unfold Stage.reword Drive.left Drive.right
    simp only [q1, q2]
  unfold N40_1Fin.cut
  rw [t1, t2]
  exact ⟨by simp only [E.chart, s2], by simp only [E.turn, s4], by simp only [E.past, E.chart, s3], rfl, by simp only [E.record, s1]⟩

/-- **The past determines the step.** -/
theorem step_det (E : Eqs c c') (hs : Sound k c i.1) (hs' : Sound k c' i.1) (hd : (c.step k i).done = false)
    (hd' : (c'.step k i).done = false) (h0 : 0 < cta k c i) (h0' : 0 < cta k c' i) (hp : (c.step k i).past.trace = (c'.step k i).past.trace) :
    cta k c i = cta k c' i ∧ (c.strand k i.1).readAt (cta k c i).toNNReal = (c'.strand k i.1).readAt (cta k c i).toNNReal ∧
      Eqs (c.step k i) (c'.step k i) := by
  obtain ⟨hr, hl, e, ht⟩ := live_step hs hd
  obtain ⟨hr', hl', e', ht'⟩ := live_step hs' hd'
  have g := (hs.2 hr).ok
  have g' := (hs'.2 hr').ok
  have hg' := g'.reg
  rw [← E.turn] at hg'
  set t := (cta k c i).toNNReal with hT
  set t' := (cta k c' i).toNNReal with hT'
  have c1 : (t : ℝ≥0∞) = cta k c i := ENNReal.coe_toNNReal hl.ne_top
  have c2 : (t' : ℝ≥0∞) = cta k c' i := ENNReal.coe_toNNReal hl'.ne_top
  rw [← c1] at hl h0
  rw [← c2] at hl' h0'
  have p0 : 0 < t := ENNReal.coe_pos.1 h0
  have p0' : 0 < t' := ENNReal.coe_pos.1 h0'
  have E' : Eqs c' c := ⟨E.chart.symm, E.w.symm, E.past.symm, E.last.symm, E.record.symm⟩
  rw [ht, ht'] at hp
  have h1 := pts_sub E hs.1 g.reg hg' p0 hl.le hl'.le hp.le
  have h2 := pts_sub E' hs'.1 hg' g.reg p0' hl'.le hl.le hp.ge
  have h3 := subset_antisymm h1 h2
  have j : InjOn (c.strand k i.1).η (Icc 0 t) := g.reg.inj.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hl.le
  have j' : InjOn (c'.strand k i.1).η (Icc 0 t') := hg'.inj.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hl'.le
  have h4 := ends_same g.reg.cont.continuousOn hg'.cont.continuousOn j j' h3 (g.reg.gen.1.1.trans hg'.gen.1.1.symm)
  obtain ⟨h5, h6⟩ := read_same g.reg hg' p0 p0' hl hl' h3 h4
  refine ⟨by rw [← c1, ← c2, h5], h6, ?_⟩
  rw [e, e']
  exact cut_same E g.reg hg' h6 rfl h5.symm

/-- A stopped stage gives the reading. -/
theorem read_stopped {a b : Stage} {t t' : ℝ≥0} (h : RootData.stopped a t = RootData.stopped b t') (hl : (t : ℝ≥0∞) < a.life)
    (hl' : (t' : ℝ≥0∞) < b.life) : t = t' ∧ a.readAt t = b.readAt t := by
  have e : t = t' := ENNReal.coe_injective (congrArg (fun x : Stage => x.life) h)
  subst e
  refine ⟨rfl, ?_⟩
  unfold Stage.readAt
  refine Prod.ext (congrArg (fun x : Stage => x.W) h) (Prod.ext ?_ (Prod.ext (congrArg (fun x : Stage => x.η) h) ?_))
  · exact congrArg (fun x : Stage => x.V) h
  · show (if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤) = if b.life ≤ (t : ℝ≥0∞) then b.life else ⊤
    rw [ite_eq_right (not_le.2 hl), ite_eq_right (not_le.2 hl')]

/-- **Equal records after the step.** -/
theorem step_rec (E : Eqs c c') (hs : Sound k c i.1) (hs' : Sound k c' i.1) (hd : (c.step k i).done = false)
    (hd' : (c'.step k i).done = false) (hp : (c.step k i).record = (c'.step k i).record) :
    cta k c i = cta k c' i ∧ (c.strand k i.1).readAt (cta k c i).toNNReal = (c'.strand k i.1).readAt (cta k c i).toNNReal ∧
      Eqs (c.step k i) (c'.step k i) := by
  obtain ⟨hr, hl, e, -⟩ := live_step hs hd
  obtain ⟨hr', hl', e', -⟩ := live_step hs' hd'
  have hg' := (hs'.2 hr').ok.reg
  rw [← E.turn] at hg'
  have c1 : ((cta k c i).toNNReal : ℝ≥0∞) = cta k c i := ENNReal.coe_toNNReal hl.ne_top
  have c2 : ((cta k c' i).toNNReal : ℝ≥0∞) = cta k c' i := ENNReal.coe_toNNReal hl'.ne_top
  rw [e, e'] at hp ⊢
  unfold N40_1Fin.cut at hp
  have h1 := (List.append_inj' hp rfl).2
  have h2 : RootData.stopped (c.strand k i.1) (cta k c i).toNNReal = RootData.stopped (c'.strand k i.1) (cta k c' i).toNNReal :=
    congrArg Prod.snd (List.singleton_injective h1)
  obtain ⟨h5, h6⟩ := read_stopped h2 (by rwa [c1]) (by rwa [c2])
  exact ⟨by rw [← c1, ← c2, h5], h6, cut_same E (hs.2 hr).ok.reg hg' h6 rfl h5.symm⟩

end IGBlueprint.Lib.N40_4Fin
