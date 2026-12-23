import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N77_2FinCuts
import IGBlueprint.Lib.N29_1SharedArc
import IGBlueprint.Lib.N29_9FinSame

/-!
# Node 77.2: the lines of an ordered pair are cuts

`cuts_of_ordered`: if `a`, `b` are ordered lifts of a pair, then both lines satisfy `Cuts`. A contact of a line with one of
its translates lies on the line of the other path in between, and the two paths have no common arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- An injective continuous time correspondence on `[0,1]` is an increasing change of time after rescaling. -/
theorem exists_clock {R : ℝ → ℝ} (hc : ContinuousOn R unitInterval) (hi : InjOn R unitInterval) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u : unitInterval, R u = R 0 + (R 1 - R 0) * (e u : ℝ) := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hne : R 1 - R 0 ≠ 0 := sub_ne_zero.2 (fun h => one_ne_zero (hi h1 h0 h))
  let f := fun u : ℝ => (R u - R 0) / (R 1 - R 0)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := div_self hne
  have hfc : ContinuousOn f unitInterval := (hc.sub continuousOn_const).div_const _
  have hfi : InjOn f unitInterval := by
    intro a ha b hb he
    apply hi ha hb
    have hh : R a - R 0 = R b - R 0 := (div_left_inj' hne).1 he
    linarith
  have hfm : StrictMonoOn f unitInterval := by
    apply ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one _ hfc hfi
    rw [hf0, hf1]
    exact zero_le_one
  let g (u : unitInterval) : unitInterval := ⟨f u, by
    refine ⟨?_, ?_⟩
    · rw [← hf0]; exact hfm.monotoneOn h0 u.2 u.2.1
    · rw [← hf1]; exact hfm.monotoneOn u.2 h1 u.2.2⟩
  have hgm : StrictMono g := fun u v huv => hfm u.2 v.2 huv
  have hgs : Surjective g := by
    intro u
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hfc
      (show (u : ℝ) ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; exact u.2)
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  refine ⟨hgm.orderIsoOfSurjective g hgs, fun u => ?_⟩
  change R u = R 0 + (R 1 - R 0) * f u
  dsimp only [f]
  field_simp
  ring

/-- An arc of one line inside the other line is a common piece. -/
theorem shared_of_sub {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ)
    (hIb : b.I = univ) {s t : ℝ} (hst : s < t) (hsub : a.pos '' Icc s t ⊆ range b.pos) : a.sharedAny b := by
  let ATime := fun u : ℝ => s + (t-s)*u
  have hAc : Continuous ATime := continuous_const.add (continuous_const.mul continuous_id)
  have hAi : Injective ATime := fun u v he => mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel he)
  have hMap : MapsTo ATime unitInterval (Icc s t) := by
    intro u hu
    have h1 : 0 ≤ (t-s)*u := mul_nonneg (sub_nonneg.2 hst.le) hu.1
    have h2 : (t-s)*u ≤ t-s := mul_le_of_le_one_right (sub_nonneg.2 hst.le) hu.2
    change s ≤ s+(t-s)*u ∧ s+(t-s)*u ≤ t
    exact ⟨by linarith, by linarith⟩
  let R := invFun b.pos ∘ a.pos ∘ ATime
  have hR (u : ℝ) (hu : u ∈ unitInterval) : b.pos (R u) = a.pos (ATime u) :=
    invFun_eq (hsub (mem_image_of_mem _ (hMap hu)))
  have hRc : ContinuousOn R unitInterval :=
    (continuousOn_time hb).comp (ha.cont.comp hAc).continuousOn fun u hu => hsub (mem_image_of_mem _ (hMap hu))
  have hRi : InjOn R unitInterval := by
    intro u hu v hv he
    exact hAi (ha.inj (by rw [← hR u hu, ← hR v hv, he]))
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, he⟩ := exists_clock hRc hRi
  have hpt : Continuous pt := OnePoint.continuous_coe
  let A : RawCurve := ⟨fun u => pt (a.pos (ATime u)), hpt.comp (ha.cont.comp (hAc.comp continuous_subtype_val))⟩
  let B : RawCurve := ⟨fun u => pt (b.pos (R 0 + (R 1 - R 0) * u)),
    hpt.comp (hb.cont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩
  have hcost : matchCost A B = 0 := N1_2.matchCost_eq_zero_of e fun u => by
    change pt (a.pos (ATime u)) = pt (b.pos (R 0 + (R 1 - R 0) * (e u : ℝ)))
    rw [← he u, hR u u.2]
  refine ⟨s, by rw [hIa]; trivial, t, by rw [hIa]; trivial, R 0, by rw [hIb]; trivial, R 1, by rw [hIb]; trivial, hst,
    fun h => zero_ne_one (hRi h0 h1 h), ?_⟩
  have haeq : a.piece s t = Curve.ofRaw A := N17_2Chart.ofFun_eq fun u => rfl
  have hbeq : b.piece (R 0) (R 1) = Curve.ofRaw B := N17_2Chart.ofFun_eq fun u => rfl
  rw [haeq, hbeq]
  exact Quot.sound hcost

/-- An arc of `g` inside `f` contains an arc of `f` inside `g`. -/
theorem sub_symm {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {s t : ℝ} (hst : s < t)
    (hsub : g '' Icc s t ⊆ range f) : ∃ s' t', s' < t' ∧ f '' Icc s' t' ⊆ range g := by
  let R := invFun f ∘ g
  have hR : ∀ u ∈ Icc s t, f (R u) = g u := fun u hu => invFun_eq (hsub (mem_image_of_mem _ hu))
  have hRc : ContinuousOn R (Icc s t) :=
    (continuousOn_time hf).comp hg.cont.continuousOn fun u hu => hsub (mem_image_of_mem _ hu)
  have ms : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have mt : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have hne : R s ≠ R t := fun e => hst.ne (hg.inj (by rw [← hR s ms, ← hR t mt, e]))
  refine ⟨min (R s) (R t), max (R s) (R t), min_lt_max.2 hne, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have h1 := intermediate_value_uIcc (f := R) (a := s) (b := t) (by rwa [uIcc_of_le hst.le])
  obtain ⟨u, hu, rfl⟩ := h1 hv
  rw [uIcc_of_le hst.le] at hu
  exact ⟨u, (hR u hu).symm⟩

theorem proper_of_line {a : Passage} (h : a.line) : ProperLine a.pos ∧ a.I = univ :=
  ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.1⟩

/-- A line between two others without common arcs is off its translates at a dense set of times. -/
theorem cuts_of {f g g' : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hg' : ProperLine g')
    (h1 : Below f g) (h2 : Below g (deck 1 ∘ f)) (h3 : Below (deck (-1) ∘ f) g') (h4 : Below g' f)
    (n1 : ∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g) (n2 : ∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g') : Cuts f := by
  have hb : Below f (deck 1 ∘ f) := h1.trans h2
  have le : ∀ {m n : ℤ}, m ≤ n → Below (deck m ∘ f) (deck n ∘ f) := fun hmn => below_deck hf hb hmn
  refine ⟨hf, hb, fun x y hxy => ?_⟩
  have key : ∀ t : ℝ, ∀ n : ℤ, n ≠ 0 → f t ∈ range (deck n ∘ f) → f t ∈ range g ∨ f t ∈ range g' := by
    rintro t n hn ⟨u, e⟩
    rcases lt_or_gt_of_ne hn with hn | hn
    · right
      refine mem_range_of_notMem hg' ?_ (h4.up hf t)
      rw [← e]
      exact ((le (by omega : n ≤ -1)).trans h3).down (proper_deck hf n) u
    · left
      refine mem_range_of_notMem hg (h1.down hf t) ?_
      rw [← e]
      exact (h2.trans (le (by omega : (1 : ℤ) ≤ n))).up (proper_deck hf n) u
  by_contra hno
  push Not at hno
  have cov : ∀ t ∈ Ioo x y, f t ∈ range g ∨ f t ∈ range g' := fun t ht => by
    obtain ⟨n, hn, h5⟩ := hno t ht; exact key t n hn h5
  have cl : IsClosed (f ⁻¹' range g) := (IGBlueprint.Lib.N29_9Fin.line_embedding hg).isClosed_range.preimage hf.cont
  obtain ⟨m, hm⟩ := exists_between hxy
  by_cases hin : Ioo x y ⊆ f ⁻¹' range g
  · obtain ⟨m', hm'⟩ := exists_between hm.2
    refine n1 m m' hm'.1 ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hin ⟨hm.1.trans_le hu.1, hu.2.trans_lt hm'.2⟩
  · obtain ⟨t, ht, htn⟩ := not_subset.1 hin
    have ho : Ioo x y ∩ (f ⁻¹' range g)ᶜ ∈ 𝓝 t := (isOpen_Ioo.inter cl.isOpen_compl).mem_nhds ⟨ht, htn⟩
    obtain ⟨ε, hε, h6⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ho
    rw [Real.closedBall_eq_Icc] at h6
    refine n2 (t - ε) (t + ε) (by linarith) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨h7, h8⟩ := h6 hu
    exact (cov u h7).resolve_left h8

theorem deck_comp (m n : ℤ) (f : ℝ → ℂ) : deck m ∘ deck n ∘ f = deck (m + n) ∘ f := by
  funext t; exact deck_add _ _ _

/-- **The two lines of an ordered pair.** -/
theorem cuts_of_ordered {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) : Cuts a.pos ∧ Cuts b.pos := by
  obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, H⟩ := h
  obtain ⟨fa, ia⟩ := proper_of_line ha
  obtain ⟨fb, ib⟩ := proper_of_line hb
  obtain ⟨l1, l2, n1, n2, -⟩ := H 0
  obtain ⟨-, l3, -, n3, -⟩ := H (-1)
  have ea : (a.translate 0).pos = a.pos := deck_zero_comp _
  have eb : (b.translate 0).pos = b.pos := deck_zero_comp _
  have ea1 : (a.translate (0 + 1)).pos = deck 1 ∘ a.pos := rfl
  have ea2 : (a.translate (-1 + 1)).pos = a.pos := deck_zero_comp _
  have L1 : Below a.pos b.pos := by
    have : Below (a.translate 0).pos (b.translate 0).pos := ⟨l1.1, l1.2.1⟩
    rwa [ea, eb] at this
  have L2 : Below b.pos (deck 1 ∘ a.pos) := by
    have : Below (b.translate 0).pos (a.translate (0 + 1)).pos := ⟨l2.1, l2.2.1⟩
    rwa [eb, ea1] at this
  have L3 : Below (deck (-1) ∘ b.pos) a.pos := by
    have : Below (b.translate (-1)).pos (a.translate (-1 + 1)).pos := ⟨l3.1, l3.2.1⟩
    rwa [ea2] at this
  have L4 : Below (deck (-1) ∘ a.pos) (deck (-1) ∘ b.pos) := by
    obtain ⟨l4, -⟩ := H (-1); exact ⟨l4.1, l4.2.1⟩
  have L5 : Below (deck 1 ∘ a.pos) (deck 1 ∘ b.pos) := by
    obtain ⟨l5, -⟩ := H 1; exact ⟨l5.1, l5.2.1⟩
  have ab : ∀ s t : ℝ, s < t → ¬ a.pos '' Icc s t ⊆ range b.pos := fun s t hst hs =>
    n1 (shared_of_sub (by rw [ea]; exact fa) (by rw [eb]; exact fb) ia ib hst (by rw [ea, eb]; exact hs))
  have ba1 : ∀ s t : ℝ, s < t → ¬ b.pos '' Icc s t ⊆ range (deck 1 ∘ a.pos) := fun s t hst hs =>
    n2 (shared_of_sub (by rw [eb]; exact fb) (proper_deck fa 1) ib ia hst (by rw [eb]; exact hs))
  have b1a : ∀ s t : ℝ, s < t → ¬ (deck (-1) ∘ b.pos) '' Icc s t ⊆ range a.pos := fun s t hst hs =>
    n3 (shared_of_sub (proper_deck fb (-1)) (by rw [ea2]; exact fa) ib ia hst (by rw [ea2]; exact hs))
  constructor
  · refine cuts_of fa fb (proper_deck fb (-1)) L1 L2 L4 L3 ab fun s t hst hs => ?_
    obtain ⟨s', t', h5, h6⟩ := sub_symm (proper_deck fb (-1)) fa hst hs
    exact b1a s' t' h5 h6
  · refine cuts_of fb (proper_deck fa 1) fa L2 L5 L3 L1 ba1 fun s t hst hs => ?_
    obtain ⟨s', t', h5, h6⟩ := sub_symm fa fb hst hs
    exact ab s' t' h5 h6

end IGBlueprint.Lib.N77_2Fin
