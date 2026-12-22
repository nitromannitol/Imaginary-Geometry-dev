import IGBlueprint.Lib.N5_2FinF
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 5.2, final assembly, part I: equal segments are followed point by point

* `Fol F G`: every point of `F` is a point of `G`, and up to it `G` only visits points which `F`
  visited before; `fol_of_clock`: a monotone change of clock gives this in both directions;
* `fol_through`: two curves cut at sets, with equal images;
* `segment_step`: two launches with equal segments.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib.N6_3Nest

open scoped unitInterval

/-- Every point of `F` is a point of `G`, and up to it `G` only visits points which `F` visited
before. -/
def Fol (F G : ℝ → Sph) : Prop :=
  ∀ t ∈ I, ∃ s ∈ I, G s = F t ∧ ∀ r ∈ Icc 0 s, ∃ r' ∈ Icc 0 t, G r = F r'

theorem Fol.trans {F G K : ℝ → Sph} (h : Fol F G) (h' : Fol G K) : Fol F K := by
  intro t ht
  obtain ⟨s, hs, e, hr⟩ := h t ht
  obtain ⟨s', hs', e', hr'⟩ := h' s hs
  refine ⟨s', hs', e'.trans e, fun r hrs => ?_⟩
  obtain ⟨r1, h1, e1⟩ := hr' r hrs
  obtain ⟨r2, h2, e2⟩ := hr r1 h1
  exact ⟨r2, h2, e1.trans e2⟩

theorem Fol.comp {F G : ℝ → Sph} (h : Fol F G) (g : Sph → Sph) : Fol (g ∘ F) (g ∘ G) := by
  intro t ht
  obtain ⟨s, hs, e, hr⟩ := h t ht
  refine ⟨s, hs, congrArg g e, fun r hrs => ?_⟩
  obtain ⟨r1, h1, e1⟩ := hr r hrs
  exact ⟨r1, h1, congrArg g e1⟩

/-- **A monotone change of clock** follows in both directions. -/
theorem fol_of_clock {F G : ℝ → Sph} {φ : I → I} (hm : Monotone φ) (hs : Function.Surjective φ)
    (h : ∀ u : I, G (φ u) = F u) : Fol F G ∧ Fol G F := by
  constructor
  · intro t ht
    refine ⟨φ ⟨t, ht⟩, (φ ⟨t, ht⟩).2, h ⟨t, ht⟩, fun r hr => ?_⟩
    have hrI : r ∈ I := ⟨hr.1, hr.2.trans (φ ⟨t, ht⟩).2.2⟩
    obtain ⟨u, hu⟩ := hs ⟨r, hrI⟩
    rcases le_total (u : ℝ) t with hut | hut
    · refine ⟨u, ⟨u.2.1, hut⟩, ?_⟩
      rw [← h u, hu]
    · refine ⟨t, ⟨ht.1, le_rfl⟩, ?_⟩
      have h1 : φ ⟨t, ht⟩ ≤ φ u := hm hut
      rw [hu] at h1
      have h2 : r = φ ⟨t, ht⟩ := le_antisymm hr.2 h1
      rw [h2]
      exact h ⟨t, ht⟩
  · intro t ht
    obtain ⟨u, hu⟩ := hs ⟨t, ht⟩
    refine ⟨u, u.2, ?_, fun r hr => ?_⟩
    · rw [← h u, hu]
    · have hrI : r ∈ I := ⟨hr.1, hr.2.trans u.2.2⟩
      refine ⟨φ ⟨r, hrI⟩, ⟨(φ ⟨r, hrI⟩).2.1, ?_⟩, (h ⟨r, hrI⟩).symm⟩
      have h1 : φ ⟨r, hrI⟩ ≤ φ u := hm (show (⟨r, hrI⟩ : I) ≤ u from hr.2)
      rw [hu] at h1
      exact h1

/-- The clock of `ofFun F`. -/
theorem exists_clock {F : ℝ → Sph} (hF : ContinuousOn F I) :
    ∃ φ : I → I, Monotone φ ∧ Function.Surjective φ ∧ ∀ u : I, (Curve.ofFun F).run (φ u) = F u := by
  rcases (N4_3Rep.clock_nonneg (N5_2.rawOf F) 1).eq_or_lt with h0 | hL
  · -- a constant curve
    have hc : ∀ u : I, F u = F 0 := by
      intro u
      have h1 : N5_2.rawOf F 0 = N5_2.rawOf F u := by
        refine N4_3Rep.eq_of_clock_eq _ u.2.1 ?_
        rw [N4_3Rep.clock_zero]
        refine le_antisymm (N4_3Rep.clock_nonneg _ _) ?_
        rw [h0]
        exact N4_3Rep.clock_mono _ u.2.2
      have e : ∀ v : I, N5_2.rawOf F v = F v := N1_2.ofFun_spec hF
      rw [← e u, ← h1, e 0]
      rfl
    refine ⟨id, monotone_id, Function.surjective_id, fun u => ?_⟩
    have h1 : (Curve.ofFun F).run (u : ℝ) ∈ (Curve.ofFun F).trace := ⟨u, u.2, rfl⟩
    rw [N5_2.trace_ofFun hF] at h1
    obtain ⟨v, hv, hve⟩ := h1
    show (Curve.ofFun F).run (u : ℝ) = F u
    rw [← hve, hc ⟨v, hv⟩, hc u]
  · exact ⟨N4_3Rep.Phi (N5_2.rawOf F), fun _ _ h => N4_3Rep.Phi_mono _ h, N4_3Rep.Phi_surj _ hL,
      fun u => N5_2.run_Phi hF hL u⟩

theorem fol_run {F : ℝ → Sph} (hF : ContinuousOn F I) :
    Fol F (Curve.ofFun F).run ∧ Fol (Curve.ofFun F).run F := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_clock hF
  exact fol_of_clock h1 h2 h3

theorem continuousOn_run (c : Curve) : ContinuousOn c.run I := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact c.rep.continuous.congr fun t => (N17_2Chart.run_coe c t).symm

/-- The curve cut at a set, as a function. -/
def cutFun (c : Curve) (A : Set Sph) (x : ℝ) : Sph := c.run (0 + (c.firstTime A - 0) * x)

theorem cut_mem (c : Curve) (A : Set Sph) {x : ℝ} (hx : x ∈ I) :
    0 + (c.firstTime A - 0) * x ∈ Icc 0 (c.firstTime A) := by
  have h := N15_3G1Cut.firstTime_mem c A
  constructor <;> nlinarith [h.1, hx.1, hx.2]

theorem continuousOn_cutFun (c : Curve) (A : Set Sph) : ContinuousOn (cutFun c A) I :=
  (continuousOn_run c).comp (by fun_prop) fun _ hx =>
    ⟨(cut_mem c A hx).1, (cut_mem c A hx).2.trans (N15_3G1Cut.firstTime_mem c A).2⟩

theorem through_eq_cut (c : Curve) (A : Set Sph) : c.through A = Curve.ofFun (cutFun c A) := rfl

/-- **Two cut curves with equal images follow each other.** -/
theorem fol_through {c d : Curve} {A B : Set Sph} {f g : Sph → Sph}
    (hf : ContinuousOn f (c.through A).trace) (hg : ContinuousOn g (d.through B).trace)
    (h : (c.through A).map f = (d.through B).map g) {t : ℝ} (ht : t ∈ Icc 0 (c.firstTime A)) :
    ∃ s ∈ Icc 0 (d.firstTime B), g (d.run s) = f (c.run t) ∧
      ∀ r ∈ Icc 0 s, ∃ r' ∈ Icc 0 t, g (d.run r) = f (c.run r') := by
  have hτ := N15_3G1Cut.firstTime_mem c A
  have hσ := N15_3G1Cut.firstTime_mem d B
  have hfr : ContinuousOn (f ∘ (c.through A).run) I :=
    hf.comp (continuousOn_run _) fun x hx => ⟨x, hx, rfl⟩
  have hgr : ContinuousOn (g ∘ (d.through B).run) I :=
    hg.comp (continuousOn_run _) fun x hx => ⟨x, hx, rfl⟩
  have e : (Curve.ofFun (f ∘ (c.through A).run)).run = (Curve.ofFun (g ∘ (d.through B).run)).run :=
    congrArg Curve.run h
  have k1 : Fol (f ∘ cutFun c A) (f ∘ (c.through A).run) :=
    (fol_run (continuousOn_cutFun c A)).1.comp f
  have k2 := (fol_run hfr).1
  rw [e] at k2
  have k3 := (fol_run hgr).2
  have k4 : Fol (g ∘ (d.through B).run) (g ∘ cutFun d B) :=
    (fol_run (continuousOn_cutFun d B)).2.comp g
  have K := ((k1.trans k2).trans k3).trans k4
  -- the parameter of a time
  have hpar : ∀ (τ : ℝ), 0 ≤ τ → ∀ r ∈ Icc 0 τ, ∃ x ∈ I, 0 + (τ - 0) * x = r := by
    intro τ h0 r hr
    rcases h0.eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
        have := hr.1; have := hr.2; linarith⟩
    · refine ⟨r / τ, ⟨div_nonneg hr.1 h0, (div_le_one h).2 hr.2⟩, ?_⟩
      field_simp
      ring
  obtain ⟨x, hx, hxt⟩ := hpar _ hτ.1 t ht
  obtain ⟨y, hy, e1, hr⟩ := K x hx
  have e1' : g (d.run (0 + (d.firstTime B - 0) * y)) = f (c.run (0 + (c.firstTime A - 0) * x)) := e1
  rw [hxt] at e1'
  refine ⟨_, cut_mem d B hy, e1', fun r hrs => ?_⟩
  have hrσ : r ∈ Icc 0 (d.firstTime B) := ⟨hrs.1, hrs.2.trans (cut_mem d B hy).2⟩
  obtain ⟨z, hz, hzr⟩ : ∃ z ∈ Icc 0 y, 0 + (d.firstTime B - 0) * z = r := by
    rcases hσ.1.eq_or_lt with h | h
    · refine ⟨0, ⟨le_rfl, hy.1⟩, ?_⟩
      have := hrσ.1; have := hrσ.2; linarith
    · obtain ⟨z, hz, hzr⟩ := hpar _ hσ.1 r hrσ
      refine ⟨z, ⟨hz.1, ?_⟩, hzr⟩
      have h2 := hrs.2
      rw [← hzr] at h2
      nlinarith
  obtain ⟨w, hw, e2⟩ := hr z hz
  have e2' : g (d.run (0 + (d.firstTime B - 0) * z)) =
      f (c.run (0 + (c.firstTime A - 0) * w)) := e2
  rw [hzr] at e2'
  refine ⟨_, ⟨(cut_mem c A ⟨hw.1, hw.2.trans hx.2⟩).1, ?_⟩, e2'⟩
  rw [← hxt]
  have := hw.2
  nlinarith [hτ.1]

/-! ### Two launches with equal segments -/

/-- A cut curve of a launch stays in the image of the closed half disc, where the embedding has a
continuous inverse. -/
theorem launch_facts {R r₁ r₂ r₃ : ℝ} {Q : ℂ → ℂ} (hQ : Sym R Q) (h₁ : 0 < r₁) (h₂ : r₁ < r₂)
    (h₃ : r₂ < r₃) (hR : r₃ < R) {w : Word} (hw : w.ready) {a : ℂ → ℝ} (ha : Lift (ball 0 R) Q a)
    {c : Curve} (h0 : c.run 0 = pt 0) (hc : c.trace ⊆ closure half) :
    ContinuousOn (InverseOn (lau w Q a).embed (closure (onSphere (nst r₁ r₂ r₃).outer.inside)))
      (c.through ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace)).trace ∧
    (∀ z ∈ cdisk r₁, InverseOn (lau w Q a).embed (closure (onSphere (nst r₁ r₂ r₃).outer.inside))
      (pt (Q z)) = pt z) ∧
    ∀ t ∈ Icc 0 (c.firstTime ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace)),
      ∃ z ∈ cdisk r₁, c.run t = pt (Q z) := by
  have hN := nst_valid h₁ h₂ h₃
  have h3 : 0 < r₃ := (h₁.trans h₂).trans h₃
  have hv := lau_valid (r₁ := r₁) (r₂ := r₂) hQ h3 hR hw ha
  have hsub := N4_1.segment_trace_subset hN hv (c := c) h0 hc
  have hin : closure (onSphere (nst r₁ r₂ r₃).inner.inside) = pt '' cdisk r₁ := closure_outer h₁
  have hout : closure (onSphere (nst r₁ r₂ r₃).outer.inside) = pt '' cdisk r₃ := closure_outer h3
  refine ⟨(N4_1.continuousOn_inverseOn hN hv).mono hsub, fun z hz => ?_, fun t ht => ?_⟩
  · have hz3 : pt z ∈ closure (onSphere (nst r₁ r₂ r₃).outer.inside) := by
      rw [hout]
      exact ⟨z, ⟨hz.1, hz.2.trans (h₂.trans h₃).le⟩, rfl⟩
    have hex : ∃ y, y ∈ closure (onSphere (nst r₁ r₂ r₃).outer.inside) ∧
        (lau w Q a).embed y = pt (Q z) := ⟨pt z, hz3, rfl⟩
    have hs := Classical.epsilon_spec hex
    exact hv.2.2.2.1 hs.1 hz3 hs.2
  · have hτ := N15_3G1Cut.firstTime_mem c ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace)
    have hm : c.run t ∈ (c.through ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace)).trace := by
      rw [through_eq_cut, N5_2.trace_ofFun (continuousOn_cutFun _ _)]
      rcases hτ.1.eq_or_lt with h | h
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        show c.run _ = c.run t
        congr 1
        have := ht.1; have := ht.2; linarith
      · refine ⟨t / _, ⟨div_nonneg ht.1 hτ.1, (div_le_one h).2 ht.2⟩, ?_⟩
        show c.run _ = c.run t
        congr 1
        field_simp
        ring
    obtain ⟨p, hp, he⟩ := hsub hm
    rw [hin] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    exact ⟨z, hz, he.symm⟩

/-- **Two launches with equal segments**: up to a time at which the first curve is still in the
image of the open half disc, the second curve follows it in the common coordinate. -/
theorem segment_step {R r₁ r₂ r₃ : ℝ} {Q E : ℂ → ℂ} (hQ : Sym R Q) (hE : Sym R E) (h₁ : 0 < r₁)
    (h₂ : r₁ < r₂) (h₃ : r₂ < r₃) (hR : r₃ < R) {w v : Word} (hw : w.ready) (hv : v.ready)
    {a b : ℂ → ℝ} (ha : Lift (ball 0 R) Q a) (hb : Lift (ball 0 R) E b) {c d : Curve}
    (hc0 : c.run 0 = pt 0) (hc : c.trace ⊆ closure half) (hd0 : d.run 0 = pt 0)
    (hd : d.trace ⊆ closure half)
    (h : (lau w Q a).segment (nst r₁ r₂ r₃) d = (lau v E b).segment (nst r₁ r₂ r₃) c)
    {T : ℝ} (hT : T ∈ I) (hin : ∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) r₁, c.run t = pt (E z)) :
    ∃ s ∈ I, (∃ z ∈ cdisk r₁, d.run s = pt (Q z) ∧ c.run T = pt (E z)) ∧
      ∀ r ∈ Icc 0 s, ∃ r' ∈ Icc 0 T, ∃ z ∈ cdisk r₁, d.run r = pt (Q z) ∧ c.run r' = pt (E z) := by
  obtain ⟨c1, c2, c3⟩ := launch_facts hE h₁ h₂ h₃ hR hv hb hc0 hc
  obtain ⟨d1, d2, d3⟩ := launch_facts hQ h₁ h₂ h₃ hR hw ha hd0 hd
  have hTτ : T ≤ c.firstTime ((lau v E b).embed '' (nst r₁ r₂ r₃).inner.edge.trace) := by
    refine le_csInf (insert_nonempty _ _) ?_
    rintro t (rfl | ⟨htI, x, hx, he⟩)
    · exact hT.2
    · by_contra hlt
      obtain ⟨z, hz, hzt⟩ := hin t ⟨htI.1, (not_le.1 hlt).le⟩
      obtain ⟨u, hu, rfl⟩ := mem_arc_trace hx
      have h1 : E (arcF r₁ u) = E z := OnePoint.coe_injective (he.trans hzt)
      have hn := norm_arcF h₁.le u
      have hz' := mem_ball_zero_iff.1 hz
      have h2 := hE.inj (show arcF r₁ u ∈ ball 0 R by
        rw [mem_ball_zero_iff, hn]; linarith) (show z ∈ ball 0 R by
        rw [mem_ball_zero_iff]; linarith) h1
      rw [← h2, hn] at hz'
      exact lt_irrefl _ hz'
  obtain ⟨s, hs, e1, hr⟩ := fol_through c1 d1 h.symm ⟨hT.1, hTτ⟩
  have hσ := N15_3G1Cut.firstTime_mem d ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace)
  -- equal inverse images give a common coordinate
  have key : ∀ r ∈ Icc 0 (d.firstTime ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace)),
      ∀ r' ∈ Icc 0 T,
      InverseOn (lau w Q a).embed (closure (onSphere (nst r₁ r₂ r₃).outer.inside)) (d.run r) =
        InverseOn (lau v E b).embed (closure (onSphere (nst r₁ r₂ r₃).outer.inside)) (c.run r') →
      ∃ z ∈ cdisk r₁, d.run r = pt (Q z) ∧ c.run r' = pt (E z) := by
    intro r hr r' hr' he
    obtain ⟨z, hz, hz'⟩ := d3 r hr
    obtain ⟨y, hy, hy'⟩ := c3 r' ⟨hr'.1, hr'.2.trans hTτ⟩
    rw [hz', hy', d2 z hz, c2 y hy] at he
    have : z = y := OnePoint.coe_injective he
    exact ⟨z, hz, hz', this ▸ hy'⟩
  refine ⟨s, ⟨hs.1, hs.2.trans hσ.2⟩, key s hs T ⟨hT.1, le_rfl⟩ e1, fun r hrs => ?_⟩
  obtain ⟨r', hr', e2⟩ := hr r hrs
  obtain ⟨z, hz⟩ := key r ⟨hrs.1, hrs.2.trans hs.2⟩ r' hr' e2
  exact ⟨r', hr', z, hz⟩

end IGBlueprint.Lib.N5_2Fin
