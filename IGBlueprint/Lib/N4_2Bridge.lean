import IGBlueprint.Lib.N4_2Core

/-! Helpers for node 4.2: translation of the sphere-level hypotheses of `IGBlueprint.n4_2` to the
plane-coordinate hypotheses of `IGBlueprint.Lib.N4_2.core`.

`Collar` restates the body of `IGBlueprint.UpperCollar` (defined in `S04Path`, which imports this
file) with the identical body, so that `UpperCollar U F x` and `Collar U F x` agree by unfolding. -/

set_option autoImplicit false
noncomputable section

open Set Complex Metric Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N4_2

/-- The body of `IGBlueprint.UpperCollar`, restated verbatim. -/
def Collar (U : Set ℂ) (F : IGBlueprint.SphereMap) (x : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Metric.ball (x : ℂ) δ ∩ IGBlueprint.H ⊆ U ∧
    ContinuousOn F (IGBlueprint.pt '' (Metric.ball (x : ℂ) δ ∩ closure IGBlueprint.H)) ∧
    (∃ r : ℝ, 0 < r ∧ Metric.ball (IGBlueprint.value (F (IGBlueprint.realPt x))) r ∩ IGBlueprint.H ⊆
      IGBlueprint.localCoord F '' (Metric.ball (x : ℂ) δ ∩ IGBlueprint.H)) ∧
    (∀ t ∈ Ioo (x-δ) (x+δ), F (IGBlueprint.realPt t) =
      IGBlueprint.realPt (IGBlueprint.value (F (IGBlueprint.realPt t))).re) ∧
    StrictMonoOn (fun t => (IGBlueprint.value (F (IGBlueprint.realPt t))).re) (Ioo (x-δ) (x+δ))

lemma value_pt (z : ℂ) : IGBlueprint.value (IGBlueprint.pt z) = z := rfl

lemma value_realPt (t : ℝ) : IGBlueprint.value (IGBlueprint.realPt t) = (t : ℂ) := rfl

/-- `value` is continuous at every finite point of the sphere. -/
lemma continuousAt_value (w : ℂ) : ContinuousAt IGBlueprint.value (IGBlueprint.pt w) := by
  have h : ContinuousAt (IGBlueprint.value ∘ ((↑) : ℂ → OnePoint ℂ)) w := by
    have e : IGBlueprint.value ∘ ((↑) : ℂ → OnePoint ℂ) = id := rfl
    rw [e]
    exact continuousAt_id
  exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.mp h

/-- A collar of radius `δx` at `x` restricts to the plane-coordinate collar of any radius `δ ≤ δx`. -/
lemma collar (U : Set ℂ) (F : IGBlueprint.SphereMap) (x δx δ : ℝ) (hle : δ ≤ δx)
    (hH : MapsTo F (IGBlueprint.pt '' U) IGBlueprint.half)
    (h1 : Metric.ball (x : ℂ) δx ∩ IGBlueprint.H ⊆ U)
    (h2 : ContinuousOn F (IGBlueprint.pt '' (Metric.ball (x : ℂ) δx ∩ closure IGBlueprint.H)))
    (h4 : ∀ t ∈ Ioo (x-δx) (x+δx), F (IGBlueprint.realPt t) =
      IGBlueprint.realPt (IGBlueprint.value (F (IGBlueprint.realPt t))).re)
    (h5 : StrictMonoOn (fun t => (IGBlueprint.value (F (IGBlueprint.realPt t))).re)
      (Ioo (x-δx) (x+δx))) :
    (∀ z ∈ ball (x : ℂ) δ, 0 < z.im → z ∈ U) ∧
    ContinuousOn (IGBlueprint.localCoord F) (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) ∧
    (∀ t ∈ Ioo (x - δ) (x + δ), (IGBlueprint.localCoord F t).im = 0) ∧
    StrictMonoOn (fun t : ℝ => (IGBlueprint.localCoord F t).re) (Ioo (x - δ) (x + δ)) := by
  have hsub : Ioo (x - δ) (x + δ) ⊆ Ioo (x - δx) (x + δx) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hball : ball (x : ℂ) δ ⊆ ball (x : ℂ) δx := ball_subset_ball hle
  refine ⟨fun z hz him => h1 ⟨hball hz, him⟩, ?_, ?_, h5.mono hsub⟩
  · have hcl : closure IGBlueprint.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    have hFc : ContinuousOn (F ∘ IGBlueprint.pt) (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
      refine h2.comp OnePoint.continuous_coe.continuousOn ?_
      intro z hz
      refine ⟨z, ⟨hball hz.1, ?_⟩, rfl⟩
      rw [hcl]
      exact hz.2
    intro z hz
    have hz2 : 0 ≤ z.im := hz.2
    obtain ⟨w, hw⟩ : ∃ w : ℂ, F (IGBlueprint.pt z) = IGBlueprint.pt w := by
      rcases hz2.lt_or_eq with him | him
      · obtain ⟨w, -, hw⟩ := hH (mem_image_of_mem IGBlueprint.pt (h1 ⟨hball hz.1, him⟩))
        exact ⟨w, hw.symm⟩
      · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← him])
        have hzb : dist z (x : ℂ) < δx := hball hz.1
        have h' : |z.re - x| < δx := by
          have := abs_re_le_norm (z - x)
          rw [Complex.sub_re, Complex.ofReal_re] at this
          rw [Complex.dist_eq] at hzb
          linarith
        have ht : z.re ∈ Ioo (x - δx) (x + δx) := by
          rw [abs_lt] at h'
          constructor <;> linarith [h'.1, h'.2]
        have e1 : F (IGBlueprint.pt z) = F (IGBlueprint.realPt z.re) :=
          congrArg (fun w => F (IGBlueprint.pt w)) hzr
        exact ⟨_, e1.trans (h4 z.re ht)⟩
    have hcA : ContinuousAt IGBlueprint.value (F (IGBlueprint.pt z)) := by
      rw [hw]
      exact continuousAt_value w
    exact ContinuousAt.comp_continuousWithinAt (f := F ∘ IGBlueprint.pt) hcA (hFc z hz)
  · intro t ht
    have e := h4 t (hsub ht)
    show (IGBlueprint.value (F (IGBlueprint.realPt t))).im = 0
    rw [e, value_realPt, Complex.ofReal_im]

/-- Node 4.2 with `UpperCollar` unfolded (as `Collar`): the sphere-level hypotheses reduce to `core`. -/
theorem bridge (U : Set ℂ) (F : IGBlueprint.SphereMap) (p q : ℝ) (c : IGBlueprint.Curve)
    (hU : IGBlueprint.IsRegion U) (hu : U ⊆ IGBlueprint.H)
    (hF : DifferentiableOn ℂ (IGBlueprint.localCoord F) U)
    (hI : InjOn F (IGBlueprint.pt '' U)) (hH : MapsTo F (IGBlueprint.pt '' U) IGBlueprint.half)
    (hp : Collar U F p) (hq : Collar U F q)
    (hc : IGBlueprint.Crosscut IGBlueprint.half c)
    (h0 : c.start = IGBlueprint.realPt p) (h1 : c.finish = IGBlueprint.realPt q)
    (hin : c.openTrace ⊆ IGBlueprint.pt '' U)
    (a : ℝ → ℝ) (ha : ContinuousOn a unitInterval) (hn : a 1 = 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, IGBlueprint.ArgOf (a t)
      (deriv (IGBlueprint.localCoord F) (IGBlueprint.value (c.run t)))) :
    let r := (q-p) * ((IGBlueprint.value (F (IGBlueprint.realPt q))).re -
      (IGBlueprint.value (F (IGBlueprint.realPt p))).re)
    (0 < r → a 0 = 0) ∧ (r < 0 → |a 0| = 2*π) := by
  rcases eq_or_ne p q with rfl | hpq
  · simp
  obtain ⟨hsimple, -⟩ := hc
  obtain ⟨δp, hδp, hp1, hp2, -, hp4, hp5⟩ := hp
  obtain ⟨δq, hδq, hq1, hq2, -, hq4, hq5⟩ := hq
  have hqp : 0 < |q - p| := abs_pos.mpr (sub_ne_zero.mpr hpq.symm)
  obtain ⟨δ, hδ, hδp', hδq', hδpq⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δp ∧ δ ≤ δq ∧ 2 * δ ≤ |q - p| :=
    ⟨min (min δp δq) (|q - p| / 2), lt_min (lt_min hδp hδq) (half_pos hqp),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      by have := min_le_right (min δp δq) (|q - p| / 2); linarith⟩
  obtain ⟨hpU, hpc, hpr, hpm⟩ := collar U F p δp δ hδp' hH hp1 hp2 hp4 hp5
  obtain ⟨hqU, hqc, hqr, hqm⟩ := collar U F q δq δ hδq' hH hq1 hq2 hq4 hq5
  -- the map on `U`
  have hfinU : ∀ z ∈ U, F (IGBlueprint.pt z) = IGBlueprint.pt (IGBlueprint.localCoord F z) ∧
      0 < (IGBlueprint.localCoord F z).im := by
    intro z hz
    obtain ⟨w, hw, hwe⟩ := hH (mem_image_of_mem IGBlueprint.pt hz)
    have e : IGBlueprint.localCoord F z = w := by
      show IGBlueprint.value (F (IGBlueprint.pt z)) = w
      rw [← hwe, value_pt]
    rw [e]
    exact ⟨hwe.symm, hw⟩
  have hinj : InjOn (IGBlueprint.localCoord F) U := by
    intro x hx y hy hxy
    apply OnePoint.coe_injective
    apply hI (mem_image_of_mem IGBlueprint.pt hx) (mem_image_of_mem IGBlueprint.pt hy)
    rw [(hfinU x hx).1, (hfinU y hy).1, hxy]
  -- the curve in plane coordinates
  have hrun : ContinuousOn c.run (Icc 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    have e : (Icc (0 : ℝ) 1).domRestrict c.run = c.rep := by
      funext t
      show c.run t = c.rep t
      unfold IGBlueprint.Curve.run
      rw [dif_pos t.2]
    rw [e]
    exact c.rep.continuous
  have hcfin : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, c.run t = IGBlueprint.pt z := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      exact ⟨(p : ℂ), h0⟩
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · subst h'
      exact ⟨(q : ℂ), h1⟩
    obtain ⟨z, -, hz⟩ := hin (mem_image_of_mem c.run (show t ∈ Ioo (0 : ℝ) 1 from ⟨h, h'⟩))
    exact ⟨z, hz.symm⟩
  have hcpt : ∀ t ∈ Icc (0 : ℝ) 1, c.run t = IGBlueprint.pt (IGBlueprint.value (c.run t)) := by
    intro t ht
    obtain ⟨z, hz⟩ := hcfin t ht
    rw [hz, value_pt]
  have hγc : ContinuousOn (fun t => IGBlueprint.value (c.run t)) (Icc 0 1) := by
    intro t ht
    obtain ⟨z, hz⟩ := hcfin t ht
    have hcA : ContinuousAt IGBlueprint.value (c.run t) := by
      rw [hz]
      exact continuousAt_value z
    exact hcA.comp_continuousWithinAt (hrun t ht)
  have hγ0 : IGBlueprint.value (c.run 0) = (p : ℂ) := by
    show IGBlueprint.value c.start = _
    rw [h0, value_realPt]
  have hγ1 : IGBlueprint.value (c.run 1) = (q : ℂ) := by
    show IGBlueprint.value c.finish = _
    rw [h1, value_realPt]
  have hγU : ∀ t ∈ Ioo (0 : ℝ) 1, IGBlueprint.value (c.run t) ∈ U := by
    intro t ht
    obtain ⟨z, hz, hze⟩ := hin (mem_image_of_mem c.run ht)
    rw [← hze, value_pt]
    exact hz
  have hγinj : InjOn (fun t => IGBlueprint.value (c.run t)) (Icc 0 1) := by
    intro s hs t ht hst
    apply hsimple hs ht
    rw [hcpt s hs, hcpt t ht]
    exact congrArg IGBlueprint.pt hst
  exact core (IGBlueprint.localCoord F) (fun t => IGBlueprint.value (c.run t)) U p q δ a
    hU.1 (fun z hz => hu hz) hF hinj (fun z hz => (hfinU z hz).2) hδ hδpq hpU hqU hpc hqc
    hpr hqr hpm hqm hγc hγ0 hγ1 hγU hγinj ha hn hd

end IGBlueprint.Lib.N4_2
