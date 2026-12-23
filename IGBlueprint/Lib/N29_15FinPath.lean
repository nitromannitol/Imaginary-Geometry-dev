import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N28_4FinRay

/-!
# Node 29.15: the whole path of one ray

`simple_iff`: the limit path of a nice ray is simple if and only if the ray is injective. `meet_of_common`: a common point
of two rays is a common point of the open traces of their limit paths. `disjoint_of`: the open traces of two injective
rays without a common point are disjoint.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_15Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin

variable {e e' : PlaneRay}

/-- The whole path of a ray. -/
def whole (e : PlaneRay) : Curve := crv (pos e 0) 0

theorem whole_path (e : PlaneRay) : whole e = e.path := by
  unfold whole crv
  rw [N24_5Ray.path_eq]
  congr 1
  funext t
  unfold pathX N24_5Ray.pathFun pos
  simp only [add_zero]

theorem path_cont (h : Nice e) : ContinuousOn (pathX (pos e 0) 0) unitInterval := (h.ridge 0).cont_path.continuousOn

theorem path_inj (hf : Fine e) (hi : Function.Injective e.η) : InjOn (pathX (pos e 0) 0) unitInterval := by
  have key : ∀ t ∈ unitInterval, t = 0 ∨ t = 1 ∨ ∃ u, t = N24_5Ray.sig u := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    refine Or.inr (Or.inr ⟨Real.log (t / (1 - t)), ?_⟩)
    have h1 : 0 < 1 - t := by linarith
    unfold N24_5Ray.sig
    rw [Real.exp_log (div_pos h h1)]
    field_simp
    ring
  have h0 : ∀ u, pt 0 ≠ pt (pos e 0 u) := fun u h => hf.ne u (by
    have := OnePoint.coe_injective h
    simpa [pos] using this.symm)
  have h1 : ∀ z, pt z ≠ pole := fun z => OnePoint.coe_ne_infty z
  intro s hs t ht h
  rcases key s hs with rfl | rfl | ⟨u, rfl⟩ <;> rcases key t ht with rfl | rfl | ⟨v, rfl⟩
  · rfl
  · rw [pathX_zero, pathX_one] at h; exact absurd h (h1 _)
  · rw [pathX_zero, pathX_sig] at h; exact absurd h (h0 v)
  · rw [pathX_zero, pathX_one] at h; exact absurd h.symm (h1 _)
  · rfl
  · rw [pathX_one, pathX_sig] at h; exact absurd h.symm (h1 _)
  · rw [pathX_zero, pathX_sig] at h; exact absurd h.symm (h0 u)
  · rw [pathX_one, pathX_sig] at h; exact absurd h (h1 _)
  · rw [pathX_sig, pathX_sig] at h
    have h2 := OnePoint.coe_injective h
    have h3 : u = v := hi (by simpa [pos] using h2)
    rw [h3]

/-- **The path is simple if and only if the ray is injective.** -/
theorem simple_iff (h : Nice e) (hf : Fine e) : (whole e).Simple ↔ Function.Injective e.η := by
  constructor
  · intro hs
    rw [whole_path] at hs
    exact N24_5Ray.injective_eta hf.gen h.top hs
  · intro hi u hu v hv huv
    obtain ⟨ψ, hψ, hr⟩ := run_ofFun (path_cont h) (path_inj hf hi)
    have h1 : (whole e).run u = pathX (pos e 0) 0 (ψ u) := hr u hu
    have h2 : (whole e).run v = pathX (pos e 0) 0 (ψ v) := hr v hv
    rw [h1, h2] at huv
    exact hψ.mono.injOn hu hv (path_inj hf hi (hψ.maps hu) (hψ.maps hv) huv)

/-- Every point of the ray is on the open trace. -/
theorem mem_open (h : Nice e) (hf : Fine e) (u : ℝ) : pt (e.η u) ∈ (whole e).openTrace := by
  have hc := path_cont h
  have h1 : pt (e.η u) ∈ (whole e).trace := by
    unfold whole crv
    rw [N5_2.trace_ofFun hc]
    exact ⟨N24_5Ray.sig u, N24_5Ray.sig_mem u, by rw [pathX_sig]; simp [pos]⟩
  obtain ⟨t, ht, he⟩ := h1
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 => ?_, lt_of_le_of_ne ht.2 fun h0 => ?_⟩, he⟩
  · have h2 : (whole e).run 0 = pathX (pos e 0) 0 0 := N4_3Rep.start_ofFun hc
    rw [← h0, h2, pathX_zero] at he
    exact hf.ne u (OnePoint.coe_injective he).symm
  · have h2 : (whole e).run 1 = pathX (pos e 0) 0 1 := by
      unfold whole
      rw [crv_eq (h.ridge 0)]
      exact N4_3Rep.finish_ofRaw _
    rw [h0, h2, pathX_one] at he
    exact OnePoint.coe_ne_infty _ he.symm

/-- The open trace of an injective ray. -/
theorem open_sub (h : Nice e) (hf : Fine e) (hi : Function.Injective e.η) {y : Sph} (hy : y ∈ (whole e).openTrace) :
    ∃ u, y = pt (e.η u) := by
  obtain ⟨t, ht, rfl⟩ := hy
  obtain ⟨ψ, hψ, hr⟩ := run_ofFun (path_cont h) (path_inj hf hi)
  have h1 : (whole e).run t = pathX (pos e 0) 0 (ψ t) := hr t (Ioo_subset_Icc_self ht)
  obtain ⟨h2, h3⟩ := hψ.maps' ht
  refine ⟨Real.log (ψ t / (1 - ψ t)), ?_⟩
  rw [h1]
  unfold pathX
  rw [ite_eq_right (not_le.2 h2), ite_eq_left h3]
  simp [pos]

/-- A common point of two rays is a common point of their open traces. -/
theorem meet_of_common (h : Nice e) (hf : Fine e) (h' : Nice e') (hf' : Fine e') {s u : ℝ} (he : e'.η u = e.η s) :
    ¬ Disjoint (whole e).openTrace (whole e').openTrace := fun hd =>
  Set.disjoint_left.1 hd (mem_open h hf s) (he ▸ mem_open h' hf' u)

/-- Two injective rays without a common point have disjoint open traces. -/
theorem disjoint_of (h : Nice e) (hf : Fine e) (h' : Nice e') (hf' : Fine e') (hi : Function.Injective e.η)
    (hi' : Function.Injective e'.η) (hn : ¬ ∃ s u, e'.η u = e.η s) :
    Disjoint (whole e).openTrace (whole e').openTrace := by
  refine Set.disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨s, h1⟩ := open_sub h hf hi hy
  obtain ⟨u, h2⟩ := open_sub h' hf' hi' hy'
  exact hn ⟨s, u, OnePoint.coe_injective (h2.symm.trans h1)⟩

/-- The limit path of the stopped sequence of a lift is the whole path of the ray. -/
theorem limit_whole (h : Nice e) (j : ℤ) : Ray.limitPath ⊤ 0 (e.addIndex j).sequence = whole e := h.limitPath j 0

end IGBlueprint.Lib.N29_15Fin
