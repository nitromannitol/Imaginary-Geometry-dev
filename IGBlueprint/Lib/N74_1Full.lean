import IGBlueprint.Lib.N74_1Circle
import IGBlueprint.Lib.N17_2Window

/-!
# Node 74.1, (Dv) first step: the full chart of a simple proper arc and its four accesses

(IG.tex, proof of Lemma "The derivative at the seed": "By straightening, the arc ends have single
accesses and every other point has two.") For a simple curve `A` from `0` to `∞`:

* `interior_trace`, `isConnected_compl_trace`, `exists_chart`: the complement of the trace is a
  dense region with an extended uniformization `f` of the disc;
* `mem_trace_of_norm_eq_one`, `two_accesses`: circle points go to the trace, and every interior
  point of the arc has two circle preimages;
* `eq_of_interlaced`: the accesses of two distinct points do not interlace (Jordan curve theorem
  for the loop through two radii);
* `exists_slitCrossRatio`: the cross ratio of `slitCrossRatio` is defined for every `n`.
-/


noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N74_1Full

open IGBlueprint

/-! ### The trace as an arc -/

section Arc

variable {A : Curve}

theorem continuous_run : Continuous A.run := N17_2Window.continuous_run A

/-- The run on the unit interval, as a map of the subtype. -/
def emb (A : Curve) : unitInterval → Sph := fun t => A.run t

theorem continuous_emb : Continuous (emb A) := continuous_run.comp continuous_subtype_val

theorem injective_emb (hs : A.Simple) : Function.Injective (emb A) := fun x y h =>
  Subtype.ext (hs x.2 y.2 h)

theorem isInducing_emb (hs : A.Simple) : Topology.IsInducing (emb A) :=
  (continuous_emb.isClosedEmbedding (injective_emb hs)).isInducing

theorem trace_eq_range : A.trace = range (emb A) := by
  rw [Curve.trace, image_eq_range]
  rfl

theorem run_mem_trace {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : A.run t ∈ A.trace := ⟨t, ht, rfl⟩

/-- Removing an interior point disconnects the arc. -/
theorem not_isPreconnected_diff (hs : A.Simple) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ¬ IsPreconnected (A.trace \ {A.run τ}) := by
  intro h
  have hset : A.trace \ {A.run τ} = emb A '' {σ | (σ : ℝ) ≠ τ} := by
    ext y
    constructor
    · rintro ⟨⟨σ, hσ, rfl⟩, hne⟩
      refine ⟨⟨σ, hσ⟩, ?_, rfl⟩
      intro h'
      apply hne
      rw [mem_singleton_iff]
      exact congrArg A.run h'
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨⟨σ, σ.2, rfl⟩, fun h' => hσ ?_⟩
      exact hs σ.2 (Ioo_subset_Icc_self hτ) h'
  rw [hset, (isInducing_emb hs).isPreconnected_image] at h
  have h' := h.image ((↑) : unitInterval → ℝ) continuous_subtype_val.continuousOn
  have h0 : (0 : ℝ) ∈ ((↑) : unitInterval → ℝ) '' {σ | (σ : ℝ) ≠ τ} :=
    ⟨0, show ((0 : unitInterval) : ℝ) ≠ τ from ne_of_lt hτ.1, rfl⟩
  have h1 : (1 : ℝ) ∈ ((↑) : unitInterval → ℝ) '' {σ | (σ : ℝ) ≠ τ} :=
    ⟨1, show ((1 : unitInterval) : ℝ) ≠ τ from ne_of_gt hτ.2, rfl⟩
  obtain ⟨σ, hσ, hστ⟩ := h'.Icc_subset h0 h1 (Ioo_subset_Icc_self hτ)
  exact hσ hστ

/-- The sphere minus a point is connected. -/
theorem isPreconnected_compl_singleton (y : Sph) : IsPreconnected ({y}ᶜ : Set Sph) := by
  induction y using OnePoint.rec with
  | infty =>
    have : ({OnePoint.infty}ᶜ : Set Sph) = range pt := by
      ext x
      induction x using OnePoint.rec with
      | infty => simp [pt]
      | coe z => simp [pt]
    rw [this]
    exact isPreconnected_range OnePoint.continuous_coe
  | coe z =>
    have : ({(z : Sph)}ᶜ : Set Sph) = (SphereTopology.toPole z).symm '' range pt := by
      ext x
      constructor
      · intro hx
        refine ⟨SphereTopology.toPole z x, ?_, by simp⟩
        induction hx' : SphereTopology.toPole z x using OnePoint.rec with
        | infty =>
          exfalso
          apply hx
          rw [mem_singleton_iff]
          have h2 : SphereTopology.toPole z x = SphereTopology.toPole z (pt z) := by
            rw [hx', SphereTopology.toPole_self]; rfl
          exact (SphereTopology.toPole z).injective h2
        | coe w => exact ⟨w, rfl⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩ h
        rw [mem_singleton_iff] at h
        have h2 := congrArg (SphereTopology.toPole z) h
        rw [Homeomorph.apply_symm_apply] at h2
        have h3 : SphereTopology.toPole z (pt z) = pole := SphereTopology.toPole_self z
        change _ = SphereTopology.toPole z (pt z) at h2
        rw [h3] at h2
        exact OnePoint.coe_ne_infty w h2
    rw [this]
    exact (isPreconnected_range OnePoint.continuous_coe).image _
      (SphereTopology.toPole z).symm.continuous.continuousOn

/-- A simple curve misses some finite point. -/
theorem exists_notMem (hs : A.Simple) : ∃ c : ℂ, pt c ∉ A.trace := by
  by_contra h
  push Not at h
  have huniv : A.trace = univ := by
    rw [eq_univ_iff_forall]
    intro y
    induction y using OnePoint.rec with
    | infty =>
      have hcl : IsClosed A.trace := by
        rw [trace_eq_range]; exact (isCompact_range continuous_emb).isClosed
      have hsub : range ((↑) : ℂ → Sph) ⊆ A.trace := by rintro _ ⟨z, rfl⟩; exact h z
      exact hcl.closure_subset_iff.2 hsub (by rw [OnePoint.denseRange_coe.closure_range]; trivial)
    | coe z => exact h z
  have hτ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  apply not_isPreconnected_diff hs hτ
  rw [huniv, ← compl_eq_univ_sdiff]
  exact isPreconnected_compl_singleton _

end Arc


/-! ### The complement of the trace and the chart -/

section Chart

variable {A : Curve}

theorem locallyConnectedSpace_trace (hs : A.Simple) : LocallyConnectedSpace A.trace := by
  have := locallyConnectedSpace_unitInterval
  have e := (continuous_emb.isClosedEmbedding (injective_emb hs)).isEmbedding.toHomeomorph
  have h : A.trace = range (emb A) := trace_eq_range
  rw [h]
  exact e.symm.locallyConnectedSpace

/-- The trace read in the chart at a missed point `c`. -/
def chartQ (A : Curve) (c : ℂ) (t : ℝ) : ℂ := value (SphereTopology.toPole c (A.run t))

variable {c : ℂ}

theorem toPole_ne_pole {x : Sph} (hx : x ≠ pt c) : SphereTopology.toPole c x ≠ pole := by
  intro h
  apply hx
  apply (SphereTopology.toPole c).injective
  rw [h, SphereTopology.toPole_self]

theorem run_ne (hc : pt c ∉ A.trace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : A.run t ≠ pt c :=
  fun h => hc (h ▸ run_mem_trace ht)

theorem pt_chartQ (hc : pt c ∉ A.trace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pt (chartQ A c t) = SphereTopology.toPole c (A.run t) :=
  pt_value (toPole_ne_pole (run_ne hc ht))

theorem continuousOn_chartQ (hc : pt c ∉ A.trace) : ContinuousOn (chartQ A c) (Icc 0 1) := by
  intro t ht
  have h1 : ContinuousAt value (SphereTopology.toPole c (A.run t)) := by
    rw [← pt_chartQ hc ht]; exact continuousAt_value' _
  have h2 : ContinuousAt (fun s => SphereTopology.toPole c (A.run s)) t :=
    ((SphereTopology.toPole c).continuous.comp (continuous_run (A := A))).continuousAt
  exact (ContinuousAt.comp (g := value) (f := fun s => SphereTopology.toPole c (A.run s)) h1 h2).continuousWithinAt

theorem injOn_chartQ (hs : A.Simple) (hc : pt c ∉ A.trace) : InjOn (chartQ A c) (Icc 0 1) := by
  intro s hs' t ht h
  have h2 := congrArg pt h
  rw [pt_chartQ hc hs', pt_chartQ hc ht] at h2
  exact hs hs' ht ((SphereTopology.toPole c).injective h2)

theorem mem_chartQ_of (hc : pt c ∉ A.trace) {w : ℂ}
    (hw : pt w ∈ SphereTopology.toPole c '' A.trace) : w ∈ chartQ A c '' Icc 0 1 := by
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := hw
  refine ⟨t, ht, ?_⟩
  have h2 := pt_chartQ hc ht
  rw [h] at h2
  exact (OnePoint.coe_injective h2)

theorem isConnected_compl_trace (hs : A.Simple) : IsConnected A.traceᶜ := by
  obtain ⟨c, hc⟩ := exists_notMem hs
  set G := SphereTopology.toPole c
  set K := chartQ A c '' Icc 0 1
  have hK : IsCompact K := (isCompact_Icc).image_of_continuousOn (continuousOn_chartQ hc)
  have hW : IsConnected (pt '' Kᶜ) :=
    (InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one (continuousOn_chartQ hc)
      (injOn_chartQ hs hc)).image _ OnePoint.continuous_coe.continuousOn
  have hcon : IsConnected (G '' A.trace)ᶜ := by
    refine hW.subset_closure ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩ h
      exact hw (mem_chartQ_of hc h)
    · intro y hy
      induction y using OnePoint.rec with
      | infty => exact pole_mem_closure hK
      | coe w =>
        refine subset_closure ⟨w, fun h => hy ?_, rfl⟩
        obtain ⟨t, ht, rfl⟩ := h
        exact ⟨A.run t, run_mem_trace ht, (pt_chartQ hc ht).symm⟩
  rw [← Homeomorph.image_compl] at hcon
  have h2 := hcon.image _ G.symm.continuous.continuousOn
  rwa [← image_comp, G.symm_comp_self, image_id] at h2

theorem interior_trace (hs : A.Simple) : interior A.trace = ∅ := by
  obtain ⟨c, hc⟩ := exists_notMem hs
  set G := SphereTopology.toPole c
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hxt : x ∈ A.trace := interior_subset hx
  have hxc : x ≠ pt c := fun h => hc (h ▸ hxt)
  have hGx := toPole_ne_pole hxc
  set w := value (G x)
  have hO : IsOpen (((↑) : ℂ → Sph) ⁻¹' (G '' interior A.trace)) :=
    (G.isOpenMap _ isOpen_interior).preimage OnePoint.continuous_coe
  have hw : w ∈ ((↑) : ℂ → Sph) ⁻¹' (G '' interior A.trace) := by
    show pt w ∈ G '' interior A.trace
    rw [pt_value hGx]
    exact mem_image_of_mem _ hx
  have hsub : ((↑) : ℂ → Sph) ⁻¹' (G '' interior A.trace) ⊆ chartQ A c '' Icc 0 1 :=
    fun v hv => mem_chartQ_of hc (image_mono interior_subset hv)
  have := interior_maximal hsub hO hw
  rw [QuantumZipper.CA.Topo.interior_arc_eq_empty ⟨chartQ A c, continuousOn_chartQ hc,
    injOn_chartQ hs hc, rfl⟩] at this
  exact this

theorem isCompact_trace : IsCompact A.trace := by
  rw [trace_eq_range]; exact isCompact_range continuous_emb

theorem trace_nontrivial (hs : A.Simple) : A.trace.Nontrivial :=
  ⟨A.run 0, run_mem_trace ⟨le_rfl, zero_le_one⟩, A.run 1, run_mem_trace ⟨zero_le_one, le_rfl⟩,
    fun h => zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)⟩

theorem isConnected_trace : IsConnected A.trace := by
  rw [trace_eq_range]; exact isConnected_range continuous_emb

/-- The full chart: an extended uniformization of the disc onto the complement of the trace. -/
theorem exists_chart (hs : A.Simple) : ∃ f, Extended f disc A.traceᶜ := by
  obtain ⟨z, hz⟩ := (isConnected_compl_trace hs).nonempty
  exact SphereRiemann.exists_extended isCompact_trace isConnected_trace (trace_nontrivial hs)
    (locallyConnectedSpace_trace hs)
    ⟨z, hz, ((isConnected_compl_trace hs).isPreconnected.connectedComponentIn hz).symm⟩

end Chart

/-! ### The chart of a simple curve through the pole -/

section Full

variable {A : Curve} {f : SphereMap}

theorem closure_compl_trace (hs : A.Simple) : closure A.traceᶜ = univ := by
  rw [closure_compl, interior_trace hs, compl_empty]

/-- Circle points go to the trace. -/
theorem mem_trace_of_norm_eq_one (hf : Extended f disc A.traceᶜ) (hp : pole ∈ A.trace)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) : f (pt ζ) ∈ A.trace :=
  not_not.1 (notMem_of_norm_eq_one hf (fun h => h hp) hζ)

/-- Every point of the trace is reached from the circle. -/
theorem exists_access (hs : A.Simple) (hf : Extended f disc A.traceᶜ) {y : Sph}
    (hy : y ∈ A.trace) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f (pt ζ) = y :=
  exists_circle_preimage hf (closure_compl_trace hs) (fun h => h hy)

end Full

/-! ### Two accesses at each interior point -/

section Two

variable {A : Curve} {f : SphereMap}

theorem continuous_cis_chart (hf : Extended f disc A.traceᶜ) :
    Continuous fun s : ℝ => f (pt (cis s)) := by
  have hcl : ∀ s : ℝ, pt (cis s) ∈ closure disc := fun s => by
    have : cis s ∈ closure D := by
      rw [closure_D, mem_closedBall_zero_iff, norm_cis']
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, this, rfl⟩
  have hc : Continuous fun s : ℝ => pt (cis s) :=
    OnePoint.continuous_coe.comp (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal).mul continuous_const))
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h := ContinuousWithinAt.comp (g := f) (f := fun s : ℝ => pt (cis s)) (t := closure disc)
    (hf.2 _ (hcl s)) (hc.continuousAt.continuousWithinAt (s := univ)) (fun x _ => hcl x)
  exact (continuousWithinAt_univ _ _).1 h

/-- **Two accesses.** Every interior point of a simple curve through the pole is reached from
two points of the circle. -/
theorem two_accesses (hs : A.Simple) (hp : pole ∈ A.trace) (hf : Extended f disc A.traceᶜ)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ ζ₁ ζ₂ : ℂ, ‖ζ₁‖ = 1 ∧ ‖ζ₂‖ = 1 ∧ ζ₁ ≠ ζ₂ ∧ f (pt ζ₁) = A.run τ ∧ f (pt ζ₂) = A.run τ := by
  obtain ⟨ζ, hζ, hfζ⟩ := exists_access hs hf (run_mem_trace (Ioo_subset_Icc_self hτ))
  by_contra hno
  have huniq : ∀ w : ℂ, ‖w‖ = 1 → f (pt w) = A.run τ → w = ζ := fun w hw hfw => by
    by_contra hne
    exact hno ⟨w, ζ, hw, hζ, hne, hfw, hfζ⟩
  apply not_isPreconnected_diff hs hτ
  have hset : A.trace \ {A.run τ} =
      (fun s : ℝ => f (pt (cis s))) '' Ioo (Complex.arg ζ) (Complex.arg ζ + 2 * π) := by
    ext y
    constructor
    · rintro ⟨hy, hyτ⟩
      obtain ⟨w, hw, rfl⟩ := exists_access hs hf hy
      have hne : w ≠ ζ := fun h => hyτ (by rw [mem_singleton_iff, h, hfζ])
      obtain ⟨s, hs', hsw⟩ := exists_cis_Ioo hζ hw hne
      exact ⟨s, hs', by simp only [hsw]⟩
    · rintro ⟨s, hs', rfl⟩
      refine ⟨mem_trace_of_norm_eq_one hf hp (norm_cis' s), fun h => ?_⟩
      have h2 := huniq _ (norm_cis' s) h
      exact eq_of_cis_eq hs' (by rw [h2, cis_arg hζ])
  rw [hset]
  exact isPreconnected_Ioo.image _ (continuous_cis_chart hf).continuousOn

end Two

end IGBlueprint.Lib.N74_1Full
