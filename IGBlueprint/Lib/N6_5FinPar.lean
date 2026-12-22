import IGBlueprint.Lib.N6_5FinTime
import IGBlueprint.Lib.N23_1FinCode

/-!
# Node 6.5: a chord of a pocket changed after its first visit of a closed set

* `Par X r φ`: the simple curve `X` runs through `r` on the clock `φ`;
* `par_map`: the image of a simple curve under an injective chart;
* `arm_move`: for almost every path `ζ` of the disk `i` that visits the closed set `K` there is a
  path off a given null set with the same part up to that visit, and off the closed set `S`
  (a part of the boundary) afterwards;
* `arm_off`: with positive probability the path of a disk with both ends off `S` misses `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N15_4Fin

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

theorem first_spec {K : Set Sph} (hK : IsClosed K) {c : Curve} (h : c.firstTime K < 1) :
    c.run (c.firstTime K) ∈ K := by
  have := rep_ft hK (hits_of_lt hK h)
  rw [← N1_2.run_eq_rep] at this
  exact this

theorem first_min {K : Set Sph} {c : Curve} {s : ℝ} (h0 : 0 ≤ s) (hs : s < c.firstTime K) :
    c.run s ∉ K := fun h =>
  absurd (csInf_le (ft_bdd K c) (mem_insert_of_mem _
    ⟨⟨h0, hs.le.trans (ft_mem K c).2⟩, h⟩)) (not_le.2 hs)

theorem first_le {K : Set Sph} {c : Curve} {s : ℝ} (hs : s ∈ I) (h : c.run s ∈ K) :
    c.firstTime K ≤ s := csInf_le (ft_bdd K c) (mem_insert_of_mem _ ⟨hs, h⟩)

/-- The simple curve `X` runs through `r` on the clock `φ`. -/
structure Par (X : Curve) (r : ℝ → Sph) (φ : ℝ → ℝ) : Prop where
  simple : X.Simple
  mem : ∀ t ∈ I, φ t ∈ I
  run : ∀ t ∈ I, X.run (φ t) = r t
  mono : StrictMonoOn φ I
  surj : ∀ u ∈ I, ∃ t ∈ I, φ t = u

namespace Par

variable {X : Curve} {r : ℝ → Sph} {φ : ℝ → ℝ} (h : Par X r φ)
include h

theorem zero : φ 0 = 0 := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨t, ht, he⟩ := h.surj 0 h0
  exact le_antisymm ((h.mono.monotoneOn h0 ht ht.1).trans he.le) (h.mem 0 h0).1

theorem one : φ 1 = 1 := by
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨t, ht, he⟩ := h.surj 1 h1
  exact le_antisymm (h.mem 1 h1).2 (he.ge.trans (h.mono.monotoneOn ht h1 ht.2))

theorem image {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    X.run '' Icc (φ s) (φ t) = r '' Icc s t := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h.surj u ⟨(h.mem s hs).1.trans hu.1, hu.2.trans (h.mem t ht).2⟩
    exact ⟨q, ⟨(h.mono.le_iff_le hs hq).1 hu.1, (h.mono.le_iff_le hq ht).1 hu.2⟩, (h.run q hq).symm⟩
  · rintro ⟨q, hq, rfl⟩
    have hqI : q ∈ I := ⟨hs.1.trans hq.1, hq.2.trans ht.2⟩
    exact ⟨φ q, ⟨(h.mono.le_iff_le hs hqI).2 hq.1, (h.mono.le_iff_le hqI ht).2 hq.2⟩, h.run q hqI⟩

/-- The first visit of a set. -/
theorem first {K : Set Sph} {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hK : r t₀ ∈ K)
    (hb : ∀ s ∈ Ico 0 t₀, r s ∉ K) : X.firstTime K = φ t₀ := by
  refine le_antisymm (first_le (h.mem _ ht₀) (by rwa [h.run _ ht₀])) ?_
  refine le_csInf (insert_nonempty _ _) ?_
  rintro x (rfl | ⟨hx, hxK⟩)
  · exact (h.mem _ ht₀).2
  · obtain ⟨t, ht, rfl⟩ := h.surj x hx
    rw [h.run t ht] at hxK
    refine (h.mono.le_iff_le ht₀ ht).2 ?_
    by_contra hn
    exact hb t ⟨ht.1, not_le.1 hn⟩ hxK

end Par

/-- **The image of a simple curve under an injective chart.** -/
theorem par_map {z : Curve} (hz : z.Simple) (ht : z.trace ⊆ closure half) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) :
    ∃ φ, Par (z.map f) (fun t => f (z.run t)) φ := by
  set p := N17_2Chart.comp f z.rep hf fun u => ht (N17_2Chart.rep_mem_trace z u) with hp
  have e : z.map f = Curve.ofRaw p := N17_2Chart.map_eq isClosed_closure.isCompact ht hf
  have hzr : Function.Injective z.rep := N7_1C.injective_rep hz
  have hpi : Function.Injective p := fun a b hab =>
    hzr (hi (ht (N17_2Chart.rep_mem_trace z a)) (ht (N17_2Chart.rep_mem_trace z b)) hab)
  have hL := N4_5B.clock_pos hpi
  rw [e]
  refine ⟨fun t => N4_3Rep.Phi p (projIcc 0 1 zero_le_one t), N4_5B.simple_ofRaw hpi,
    fun t _ => (N4_3Rep.Phi p _).2, fun t ht' => ?_, fun s hs t ht' hst => ?_, fun u hu => ?_⟩
  · show (Curve.ofRaw p).run (N4_3Rep.Phi p (projIcc 0 1 zero_le_one t)) = f (z.run t)
    rw [N4_5B.run_Phi hpi, projIcc_of_mem _ ht', show z.run t = z.rep ⟨t, ht'⟩ from
      N17_2Chart.run_coe z ⟨t, ht'⟩]
    rfl
  · show (N4_3Rep.Phi p (projIcc 0 1 zero_le_one s) : ℝ) < N4_3Rep.Phi p (projIcc 0 1 zero_le_one t)
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht']
    refine lt_of_le_of_ne (N4_3Rep.Phi_mono p (show (⟨s, hs⟩ : I) ≤ ⟨t, ht'⟩ from hst.le)) fun he => ?_
    exact hst.ne (congrArg Subtype.val (N4_5B.Phi_inj hpi (Subtype.ext he)))
  · obtain ⟨t, ht'⟩ := N4_3Rep.Phi_surj p hL ⟨u, hu⟩
    refine ⟨t, t.2, ?_⟩
    show (N4_3Rep.Phi p (projIcc 0 1 zero_le_one (t : ℝ)) : ℝ) = u
    rw [projIcc_val, ht']

variable {σ : Side} {c : Curve} {k b : ℝ} {w : Word}

/-- The set `K` read in the chart `f`. -/
def pull (f : SphereMap) (K : Set Sph) : Set Sph := closure half ∩ f ⁻¹' K

theorem isClosed_pull {f : SphereMap} (hf : ContinuousOn f (closure half)) {K : Set Sph}
    (hK : IsClosed K) : IsClosed (pull f K) := hf.preimage_isClosed_of_isClosed isClosed_closure hK

theorem mem_trace_of {z : Curve} {t : ℝ} (ht : t ∈ I) : z.run t ∈ z.trace := mem_image_of_mem _ ht

/-- The first visit of `K` by the image. -/
theorem map_first {z : Curve} (ht : z.trace ⊆ closure half) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) {φ : ℝ → ℝ}
    (hφ : Par (z.map f) (fun t => f (z.run t)) φ) {K : Set Sph} (hK : IsClosed K)
    (h : z.firstTime (pull f K) < 1) : (z.map f).firstTime K = φ (z.firstTime (pull f K)) := by
  have hI := ft_mem (pull f K) z
  exact hφ.first hI (first_spec (isClosed_pull hf hK) h).2
    fun s hs hsK => first_min hs.1 hs.2 ⟨ht (mem_trace_of ⟨hs.1, hs.2.le.trans hI.2⟩), hsK⟩

/-- Images of chords with the same part up to the visit. -/
theorem map_through {z z' : Curve} (hz : Good z) (hz' : Good z') {f : SphereMap}
    (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {K : Set Sph}
    (hK : IsClosed K) (h0 : f (pt 0) ∉ K) (h : z.firstTime (pull f K) < 1)
    (h' : z'.firstTime (pull f K) < 1) (he : z.through (pull f K) = z'.through (pull f K)) :
    (z.map f).through K = (z'.map f).through K := by
  obtain ⟨φ, hφ⟩ := par_map hz.1 hz.2.2.2 hf hi
  obtain ⟨φ', hφ'⟩ := par_map hz'.1 hz'.2.2.2 hf hi
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have key : ∀ {z : Curve} (_ : Good z) {φ : ℝ → ℝ} (hφ : Par (z.map f) (fun t => f (z.run t)) φ)
      (h : z.firstTime (pull f K) < 1),
      (z.map f).firstTime K = φ (z.firstTime (pull f K)) ∧ 0 < φ (z.firstTime (pull f K)) ∧
      (z.map f).run '' Icc 0 (φ (z.firstTime (pull f K))) = f '' (z.through (pull f K)).trace ∧
      (z.map f).run 0 = f (pt 0) ∧
      (z.map f).run (φ (z.firstTime (pull f K))) = f (z.through (pull f K)).finish := by
    intro z hz φ hφ h
    have hI := ft_mem (pull f K) z
    have hpos : 0 < z.firstTime (pull f K) := by
      refine lt_of_le_of_ne hI.1 fun he => h0 ?_
      have := (first_spec (isClosed_pull hf hK) h).2
      rw [← he, show z.run 0 = pt 0 from hz.2.1] at this
      exact this
    have hz0 : (z.map f).run 0 = f (pt 0) := by
      have := hφ.run 0 h0I
      rwa [hφ.zero, show z.run 0 = pt 0 from hz.2.1] at this
    refine ⟨map_first hz.2.2.2 hf hφ hK h, ?_, ?_, hz0, ?_⟩
    · have := hφ.mono h0I hI hpos
      rwa [hφ.zero] at this
    · have := hφ.image h0I hI
      rw [hφ.zero] at this
      rw [this, Curve.through, N15_1.trace_part z le_rfl hI.1 hI.2, image_image]
    · rw [hφ.run _ hI, Curve.through, N1_1J.part_finish]
  obtain ⟨a1, a2, a3, a4, a5⟩ := key hz hφ h
  obtain ⟨b1, b2, b3, b4, b5⟩ := key hz' hφ' h'
  rw [Curve.through, Curve.through, a1, b1]
  exact part_ext hφ.simple hφ'.simple le_rfl a2 (hφ.mem _ (ft_mem _ _)).2 le_rfl b2
    (hφ'.mem _ (ft_mem _ _)).2 (by rw [a3, b3, he]) (by rw [a4, b4]) (by rw [a5, b5, he])

/-- The real points read in `S`. -/
def reals (f : SphereMap) (S : Set Sph) : Set ℝ := {x | f (realPt x) ∈ S}

theorem compact_reals {f : SphereMap} (hf : ContinuousOn f (closure half)) {S : Set Sph}
    (hS : IsClosed S) (hp : f pole ∉ S) : IsCompact (reals f S) := by
  have hg : Continuous fun x : ℝ => f (realPt x) :=
    hf.comp_continuous continuous_realPt N9_8.realPt_mem_closure_half
  have h2 : ∀ᶠ x : ℝ in cocompact ℝ, f (realPt x) ∈ Sᶜ := by
    have h3 : Tendsto realPt (cocompact ℝ) (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2
        ⟨tendsto_realPt, Eventually.of_forall N9_8.realPt_mem_closure_half⟩
    have h4 : Tendsto (fun x => f (realPt x)) (cocompact ℝ) (𝓝 (f pole)) :=
      (hf pole N4_5.pole_mem_closure_half).tendsto.comp h3
    exact h4.eventually (hS.isOpen_compl.mem_nhds hp)
  obtain ⟨C, hC, hCs⟩ := Filter.mem_cocompact.1 h2
  refine hC.of_isClosed_subset (hS.preimage hg) fun x hx => ?_
  by_contra hn
  exact hCs hn hx

/-- A chord off the real points read in `S` has its image off `S`. -/
theorem image_off {f : SphereMap} {S : Set Sph} (hSh : MapsTo f half Sᶜ) (hp : f pole ∉ S)
    {A : Set Sph} (hA : A ⊆ closure half) (h : Disjoint A (realPt '' reals f S)) :
    Disjoint (f '' A) S := by
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hqS
  rcases N5_2Fin.closure_half_cases' (hA hq) with h1 | rfl | ⟨x, rfl⟩
  · exact hSh h1 hqS
  · exact hp hqS
  · exact disjoint_left.1 h hq (mem_image_of_mem _ hqS)

theorem chart_half {p : Pocket} (hp : p.ofChord c) : MapsTo p.chart half half := fun _ hz =>
  (N6_6Region.dom_in hp).trans sdiff_subset (hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo hz)

theorem good_iff {z : Curve} (h : N4_5I.Good z) : Good z := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end IGBlueprint.Lib.N6_5Fin
