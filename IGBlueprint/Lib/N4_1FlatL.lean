import IGBlueprint.Lib.N4_1L2
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N1_1Curve

/-! # Node 4.1: the chart of a valid launch is flat at the middle contacts

`flatAt_launch`: for a valid nest and launch, `localCoord A.embed` is a flat chart
(`FlatAt`) of the outer corridor at the contact points of the middle one: each contact point lies
strictly inside the outer flat and off the outer edge, so a half-disk around it lies in the outer
cap, the chart is continuous and injective on the closed half-disk (the embedding is, and never
hits the pole there), and real on the axis (`A.embed (realPt x) = realPt (A.wall x)`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N4_1

open IGBlueprint IGBlueprint.Lib.N2_2Integrand

theorem real_not_onSphere_cap {C : Cap} (hC : C.valid) (x : ℝ) : realPt x ∉ onSphere C.inside := by
  rintro ⟨z, hz, hzx⟩
  have hz' : z = (x : ℂ) := OnePoint.coe_injective hzx
  have him : 0 < z.im := inside_le_hWin hC hz
  rw [hz'] at him
  simp at him

theorem contact_strict {N : Nest} (hN : N.valid) {x : ℝ}
    (hx : (x : ℂ) ∈ closure (points N.middle.inside)) :
    (N.outer.l < x ∧ x < N.outer.r) ∧ realPt x ∉ N.outer.edge.trace := by
  obtain ⟨-, -, hO, -, -, -, hsub, hdisj⟩ := hN
  have h1 : realPt x ∈ closure (onSphere N.middle.inside) :=
    map_mem_closure (f := ((↑) : ℂ → OnePoint ℂ)) OnePoint.continuous_coe hx (mapsTo_image _ _)
  have hE : realPt x ∉ N.outer.edge.trace := fun h => Set.disjoint_left.1 hdisj h1 h
  have h2 : realPt x ∈ closure (onSphere N.outer.inside) := closure_mono hsub h1
  rw [closure_eq_self_union_frontier, frontier_of_valid hO] at h2
  rcases h2 with h | h | ⟨y, hy, hyx⟩
  · exact absurd h (real_not_onSphere_cap hO x)
  · exact absurd h hE
  · have hxy : y = x := Complex.ofReal_inj.1 (OnePoint.coe_injective hyx)
    subst hxy
    refine ⟨⟨lt_of_le_of_ne hy.1 fun he => hE ?_, lt_of_le_of_ne hy.2 fun he => hE ?_⟩, hE⟩
    · rw [← he, ← show N.outer.edge.start = realPt N.outer.l from hO.2.2.2.1]
      exact ⟨0, unitInterval.zero_mem, rfl⟩
    · rw [he, ← show N.outer.edge.finish = realPt N.outer.r from hO.2.2.2.2.1]
      exact ⟨1, unitInterval.one_mem, rfl⟩

/-- **The chart of a valid launch is flat at the middle contacts.** -/
theorem flatAt_launch {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N) :
    FlatAt N.outer.inside N.middle.inside (localCoord A.embed) := by
  intro x hx
  obtain ⟨⟨hxl, hxr⟩, hxE⟩ := contact_strict hN hx
  obtain ⟨ε, hε, hup, hcl⟩ := nhd_inside hN.2.2.1 ⟨hxl.le, hxr.le⟩ hxE
  set δ := min ε (min (x - N.outer.l) (N.outer.r - x)) with hδdef
  have hδ : 0 < δ := lt_min hε (lt_min (by linarith) (by linarith))
  have hδε : ∀ w ∈ ball (x : ℂ) δ, w ∈ ball (x : ℂ) ε := fun w hw =>
    ball_subset_ball (min_le_left _ _) hw
  obtain ⟨-, -, hcont, hinj, -, hpole, -, -, -, hwall⟩ := hA
  have hclw : ∀ w ∈ ball (x : ℂ) δ ∩ {z | 0 ≤ z.im},
      pt w ∈ closure (onSphere N.outer.inside) := fun w hw => hcl w (hδε w hw.1) hw.2
  have hval : ∀ w ∈ ball (x : ℂ) δ ∩ {z | 0 ≤ z.im},
      A.embed (pt w) = pt (localCoord A.embed w) := by
    intro w hw
    have hne : A.embed (pt w) ≠ pole := fun h => hpole ⟨pt w, hclw w hw, h⟩
    rcases h : A.embed (pt w) with _ | z
    · exact absurd h hne
    · show _ = pt (value (A.embed (pt w)))
      rw [h]
      rfl
  refine ⟨δ, hδ, fun w hw => ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, hz, hzw⟩ := hup w (hδε w hw.1) hw.2
    rwa [OnePoint.coe_injective hzw] at hz
  · intro w hw
    have hc1 : ContinuousWithinAt (A.embed ∘ pt) (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) w :=
      (hcont (pt w) (hclw w hw)).comp OnePoint.continuous_coe.continuousWithinAt
        (fun z hz => hclw z hz)
    have hc2 : ContinuousAt value (A.embed (pt w)) := by
      rw [hval w hw]
      exact N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := A.embed ∘ pt) hc2 hc1
  · intro w hw him
    have hwre : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    have hre : |w.re - x| < δ := by
      calc |w.re - x| = |(w - x).re| := by simp
        _ ≤ ‖w - x‖ := Complex.abs_re_le_norm _
        _ = dist w (x : ℂ) := (dist_eq_norm _ _).symm
        _ < δ := hw
    have h1 : δ ≤ x - N.outer.l := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ N.outer.r - x := (min_le_right _ _).trans (min_le_right _ _)
    have hflat : w.re ∈ N.outer.flat := by
      rw [abs_lt] at hre
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    show (value (A.embed (pt w))).im = 0
    rw [hwre]
    show (value (A.embed (realPt w.re))).im = 0
    rw [hwall _ hflat]
    show ((A.wall w.re : ℝ) : ℂ).im = 0
    simp
  · intro w₁ h₁ w₂ h₂ he
    have hc : A.embed (pt w₁) = A.embed (pt w₂) := by rw [hval w₁ h₁, hval w₂ h₂, he]
    exact OnePoint.coe_injective (hinj (hclw w₁ h₁) (hclw w₂ h₂) hc)

theorem nonempty_points_cap {C : Cap} (hC : C.valid) : (points C.inside).Nonempty := by
  obtain ⟨z₀, hz₀, hU⟩ := hC.2.2.2.2.2.1
  have hne : (onSphere C.inside).Nonempty := by
    rw [hU]
    exact ⟨z₀, mem_connectedComponentIn hz₀⟩
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := hne
  exact ⟨z, hz⟩

theorem isCompact_closure_cap {C : Cap} (hC : C.valid) :
    IsCompact (closure (points C.inside)) := by
  have hp : pole ∉ closure (onSphere C.inside) := hC.2.2.2.2.2.2.2
  have hn : (closure (onSphere C.inside))ᶜ ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) :=
    isClosed_closure.isOpen_compl.mem_nhds hp
  obtain ⟨s, ⟨hsc, hsk⟩, hss⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hn
  have hsub : points C.inside ⊆ s := by
    intro z hz
    by_contra hzs
    exact hss (Or.inl ⟨z, hzs, rfl⟩) (subset_closure ⟨z, hz, rfl⟩)
  exact hsk.of_isClosed_subset isClosed_closure (hsc.closure_subset_iff.2 hsub)

/-- (b1), the mean side: the pulled-back means of matched launches differ by a function vanishing
at the middle contact segments. -/
def MeanMatch (q : ℝ) : Prop :=
  ∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
    ∀ x : ℝ, (x : ℂ) ∈ closure (points N.middle.inside) → ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (x - r) (x + r), Tendsto
        (fun z => (A.word.mean q (localCoord A.embed z) - chi q * A.arg z) -
          (B.word.mean q (localCoord B.embed z) - chi q * B.arg z)) (𝓝[H] (t : ℂ)) (𝓝 0)

/-- (b2): the graph of one matched launch also reads the segment of the other. -/
def GraphShare (q : ℝ) : Prop :=
  ∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
    ∀ G : Fld N.middle.inside → Curve, Measurable G →
      (∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1) →
      ∀ᵐ x ∂paired q B.word, G (B.localField N q x.2) = B.segment N x.1

/-- **(b1) for valid launches**: the local-field laws are equivalent once the means match. -/
theorem localLaw_equiv {q : ℝ} {N : Nest} (hN : N.valid) {A B : Launch} (hA : A.valid N)
    (hB : B.valid N)
    (hlim : ∀ x : ℝ, (x : ℂ) ∈ closure (points N.middle.inside) → ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (x - r) (x + r), Tendsto
        (fun z => (A.word.mean q (localCoord A.embed z) - chi q * A.arg z) -
          (B.word.mean q (localCoord B.embed z) - chi q * B.arg z)) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Equivalent (localLaw N q A) (localLaw N q B) := by
  have hsub := middle_subset_outer hN
  have hmid := hN.2.1
  obtain ⟨z₀, hz₀⟩ := nonempty_points_cap hmid
  have hcl : closure (points N.middle.inside) ∩ H ⊆ points N.outer.inside := by
    rintro z ⟨hz, hzH⟩
    have h1 : pt z ∈ closure (onSphere N.middle.inside) :=
      map_mem_closure (f := ((↑) : ℂ → OnePoint ℂ)) OnePoint.continuous_coe hz (mapsTo_image _ _)
    have h2 : pt z ∈ closure (onSphere N.outer.inside) := closure_mono hN.2.2.2.2.2.2.1 h1
    rw [closure_eq_self_union_frontier, frontier_of_valid hN.2.2.1] at h2
    rcases h2 with ⟨w, hw, hwz⟩ | h | ⟨y, -, hyz⟩
    · rwa [← OnePoint.coe_injective hwz]
    · exact absurd h (Set.disjoint_left.1 hN.2.2.2.2.2.2.2 h1)
    · have : (y : ℂ) = z := OnePoint.coe_injective hyz
      have him : (0 : ℝ) < z.im := hzH
      rw [← this] at him
      simp at him
  obtain ⟨-, -, -, -, -, -, hdA, hlA, -⟩ := id hA
  obtain ⟨-, -, -, -, -, -, hdB, hlB, -⟩ := id hB
  have hmaps : ∀ {C : Launch}, C.valid N →
      MapsTo (localCoord C.embed) (points N.outer.inside) H := fun hC z hz =>
    (embed_pt hC hz).2
  exact local_equiv_of_charts (mean_ext A.word q).1 (mean_ext B.word q).1
    (fun z hz => inside_le_hWin hN.2.2.1 hz) hsub (isCompact_closure_cap hmid) hcl ⟨z₀, hz₀⟩
    hdA (injOn_localCoord hA) (hmaps hA) hlA (flatAt_launch hN hA)
    hdB (injOn_localCoord hB) (hmaps hB) hlB (flatAt_launch hN hB) hlim

/-- **L2 from (b1) and (b2).** -/
theorem experimentEquivalent_of {q : ℝ} (hq : 0 < q) (hM : MeanMatch q) (hG : GraphShare q) :
    ExperimentEquivalent q := fun N A B hN hA hB hAB =>
  experiment_equiv_of_local hq hN hA hB (localLaw_equiv hN hA hB (hM N A B hN hA hB hAB))
    (hG N A B hN hA hB hAB)

/-- **Node 4.1 from its three remaining parts**: the mean side (b1) of L2, the common graph (b2),
and statement V1 (`BV`) for the conditional domain of a fitting corridor. -/
theorem n4_1_of_parts {q : ℝ} (hq : 0 < q) (hM : MeanMatch q) (hG : GraphShare q)
    (hBV : ∀ (C : Corridor) (V : Window), C.fits V → ∀ (hd : DifferentiableOn ℂ C.f (points C.outer))
      (hi : InjOn C.f (points C.outer)), BV V (imgWin C.outer C.f hd hi) C.f C.obs) :
    (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m) :=
  n4_1_of_vside hq (experimentEquivalent_of hq hM hG) (vside_of_bv hBV)

end IGBlueprint.Lib.N4_1
