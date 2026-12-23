import IGBlueprint.Lib.N42_2_First
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N5_4Restart

/-!
# Node 42.2: equal segments give an initial part

`map_prefix`: the image of an initial part is an initial part of the image.
`segment_prefix`: when two launches read the same local segment on the curves `d` and `c`, a part of
`c` inside the inner cap, read in the coordinate of `d`, is an initial part of `d`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open scoped unitInterval

theorem prefix_refl (c : Curve) : c.Prefix c := ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one c⟩

theorem trace_mono {d c : Curve} (h : d.Prefix c) : d.trace ⊆ c.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [N15_1.trace_part c le_rfl ht.1 ht.2]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, rfl⟩

/-- **The image of an initial part is an initial part of the image.** -/
theorem map_prefix {c d : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) (h : d.Prefix c) :
    (d.map F).Prefix (c.map F) := by
  by_cases hne : ∃ x ∈ c.trace, ∃ y ∈ c.trace, F x ≠ F y
  · exact map_prefix422 (N5_4.isCompact_trace c) subset_rfl hF hne h
  · push Not at hne
    have h0 : c.run 0 ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h1 : EqOn F (fun _ => F (c.run 0)) c.trace := fun x hx => hne x hx _ h0
    rw [N17_2Chart.map_congr subset_rfl h1, N17_2Chart.map_congr (trace_mono h) h1]
    exact prefix_refl _

/-- **Equal segments give an initial part.** -/
theorem segment_prefix {R r₁ r₂ r₃ : ℝ} {Q E : ℂ → ℂ} (hQ : Sym R Q) (hE : Sym R E) (h₁ : 0 < r₁)
    (h₂ : r₁ < r₂) (h₃ : r₂ < r₃) (hR : r₃ < R) {w v : Word} (hw : w.ready) (hv : v.ready)
    {a b : ℂ → ℝ} (ha : Lift (ball 0 R) Q a) (hb : Lift (ball 0 R) E b) {c d : Curve}
    (hc0 : c.run 0 = pt 0) (hc : c.trace ⊆ closure half) (hd0 : d.run 0 = pt 0)
    (hd : d.trace ⊆ closure half)
    (h : (lau w Q a).segment (nst r₁ r₂ r₃) d = (lau v E b).segment (nst r₁ r₂ r₃) c)
    {g : SphereMap} (hg : ∀ z ∈ cdisk r₁, g (pt (E z)) = pt (Q z))
    {T : ℝ} (hT : T ∈ I) (hin : ∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) r₁, c.run t = pt (E z)) :
    ((c.part 0 T).map g).Prefix d := by
  have hN := nst_valid h₁ h₂ h₃
  have h3 : 0 < r₃ := (h₁.trans h₂).trans h₃
  have hvQ := lau_valid (r₁ := r₁) (r₂ := r₂) hQ h3 hR hw ha
  have hvE := lau_valid (r₁ := r₁) (r₂ := r₂) hE h3 hR hv hb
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
  have hin1 : closure (onSphere (nst r₁ r₂ r₃).inner.inside) = pt '' cdisk r₁ := closure_outer h₁
  have hout : closure (onSphere (nst r₁ r₂ r₃).outer.inside) = pt '' cdisk r₃ := closure_outer h3
  have hsub13 : cdisk r₁ ⊆ cdisk r₃ := fun z hz => ⟨hz.1, hz.2.trans (h₂.trans h₃).le⟩
  set cE := c.through ((lau v E b).embed '' (nst r₁ r₂ r₃).inner.edge.trace) with hcE
  set dQ := d.through ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace) with hdQ
  set iE := InverseOn (lau v E b).embed (closure (onSphere (nst r₁ r₂ r₃).outer.inside)) with hiE
  set iQ := InverseOn (lau w Q a).embed (closure (onSphere (nst r₁ r₂ r₃).outer.inside)) with hiQ
  have htE : ∀ x ∈ cE.trace, ∃ z ∈ cdisk r₁, x = pt (E z) := fun x hx => by
    obtain ⟨p, hp, he⟩ := N4_1.segment_trace_subset hN hvE (c := c) hc0 hc hx
    rw [hin1] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    exact ⟨z, hz, he.symm⟩
  have htQ : ∀ x ∈ dQ.trace, ∃ z ∈ cdisk r₁, x = pt (Q z) := fun x hx => by
    obtain ⟨p, hp, he⟩ := N4_1.segment_trace_subset hN hvQ (c := d) hd0 hd hx
    rw [hin1] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    exact ⟨z, hz, he.symm⟩
  have hcQ : ContinuousOn (lau w Q a).embed (closure (onSphere (nst r₁ r₂ r₃).outer.inside)) :=
    hvQ.2.2.1
  have hmE : MapsTo iE cE.trace (closure (onSphere (nst r₁ r₂ r₃).outer.inside)) := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := htE x hx
    rw [hout, c2 z hz]
    exact ⟨z, hsub13 hz, rfl⟩
  have hmQ : MapsTo iQ dQ.trace (closure (onSphere (nst r₁ r₂ r₃).outer.inside)) := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := htQ x hx
    rw [hout, d2 z hz]
    exact ⟨z, hsub13 hz, rfl⟩
  have hK : IsCompact (closure (onSphere (nst r₁ r₂ r₃).outer.inside)) := isClosed_closure.isCompact
  -- the two cut curves in the coordinate of `d`
  have e1 : dQ = cE.map ((lau w Q a).embed ∘ iE) := by
    have h1 : (dQ.map iQ).map (lau w Q a).embed = (cE.map iE).map (lau w Q a).embed :=
      congrArg (fun x : Curve => x.map (lau w Q a).embed) h
    rw [N17_2Chart.map_map (N5_4.isCompact_trace dQ) hK subset_rfl d1 hmQ hcQ,
      N17_2Chart.map_map (N5_4.isCompact_trace cE) hK subset_rfl c1 hmE hcQ] at h1
    rw [← h1]
    refine (N7_4.map_congr_id subset_rfl fun x hx => ?_).symm
    obtain ⟨z, hz, rfl⟩ := htQ x hx
    show (lau w Q a).embed (iQ (pt (Q z))) = _
    rw [d2 z hz]
    rfl
  have hτ := N15_3G1Cut.firstTime_mem c ((lau v E b).embed '' (nst r₁ r₂ r₃).inner.edge.trace)
  have h4 : (c.part 0 T).Prefix cE := StrongMarkov.prefix_part hT hτ hTτ
  have h5 : ((c.part 0 T).map ((lau w Q a).embed ∘ iE)).Prefix dQ := by
    rw [e1]
    exact map_prefix (hcQ.comp c1 hmE) h4
  have h6 : (c.part 0 T).map g = (c.part 0 T).map ((lau w Q a).embed ∘ iE) := by
    refine N17_2Chart.map_congr (trace_mono h4) fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := htE x hx
    show _ = (lau w Q a).embed (iE (pt (E z)))
    rw [c2 z hz, hg z hz]
    rfl
  rw [h6]
  exact StrongMarkov.prefix_trans h5 (StrongMarkov.prefix_self_part
    (N15_3G1Cut.firstTime_mem d ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace)))

end IGBlueprint.Lib.N42_2
