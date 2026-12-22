import IGBlueprint.Lib.N12_1FinUse

/-!
# Node 12.1: the chart between two usable shields

`usable_shields`: the arcs of a usable pair are shields of a middle path. `between_reg`: the chart between
them is the composition of the chart of the region behind the left arc and the chart of a region behind
the right arc. `between_lc`: such charts agree at the ends if the arcs do.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht Shield middle_side1)
open IGBlueprint.Lib.N7_3Fin (Side1 Walk Emb realPt_mem side1_incident)

theorem sgn_ray (σ : Side) : realPt σ.sign ∈ σ.physicalRay :=
  ⟨σ.sign, by show 0 < σ.sign * σ.sign; rcases sgn σ with h | h <;> rw [h] <;> norm_num, rfl⟩

/-- A connected set off the arc which meets the region lies in it. -/
theorem side1_meet {s : Side} {A : Curve} {r : Pocket} (h : Side1 s A r) {E : Set Sph} (hE : E ⊆ half)
    (hEc : IsPreconnected E) (hd : Disjoint E A.trace) (hm : (E ∩ r.chart '' half).Nonempty) :
    E ⊆ r.chart '' half := by
  have hEr : pt '' (pt ⁻¹' E) = E := image_preimage_eq_of_subset fun x hx => by
    obtain ⟨z, -, rfl⟩ := hE hx; exact ⟨z, rfl⟩
  have hEc' : IsPreconnected (pt ⁻¹' E) := by
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
    exact hEr.symm ▸ hEc
  rw [h.image, onSphere] at hm ⊢
  rw [← hEr]
  refine image_mono ?_
  obtain ⟨_, hpE, ⟨w, hwd, rfl⟩⟩ := hm
  obtain ⟨z, -, e⟩ := h.chord.2.2.2.1
  rw [e] at hwd ⊢
  rw [connectedComponentIn_eq hwd]
  exact hEc'.subset_connectedComponentIn hpE fun x hx =>
    ⟨mem_half.1 (hE hx), fun hm => disjoint_left.1 hd hx hm⟩

/-- **The arcs of a usable pair are shields of a middle path.** -/
theorem usable_shields {L R : Curve} (h : usable (L, R)) :
    ∃ M, Middle M ∧ Shield .left M L ∧ Shield .right M R := by
  obtain ⟨hL, hR, sL, sR, U, hU, f, hf, -, -, b1, b2⟩ := h
  have hf : StripChart f U (pt 0) pole := by
    have h1 : (L, R).1.start = pt 0 := hL.1
    have h2 : (L, R).1.finish = pole := hL.2.1
    rwa [h1, h2] at hf
  have hb : ∀ σ : Side, bank f σ = (σ.select L R).openTrace := fun σ => by cases σ; exacts [b1, b2]
  have hC : ∀ σ : Side, halfChord (σ.select L R) ∧ (σ.select L R).Simple := fun σ => by
    cases σ; exacts [⟨hL, sL⟩, ⟨hR, sR⟩]
  have hup : MapsTo f half half := fun p hp => hU (hf.1.1.1.2.2.1.mapsTo hp)
  have hcf : Cht f := ⟨hf.1.1.2, hf.2, hup, fun z hz =>
    (hf.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun h => N17_2Comp.pole_not_mem_half (h ▸ hup ⟨z, hz, rfl⟩)).differentiableWithinAt⟩
  have hf0 : f (pt 0) = pt 0 := hf.1.2.1
  have hf1 : f pole = pole := hf.1.2.2
  have haxm := axis_middle
  set a := N1_2.axisCurve with ha
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts haxm.1.2.2 hcf.cont
  set M := a.map f with hMd
  have hMs : M.Simple := N7_3Fin.simple_map haxm.2.1 haxm.1.2.2 hcf.cont hcf.inj
  have hMo : M.openTrace = f '' a.openTrace := by
    rw [N9_3Fin.openTrace_simple hMs, N9_3Fin.openTrace_simple haxm.2.1, m1, m2, m3]
    have hi : InjOn f a.trace := hcf.inj.mono haxm.1.2.2
    rw [hi.image_sdiff_subset, image_pair]
    rintro x (rfl | rfl)
    exacts [N7_3Fin.start_mem a, N7_3Fin.finish_mem a]
  have hM : Middle M := by
    refine ⟨⟨by rw [m1, haxm.1.1, hf0], by rw [m2, haxm.1.2.1, hf1], ?_⟩, hMs, ?_⟩
    · rw [m3]; rintro _ ⟨p, hp, rfl⟩; exact hcf.maps (haxm.1.2.2 hp)
    · rw [hMo]; rintro _ ⟨p, hp, rfl⟩; exact hup (haxm.2.2 hp)
  set r0 : Side → SphereMap := fun σ => (incident a σ.sign).chart with hr0
  have R0 : ∀ σ, Reg σ a.trace (r0 σ) := fun σ => middle_reg haxm σ
  set q : Side → SphereMap := fun σ => (incident M σ.sign).chart with hq
  have Rq : ∀ σ, Reg σ M.trace (q σ) := fun σ => middle_reg hM σ
  have hFc : ∀ σ, Cht (f ∘ r0 σ) := fun σ => hcf.comp (R0 σ).cht
  have hFM : ∀ σ, Disjoint ((f ∘ r0 σ) '' half) M.trace := fun σ => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hm
    rw [m3] at hm
    obtain ⟨p', hp', e⟩ := hm
    have := hcf.inj (haxm.1.2.2 hp') ((R0 σ).cht.maps (subset_closure hp)) e
    exact (R0 σ).avoid p hp (this ▸ hp')
  have absorb : ∀ σ τ, ((f ∘ r0 σ) '' half ∩ q τ '' half).Nonempty → (f ∘ r0 σ) '' half ⊆ q τ '' half := fun σ τ h =>
    side1_meet (middle_side hM τ) (hFc σ).up.image_subset
      (N1_2.isRegion_half.2.isPreconnected.image _ ((hFc σ).cont.mono subset_closure)) (hFM σ) h
  have h1M : f (a.run (1 / 2)) ∈ M.openTrace := by
    rw [hMo]; exact ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, rfl⟩
  have claim : ∀ τ, ∃ σ, (f ∘ r0 σ) '' half ⊆ q τ '' half := fun τ => by
    have h2 := N9_3Fin.S1.bank_opp (middle_side hM τ)
    rw [← h2] at h1M
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := h1M
    have h3 : f (a.run (1 / 2)) ∈ closure (q τ '' half) := by
      rw [← hx]
      exact (Rq τ).cht.cont.image_closure ⟨_, realPt_mem x, rfl⟩
    have h4 : f '' half ∈ 𝓝 (f (a.run (1 / 2))) :=
      hcf.isOpen_image.mem_nhds ⟨_, haxm.2.2 ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, rfl⟩
    obtain ⟨p, ⟨p', hp', rfl⟩, hpq⟩ := mem_closure_iff_nhds.1 h3 _ h4
    have h5 : p' ∉ a.trace := fun h => by
      obtain ⟨p'', hp'', e⟩ := hpq
      exact (Rq τ).avoid p'' hp'' (by rw [m3]; exact ⟨p', h, e.symm⟩)
    obtain ⟨σ, w, hw, e⟩ := axis_cover hp' h5
    exact ⟨σ, absorb σ τ ⟨f p', ⟨w, hw, congrArg f e⟩, hpq⟩⟩
  have good : ∀ σ, (f ∘ r0 σ) '' half ⊆ q σ '' half := fun σ => by
    obtain ⟨σ', h⟩ := claim σ
    rcases side_cases σ σ' with rfl | rfl
    · exact h
    · exfalso
      obtain ⟨ψ, hψ, hψe⟩ := cht_lift (Rq σ).cht (hFc _) h
      have h0m := mem_cl.2 (le_refl (0 : ℂ).im)
      have hpm := N17_2Chart.pole_mem
      have hψ0 : ψ (pt 0) = pt 0 := (Rq σ).cht.inj (hψ.maps h0m) h0m (by
        rw [hψe _ h0m, (Rq σ).zero]
        show f (r0 _ (pt 0)) = _
        rw [(R0 _).zero, hf0])
      have hψ1 : ψ pole = pole := (Rq σ).cht.inj (hψ.maps hpm) hpm (by
        rw [hψe _ hpm, (Rq σ).inf]
        show f (r0 _ pole) = _
        rw [(R0 _).inf, hf1])
      refine no_flip hψ hψ0 hψ1 σ ?_
      -- both banks are the preimage of the open trace of the middle path
      have e1 : bank (r0 σ.opp) σ = a.openTrace := by
        have := N9_3Fin.S1.bank_opp (middle_side haxm σ.opp)
        rwa [opp_opp] at this
      have e2 : bank (q σ) σ.opp = M.openTrace := N9_3Fin.S1.bank_opp (middle_side hM σ)
      have hray : ∀ {τ : Side} {p : Sph}, p ∈ τ.physicalRay → p ∈ closure half := by
        rintro τ _ ⟨x, -, rfl⟩; exact realPt_mem x
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h3 : q σ (ψ x) ∈ bank (q σ) σ.opp := by
          rw [hψe _ (hray hx), e2, hMo]
          exact ⟨_, e1 ▸ ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨y, hy, e⟩ := h3
        exact (Rq σ).cht.inj (hray hy) (hψ.maps (hray hx)) e ▸ hy
      · intro hp
        have h3 : q σ p ∈ f '' a.openTrace := by rw [← hMo, ← e2]; exact ⟨p, hp, rfl⟩
        rw [← e1] at h3
        obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h3
        refine ⟨x, hx, (Rq σ).cht.inj (hψ.maps (hray hx)) (hray hp) ?_⟩
        rw [hψe _ (hray hx)]; exact e
  have fin : ∀ σ, Shield σ M (σ.select L R) := fun σ => by
    refine ⟨(hC σ).1, (hC σ).2, disjoint_left.2 fun p hp hm => ?_, fun p hp => ?_⟩
    · rw [hMo] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      have hxh := haxm.2.2 hx
      rcases N9_3Fin.trace_split _ hp with h | h | h
      · rw [← hb σ] at h
        obtain ⟨_, ⟨y, -, rfl⟩, e⟩ := h
        exact N7_3Fin.realPt_not_half y (hcf.inj (realPt_mem y) (subset_closure hxh) e ▸ hxh)
      · rw [(hC σ).1.1, ← hf0] at h
        have := hcf.inj (subset_closure hxh) (mem_cl.2 le_rfl) h
        rw [this, ← N7_3Fin.realPt_zero] at hxh
        exact N7_3Fin.realPt_not_half 0 hxh
      · rw [(hC σ).1.2.1, ← hf1] at h
        have := hcf.inj (subset_closure hxh) N17_2Chart.pole_mem h
        exact N17_2Comp.pole_not_mem_half (this ▸ hxh)
    · have h1 : p ∈ (f ∘ r0 σ) '' closure half := by
        rcases N9_3Fin.trace_split _ hp with h | h | h
        · rw [← hb σ] at h
          obtain ⟨y, hy, rfl⟩ := h
          have h2 := (middle_side haxm σ).base
          rw [Pocket.base, bank, (middle_side haxm σ).side, opp_opp] at h2
          rw [← h2] at hy
          obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hy
          exact ⟨_, realPt_mem x, rfl⟩
        · refine ⟨pt 0, mem_cl.2 le_rfl, ?_⟩
          show f (r0 σ (pt 0)) = p
          rw [(R0 σ).zero, hf0, h, (hC σ).1.1]
        · refine ⟨pole, N17_2Chart.pole_mem, ?_⟩
          show f (r0 σ pole) = p
          rw [(R0 σ).inf, hf1, h, (hC σ).1.2.1]
      rw [← (middle_side hM σ).image]
      obtain ⟨x, hx, rfl⟩ := h1
      exact closure_mono (good σ) ((hFc σ).cont.image_closure ⟨x, hx, rfl⟩)
  exact ⟨M, hM, fin .left, fin .right⟩

end IGBlueprint.Lib.N12_1Fin
