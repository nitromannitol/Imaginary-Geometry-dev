import IGBlueprint.Lib.N12_1FinBet
import IGBlueprint.Lib.N13_1FinFrame
import IGBlueprint.Lib.N9_4FinStep
import IGBlueprint.Lib.N4_5D

/-!
# Node 13.3: shields and the region between them

`mid_cover`: a middle path cuts the half-plane into its two sides. `shields_region`: two walls are shields of every
middle path in the region between them. `gp_region`, `gp_usable`, `gp_sub`: fitting pairs of a middle path and shields
are the middle paths in the region of a usable pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_3Fin

open IGBlueprint IGBlueprint.Lib.N12_1Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N9_3Fin (Cht Shield middle_side1)
open IGBlueprint.Lib.N7_3Fin (Side1 Walk Emb realPt_mem side1_incident)

/-- **A middle path cuts the half-plane into its two sides.** -/
theorem mid_cover {M : Curve} (hM : Middle M) {p : Sph} (hp : p ∈ half) (hn : p ∉ M.trace) :
    ∃ σ : Side, p ∈ (incident M σ.sign).chart '' half := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨x, hx, h⟩ := N4_5D.first_contact hM.2.1 hM.1.2.1 hM.1.2.2 (z := z) ⟨hz, hn⟩
  have hx0 : x ≠ 0 := fun h0 => hx (by
    rw [h0, N7_3Fin.realPt_zero, ← hM.1.1]; exact N7_3Fin.start_mem M)
  obtain ⟨σ, hσ⟩ := N9_3Fin.sign_pos_or hx0
  set E := connectedComponentIn (H \ M.finiteTrace) z
  have hE : E ⊆ H \ M.finiteTrace := connectedComponentIn_subset _ _
  refine ⟨σ, (middle_reg hM σ).absorb (pt '' E) ?_ ?_ ?_ ⟨realPt x, ⟨x, hσ, rfl⟩, ?_⟩
    ⟨z, mem_connectedComponentIn ⟨hz, hn⟩, rfl⟩⟩
  · rintro _ ⟨w, hw, rfl⟩; exact mem_half.2 (hE hw).1
  · exact isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hm
    exact (hE hw).2 hm
  · have h1 : (x : ℂ) ∈ closure E := Metric.mem_closure_iff.2 fun r hr => by
      obtain ⟨w, hw, -, hwE⟩ := h r hr
      exact ⟨w, hwE, by rw [dist_comm]; exact hw⟩
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩

/-- A middle path in the image of a chart is the image of a middle path. -/
theorem mid_pull {f : SphereMap} (hf : Emb f) (h0 : f (pt 0) = pt 0) {M : Curve} (hM : Middle M)
    (hs : M.openTrace ⊆ f '' half) : ∃ a, Middle a ∧ a.map f = M := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hKf : IsCompact (f '' closure half) := hK.image_of_continuousOn hf.cont
  set j := InverseOn f (closure half) with hj
  have hjc : ContinuousOn j (f '' closure half) := N14_1.continuousOn_inverseOn hK hf.cont hf.inj
  have hjs : ∀ q ∈ f '' closure half, j q ∈ closure half ∧ f (j q) = q := fun q hq => N14_1.inverseOn_spec hq
  have hjg : ∀ q ∈ closure half, j (f q) = q := fun q hq =>
    hf.inj (hjs _ ⟨q, hq, rfl⟩).1 hq (hjs _ ⟨q, hq, rfl⟩).2
  have hji : InjOn j (f '' closure half) := fun a ha b hb h => by rw [← (hjs a ha).2, ← (hjs b hb).2, h]
  have z0 : pt 0 ∈ closure half := N17_2Chart.pt_zero_mem
  have p0 : pole ∈ closure half := N17_2Chart.pole_mem
  have hT : M.trace ⊆ f '' closure half := fun p hp => by
    rcases N9_3Fin.trace_split M hp with h | h | h
    · exact image_mono subset_closure (hs h)
    · exact ⟨pt 0, z0, by rw [h0, h, hM.1.1]⟩
    · exact ⟨pole, p0, by rw [hf.inf, h, hM.1.2.1]⟩
  obtain ⟨m1, m2, m3⟩ := N9_3Fin.map_facts' hKf hT hjc
  have hsim : (M.map j).Simple := N9_3Fin.simple_map' hKf hM.2.1 hT hjc hji
  have e1 : (M.map j).start = pt 0 := by rw [m1, hM.1.1]; nth_rewrite 1 [← h0]; exact hjg _ z0
  have e2 : (M.map j).finish = pole := by rw [m2, hM.1.2.1]; nth_rewrite 1 [← hf.inf]; exact hjg _ p0
  refine ⟨M.map j, ⟨⟨e1, e2, ?_⟩, hsim, ?_⟩, ?_⟩
  · rw [m3]; rintro _ ⟨p, hp, rfl⟩; exact (hjs p (hT hp)).1
  · rw [N9_3Fin.openTrace_simple hsim, m3]
    rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
    rcases N9_3Fin.trace_split M hp with h | h | h
    · obtain ⟨q, hq, rfl⟩ := hs h
      rwa [hjg q (subset_closure hq)]
    · exact (hn (.inl (by rw [h, m1]))).elim
    · exact (hn (.inr (by rw [h]; exact m2.symm))).elim
  · rw [N17_2Chart.map_map hKf hK hT hjc (fun q hq => (hjs q hq).1) hf.cont,
      N17_2Chart.map_congr (f := f ∘ j) (g := id) hT fun q hq => (hjs q hq).2]
    exact N1_1.map_id M

/-- **Two walls are shields of every middle path between them.** -/
theorem shields_region {L R M : Curve} {f : SphereMap} (hL : halfChord L) (hR : halfChord R) (sL : L.Simple)
    (sR : R.Simple) (hB : Btw L R f) (hM : Middle M) (hsub : M.openTrace ⊆ f '' half) :
    Shield .left M L ∧ Shield .right M R := by
  obtain ⟨a, haxm, haM⟩ := mid_pull hB.emb hB.zero hM hsub
  have hcf : Cht f := hB.emb.cht
  have hb : ∀ σ : Side, bank f σ = (σ.select L R).openTrace := fun σ => by cases σ; exacts [hB.left, hB.right]
  have hC : ∀ σ : Side, halfChord (σ.select L R) ∧ (σ.select L R).Simple := fun σ => by
    cases σ; exacts [⟨hL, sL⟩, ⟨hR, sR⟩]
  have hup : MapsTo f half half := hB.emb.up
  have hf0 : f (pt 0) = pt 0 := hB.zero
  have hf1 : f pole = pole := hB.emb.inf
  have m3 : M.trace = f '' a.trace := by rw [← haM]; exact (N7_3Fin.map_facts haxm.1.2.2 hcf.cont).2.2
  have hMo : M.openTrace = f '' a.openTrace := by
    obtain ⟨m1, m2, -⟩ := N7_3Fin.map_facts haxm.1.2.2 hcf.cont
    rw [N9_3Fin.openTrace_simple hM.2.1, N9_3Fin.openTrace_simple haxm.2.1, m3]
    rw [haM] at m1 m2
    rw [m1, m2]
    have hi : InjOn f a.trace := hcf.inj.mono haxm.1.2.2
    rw [hi.image_sdiff_subset, image_pair]
    rintro x (rfl | rfl)
    exacts [N7_3Fin.start_mem a, N7_3Fin.finish_mem a]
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
    obtain ⟨σ, w, hw, e⟩ := mid_cover haxm hp' h5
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
  exact ⟨fin .left, fin .right⟩

theorem gp_btw {x : Curve} {s : Shields} (h : (x, s) ∈ GP) : ∃ f, Btw s.1 s.2 f := by
  obtain ⟨⟨hM, h1⟩, -, h2⟩ := h
  obtain ⟨f, a, b, c, d⟩ := N9_3Fin.between_exists (s := .left) hM h1 h2
  exact ⟨f, a, b, c, d⟩

theorem gp_middle {x : Curve} {s : Shields} (h : (x, s) ∈ GP) : Middle x := h.1.1

/-- The shields of a middle path are usable. -/
theorem gp_usable {x : Curve} {s : Shields} (h : (x, s) ∈ GP) : usable s := by
  obtain ⟨f, hf⟩ := gp_btw h
  obtain ⟨⟨hM, h1⟩, -, h2⟩ := h
  have hE := hf.emb.strip hf.zero
  refine ⟨h1.chord, h2.chord, h1.simple, h2.simple, f '' half, hf.emb.up.image_subset, f, ?_⟩
  exact ⟨by rw [h1.chord.1, h1.chord.2.1]; exact hE, h2.chord.1.trans h1.chord.1.symm,
    h2.chord.2.1.trans h1.chord.2.1.symm, hf.left, hf.right⟩

/-- A middle path lies between its shields. -/
theorem gp_sub {x : Curve} {s : Shields} (h : (x, s) ∈ GP) : x.openTrace ⊆ betweenChart s.1 s.2 '' half :=
  mid_sub h.1.1 h.1.2 h.2.2 (N13_1Fin.btw_of_usable (gp_usable h))

/-- **The middle paths in the region of a usable pair fit the pair.** -/
theorem gp_region {y : Curve} {s : Shields} (hs : usable s) (hy : Middle y)
    (h : y.openTrace ⊆ betweenChart s.1 s.2 '' half) : (y, s) ∈ GP := by
  have h1 := shields_region hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 (N13_1Fin.btw_of_usable hs) hy h
  exact ⟨⟨hy, h1.1⟩, hy, h1.2⟩

end IGBlueprint.Lib.N13_3Fin
