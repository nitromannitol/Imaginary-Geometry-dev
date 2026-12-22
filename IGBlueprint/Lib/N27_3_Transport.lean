import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.Lib.N27_3_Continuation
import IGBlueprint.Lib.N27_3_Match
import IGBlueprint.Lib.N27_4_ExtendPair
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N30_1AffineDiskEmbedding
import SmallGammaGeodesics.CC.Pullback

/-!
# Node 27.3: transport of contact data through a common chart

Two passages which are carried near a contact by a chart to a pair of boundary passages inherit the
signed gap, the crossing, the side, the output matching and the separation of the boundary pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ## A flattening read through the chart -/

theorem pull_flat_open {W : Set ℂ} (ho : IsOpen W) {p : ℂ} (hp : p ∈ W) {f : ℂ → ℂ}
    {L : ℂ → ℂ → ℝ} (hd : DifferentiableOn ℂ f W) (hi : InjOn f W) (hl : PairLift W f L)
    {F : Flattening} (hF : PairLift univ F.F F.L) :
    ∃ G : Flattening, PairLift univ G.F G.L ∧
      ∃ U ∈ 𝓝 p, EqOn G.F (F.F ∘ f) U ∧
        ∀ z ∈ U, ∀ w ∈ U, z ≠ w → G.L z w = L z w + F.L (f z) (f w) := by
  obtain ⟨r, hr, hC⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hp)
  have hB : Metric.ball p r ⊆ W := Metric.ball_subset_closedBall.trans hC
  obtain ⟨E, hE⟩ := N30_1AffineDiskEmbedding.exists_homeo_extending_ball hr
    (hd.continuousOn.mono hC) (hi.mono hC)
    (QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball (hd.mono hB) (hi.mono hB))
  let V : ℂ ≃ₜ ℂ := E.trans F.F
  have hV : ∀ z ∈ Metric.closedBall p r, V z = F.F (f z) := fun z hz =>
    congrArg (fun x => F.F x) (hE hz)
  have hM : PairLift (Metric.closedBall p r) V (fun z w => L z w + F.L (f z) (f w)) := by
    refine ⟨?_, fun z hz w hw hne => ⟨?_, ?_⟩⟩
    · have k1 : ContinuousOn (Function.uncurry L)
          {z : ℂ × ℂ | z.1 ∈ Metric.closedBall p r ∧ z.2 ∈ Metric.closedBall p r ∧ z.1 ≠ z.2} :=
        hl.1.mono fun z hz => ⟨hC hz.1, hC hz.2.1, hz.2.2⟩
      have k2 : ContinuousOn (fun z : ℂ × ℂ => (f z.1, f z.2))
          {z : ℂ × ℂ | z.1 ∈ Metric.closedBall p r ∧ z.2 ∈ Metric.closedBall p r ∧ z.1 ≠ z.2} :=
        (hd.continuousOn.comp continuousOn_fst fun z hz => hC hz.1).prodMk
          (hd.continuousOn.comp continuousOn_snd fun z hz => hC hz.2.1)
      exact k1.add (hF.1.comp k2 fun z hz =>
        ⟨mem_univ _, mem_univ _, hi.ne (hC hz.1) (hC hz.2.1) hz.2.2⟩)
    · rw [hV z hz, hV w hw]
      exact N27_2.pair_comp hl hi hF (hC hw) (hC hz) hne.symm
    · show L z w + F.L (f z) (f w) = L w z + F.L (f w) (f z)
      rw [(hl.2 z (hC hz) w (hC hw) hne).2,
        (hF.2 (f z) (mem_univ _) (f w) (mem_univ _) (hi.ne (hC hz) (hC hw) hne)).2]
  obtain ⟨J, hJ, hJe⟩ := N27_4.extend_pair hr hM
  exact ⟨⟨V, J⟩, hJ, Metric.closedBall p r, Metric.closedBall_mem_nhds p hr, hV, hJe⟩

theorem argOf_inv {a : ℝ} {z : ℂ} (h : ArgOf a z) : ArgOf (-a) z⁻¹ := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  conv_lhs => rw [h.2]
  rw [mul_inv, norm_inv, Complex.ofReal_inv]
  congr 1
  rw [cis, cis, ← Complex.exp_neg]
  push_cast
  ring_nf

theorem chart_flat {C : GateChart} {O : Window} (hC : C.good O) {F : Flattening}
    (hF : PairLift univ F.F F.L) {p : ℂ} (hp : p ∈ points C.cap) :
    ∃ G : Flattening, PairLift univ G.F G.L ∧ ∃ U ∈ 𝓝 (C.map p),
      (∀ z ∈ points C.cap, C.map z ∈ U → G.F (C.map z) = F.F z) ∧
      ∀ z ∈ points C.cap, ∀ w ∈ points C.cap, C.map z ∈ U → C.map w ∈ U → z ≠ w →
        G.L (C.map z) (C.map w) = -(C.turn z w) + F.L z w := by
  obtain ⟨_, _, hd, hi, _, _, hT, _⟩ := hC
  have hVo : IsOpen (points C.cap) := C.cap.isOpen
  set g := Function.invFunOn C.map (points C.cap) with hgdef
  have hg : ∀ z ∈ points C.cap, g (C.map z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hWo : IsOpen (C.map '' points C.cap) :=
    QuantumZipper.CA.isOpen_image_of_injOn' hVo hd hi
  have hgd : DifferentiableOn ℂ g (C.map '' points C.cap) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv hVo hd hi hg
  have hgm : ∀ w ∈ C.map '' points C.cap, g w ∈ points C.cap := by
    rintro w ⟨z, hz, rfl⟩
    rw [hg z hz]; exact hz
  have hgr : ∀ w ∈ C.map '' points C.cap, C.map (g w) = w := by
    rintro w ⟨z, hz, rfl⟩
    rw [hg z hz]
  have hgi : InjOn g (C.map '' points C.cap) := fun x hx y hy h => by
    rw [← hgr x hx, ← hgr y hy, h]
  have hL : PairLift (C.map '' points C.cap) g (fun z w => -(C.turn (g z) (g w))) := by
    refine ⟨?_, fun z hz w hw hne => ?_⟩
    · have k2 : ContinuousOn (fun z : ℂ × ℂ => (g z.1, g z.2))
          {z : ℂ × ℂ | z.1 ∈ C.map '' points C.cap ∧ z.2 ∈ C.map '' points C.cap ∧ z.1 ≠ z.2} :=
        (hgd.continuousOn.comp continuousOn_fst fun z hz => hz.1).prodMk
          (hgd.continuousOn.comp continuousOn_snd fun z hz => hz.2.1)
      exact (hT.1.comp k2 fun z hz =>
        ⟨hgm _ hz.1, hgm _ hz.2.1, hgi.ne hz.1 hz.2.1 hz.2.2⟩).neg
    · have h := hT.2 (g z) (hgm z hz) (g w) (hgm w hw) (hgi.ne hz hw hne)
      rw [hgr z hz, hgr w hw] at h
      refine ⟨?_, show -C.turn (g z) (g w) = -C.turn (g w) (g z) by rw [h.2]⟩
      have h' := argOf_inv h.1
      rwa [inv_div] at h'
  obtain ⟨G, hG, U, hU, hE, hGL⟩ :=
    pull_flat_open hWo (mem_image_of_mem C.map hp) hgd hgi hL hF
  refine ⟨G, hG, U ∩ C.map '' points C.cap,
    inter_mem hU (hWo.mem_nhds (mem_image_of_mem C.map hp)), fun z hz hzU => ?_,
    fun z hz w hw hzU hwU hne => ?_⟩
  · rw [hE hzU.1]
    simp only [Function.comp_apply, hg z hz]
  · rw [hGL _ hzU.1 _ hwU.1 (hi.ne hz hw hne), hg z hz, hg w hw]

/-! ## One-variable changes of clock -/

theorem exists_inverse {j : ℝ → ℝ} {t t1 : ℝ} (h : t ≤ t1) (hm : StrictMonoOn j (Icc t t1))
    (hc : ContinuousOn j (Icc t t1)) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Icc (j t) (j t1)) ∧ ContinuousOn g (Icc (j t) (j t1)) ∧
      MapsTo g (Icc (j t) (j t1)) (Icc t t1) ∧ (∀ y ∈ Icc (j t) (j t1), j (g y) = y) ∧
      ∀ x ∈ Icc t t1, g (j x) = x := by
  set g := Function.invFunOn j (Icc t t1) with hg
  have hs : SurjOn j (Icc t t1) (Icc (j t) (j t1)) := intermediate_value_Icc h hc
  have hmap : MapsTo g (Icc (j t) (j t1)) (Icc t t1) := hs.mapsTo_invFunOn
  have hr : ∀ y ∈ Icc (j t) (j t1), j (g y) = y := fun y hy => hs.rightInvOn_invFunOn hy
  have hl : ∀ x ∈ Icc t t1, g (j x) = x := fun x hx => hm.injOn.leftInvOn_invFunOn hx
  have hmono : StrictMonoOn g (Icc (j t) (j t1)) := by
    intro y hy y' hy' hlt
    by_contra hn
    have := hm.monotoneOn (hmap hy') (hmap hy) (not_lt.1 hn)
    rw [hr y hy, hr y' hy'] at this
    exact (hlt.trans_le this).false
  refine ⟨g, hmono, ?_, hmap, hr, hl⟩
  refine continuousOn_iff_isClosed.2 fun K hK => ⟨j '' (K ∩ Icc t t1),
    ((isCompact_Icc.inter_left hK).image_of_continuousOn (hc.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyK, hy⟩
    exact ⟨⟨g y, ⟨hyK, hmap hy⟩, hr y hy⟩, hy⟩
  · rintro ⟨⟨x, ⟨hxK, hx⟩, hxy⟩, hy⟩
    refine ⟨?_, hy⟩
    show g y ∈ K
    rw [← hxy, hl x hx]; exact hxK

theorem map_nhdsLT_mono {j : ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ) (hm : StrictMonoOn j (Icc (t-δ) (t+δ)))
    (hc : ContinuousOn j (Icc (t-δ) (t+δ))) : Filter.map j (𝓝[<] t) = 𝓝[<] (j t) := by
  have ht : t ∈ Icc (t-δ) (t+δ) := ⟨by linarith, by linarith⟩
  have hct : ContinuousAt j t := hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  apply le_antisymm
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hct.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT (show t - δ < t by linarith)] with x hx
    exact hm ⟨hx.1.le, by linarith [hx.2]⟩ ht hx.2
  · refine (Filter.le_map_iff).2 fun S hS => ?_
    obtain ⟨l, hl, hlS⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hS
    have h1 : max l (t-δ) < t := max_lt hl (by linarith)
    have hsub : Icc (max l (t-δ)) t ⊆ Icc (t-δ) (t+δ) :=
      Icc_subset_Icc (le_max_right _ _) (by linarith)
    have h2 : j (max l (t-δ)) < j t := hm (hsub ⟨le_rfl, h1.le⟩) ht h1
    refine mem_of_superset (Ioo_mem_nhdsLT h2) ?_
    refine (intermediate_value_Ioo h1.le (hc.mono hsub)).trans (image_mono ?_)
    exact (Ioo_subset_Ioo_left (le_max_left _ _)).trans hlS

theorem map_nhdsGT_mono {j : ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ) (hm : StrictMonoOn j (Icc (t-δ) (t+δ)))
    (hc : ContinuousOn j (Icc (t-δ) (t+δ))) : Filter.map j (𝓝[>] t) = 𝓝[>] (j t) := by
  have ht : t ∈ Icc (t-δ) (t+δ) := ⟨by linarith, by linarith⟩
  have hct : ContinuousAt j t := hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  apply le_antisymm
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hct.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (show t < t + δ by linarith)] with x hx
    exact hm ht ⟨by linarith [hx.1], hx.2.le⟩ hx.1
  · refine (Filter.le_map_iff).2 fun S hS => ?_
    obtain ⟨u, hu, huS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
    have h1 : t < min u (t+δ) := lt_min hu (by linarith)
    have hsub : Icc t (min u (t+δ)) ⊆ Icc (t-δ) (t+δ) :=
      Icc_subset_Icc (by linarith) (min_le_right _ _)
    have h2 : j t < j (min u (t+δ)) := hm ht (hsub ⟨h1.le, le_rfl⟩) h1
    refine mem_of_superset (Ioo_mem_nhdsGT h2) ?_
    refine (intermediate_value_Ioo h1.le (hc.mono hsub)).trans (image_mono ?_)
    exact (Ioo_subset_Ioo_right (min_le_left _ _)).trans huS

/-! ## A passage carried to a boundary passage near one time -/

/-- `f` carries the passage `a` near the time `s` to the passage `A` seen through the chart `C`. -/
structure Link (k : ℝ) (C : GateChart) (a A : Passage) (s δ : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < δ
  mono : StrictMonoOn f (Icc (s-δ) (s+δ))
  cont : ContinuousOn f (Icc (s-δ) (s+δ))
  dom : Icc (s-δ) (s+δ) ⊆ a.I
  maps : MapsTo f (Icc (s-δ) (s+δ)) A.I
  pt : ∀ r ∈ Icc (s-δ) (s+δ), A.pos (f r) ∈ points C.cap ∧ C.map (A.pos (f r)) = a.pos r
  arg : ∀ r ∈ Icc (s-δ) (s+δ), ∀ w ∈ Icc (s-δ) (s+δ), r < w → a.offset + chi k * a.arg r w
    = A.offset + chi k * (A.arg (f r) (f w) + C.turn (A.pos (f r)) (A.pos (f w)))

theorem Link.self_mem {k : ℝ} {C : GateChart} {a A : Passage} {s δ : ℝ} {f : ℝ → ℝ}
    (h : Link k C a A s δ f) : s ∈ Icc (s-δ) (s+δ) := ⟨by linarith [h.pos], by linarith [h.pos]⟩

theorem Link.shrink {k : ℝ} {C : GateChart} {a A : Passage} {s δ δ' : ℝ} {f : ℝ → ℝ}
    (h : Link k C a A s δ f) (h0 : 0 < δ') (hle : δ' ≤ δ) : Link k C a A s δ' f := by
  have hs : Icc (s-δ') (s+δ') ⊆ Icc (s-δ) (s+δ) := Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨h0, h.mono.mono hs, h.cont.mono hs, hs.trans h.dom, h.maps.mono_left hs,
    fun r hr => h.pt r (hs hr), fun r hr w hw => h.arg r (hs hr) w (hs hw)⟩

theorem Link.continuousAt {k : ℝ} {C : GateChart} {a A : Passage} {s δ : ℝ} {f : ℝ → ℝ}
    (h : Link k C a A s δ f) : ContinuousAt f s :=
  h.cont.continuousAt (Icc_mem_nhds (by linarith [h.pos]) (by linarith [h.pos]))

theorem Link.eventually_mem {k : ℝ} {C : GateChart} {a A : Passage} {s δ : ℝ} {f : ℝ → ℝ}
    (h : Link k C a A s δ f) : ∀ᶠ r in 𝓝 s, r ∈ Icc (s-δ) (s+δ) :=
  Icc_mem_nhds (by linarith [h.pos]) (by linarith [h.pos])

theorem link_of_follows {k : ℝ} {C : GateChart} {a A : Passage} {u r s : ℝ} {f : ℝ → ℝ}
    (hi : InjOn C.map (points C.cap)) (h : Follows C k a A u r f) (hs : s ∈ Ioo u r) :
    ∃ δ, Link k C a A s δ f ∧ Icc (s-δ) (s+δ) ⊆ Ioo u r := by
  obtain ⟨hmono, hcont, hcar⟩ := h
  obtain ⟨_, I, hI, hIa, t, hts, htm, _, htc, htp, harg⟩ := hcar s hs
  have hx1 : (s + r) / 2 ∈ Ioo u r := ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
  obtain ⟨_, hfl, hfi, _⟩ := (hcar _ hx1).1
  have hpt : ∀ y ∈ Ioo u r, A.pos (f y) ∈ points C.cap ∧ C.map (A.pos (f y)) = a.pos y := by
    intro y hy
    obtain ⟨_, J, hJ, _, t', hty, _, _, _, htp', _⟩ := hcar y hy
    have := htp' y (mem_of_mem_nhds hJ)
    rwa [hty] at this
  have hfs : f s < f ((s + r) / 2) := hmono hs hx1 (by linarith [hs.2])
  obtain ⟨hfs0, _⟩ := (hcar s hs).1
  have hev : ∀ᶠ y in 𝓝 s, y ∈ I ∧ y ∈ Ioo u r ∧ t y = f y := by
    have h1 : ∀ᶠ y in 𝓝 s, t y ∈ Ioo 0 (f ((s + r) / 2)) :=
      (htc.continuousAt hI).preimage_mem_nhds (by rw [hts]; exact Ioo_mem_nhds hfs0 hfs)
    have h2 : ∀ᶠ y in 𝓝 s, f y ∈ Ioo 0 (f ((s + r) / 2)) :=
      (hcont.continuousAt (Ioo_mem_nhds hs.1 hs.2)).preimage_mem_nhds (Ioo_mem_nhds hfs0 hfs)
    filter_upwards [hI, Ioo_mem_nhds hs.1 hs.2, h1, h2] with y hyI hyu hy1 hy2
    refine ⟨hyI, hyu, hfi ⟨hy1.1.le, hy1.2.le⟩ ⟨hy2.1.le, hy2.2.le⟩ ?_⟩
    exact hi (htp y hyI).1 (hpt y hyu).1 ((htp y hyI).2.trans (hpt y hyu).2.symm)
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  rw [Real.closedBall_eq_Icc] at hsub
  have hur : Icc (s-δ) (s+δ) ⊆ Ioo u r := fun y hy => (hsub hy).2.1
  refine ⟨δ, ⟨hδ, hmono.mono hur, hcont.mono hur, fun y hy => hIa (hsub hy).1,
    fun y hy => ?_, fun y hy => hpt y (hur hy), fun y hy w hw hyw => ?_⟩, hur⟩
  · rw [← (hsub hy).2.2]; exact htm (hsub hy).1
  · have := harg y (hsub hy).1 w (hsub hw).1 hyw
    rwa [(hsub hy).2.2, (hsub hw).2.2] at this

/-! ## Matched pieces under a change of clocks -/

theorem corr_conj {x y X Y : Passage} {α β φ : ℝ → ℝ} {s s1 t t1 c w : ℝ}
    (hs : s < s1) (ht : t < t1)
    (hαm : StrictMonoOn α (Icc s s1)) (hαc : ContinuousOn α (Icc s s1))
    (hβm : StrictMonoOn β (Icc t t1)) (hβc : ContinuousOn β (Icc t t1))
    (h : Corr X Y (α s) c (β t) w φ) (hαs : α s < c)
    (hpt : ∀ r ∈ Icc s s1, ∀ q ∈ Icc t t1, α r ∈ Icc (α s) c → β q = φ (α r) →
      x.pos r = y.pos q) :
    ∃ s2 ∈ Ioc s s1, ∃ w' ∈ Ioc t t1, ∃ ψ, Corr x y s s2 t w' ψ ∧ α s2 ≤ c ∧
      ∀ r ∈ Icc s s2, β (ψ r) = φ (α r) := by
  obtain ⟨g, hgm, hgc, hgmap, hgr, hgl⟩ := exists_inverse ht.le hβm hβc
  have h0 : Icc s s1 ∈ 𝓝[≥] s := Icc_mem_nhdsGE hs
  have h1 : ∀ᶠ r in 𝓝[≥] s, α r < c := by
    have := ((hαc s ⟨le_rfl, hs.le⟩).mono_of_mem_nhdsWithin h0).eventually (gt_mem_nhds hαs)
    exact this
  obtain ⟨s', hs', hsub⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 (inter_mem h0 h1)
  have hs's : s < s' := hs'
  have hmapsα : MapsTo α (Icc s s') (Icc (α s) c) := fun r hr =>
    ⟨hαm.monotoneOn ⟨le_rfl, hs.le⟩ (hsub hr).1 hr.1, (hsub hr).2.le⟩
  have hcomp : ContinuousOn (φ ∘ α) (Icc s s') :=
    h.cont.comp (hαc.mono fun r hr => (hsub hr).1) hmapsα
  have hφs : φ (α s) < β t1 := by
    rw [h.left]; exact hβm ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have h2 : ∀ᶠ r in 𝓝[≥] s, φ (α r) < β t1 := by
    have := ((hcomp s ⟨le_rfl, hs's.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hs's)).eventually (gt_mem_nhds hφs)
    exact this
  obtain ⟨s2, hs2, hsub2⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1
    (inter_mem (Icc_mem_nhdsGE hs's) h2)
  have hs2s : s < s2 := hs2
  have hs2s' : s2 ≤ s' := (hsub2 ⟨hs2s.le, le_rfl⟩).1.2
  have hI' : Icc s s2 ⊆ Icc s s' := Icc_subset_Icc_right hs2s'
  have hI1 : Icc s s2 ⊆ Icc s s1 := fun r hr => (hsub (hI' hr)).1
  have hα2 : α s2 ∈ Icc (α s) c := hmapsα (hI' ⟨hs2s.le, le_rfl⟩)
  have hmaps2 : MapsTo α (Icc s s2) (Icc (α s) c) := hmapsα.mono_left hI'
  have hφmem : MapsTo (φ ∘ α) (Icc s s2) (Icc (β t) (β t1)) := fun r hr => by
    refine ⟨?_, (hsub2 hr).2.le⟩
    have := h.mono.monotoneOn ⟨le_rfl, hαs.le⟩ (hmaps2 hr) (hmaps2 hr).1
    rwa [h.left] at this
  have hφs2 : β t < φ (α s2) := by
    have h3 : α s < α s2 := hαm ⟨le_rfl, hs.le⟩ (hI1 ⟨hs2s.le, le_rfl⟩) hs2s
    have := h.mono ⟨le_rfl, hαs.le⟩ hα2 h3
    rwa [h.left] at this
  set ψ : ℝ → ℝ := g ∘ (φ ∘ α) with hψ
  have hψm : StrictMonoOn ψ (Icc s s2) := by
    intro r hr q hq hrq
    exact hgm (hφmem hr) (hφmem hq)
      (h.mono (hmaps2 hr) (hmaps2 hq) (hαm (hI1 hr) (hI1 hq) hrq))
  have hψc : ContinuousOn ψ (Icc s s2) := hgc.comp (hcomp.mono hI') hφmem
  have hψs : ψ s = t := by
    show g (φ (α s)) = t
    rw [h.left]; exact hgl t ⟨le_rfl, ht.le⟩
  have hmem2 := hφmem ⟨hs2s.le, le_rfl⟩
  have hwt : t < ψ s2 := by
    have h3 : g (β t) < g (φ (α s2)) := hgm ⟨le_rfl, (hβm.monotoneOn ⟨le_rfl, ht.le⟩
      ⟨ht.le, le_rfl⟩ ht.le)⟩ hmem2 hφs2
    rwa [hgl t ⟨le_rfl, ht.le⟩] at h3
  have hback : ∀ r ∈ Icc s s2, β (ψ r) = φ (α r) := fun r hr => hgr _ (hφmem hr)
  refine ⟨s2, ⟨hs2s, (hI1 ⟨hs2s.le, le_rfl⟩).2⟩, ψ s2, ⟨hwt, (hgmap hmem2).2⟩, ψ,
    ⟨hψm, hψc, hψs, rfl, ?_, ?_⟩, hα2.2, hback⟩
  · have := intermediate_value_Icc hs2s.le hψc
    rwa [hψs] at this
  · intro r hr
    exact hpt r (hI1 hr) (ψ r) (hgmap (hφmem hr)) (hmaps2 hr) (hback r hr)

theorem piece_short {x y : Passage} {s u t w d e : ℝ} (hsu : s < u) (htw : t < w) (hd : 0 < d)
    (he : 0 < e) (hx : ContinuousOn x.pos (Icc s u)) (hy : ContinuousOn y.pos (Icc t w))
    (hxi : InjOn x.pos (Icc s (s+d))) (hyi : InjOn y.pos (Icc t (t+e)))
    (h : x.piece s u = y.piece t w) :
    ∃ u' ∈ Ioc s u, ∃ w' ∈ Ioc t w, u' ≤ s+d ∧ w' ≤ t+e ∧ x.piece s u' = y.piece t w' := by
  have hc1 : t < min w (t+e) := lt_min htw (by linarith)
  obtain ⟨u1, hu1, h1⟩ := piece_trim (a := y) (b := x) hc1 (min_le_left _ _) hsu hy
    (hyi.mono (Icc_subset_Icc_right (min_le_right _ _))) hx h.symm
  have hc2 : s < min u1 (s+d) := lt_min hu1.1 (by linarith)
  obtain ⟨w', hw', h2⟩ := piece_trim (a := x) (b := y) hc2 (min_le_left _ _) hc1
    (hx.mono (Icc_subset_Icc_right hu1.2)) (hxi.mono (Icc_subset_Icc_right (min_le_right _ _)))
    (hy.mono (Icc_subset_Icc_right (min_le_left _ _))) h1.symm
  exact ⟨_, ⟨hc2, (min_le_left _ _).trans hu1.2⟩, w', ⟨hw'.1, hw'.2.trans (min_le_left _ _)⟩,
    min_le_right _ _, hw'.2.trans (min_le_right _ _), h2⟩

theorem localArc_near {a : Passage} {s : ℝ} (h : a.localArc s) :
    ∃ r > (0 : ℝ), (∀ y ∈ Icc (s-r) (s+r), a.localArc y) ∧ InjOn a.pos (Icc (s-r) (s+r)) := by
  obtain ⟨d, hd, hI, hc, hi, hl⟩ := h
  have h0 : Icc (s-d/2) (s+d/2) ⊆ Icc (s-d) (s+d) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨d/2, by linarith, fun y hy => ?_, hi.mono h0⟩
  have hsub : Icc (y-d/2) (y+d/2) ⊆ Icc (s-d) (s+d) :=
    Icc_subset_Icc (by linarith [hy.1]) (by linarith [hy.2])
  have hsec : secantDomain (Icc (y-d/2) (y+d/2)) ⊆ secantDomain (Icc (s-d) (s+d)) :=
    fun p hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
  exact ⟨d/2, by linarith, hsub.trans hI, hc.mono hsub, hi.mono hsub, hl.1.mono hsec,
    fun p hp => hl.2 p (hsec hp)⟩

/-! ## The two carried passages -/

section Pair

variable {U : Set ℂ} {k : ℝ} {C : GateChart} {a b A B : Passage} {s t δ ε : ℝ} {f j : ℝ → ℝ}

theorem common_output (hk : flowing k) (hi : InjOn C.map (points C.cap))
    (La : Link k C a A s δ f) (Lb : Link k C b B t ε j) (ha : Arc U a) (hb : Arc U b)
    (hAo : OrdConnected A.I) (hAc : ContinuousOn A.pos A.I)
    (hBo : OrdConnected B.I) (hBc : ContinuousOn B.pos B.I)
    (hA : A.localArc (f s)) (hB : B.localArc (j t))
    (h : A.matchedOut B k (f s) (j t)) : a.matchedOut b k s t := by
  have hchi : chi k ≠ 0 := (chi_pos' hk).ne'
  have hsI : s ∈ a.I := La.dom La.self_mem
  have htI : t ∈ b.I := Lb.dom Lb.self_mem
  obtain ⟨u, huI, v, hvI, hsu, htv, hag⟩ := h
  obtain ⟨rA, hrA, _, hAinj⟩ := localArc_near hA
  obtain ⟨rB, hrB, hBloc, hBinj⟩ := localArc_near hB
  have hfsI : f s ∈ A.I := La.maps La.self_mem
  have hjtI : j t ∈ B.I := Lb.maps Lb.self_mem
  have hAsub : Icc (f s) u ⊆ A.I := hAo.out hfsI huI
  have hBsub : Icc (j t) v ⊆ B.I := hBo.out hjtI hvI
  obtain ⟨u', hu', w', hw', hud, hwd, hpiece⟩ := piece_short (x := A) (y := B) hsu htv hrA hrB
    (hAc.mono hAsub) (hBc.mono hBsub) (hAinj.mono (Icc_subset_Icc_left (by linarith)))
    (hBinj.mono (Icc_subset_Icc_left (by linarith))) hag.1
  have hAs : Icc (f s) u' ⊆ A.I := (Icc_subset_Icc_right hu'.2).trans hAsub
  have hBs : Icc (j t) w' ⊆ B.I := (Icc_subset_Icc_right hw'.2).trans hBsub
  have hAi : InjOn A.pos (Icc (f s) u') := hAinj.mono (Icc_subset_Icc (by linarith) hud)
  have hBm : Moving B (j t) w' := fun y hy =>
    hBloc y ⟨by linarith [hy.1], hy.2.trans hwd⟩
  have hag' : A.agreesOn B k (f s) u' (j t) w' := by
    refine ⟨hpiece, fun x hx y hy hxy => ?_⟩
    have hsx : Icc (f s) u' ⊆ Icc (f s) u := Icc_subset_Icc_right hu'.2
    have hsy : Icc (j t) w' ⊆ Icc (j t) v := Icc_subset_Icc_right hw'.2
    exact (hag.2 x (hsx hx) y (hsy hy) hxy).mono
      fun z hz h1 h2 h3 h4 => hz (hsx h1) (hsy h2) (hsx h3) (hsy h4)
  obtain ⟨φ, hφ, hG⟩ := corr_of_agreesOn hu'.1 hw'.1 (hAc.mono hAs) hAi (hBc.mono hBs) hBm hag'
  obtain ⟨da, hda, _, hainj⟩ := localArc_near (ha.loc s hsI)
  obtain ⟨db, hdb, _, _⟩ := localArc_near (hb.loc t htI)
  set δ' := min δ da with hδ'
  set ε' := min ε db with hε'
  have hδ0 : 0 < δ' := lt_min La.pos hda
  have hε0 : 0 < ε' := lt_min Lb.pos hdb
  have Sa : Icc s (s+δ') ⊆ Icc (s-δ) (s+δ) :=
    Icc_subset_Icc (by linarith [La.pos]) (by linarith [min_le_left δ da])
  have Sb : Icc t (t+ε') ⊆ Icc (t-ε) (t+ε) :=
    Icc_subset_Icc (by linarith [Lb.pos]) (by linarith [min_le_left ε db])
  have hpt : ∀ r ∈ Icc s (s+δ'), ∀ q ∈ Icc t (t+ε'), f r ∈ Icc (f s) u' → j q = φ (f r) →
      a.pos r = b.pos q := by
    intro r hr q hq hfr hjq
    rw [← (La.pt r (Sa hr)).2, ← (Lb.pt q (Sb hq)).2, hjq, hφ.pos (f r) hfr]
  obtain ⟨s2, hs2, w2, hw2, ψ, hψ, hαc, hback⟩ := corr_conj (x := a) (y := b) (X := A) (Y := B)
    (α := f) (β := j) (s := s) (s1 := s+δ') (t := t) (t1 := t+ε') (by linarith) (by linarith)
    (La.mono.mono Sa) (La.cont.mono Sa) (Lb.mono.mono Sb) (Lb.cont.mono Sb) hφ hu'.1 hpt
  have hI2 : Icc s s2 ⊆ Icc s (s+δ') := Icc_subset_Icc_right hs2.2
  have hJ2 : Icc t w2 ⊆ Icc t (t+ε') := Icc_subset_Icc_right hw2.2
  have haI : Icc s s2 ⊆ a.I := fun r hr => La.dom (Sa (hI2 hr))
  have hbI : Icc t w2 ⊆ b.I := fun r hr => Lb.dom (Sb (hJ2 hr))
  have hai : InjOn a.pos (Icc s s2) := hainj.mono
    (Icc_subset_Icc (by linarith) (hs2.2.trans (by linarith [min_le_right δ da])))
  have hGood : Good a b k s s2 ψ s := by
    have hten : Tendsto (fun p : ℝ × ℝ => (f p.1, f p.2)) (𝓝 (s, s)) (𝓝 (f s, f s)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact La.continuousAt.tendsto.prodMap La.continuousAt.tendsto
    refine (hten.eventually hG).mono fun p hp h1 h2 h12 => ?_
    have hf1 : f p.1 ∈ Icc (f s) u' := ⟨(La.mono.mono Sa).monotoneOn
      ⟨le_rfl, by linarith⟩ (hI2 h1) h1.1, ((La.mono.mono Sa).monotoneOn (hI2 h2)
      (hI2 ⟨hs2.1.le, le_rfl⟩) h2.2).trans' ((La.mono.mono Sa).monotoneOn (hI2 h1) (hI2 h2) h12.le)
      |>.trans hαc⟩
    have hf2 : f p.2 ∈ Icc (f s) u' := ⟨(La.mono.mono Sa).monotoneOn
      ⟨le_rfl, by linarith⟩ (hI2 h2) h2.1, ((La.mono.mono Sa).monotoneOn (hI2 h2)
      (hI2 ⟨hs2.1.le, le_rfl⟩) h2.2).trans hαc⟩
    have hf12 : f p.1 < f p.2 := La.mono (Sa (hI2 h1)) (Sa (hI2 h2)) h12
    have hm := hp hf1 hf2 hf12
    have hψ12 : ψ p.1 < ψ p.2 := hψ.mono h1 h2 h12
    have hψ1 : ψ p.1 ∈ Icc t (t+ε') := hJ2 (hψ.maps hs2.1.le h1)
    have hψ2 : ψ p.2 ∈ Icc t (t+ε') := hJ2 (hψ.maps hs2.1.le h2)
    have e1 := La.arg p.1 (Sa (hI2 h1)) p.2 (Sa (hI2 h2)) h12
    have e2 := Lb.arg (ψ p.1) (Sb hψ1) (ψ p.2) (Sb hψ2) hψ12
    rw [hback _ h1, hback _ h2, ← hφ.pos _ hf1, ← hφ.pos _ hf2] at e2
    rw [e1, e2]
    linear_combination hm
  have hagab : a.agreesOn b k s s2 t w2 := agreesOn_of_corr hs2.1 hw2.1 hψ
    (ha.cont.mono haI) hai (hb.cont.mono hbI) (fun y hy => ha.loc y (haI hy))
    (fun y hy => hb.loc y (hbI hy)) ⟨le_rfl, hs2.1.le⟩ hGood
  exact ⟨s2, haI ⟨hs2.1.le, le_rfl⟩, w2, hbI ⟨hw2.1.le, le_rfl⟩, hs2.1, hw2.1, hagab⟩

theorem sameOut_carry (hi : InjOn C.map (points C.cap))
    (La : Link k C a A s δ f) (Lb : Link k C b B t ε j) (ha : Arc U a) (hb : Arc U b)
    (hAo : OrdConnected A.I) (hAc : ContinuousOn A.pos A.I)
    (hBo : OrdConnected B.I) (hBc : ContinuousOn B.pos B.I) :
    ∃ δ' > (0 : ℝ), ∃ ε' > (0 : ℝ), ∀ p ∈ Ioo (s-δ') (s+δ'), ∀ q ∈ Ioo (t-ε') (t+ε'),
      a.sameOut b p q → A.sameOut B (f p) (j q) := by
  have hsI : s ∈ a.I := La.dom La.self_mem
  have htI : t ∈ b.I := Lb.dom Lb.self_mem
  obtain ⟨da, hda, _, hainj⟩ := localArc_near (ha.loc s hsI)
  obtain ⟨db, hdb, _, hbinj⟩ := localArc_near (hb.loc t htI)
  set d := min δ da with hd
  set e := min ε db with he
  have hd0 : 0 < d := lt_min La.pos hda
  have he0 : 0 < e := lt_min Lb.pos hdb
  have hdδ : d ≤ δ := min_le_left _ _
  have hdd : d ≤ da := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  have hed : e ≤ db := min_le_right _ _
  refine ⟨d/2, by linarith, e/2, by linarith, fun p hp q hq hsame => ?_⟩
  obtain ⟨u, huI, v, hvI, hpu, hqv, hpiece⟩ := hsame
  have hpδ : p ∈ Icc (s-δ) (s+δ) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hqε : q ∈ Icc (t-ε) (t+ε) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hpI : p ∈ a.I := La.dom hpδ
  have hqI : q ∈ b.I := Lb.dom hqε
  have haI : Icc p u ⊆ a.I := fun r hr => ha.down u huI hr.2
  have hbI : Icc q v ⊆ b.I := fun r hr => hb.down v hvI hr.2
  obtain ⟨u', hu', w', hw', hud, hwd, hpiece'⟩ := piece_short (x := a) (y := b) hpu hqv
    (d := d/2) (e := e/2) (by linarith) (by linarith) (ha.cont.mono haI) (hb.cont.mono hbI)
    (hainj.mono (Icc_subset_Icc (by linarith [hp.1]) (by linarith [hp.2])))
    (hbinj.mono (Icc_subset_Icc (by linarith [hq.1]) (by linarith [hq.2]))) hpiece
  have haI' : Icc p u' ⊆ a.I := (Icc_subset_Icc_right hu'.2).trans haI
  have hbI' : Icc q w' ⊆ b.I := (Icc_subset_Icc_right hw'.2).trans hbI
  have hai : InjOn a.pos (Icc p u') := hainj.mono
    (Icc_subset_Icc (by linarith [hp.1]) (by linarith [hp.2]))
  obtain ⟨φ, hφ⟩ := corr_of_piece_eq hu'.1 hw'.1 (ha.cont.mono haI') hai (hb.cont.mono hbI')
    (fun y hy => hb.loc y (hbI' hy)) hpiece'
  have Sa : Icc p (s+d) ⊆ Icc (s-δ) (s+δ) := Icc_subset_Icc hpδ.1 (by linarith)
  have Sb : Icc q (t+e) ⊆ Icc (t-ε) (t+ε) := Icc_subset_Icc hqε.1 (by linarith)
  have hps : p < s+d := by linarith [hp.2]
  have hqs : q < t+e := by linarith [hq.2]
  obtain ⟨g, hgm, hgc, hgmap, hgr, hgl⟩ := exists_inverse hps.le (La.mono.mono Sa)
    (La.cont.mono Sa)
  obtain ⟨h, hhm, hhc, hhmap, hhr, hhl⟩ := exists_inverse hqs.le (Lb.mono.mono Sb)
    (Lb.cont.mono Sb)
  have hgp : g (f p) = p := hgl p ⟨le_rfl, hps.le⟩
  have hhq : h (j q) = q := hhl q ⟨le_rfl, hqs.le⟩
  have hfs : f p < f (s+d) := La.mono.mono Sa ⟨le_rfl, hps.le⟩ ⟨hps.le, le_rfl⟩ hps
  have hjt : j q < j (t+e) := Lb.mono.mono Sb ⟨le_rfl, hqs.le⟩ ⟨hqs.le, le_rfl⟩ hqs
  have hpt : ∀ r ∈ Icc (f p) (f (s+d)), ∀ z ∈ Icc (j q) (j (t+e)), g r ∈ Icc (g (f p)) u' →
      h z = φ (g r) → A.pos r = B.pos z := by
    intro r hr z hz hgr' hhz
    have h1 := La.pt (g r) (Sa (hgmap hr))
    have h2 := Lb.pt (h z) (Sb (hhmap hz))
    rw [hgr r hr] at h1
    rw [hhr z hz] at h2
    rw [hgp] at hgr'
    refine hi h1.1 h2.1 ?_
    rw [h1.2, h2.2, hhz]
    exact hφ.pos (g r) hgr'
  have hφ' : Corr a b (g (f p)) u' (h (j q)) w' φ := by rw [hgp, hhq]; exact hφ
  obtain ⟨s2, hs2, w2, hw2, ψ, hψ, _, _⟩ := corr_conj (x := A) (y := B) (X := a) (Y := b)
    (α := g) (β := h) (s := f p) (s1 := f (s+d)) (t := j q) (t1 := j (t+e)) hfs hjt
    hgm hgc hhm hhc hφ' (by rw [hgp]; exact hu'.1) hpt
  have hfpI : f p ∈ A.I := La.maps hpδ
  have hjqI : j q ∈ B.I := Lb.maps hqε
  have hfsI : f (s+d) ∈ A.I := La.maps (Sa ⟨hps.le, le_rfl⟩)
  have hjtI : j (t+e) ∈ B.I := Lb.maps (Sb ⟨hqs.le, le_rfl⟩)
  have hAs : Icc (f p) s2 ⊆ A.I := (Icc_subset_Icc_right hs2.2).trans (hAo.out hfpI hfsI)
  have hBs : Icc (j q) w2 ⊆ B.I := (Icc_subset_Icc_right hw2.2).trans (hBo.out hjqI hjtI)
  exact ⟨s2, hAs ⟨hs2.1.le, le_rfl⟩, w2, hBs ⟨hw2.1.le, le_rfl⟩, hs2.1, hw2.1,
    piece_eq_of_corr hs2.1 hw2.1 hψ (hAc.mono hAs) (hBc.mono hBs)⟩

theorem common_noCommon (hi : InjOn C.map (points C.cap))
    (La : Link k C a A s δ f) (Lb : Link k C b B t ε j) (ha : Arc U a) (hb : Arc U b)
    (hAo : OrdConnected A.I) (hAc : ContinuousOn A.pos A.I)
    (hBo : OrdConnected B.I) (hBc : ContinuousOn B.pos B.I)
    (h : A.noCommonNear B (f s) (j t)) : a.noCommonNear b s t := by
  obtain ⟨N, hN, V, hV, hno⟩ := h
  obtain ⟨d, hd, e, he, hcar⟩ := sameOut_carry hi La Lb ha hb hAo hAc hBo hBc
  refine ⟨Ioo (s-d) (s+d) ∩ f ⁻¹' N, inter_mem (Ioo_mem_nhds (by linarith) (by linarith))
      (La.continuousAt.preimage_mem_nhds hN),
    Ioo (t-e) (t+e) ∩ j ⁻¹' V, inter_mem (Ioo_mem_nhds (by linarith) (by linarith))
      (Lb.continuousAt.preimage_mem_nhds hV), fun p hp q hq hs => ?_⟩
  exact hno (f p) hp.2 (j q) hq.2 (hcar p hp.1 q hq.1 hs)

end Pair

/-! ## The flattening at the contact and the angles -/

theorem argOf_halfArg_any (e : Side) {z : ℂ} (hz : z ≠ 0) : ArgOf (Flattening.halfArg e z) z := by
  refine ⟨hz, ?_⟩
  unfold Flattening.halfArg Side.select cis
  split_ifs
  · have h := Complex.norm_mul_exp_arg_mul_I (star z)
    have h' := congrArg (starRingEnd ℂ) h
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, norm_star] at h'
    rw [starRingEnd_apply (star z), star_star] at h'
    conv_lhs => rw [← h']
    push_cast
    ring_nf
  · exact (Complex.norm_mul_exp_arg_mul_I z).symm

theorem cis_eq_of_argOf {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) : cis x = cis y := by
  have h : (‖z‖ : ℂ) * cis x = (‖z‖ : ℂ) * cis y := hx.2.symm.trans hy.2
  exact mul_left_cancel₀ (by simpa using hx.1) h

theorem int_of_cis {c : ℝ} (h : cis c = 1) : ∃ n : ℤ, c = fullTurn * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  rw [this, fullTurn]; ring

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  rw [cis, cis, cis, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_fullTurn (n : ℤ) : cis (fullTurn * n) = 1 := by
  rw [cis]
  refine Complex.exp_eq_one_iff.2 ⟨n, ?_⟩
  rw [fullTurn]; push_cast; ring

section Flat

variable {U : Set ℂ} {k : ℝ} {C : GateChart} {O : Window} {a b A B : Passage} {s t δ ε : ℝ}
  {f j : ℝ → ℝ}

/-- The flattening pulled through the chart reads both passages as the given one reads the boundary
pair, and shifts both angles by constants. -/
theorem flat_data (hk : flowing k) (hC : C.good O) (La : Link k C a A s δ f)
    (Lb : Link k C b B t ε j) (ha : Arc U a) (hb : Arc U b) (hpos : a.pos s = b.pos t)
    {F : Flattening} (hF : F.straight A (f s)) :
    ∃ G : Flattening, G.straight a s ∧
      (∀ᶠ r in 𝓝 s, G.F (a.pos r) = F.F (A.pos (f r))) ∧
      (∀ᶠ r in 𝓝 t, G.F (b.pos r) = F.F (B.pos (j r))) ∧
      (∀ᶠ u in 𝓝[>] s, G.angle a s u = F.angle A (f s) (f u) + (A.offset - a.offset) / chi k) ∧
      (∀ᶠ u in 𝓝[<] t, G.angle b u t = F.angle B (j u) (j t) + (B.offset - b.offset) / chi k) := by
  have hchi : chi k ≠ 0 := (chi_pos' hk).ne'
  have hsI : s ∈ a.I := La.dom La.self_mem
  have htI : t ∈ b.I := Lb.dom Lb.self_mem
  have hi : InjOn C.map (points C.cap) := hC.2.2.2.1
  obtain ⟨hFL, hF0, N, hN, hNm, hNi⟩ := hF
  have hp := La.pt s La.self_mem
  have hq := Lb.pt t Lb.self_mem
  have hBA : B.pos (j t) = A.pos (f s) := hi hq.1 hp.1 (by rw [hq.2, hp.2, hpos])
  obtain ⟨G, hG, W, hW, hGF, hGL⟩ := chart_flat hC hFL hp.1
  rw [hp.2] at hW
  have hca : ContinuousAt a.pos s := by
    obtain ⟨d, hd, hI, hc, _⟩ := ha.loc s hsI
    exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hcb : ContinuousAt b.pos t := by
    obtain ⟨d, hd, hI, hc, _⟩ := hb.loc t htI
    exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have eva : ∀ᶠ r in 𝓝 s, r ∈ Icc (s-δ) (s+δ) ∧ a.pos r ∈ W :=
    La.eventually_mem.and (hca.preimage_mem_nhds hW)
  have evb : ∀ᶠ r in 𝓝 t, r ∈ Icc (t-ε) (t+ε) ∧ b.pos r ∈ W :=
    Lb.eventually_mem.and (hcb.preimage_mem_nhds (hpos ▸ hW))
  have hFa : ∀ᶠ r in 𝓝 s, G.F (a.pos r) = F.F (A.pos (f r)) := eva.mono fun r hr => by
    have h := La.pt r hr.1
    rw [← h.2, hGF _ h.1 (h.2.symm ▸ hr.2)]
  have hFb : ∀ᶠ r in 𝓝 t, G.F (b.pos r) = F.F (B.pos (j r)) := evb.mono fun r hr => by
    have h := Lb.pt r hr.1
    rw [← h.2, hGF _ h.1 (h.2.symm ▸ hr.2)]
  have hG0 : G.F (a.pos s) = 0 := by rw [hFa.self_of_nhds, hF0]
  have hstr : G.straight a s := by
    have h1 : ∀ᶠ r in 𝓝 s, f r ∈ N := La.continuousAt.preimage_mem_nhds hN
    obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (inter_mem hFa h1) La.eventually_mem)
    rw [Real.closedBall_eq_Icc] at hsub
    refine ⟨hG, hG0, Icc (s-d) (s+d), Icc_mem_nhds (by linarith) (by linarith), ?_, ?_⟩
    · intro x hx y hy hxy
      show (G.F (a.pos x)).re < (G.F (a.pos y)).re
      rw [(hsub hx).1.1, (hsub hy).1.1]
      exact hNm (hsub hx).1.2 (hsub hy).1.2 (La.mono (hsub hx).2 (hsub hy).2 hxy)
    · intro x hx
      rw [(hsub hx).1.1]
      exact hNi _ (hsub hx).1.2
  obtain ⟨da, hda, _, hainj⟩ := localArc_near (ha.loc s hsI)
  obtain ⟨db, hdb, _, hbinj⟩ := localArc_near (hb.loc t htI)
  refine ⟨G, hstr, hFa, hFb, ?_, ?_⟩
  · have h1 : ∀ᶠ u in 𝓝[>] s, u ∈ Icc (s-δ) (s+δ) ∧ a.pos u ∈ W := nhdsWithin_le_nhds eva
    have h2 : ∀ᶠ u in 𝓝[>] s, u ∈ Icc (s-da) (s+da) :=
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with u hu hu2 hsu
    have hsu' : s < u := hsu
    have hne : a.pos s ≠ a.pos u := fun h =>
      hsu'.ne (hainj ⟨by linarith, by linarith⟩ hu2 h)
    have h3 := La.pt u hu.1
    have hne' : A.pos (f s) ≠ A.pos (f u) := fun h => hne (by rw [← hp.2, ← h3.2, h])
    have e1 := hGL _ hp.1 _ h3.1 (by rw [hp.2]; exact mem_of_mem_nhds hW)
      (by rw [h3.2]; exact hu.2) hne'
    rw [hp.2, h3.2] at e1
    have e2 := La.arg s La.self_mem u hu.1 hsu'
    have e3 : a.arg s u = (A.offset - a.offset) / chi k + A.arg (f s) (f u)
        + C.turn (A.pos (f s)) (A.pos (f u)) := by
      field_simp
      linear_combination e2
    unfold Flattening.angle
    rw [e1, e3]; ring
  · have h1 : ∀ᶠ u in 𝓝[<] t, u ∈ Icc (t-ε) (t+ε) ∧ b.pos u ∈ W := nhdsWithin_le_nhds evb
    have h2 : ∀ᶠ u in 𝓝[<] t, u ∈ Icc (t-db) (t+db) :=
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with u hu hu2 hut
    have hut' : u < t := hut
    have hne : b.pos u ≠ b.pos t := fun h =>
      hut'.ne (hbinj hu2 ⟨by linarith, by linarith⟩ h)
    have h3 := Lb.pt u hu.1
    have hne' : B.pos (j u) ≠ B.pos (j t) := fun h => hne (by rw [← h3.2, ← hq.2, h])
    have e1 := hGL _ h3.1 _ hq.1 (by rw [h3.2]; exact hu.2)
      (by rw [hq.2, ← hpos]; exact mem_of_mem_nhds hW) hne'
    rw [h3.2, hq.2] at e1
    have e2 := Lb.arg u hu.1 t Lb.self_mem hut'
    have e3 : b.arg u t = (B.offset - b.offset) / chi k + B.arg (j u) (j t)
        + C.turn (B.pos (j u)) (B.pos (j t)) := by
      field_simp
      linear_combination e2
    unfold Flattening.angle
    rw [e1, e3]; ring

theorem common_signed (hk : flowing k) (hC : C.good O) (La : Link k C a A s δ f)
    (Lb : Link k C b B t ε j) (ha : Arc U a) (hb : Arc U b) (hpos : a.pos s = b.pos t)
    {e : Side} {d : ℝ} (h : A.signed B k (f s) (j t) e d) : a.signed b k s t e d := by
  have hchi : chi k ≠ 0 := (chi_pos' hk).ne'
  have hsI : s ∈ a.I := La.dom La.self_mem
  have htI : t ∈ b.I := Lb.dom Lb.self_mem
  obtain ⟨_, F, hstr, hfrom, m, n, ⟨hma, hnb⟩, hd⟩ := h
  obtain ⟨G, hG, hFa, hFb, hAa, hAb⟩ := flat_data hk hC La Lb ha hb hpos hstr
  have hmapj := map_nhdsLT_mono Lb.pos Lb.mono Lb.cont
  have hmapf := map_nhdsGT_mono La.pos La.mono La.cont
  have hheight : ∀ᶠ u in 𝓝[<] t, G.height e b u = F.height e B (j u) :=
    nhdsWithin_le_nhds (hFb.mono fun u hu => by unfold Flattening.height; rw [hu])
  have hm' : ∀ᶠ u in 𝓝[>] s, F.angle A (f s) (f u) = fullTurn * m := by
    have h1 : Tendsto f (𝓝[>] s) (𝓝[>] (f s)) := hmapf.le
    exact h1.eventually hma
  have hn' : ∀ᶠ u in 𝓝[<] t, F.angle B (j u) (j t)
      = Flattening.halfArg e (-F.F (B.pos (j u))) + fullTurn * n := by
    have h1 : Tendsto j (𝓝[<] t) (𝓝[<] (j t)) := hmapj.le
    exact h1.eventually hnb
  have hfromG : G.fromSide e b t := by
    constructor
    · have h1 : Tendsto j (𝓝[<] t) (𝓝[<] (j t)) := hmapj.le
      filter_upwards [h1.eventually hfrom.1, hheight] with u hu hv
      rwa [hv]
    · have h1 : ∃ᶠ u in 𝓝[<] t, 0 < F.height e B (j u) := by
        have h2 := hfrom.2
        rw [← hmapj, frequently_map] at h2
        exact h2
      exact (h1.and_eventually hheight).mono fun u hu => hu.2 ▸ hu.1
  obtain ⟨da, hda, _, hainj⟩ := localArc_near (ha.loc s hsI)
  obtain ⟨db, hdb, _, hbinj⟩ := localArc_near (hb.loc t htI)
  have hG0 : G.F (a.pos s) = 0 := hG.2.1
  have hcisa : cis ((A.offset - a.offset) / chi k) = 1 := by
    obtain ⟨_, _, N, hN, hNm, hNi⟩ := id hG
    have ev1 : ∀ᶠ u in 𝓝[>] s, u ∈ N ∧ u ∈ Icc (s-da) (s+da) := nhdsWithin_le_nhds
      ((eventually_mem_set.2 hN).and (Icc_mem_nhds (by linarith) (by linarith)))
    have ev2 : ∀ᶠ u in 𝓝[>] s, secantDomain (Icc (s-da) (s+da)) (s, u) := by
      filter_upwards [ev1, self_mem_nhdsWithin] with u hu hsu
      exact ⟨⟨by linarith, by linarith⟩, hu.2, hsu⟩
    obtain ⟨d0, hd0, _, _, _, hlift⟩ := ha.loc s hsI
    have ev3 : ∀ᶠ u in 𝓝[>] s, u ∈ Icc (s-d0) (s+d0) := nhdsWithin_le_nhds
      (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨u, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hsu⟩ :=
      ((((hAa.and hm').and ev1).and ev3).and self_mem_nhdsWithin).exists
    have hsu' : s < u := hsu
    have hne : a.pos s ≠ a.pos u := fun h =>
      hsu'.ne (hainj ⟨by linarith, by linarith⟩ h3.2 h)
    have hA1 : ArgOf (a.arg s u) (a.pos u - a.pos s) :=
      hlift.2 (s, u) ⟨⟨by linarith, by linarith⟩, h4, hsu'⟩
    have hA2 := (hG.1.2 (a.pos s) (mem_univ _) (a.pos u) (mem_univ _) hne).1
    have hA3 := N27_2.arg_mul hA1 hA2
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 hne.symm), hG0, sub_zero] at hA3
    have hre : 0 < (G.F (a.pos u)).re := by
      have h5 : (G.F (a.pos s)).re < (G.F (a.pos u)).re := hNm (mem_of_mem_nhds hN) h3.1 hsu'
      rwa [hG0, Complex.zero_re] at h5
    have hreal : G.F (a.pos u) = ((G.F (a.pos u)).re : ℂ) :=
      Complex.ext (by simp) (by simpa using hNi u h3.1)
    have h0 : ArgOf 0 (G.F (a.pos u)) := by
      refine ⟨hA3.1, ?_⟩
      have hz : cis 0 = 1 := by simp [cis]
      rw [hz, mul_one]
      conv_lhs => rw [hreal]
      rw [hreal, Complex.norm_of_nonneg hre.le]
      simp
    have h6 := cis_eq_of_argOf hA3 h0
    have h7 : a.arg s u + G.L (a.pos s) (a.pos u)
        = fullTurn * m + (A.offset - a.offset) / chi k := by
      rw [← h2, ← h1]; rfl
    rw [h7, cis_add, cis_fullTurn, one_mul] at h6
    rw [h6]; simp [cis]
  have hcisb : cis ((B.offset - b.offset) / chi k) = 1 := by
    have ev1 : ∀ᶠ u in 𝓝[<] t, u ∈ Icc (t-db) (t+db) := nhdsWithin_le_nhds
      (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨d0, hd0, _, _, _, hlift⟩ := hb.loc t htI
    have ev3 : ∀ᶠ u in 𝓝[<] t, u ∈ Icc (t-d0) (t+d0) := nhdsWithin_le_nhds
      (Icc_mem_nhds (by linarith) (by linarith))
    have evF : ∀ᶠ u in 𝓝[<] t, G.F (b.pos u) = F.F (B.pos (j u)) := nhdsWithin_le_nhds hFb
    obtain ⟨u, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, huF⟩, hut⟩ :=
      (((((hAb.and hn').and ev1).and ev3).and evF).and self_mem_nhdsWithin).exists
    have hut' : u < t := hut
    have hne : b.pos u ≠ b.pos t := fun h =>
      hut'.ne (hbinj h3 ⟨by linarith, by linarith⟩ h)
    have hGt : G.F (b.pos t) = 0 := by rw [← hpos]; exact hG0
    have hA1 : ArgOf (b.arg u t) (b.pos t - b.pos u) :=
      hlift.2 (u, t) ⟨h4, ⟨by linarith, by linarith⟩, hut'⟩
    have hA2 := (hG.1.2 (b.pos u) (mem_univ _) (b.pos t) (mem_univ _) hne).1
    have hA3 := N27_2.arg_mul hA1 hA2
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 hne.symm), hGt, zero_sub] at hA3
    have h6 := cis_eq_of_argOf hA3 (argOf_halfArg_any e hA3.1)
    have h7 : b.arg u t + G.L (b.pos u) (b.pos t)
        = Flattening.halfArg e (-G.F (b.pos u)) + fullTurn * n + (B.offset - b.offset) / chi k := by
      rw [huF, ← h2, ← h1]; rfl
    rw [h7, cis_add, cis_add, cis_fullTurn, mul_one] at h6
    have h8 : cis (Flattening.halfArg e (-G.F (b.pos u))) ≠ 0 := Complex.exp_ne_zero _
    exact mul_left_cancel₀ h8 (by rw [h6, mul_one])
  obtain ⟨na, hna⟩ := int_of_cis hcisa
  obtain ⟨nb, hnb'⟩ := int_of_cis hcisb
  refine ⟨⟨ha.loc s hsI, hb.loc t htI, hpos⟩, G, hG, hfromG, m + na, n + nb, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [hAa, hm'] with u h1 h2
    rw [h1, h2, hna]; push_cast; ring
  · have h3 : ∀ᶠ u in 𝓝[<] t, G.F (b.pos u) = F.F (B.pos (j u)) := nhdsWithin_le_nhds hFb
    filter_upwards [hAb, hn', h3] with u h1 h2 h4
    rw [h1, h2, h4, hnb']; push_cast; ring
  · have e1 : A.offset - a.offset = fullTurn * na * chi k := by
      rw [← hna, div_mul_cancel₀ _ hchi]
    have e2 : B.offset - b.offset = fullTurn * nb * chi k := by
      rw [← hnb', div_mul_cancel₀ _ hchi]
    have e3 : period k = fullTurn * chi k := by rw [period, fullTurn]
    rw [hd, e3]; push_cast
    linear_combination e2 - e1

theorem common_crosses (hk : flowing k) (hC : C.good O) (La : Link k C a A s δ f)
    (Lb : Link k C b B t ε j) (ha : Arc U a) (hb : Arc U b) (hpos : a.pos s = b.pos t)
    {e : Side} (h : A.crossesAt B (f s) (j t) e) : a.crossesAt b s t e := by
  obtain ⟨_, F, hstr, hsw⟩ := h
  obtain ⟨G, hG, _, hFb, _⟩ := flat_data hk hC La Lb ha hb hpos hstr
  have hheight : ∀ e' : Side, ∀ᶠ u in 𝓝 t, G.height e' b u = F.height e' B (j u) :=
    fun e' => hFb.mono fun u hu => by unfold Flattening.height; rw [hu]
  refine ⟨⟨ha.loc s (La.dom La.self_mem), hb.loc t (Lb.dom Lb.self_mem), hpos⟩, G, hG, ?_, ?_⟩
  · have h2 := hsw.1
    rw [← map_nhdsLT_mono Lb.pos Lb.mono Lb.cont, frequently_map] at h2
    have h3 : ∀ᶠ u in 𝓝[<] t, G.height e b u = F.height e B (j u) :=
      nhdsWithin_le_nhds (hheight e)
    exact (h2.and_eventually h3).mono fun u hu => hu.2 ▸ hu.1
  · have h2 := hsw.2
    rw [← map_nhdsGT_mono Lb.pos Lb.mono Lb.cont, frequently_map] at h2
    have h3 : ∀ᶠ u in 𝓝[>] t, G.height e.opp b u = F.height e.opp B (j u) :=
      nhdsWithin_le_nhds (hheight e.opp)
    exact (h2.and_eventually h3).mono fun u hu => hu.2 ▸ hu.1

theorem common_onSide (hk : flowing k) (hC : C.good O) (La : Link k C a A s δ f)
    (Lb : Link k C b B t ε j) (ha : Arc U a) (hb : Arc U b) (hpos : a.pos s = b.pos t)
    {e : Side} (h : A.onSide B (f s) (j t) e) : a.onSide b s t e := by
  obtain ⟨_, F, hstr, hside⟩ := h
  obtain ⟨G, hG, _, hFb, _⟩ := flat_data hk hC La Lb ha hb hpos hstr
  refine ⟨⟨ha.loc s (La.dom La.self_mem), hb.loc t (Lb.dom Lb.self_mem), hpos⟩, G, hG, ?_⟩
  filter_upwards [Lb.continuousAt.tendsto.eventually hside, hFb] with u h1 h2
  unfold Flattening.height at h1 ⊢
  rw [h2]; exact h1

end Flat

end IGBlueprint.Lib.N27_3
