import IGBlueprint.Lib.N34_3_DiskSample
import IGBlueprint.Lib.N34_3_ChordRead
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N1_2Chart

/-! Node 34.3: the chart of the disk lens is a pocket of the chord of the full strip lens
along the second ray, with the lifted argument of the disk lens. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_7

variable {Ω : Type} [MeasurableSpace Ω]

/-- A chart of a part of the half plane which carries the half plane onto the lens `m`, bounded
by the line `b`, inside the lens `f`, is a left pocket of the chord of `f` along `b`. -/
theorem pocket_ofChord (b a1 : Passage) (hb : ProperLine b) (ha1 : ProperLine a1)
    (hd : Disjoint (range b.pos) (range a1.pos))
    (f m : Lens) (hf : f.valid) (he : f.entry = pt (-1)) (hx : f.exit = pt 1)
    (hfd : points f.dom ⊆ downSet a1.pos)
    (hm : m.incident b a1) (hmd : points m.dom = upSet b.pos ∩ downSet a1.pos)
    (G : SphereMap) (g : ℂ → ℂ) (arg : ℂ → ℝ)
    (hGc : ContinuousOn G (closure half)) (hGi : InjOn G (closure half))
    (hG0 : G (pt 0) = pt 0) (hGp : G pole = pole)
    (hGg : ∀ z ∈ closure H \ {(0:ℂ)}, G (pt z) = pt (g z)) (hgH : MapsTo g H H)
    (hgd : DifferentiableOn ℂ g H)
    (hneg : g '' {z | z.im = 0 ∧ z.re < 0} = {z | z.im = 0 ∧ z.re < 0})
    (hfg : ∀ z ∈ closure H \ {(0:ℂ)}, f.chart (pt (g z)) = m.chart (pt z))
    (harg : Lift H g arg) (hlim : ∀ x ∈ Side.left.ray, Tendsto arg (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ p : Pocket, p.side = .left ∧ p.first = 0 ∧ p.last = 1 ∧ p.chart = G ∧ p.arg = arg ∧
      p.ofChord (f.traversal b.packedLine) ∧ halfChord (f.traversal b.packedLine) := by
  have hsub : H ⊆ closure H \ {(0:ℂ)} := fun z hz =>
    N29_8.mem_base (le_of_lt hz) (N29_8.ne_zero_of_im hz)
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz =>
    image_closure_subset_closure_image (s := H) OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hGh : MapsTo G half half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hGg z (hsub hz)]
    exact mem_image_of_mem pt (hgH hz)
  have hGcl : MapsTo G (closure half) (closure half) := hGh.closure_of_continuousOn hGc
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have hI : Complex.I ∈ H := by
    change (0:ℝ) < Complex.I.im
    simp
  have hHc : IsConnected H := (convex_halfSpace_im_gt (0:ℝ)).isConnected ⟨Complex.I, hI⟩
  obtain ⟨hmlift, -, hmch, -⟩ := lens_half hm.1
  obtain ⟨hflift, hfdiff, hfch, -⟩ := lens_half hf
  have hfl : ∀ z ∈ H, f.liftMap (g z) = m.liftMap z := by
    intro z hz
    apply packed_injective
    rw [← hfch _ (hgH hz), ← hmch z hz]
    exact hfg z (hsub hz)
  have hS : g '' H = H ∩ f.liftMap ⁻¹' points m.dom := by
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hgH hz, ?_⟩
      change f.liftMap (g z) ∈ points m.dom
      rw [hfl z hz]
      exact hmlift.mapsTo hz
    · rintro ⟨hu, hum⟩
      obtain ⟨z, hz, e⟩ := hmlift.surjOn hum
      refine ⟨z, hz, hflift.injOn (hgH hz) hu ?_⟩
      rw [hfl z hz, e]
  have hSo : IsOpen (g '' H) := by
    rw [hS]
    exact hfdiff.continuousOn.isOpen_inter_preimage hHo m.dom.isOpen
  have hSc : IsConnected (g '' H) := hHc.image g hgd.continuousOn
  -- the two boundary rays
  have hrayL : ∀ x : ℝ, x ∈ Side.left.ray ↔ x < 0 := fun x => by
    change 0 < (-1:ℝ) * x ↔ x < 0
    constructor <;> intro h <;> linarith
  have hrayR : ∀ x : ℝ, x ∈ Side.right.ray ↔ 0 < x := fun x => by
    change 0 < (1:ℝ) * x ↔ 0 < x
    rw [one_mul]
  have hreal : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz =>
    Complex.ext (by simp) (by simp [hz])
  have hreal_cl : ∀ x : ℝ, x ≠ 0 → (x:ℂ) ∈ closure H \ {(0:ℂ)} := by
    intro x hx0
    have h3 : closure H = QuantumZipper.Hbar := Complex.closure_setOf_lt_im 0
    refine ⟨?_, fun e => hx0 (Complex.ofReal_eq_zero.1 e)⟩
    rw [h3]
    show (0:ℝ) ≤ (x:ℂ).im
    simp
  have hchart : ∀ x : ℝ, x ≠ 0 → f.chart (G (pt (x:ℂ))) = m.chart (pt (x:ℂ)) := by
    intro x hx0
    rw [hGg _ (hreal_cl x hx0)]
    exact hfg _ (hreal_cl x hx0)
  obtain ⟨hme, hmx⟩ := entry_exit hb ha1 hd hm.1 hm.2.2
  have hmb := (walls_iff_banks hb ha1 hme hmx).1 hm.2.2
  have hR : ∀ x : ℝ, 0 < x → ∃ t, m.chart (pt (x:ℂ)) = packed (b.pos t) := by
    intro x hx0
    have : m.chart (pt (x:ℂ)) ∈ bank m.chart .right :=
      ⟨pt (x:ℂ), ⟨x, (hrayR x).2 hx0, rfl⟩, rfl⟩
    rw [← hmb.1] at this
    obtain ⟨_, ⟨t, rfl⟩, e⟩ := this
    exact ⟨t, e.symm⟩
  have hR' : ∀ t, ∃ x : ℝ, 0 < x ∧ m.chart (pt (x:ℂ)) = packed (b.pos t) := by
    intro t
    have : packed (b.pos t) ∈ bank m.chart .right :=
      hmb.1 ▸ mem_image_of_mem _ (mem_range_self t)
    obtain ⟨_, ⟨x, hx0, rfl⟩, e⟩ := this
    exact ⟨x, (hrayR x).1 hx0, e⟩
  have hL : ∀ x : ℝ, x < 0 → ∃ t, m.chart (pt (x:ℂ)) = packed (a1.pos t) := by
    intro x hx0
    have : m.chart (pt (x:ℂ)) ∈ bank m.chart .left :=
      ⟨pt (x:ℂ), ⟨x, (hrayL x).2 hx0, rfl⟩, rfl⟩
    rw [← hmb.2] at this
    obtain ⟨_, ⟨t, rfl⟩, e⟩ := this
    exact ⟨t, e.symm⟩
  -- the chord
  have hfbij : BijOn f.chart (closure half) (closure f.room) := hf.2.2.2.1
  have hbroom : ∀ t, packed (b.pos t) ∈ closure f.room := by
    intro t
    obtain ⟨x, hx0, e⟩ := hR' t
    rw [← e, ← hchart x hx0.ne']
    exact hfbij.mapsTo (hGcl (hcl _ (hreal_cl x hx0.ne').1))
  have hmem : ∀ u, lineRaw b hb u ∈ closure f.room := by
    intro u
    rw [lineRaw_apply]
    unfold lineFun
    split_ifs
    · rw [← he]
      exact hfbij.mapsTo zero_mem_closure_half
    · rw [← hx]
      exact hfbij.mapsTo pole_mem_closure_half
    · exact hbroom _
  set I := InverseOn f.chart (closure half) with hIdef
  have hK : IsCompact (closure f.room) := isClosed_closure.isCompact
  have hIc : ContinuousOn I (closure f.room) := by
    rw [← hfbij.image_eq]
    exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hf.2.2.1 hfbij.injOn
  have hIs : ∀ y ∈ closure f.room, I y ∈ closure half ∧ f.chart (I y) = y := fun y hy =>
    N14_1.inverseOn_spec (hfbij.image_eq ▸ hy)
  have hIf : ∀ y ∈ closure half, I (f.chart y) = y := fun y hy =>
    hfbij.injOn (hIs _ (hfbij.mapsTo hy)).1 hy (hIs _ (hfbij.mapsTo hy)).2
  set p := N17_2Chart.comp I (lineRaw b hb) hIc hmem with hp
  have hpv : ∀ u, p u = I (lineRaw b hb u) := fun u => rfl
  have hq : (b.packedLine).between f.entry f.exit = b.packedLine := by
    have hs : b.packedLine.start = pt (-1) := packedLine_start hb
    have hfin : b.packedLine.finish = pt 1 := packedLine_finish hb
    rw [he, hx, ← hs, ← hfin]
    exact between_ends (packedLine_simple hb)
  have hT : f.traversal b.packedLine = Curve.ofRaw p := by
    unfold Lens.traversal
    rw [hq, packedLine_eq hb]
    exact N17_2Chart.map_ofRaw hK hmem hIc
  have hpi : Function.Injective p := by
    intro u v huv
    have h : I (lineRaw b hb u) = I (lineRaw b hb v) := huv
    have e := congrArg f.chart h
    rw [(hIs _ (hmem u)).2, (hIs _ (hmem v)).2] at e
    exact lineRaw_injective hb e
  have hm1 : ∀ w : ℂ, packed w ≠ pt (-1) := fun w => by
    have := packed_ne_pt w (s := -1) (by norm_num)
    rwa [Complex.ofReal_neg, Complex.ofReal_one] at this
  have hp1 : ∀ w : ℂ, packed w ≠ pt 1 := fun w => by
    have := packed_ne_pt w (s := 1) (by norm_num)
    rwa [Complex.ofReal_one] at this
  -- a value of the line which is a packed point is a point of `b`
  have hline : ∀ (u : unitInterval) (w : ℂ), lineRaw b hb u = packed w → w ∈ range b.pos := by
    intro u w h
    rw [lineRaw_apply] at h
    unfold lineFun at h
    split_ifs at h
    · exact absurd h.symm (hm1 _)
    · exact absurd h.symm (hp1 _)
    · exact ⟨_, packed_injective h⟩
  have htrace : (Curve.ofRaw p).trace = range p := N4_7Dim.trace_ofRaw p
  have hopen : (Curve.ofRaw p).openTrace = I '' (packed '' range b.pos) := by
    rw [N4_5B.openTrace_ofRaw hpi]
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨_, mem_image_of_mem _ (mem_range_self (logit t)), ?_⟩
      rw [hpv, lineRaw_apply, lineFun_mid b ht]
    · rintro ⟨_, ⟨_, ⟨T, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨t, ht, e⟩ := logit_surj T
      refine ⟨⟨t, Ioo_subset_Icc_self ht⟩, ht, ?_⟩
      rw [hpv, lineRaw_apply, lineFun_mid b ht, e]
  -- the chord inside the half plane
  have hfin : ∀ u ∈ H, u ∈ (Curve.ofRaw p).finiteTrace ↔ f.liftMap u ∈ range b.pos := by
    intro u hu
    have huc : pt u ∈ closure half := hcl u (subset_closure hu)
    change pt u ∈ (Curve.ofRaw p).trace ↔ _
    rw [htrace]
    constructor
    · rintro ⟨v, hv⟩
      apply hline v
      rw [← hfch u hu, ← hv, hpv]
      exact ((hIs _ (hmem v)).2).symm
    · rintro ⟨T, hT'⟩
      obtain ⟨t, ht, e⟩ := logit_surj T
      refine ⟨⟨t, Ioo_subset_Icc_self ht⟩, ?_⟩
      rw [hpv, lineRaw_apply, lineFun_mid b ht, e, hT', ← hfch u hu]
      exact hIf _ huc
  have hbL := (⟨hb.cont, hb.inj, hb.bot, hb.top⟩ : N29_1.ProperLine b.pos).sides'
  have h0 : (Curve.ofRaw p).run 0 = pt 0 := by
    change (Curve.ofRaw p).start = pt 0
    rw [N4_3Rep.start_ofRaw, hpv, lineRaw_apply]
    change I (lineFun b 0) = pt 0
    rw [lineFun_zero, ← he]
    exact hIf _ zero_mem_closure_half
  have h1 : (Curve.ofRaw p).run 1 = pole := by
    change (Curve.ofRaw p).finish = pole
    rw [N4_3Rep.finish_ofRaw, hpv, lineRaw_apply]
    change I (lineFun b 1) = pole
    rw [lineFun_one, ← hx]
    exact hIf _ pole_mem_closure_half
  have hhalf : halfChord (Curve.ofRaw p) := by
    refine ⟨h0, h1, ?_⟩
    rw [htrace]
    rintro _ ⟨v, rfl⟩
    exact (hIs _ (hmem v)).1
  rw [hT]
  refine ⟨⟨.left, 0, 1, ⟨g '' H, hSo⟩, G, arg⟩, rfl, rfl, rfl, rfl, rfl, ?_, hhalf⟩
  refine ⟨le_rfl, zero_lt_one, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the component
    have hST : g '' H ⊆ H \ (Curve.ofRaw p).finiteTrace := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨hgH hz, fun h => ?_⟩
      have h1 := (hfin _ (hgH hz)).1 h
      rw [hfl z hz] at h1
      have h2 := hmlift.mapsTo hz
      rw [hmd] at h2
      have h3 : m.liftMap z ∈ upSet b.pos ∪ downSet b.pos := Or.inl h2.1
      rw [hbL.2.2.2.1] at h3
      exact h3 h1
    refine ⟨g Complex.I, hST (mem_image_of_mem g hI), ?_⟩
    change g '' H = connectedComponentIn (H \ (Curve.ofRaw p).finiteTrace) (g Complex.I)
    refine Subset.antisymm
      (hSc.isPreconnected.subset_connectedComponentIn (mem_image_of_mem g hI) hST) ?_
    have hVo : IsOpen (H ∩ f.liftMap ⁻¹' downSet b.pos) :=
      hfdiff.continuousOn.isOpen_inter_preimage hHo hbL.2.1
    have hdis : Disjoint (g '' H) (H ∩ f.liftMap ⁻¹' downSet b.pos) := by
      rw [disjoint_left, hS]
      rintro u ⟨-, hu⟩ ⟨-, hu'⟩
      change f.liftMap u ∈ points m.dom at hu
      rw [hmd] at hu
      exact disjoint_left.1 hbL.2.2.1 hu.1 hu'
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hSo hVo hdis
      (fun u hu => ?_) ⟨g Complex.I, mem_connectedComponentIn (hST (mem_image_of_mem g hI)),
        mem_image_of_mem g hI⟩
    obtain ⟨huH, huT⟩ := connectedComponentIn_subset _ _ hu
    have h1 : f.liftMap u ∈ upSet b.pos ∪ downSet b.pos := by
      rw [hbL.2.2.2.1]
      exact fun h => huT ((hfin u huH).2 h)
    rcases h1 with h1 | h1
    · left
      rw [hS]
      refine ⟨huH, ?_⟩
      change f.liftMap u ∈ points m.dom
      rw [hmd]
      exact ⟨h1, hfd (hflift.mapsTo huH)⟩
    · exact Or.inr ⟨huH, h1⟩
  · -- the chart
    have hreg : IsRegion (onSphere ⟨g '' H, hSo⟩) :=
      ⟨OnePoint.isOpen_image_coe.2 hSo, hSc.image pt OnePoint.continuous_coe.continuousOn⟩
    have hbij : BijOn G half (onSphere ⟨g '' H, hSo⟩) := by
      refine ⟨?_, hGi.mono subset_closure, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        rw [hGg z (hsub hz)]
        exact mem_image_of_mem pt (mem_image_of_mem g hz)
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨pt z, mem_image_of_mem pt hz, hGg z (hsub hz)⟩
    have hdiff : ∀ z, pt z ∈ half → G (pt z) ≠ pole → DifferentiableAt ℂ (localCoord G) z := by
      rintro z ⟨y, hy, e⟩ -
      have hz : z ∈ H := pt_injective e ▸ hy
      have hev : localCoord G =ᶠ[𝓝 z] g := by
        filter_upwards [hHo.mem_nhds hz] with u hu
        change value (G (pt u)) = g u
        rw [hGg u (hsub hu)]
        rfl
      exact (hgd.differentiableAt (hHo.mem_nhds hz)).congr_of_eventuallyEq hev
    change StripChart G (onSphere ⟨g '' H, hSo⟩) ((Curve.ofRaw p).run 0) ((Curve.ofRaw p).run 1)
    rw [h0, h1]
    exact ⟨⟨⟨⟨N1_2.isRegion_half, hreg, hbij, hGc.mono subset_closure, hdiff⟩, hGc⟩,
      hG0, hGp⟩, hGi⟩
  · -- the base lies on the left ray
    rintro _ ⟨_, ⟨x, hx0, rfl⟩, rfl⟩
    have hx' := (hrayL x).1 hx0
    have h1 : g (x:ℂ) ∈ g '' {z : ℂ | z.im = 0 ∧ z.re < 0} :=
      mem_image_of_mem g (show (x:ℂ) ∈ {z : ℂ | z.im = 0 ∧ z.re < 0} from
        ⟨by simp, by simpa using hx'⟩)
    rw [hneg] at h1
    refine ⟨(g (x:ℂ)).re, (hrayL _).2 h1.2, ?_⟩
    change pt (((g (x:ℂ)).re : ℝ) : ℂ) = G (pt (x:ℂ))
    rw [hGg _ (hreal_cl x hx'.ne), hreal _ h1.1]
  · -- the base misses the chord
    rw [disjoint_left]
    rintro _ ⟨_, ⟨x, hx0, rfl⟩, rfl⟩ htr
    have hx' := (hrayL x).1 hx0
    rw [htrace] at htr
    obtain ⟨v, hv⟩ := htr
    obtain ⟨t, ht⟩ := hL x hx'
    have h1 : lineRaw b hb v = packed (a1.pos t) := by
      rw [← ht, ← hchart x hx'.ne]
      change lineRaw b hb v = f.chart (G (realPt x))
      change p v = G (realPt x) at hv
      rw [← hv, hpv]
      exact ((hIs _ (hmem v)).2).symm
    exact disjoint_left.1 hd (hline v _ h1) (mem_range_self t)
  · -- the other bank is the chord
    change bank G .right = ((Curve.ofRaw p).part 0 1).openTrace
    rw [N1_1.part_zero_one, hopen]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx0, rfl⟩, rfl⟩
      have hx' := (hrayR x).1 hx0
      obtain ⟨t, ht⟩ := hR x hx'
      refine ⟨_, mem_image_of_mem _ (mem_range_self t), ?_⟩
      rw [← ht, ← hchart x hx'.ne']
      exact hIf _ (hGcl (hcl _ (hreal_cl x hx'.ne').1))
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨x, hx', e⟩ := hR' t
      refine ⟨pt (x:ℂ), ⟨x, (hrayR x).2 hx', rfl⟩, ?_⟩
      rw [← e, ← hchart x hx'.ne']
      exact (hIf _ (hGcl (hcl _ (hreal_cl x hx'.ne').1))).symm
  · -- simple
    change ((Curve.ofRaw p).part 0 1).Simple
    rw [N1_1.part_zero_one]
    exact N4_5B.simple_ofRaw hpi
  · -- the argument
    have hev : ∀ z ∈ H, localCoord G =ᶠ[𝓝 z] g := by
      intro z hz
      filter_upwards [hHo.mem_nhds hz] with u hu
      change value (G (pt u)) = g u
      rw [hGg u (hsub hu)]
      rfl
    refine ⟨⟨harg.1, fun z hz => ?_⟩, hlim⟩
    change ArgOf (arg z) (deriv (localCoord G) z)
    rw [(hev z hz).deriv_eq]
    exact harg.2 z hz

/-- At almost every sample point with `w` in the right open side, the right disk lens is read
in a left pocket of the chord of the full strip lens. -/
theorem disk_chord (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H' : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H' γ)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      let p := Seed.flow k α β
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      let B := fun x => (X x).companion (γ x 1)
      (∀ h, conicPair p P θ h γ →
        Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
        Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
      (∀ (U : Window) m (h : Ω → Fld U), properData U m →
        RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
          ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1)))
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled)
    (w : ℂ) :
    ∀ᵐ x ∂P, w ∈ points ((ordinaryContour k (h x)).openSide z .right) →
      let f := fullLens k (rayA γ x)
      let l := rightLens k z w L R x
      ∃ p : Pocket, p.side = .left ∧ p.first = 0 ∧ p.last = 1 ∧ p.ofChord (chordT k γ x) ∧
        halfChord (chordT k γ x) ∧ InjOn f.project H ∧ EqOn l.project (f.project ∘ localCoord p.chart) H ∧
        EqOn (fun u => (l.liftMap u).im + l.argument u)
          (fun u => (f.liftMap (localCoord p.chart u)).im + f.argument (localCoord p.chart u)
            + p.arg u - fullTurn) H := by
  have hroom := room_data k P z h L R h28_3 h29_5 h29_7 h29_8 S.hk S.hu S.hp S.hl S.hr
  filter_upwards [hroom, S.hae, S.hg, hfull] with x hx hae hg hf hw
  intro f l
  obtain ⟨hs, h0, -, h2, -, -, -, hd0, hd1, hdB, hB, ha, hc0, hc, -, -⟩ := hx
  set a0 := sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 0 with ha0
  set a1 := sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 1 with ha1
  set B := sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2 0 with hB0
  have hfspec : f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled := Classical.epsilon_spec hf
  have hray : rayA γ x = (wallData L R x).1 := hae.1
  have hfb : f.incident a0 a1 ∧ f.calibrated a0 a1 := by
    have := hfspec.1
    rw [hray] at this
    exact this
  have hex : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w-z ∈ l.physical := by
    obtain ⟨⟨l', h1, h2⟩, hall⟩ := hg
    have h3 := (hall l' h1).1
    have hwl : w ∈ points (l'.window z) := by
      rw [h3]; exact hw
    obtain ⟨b, hb, hbw⟩ := (interior_subset hwl : w ∈ (fun u => u+z) '' l'.physical)
    exact ⟨l', h1, h2, by rw [← hbw]; simpa using hb⟩
  have hlspec : l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w-z ∈ l.physical :=
    Classical.epsilon_spec hex
  have hlw : l.incident B a0 ∧ l.calibrated B a0 := hlspec.1
  have e1 : a1.pos = fun t => deck 1 (a0.pos t) := hs.2.2.2.1
  have haa : a1.arg = a0.arg := by
    rw [h2, h0, e1, logSecants_deck]
  obtain ⟨G, g, arg, hGc, hGi, -, hG0, hGp, hGg, hgH, harg, hlim, hinj, hproj, harge,
      hmi, hfg, hgd, hneg⟩ :=
    disk_pocket_map a0 (deckBy 1 B) a1 B a0 hs hd0 hd1 hc0 hc hB ha hdB (fun t => rfl)
      (fun t => congrFun e1 t) rfl rfl rfl haa f hfb.1 hfb.2 l hlw.1 hlw.2
  set b := deckBy 1 B with hbdef
  have hbl := properLine_of_line hs.2.1
  have ha1l := properLine_of_line hs.2.2.1
  have ha0l := properLine_of_line hs.1
  have hbP : ProperLine b := ⟨hbl.cont, hbl.inj, hbl.lo, hbl.hi⟩
  have ha1P : ProperLine a1 := ⟨ha1l.cont, ha1l.inj, ha1l.lo, ha1l.hi⟩
  have ha0P : ProperLine a0 := ⟨ha0l.cont, ha0l.inj, ha0l.lo, ha0l.hi⟩
  have h01 : Disjoint (range a0.pos) (range a1.pos) := by
    have hup : upSet b.pos ⊆ upSet a0.pos := Above.up_subset ha0l hbl (above_ab hs)
    have h1up : range a1.pos ⊆ upSet b.pos := by
      intro u hu
      have hu1 : u ∉ range b.pos := disjoint_right.1 hd1 hu
      have : u ∈ upSet b.pos ∪ downSet b.pos := by rw [hbl.sides'.2.2.2.1]; exact hu1
      refine this.resolve_right fun hdn => ?_
      exact disjoint_left.1 hbl.disjoint_closure_up hdn (above_bc hs hu)
    exact disjoint_left.2 fun u h0' h1' => notMem_of_mem_up ha0l (hup (h1up h1')) h0'
  have hfe := entry_exit ha0P ha1P h01 hfb.1.1 hfb.1.2.2
  have hfd : points f.dom = a0.gapRegion a1 := by
    obtain ⟨u, hu, e⟩ := hfb.1.2.1
    rw [e]
    exact hc0.isPreconnected.connectedComponentIn hu
  have hmd : points (shiftLens 1 l).dom = b.gapRegion a1 := by
    obtain ⟨u, hu, e⟩ := hmi.2.1
    rw [e]
    exact hc.isPreconnected.connectedComponentIn hu
  obtain ⟨p, hps, hp0, hp1, hpc, hpa, hpo, hph⟩ :=
    pocket_ofChord b a1 hbP ha1P hd1 f (shiftLens 1 l) hfb.1.1 hfe.1 hfe.2
      (by rw [hfd]; exact inter_subset_right) hmi hmd G g arg hGc hGi hG0 hGp hGg hgH hgd hneg
      hfg harg hlim
  have hbpos : (sheets (Seed.flow k 0 0) (3*π/2) (rayB γ x) 0).pos = b.pos := by
    funext t
    have e : rayB γ x = (wallData L R x).2.addIndex 1 := hae.2.1
    rw [sheets_pos, deck_zero, e, N27_1.TurnShift.logPath_addIndex, hbdef]
    change _ = deck 1 (B.pos t)
    rw [hB0, sheets_pos, deck_zero]
  have hchord : chordT k γ x = f.traversal b.packedLine := by
    change f.traversal (sheets (Seed.flow k 0 0) (3*π/2) (rayB γ x) 0).packedLine =
      f.traversal b.packedLine
    have : (sheets (Seed.flow k 0 0) (3*π/2) (rayB γ x) 0).packedLine = b.packedLine := by
      unfold Passage.packedLine
      rw [hbpos]
    rw [this]
  have hloc : ∀ u ∈ H, localCoord p.chart u = g u := by
    intro u hu
    rw [hpc]
    change value (G (pt u)) = g u
    rw [hGg u (N29_8.mem_base (le_of_lt hu) (N29_8.ne_zero_of_im hu))]
    rfl
  refine ⟨p, hps, hp0, hp1, hchord ▸ hpo, hchord ▸ hph, hinj, fun u hu => ?_, fun u hu => ?_⟩
  · rw [Function.comp_apply, hloc u hu]
    exact hproj hu
  · change _ = (f.liftMap (localCoord p.chart u)).im + f.argument (localCoord p.chart u)
      + p.arg u - fullTurn
    rw [hloc u hu, hpa]
    exact harge hu

end IGBlueprint.Lib.N34_3
