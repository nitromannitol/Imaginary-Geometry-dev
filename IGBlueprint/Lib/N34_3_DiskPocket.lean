import IGBlueprint.Lib.N34_3_PocketArg
import IGBlueprint.Lib.N34_3_PocketMap
import IGBlueprint.Lib.N34_3_RoomTools

/-! Node 34.3: the disk lens of the walls is the full strip lens composed with the pocket
chart, and the lifted arguments add up. This is the geometry of one sample point. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

/-- The walls of the disk are `b0, c0`; their deck translates `b, a1` bound, with `a1`, the
right part of the strip between `a0` and `a1`. This form also records how the chart is
obtained. -/
theorem disk_pocket_map (a0 b a1 b0 c0 : Passage) (hs : StripData a0 b a1)
    (hd0 : Disjoint (range b.pos) (range a0.pos)) (hd1 : Disjoint (range b.pos) (range a1.pos))
    (hc0 : IsConnected (a0.gapRegion a1)) (hc : IsConnected (b.gapRegion a1))
    (hb0 : ProperLine b0) (hc0l : ProperLine c0) (hdd : Disjoint (range b0.pos) (range c0.pos))
    (eb : ∀ t, b.pos t = deck 1 (b0.pos t)) (ec : ∀ t, a1.pos t = deck 1 (c0.pos t))
    (hbI : b.I = b0.I) (hba : b.arg = b0.arg) (hcI : a1.I = c0.I) (hca : a1.arg = c0.arg)
    (f : Lens) (hf : f.incident a0 a1) (hfc : f.calibrated a0 a1)
    (l : Lens) (hl : l.incident b0 c0) (hlc : l.calibrated b0 c0) :
    ∃ (G : SphereMap) (g : ℂ → ℂ) (arg : ℂ → ℝ), ContinuousOn G (closure half) ∧
      InjOn G (closure half) ∧ MapsTo G half half ∧ G (pt 0) = pt 0 ∧ G pole = pole ∧
      (∀ z ∈ closure H \ {(0:ℂ)}, G (pt z) = pt (g z)) ∧ MapsTo g H H ∧
      Lift H g arg ∧ (∀ x ∈ Side.left.ray, Tendsto arg (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
      InjOn f.project H ∧ EqOn l.project (f.project ∘ g) H ∧
      EqOn (fun u => (l.liftMap u).im + l.argument u)
        (fun u => (f.liftMap (g u)).im + f.argument (g u) + arg u - fullTurn) H ∧
      (shiftLens 1 l).incident b a1 ∧
      (∀ z ∈ closure H \ {(0:ℂ)}, f.chart (pt (g z)) = (shiftLens 1 l).chart (pt z)) ∧
      DifferentiableOn ℂ g H ∧
      g '' {z | z.im = 0 ∧ z.re < 0} = {z | z.im = 0 ∧ z.re < 0}  := by
  have hb := properLine_of_line hs.2.1
  have ha1 := properLine_of_line hs.2.2.1
  have hbP : ProperLine b := ⟨hb.cont, hb.inj, hb.lo, hb.hi⟩
  have ha1P : ProperLine a1 := ⟨ha1.cont, ha1.inj, ha1.lo, ha1.hi⟩
  set m : Lens := shiftLens 1 l with hm
  have hmi : m.incident b a1 := shiftLens_incident l b0 c0 b a1 1 hb0 hc0l hdd eb ec hl
  have hmc : m.calibrated b a1 :=
    shiftLens_calibrated b0 c0 b a1 1 hb0 hc0l hdd eb ec hbI hba hcI hca l hl hlc
  obtain ⟨G, g, hGc, hGi, hGh, -, hG0, hGp, hGg, hgm, hgd, -, hneg, -, hfg⟩ :=
    pocket_map_of_pair a0 b a1 hs hd0 hd1 hc0 hc f hf m hmi
  have hsub : H ⊆ closure H \ {(0:ℂ)} := fun z hz =>
    N29_8.mem_base (le_of_lt hz) (N29_8.ne_zero_of_im hz)
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz =>
    image_closure_subset_closure_image (s := H) OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hgH : MapsTo g H H := by
    intro z hz
    have h1 := hGh (mem_image_of_mem pt hz)
    rw [hGg z (hsub hz)] at h1
    obtain ⟨w, hw, e⟩ := h1
    exact (pt_injective e : w = g z) ▸ hw
  have hgc : ContinuousOn g (closure H \ {(0:ℂ)}) := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 ?_
    have h1 : ContinuousOn (fun z => G (pt z)) (closure H \ {(0:ℂ)}) :=
      hGc.comp OnePoint.continuous_coe.continuousOn fun z hz => hcl z hz.1
    exact h1.congr fun z hz => (hGg z hz).symm
  have hgi : InjOn g (closure H \ {(0:ℂ)}) := by
    intro x hx y hy h
    have h1 : G (pt x) = G (pt y) := by rw [hGg x hx, hGg y hy, h]
    exact pt_injective (hGi (hcl x hx.1) (hcl y hy.1) h1)
  have hgneg : ∀ x : ℝ, x < 0 → (g x).im = 0 ∧ (g x).re < 0 := by
    intro x hx
    have h1 : g (x:ℂ) ∈ g '' {z : ℂ | z.im = 0 ∧ z.re < 0} :=
      mem_image_of_mem g (show (x:ℂ) ∈ {z : ℂ | z.im = 0 ∧ z.re < 0} from
        ⟨by simp, by simpa using hx⟩)
    rw [hneg] at h1
    exact h1
  obtain ⟨he, hx⟩ := entry_exit hbP ha1P hd1 hmi.1 hmi.2.2
  have hmb := (walls_iff_banks hbP ha1P he hx).1 hmi.2.2
  obtain ⟨harg, hlim⟩ := pocket_arg hs.2.2.1.1 f m hf.1 hmi.1 hfc.2 hmc.2 hmb.2 g hgc hgm hgi
    hgd hgH hfg hgneg
  -- the translated lens reads two turns more
  have hlift : ∀ u ∈ H, m.liftMap u = deck 1 (l.liftMap u) := by
    intro u hu
    obtain ⟨w, -, hw⟩ := hl.1.2.1 (mem_image_of_mem pt hu)
    change unpack (turnHomeo 1 (l.chart (pt u))) = deck 1 (unpack (l.chart (pt u)))
    rw [← hw, turnHomeo_packed, unpack_packed, unpack_packed]
  have hfl : ∀ u ∈ H, f.liftMap (g u) = m.liftMap u := by
    intro u hu
    change unpack (f.chart (pt (g u))) = unpack (m.chart (pt u))
    rw [hfg u (hsub hu)]
  have hds := deckPair_of_strip hs
  have hinj : InjOn f.project H := by
    have hfd : points f.dom = a0.gapRegion a1 := by
      obtain ⟨z, hz, e⟩ := hf.2.1
      rw [e]
      exact hc0.isPreconnected.connectedComponentIn hz
    have hmap : MapsTo f.liftMap H (points f.dom) := by
      intro z hz
      obtain ⟨w, hw, e⟩ := hf.1.2.1 (mem_image_of_mem pt hz)
      have : f.liftMap z = w := by
        change unpack (f.chart (pt z)) = w
        rw [← e, unpack_packed]
      exact this ▸ hw
    have hli : InjOn f.liftMap H := by
      intro x hx y hy h
      have hmem : ∀ z ∈ H, pt z ∈ closure half := fun z hz => hcl z (subset_closure hz)
      have hch : ∀ z ∈ H, f.chart (pt z) = packed (f.liftMap z) := by
        intro z hz
        obtain ⟨w, -, e⟩ := hf.1.2.1 (mem_image_of_mem pt hz)
        change f.chart (pt z) = packed (unpack (f.chart (pt z)))
        rw [← e, unpack_packed]
      have h1 : f.chart (pt x) = f.chart (pt y) := by rw [hch x hx, hch y hy, h]
      exact pt_injective (hf.1.2.2.2.1.injOn (hmem x hx) (hmem y hy) h1)
    rw [hfd, gapRegion_eq hds] at hmap
    exact (exp_injOn_gap hds).comp hli hmap
  refine ⟨G, g, fun u => m.argument u - f.argument (g u), hGc, hGi, hGh, hG0, hGp, hGg, hgH,
    harg, hlim, hinj, ?_, ?_, hmi, hfg, hgd, hneg⟩
  · intro u hu
    change exp (l.liftMap u) = exp (f.liftMap (g u))
    rw [hfl u hu, hlift u hu]
    unfold deck fullTurn
    rw [Complex.exp_add]
    have : exp ((2 * π : ℝ) * ((1:ℤ):ℂ) * I) = 1 := by
      rw [show ((2 * π : ℝ) : ℂ) * ((1:ℤ):ℂ) * I = 2 * π * I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
    rw [this, mul_one]
  · intro u hu
    have h1 : (m.liftMap u).im = (l.liftMap u).im + fullTurn := by
      rw [hlift u hu]
      simp [deck]
    have h2 : m.argument u = l.argument u := rfl
    change (l.liftMap u).im + l.argument u =
      (f.liftMap (g u)).im + f.argument (g u) + (m.argument u - f.argument (g u)) - fullTurn
    rw [hfl u hu, h1, h2]
    ring

/-- The pocket chart of the disk lens with the two identities it satisfies. -/
theorem disk_pocket (a0 b a1 b0 c0 : Passage) (hs : StripData a0 b a1)
    (hd0 : Disjoint (range b.pos) (range a0.pos)) (hd1 : Disjoint (range b.pos) (range a1.pos))
    (hc0 : IsConnected (a0.gapRegion a1)) (hc : IsConnected (b.gapRegion a1))
    (hb0 : ProperLine b0) (hc0l : ProperLine c0) (hdd : Disjoint (range b0.pos) (range c0.pos))
    (eb : ∀ t, b.pos t = deck 1 (b0.pos t)) (ec : ∀ t, a1.pos t = deck 1 (c0.pos t))
    (hbI : b.I = b0.I) (hba : b.arg = b0.arg) (hcI : a1.I = c0.I) (hca : a1.arg = c0.arg)
    (f : Lens) (hf : f.incident a0 a1) (hfc : f.calibrated a0 a1)
    (l : Lens) (hl : l.incident b0 c0) (hlc : l.calibrated b0 c0) :
    ∃ (G : SphereMap) (g : ℂ → ℂ) (arg : ℂ → ℝ), ContinuousOn G (closure half) ∧
      InjOn G (closure half) ∧ MapsTo G half half ∧ G (pt 0) = pt 0 ∧ G pole = pole ∧
      (∀ z ∈ closure H \ {(0:ℂ)}, G (pt z) = pt (g z)) ∧ MapsTo g H H ∧
      Lift H g arg ∧ (∀ x ∈ Side.left.ray, Tendsto arg (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
      InjOn f.project H ∧ EqOn l.project (f.project ∘ g) H ∧
      EqOn (fun u => (l.liftMap u).im + l.argument u)
        (fun u => (f.liftMap (g u)).im + f.argument (g u) + arg u - fullTurn) H := by
  obtain ⟨G, g, arg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ :=
    disk_pocket_map a0 b a1 b0 c0 hs hd0 hd1 hc0 hc hb0 hc0l hdd eb ec hbI hba hcI hca f hf hfc l hl hlc
  exact ⟨G, g, arg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end IGBlueprint.Lib.N34_3
