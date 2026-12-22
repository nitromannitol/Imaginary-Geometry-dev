import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N27_5ExitIdent
import IGBlueprint.Lib.LiftedFuture

/-! Node 34.3: the pocket between the second and the third wall line, read in the chart of the
whole strip. Only the existence of a lens of the pocket is used. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

private lemma comp_eq {A U : Set ℂ} (h : IsComp A U) (hA : IsConnected A) : U = A := by
  obtain ⟨x, hx, rfl⟩ := h
  exact hA.isPreconnected.connectedComponentIn hx

/-- What a valid lens gives on the open half plane. -/
private lemma lens_half {l : Lens} (hv : l.valid) :
    BijOn l.liftMap H (points l.dom) ∧ DifferentiableOn ℂ l.liftMap H ∧
      (∀ z ∈ H, l.chart (pt z) = packed (l.liftMap z)) ∧ BijOn l.chart half l.room := by
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, hmaps, -, hcl, -⟩ := hv
  have hmem : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have hch : ∀ z ∈ H, l.chart (pt z) = packed (l.liftMap z) := by
    intro z hz
    obtain ⟨w, -, hw⟩ := hmaps (hmem z hz)
    have : l.liftMap z = w := by
      change unpack (l.chart (pt z)) = w
      rw [← hw, unpack_packed]
    rw [this, hw]
  have hmap : MapsTo l.liftMap H (points l.dom) := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hbij.mapsTo (hmem z hz)
    have : w = l.liftMap z := pt_injective e
    exact this ▸ hw
  have hinj : InjOn l.liftMap H := by
    intro a ha b hb h
    have := hbij.injOn (hmem a ha) (hmem b hb)
      (show pt (l.liftMap a) = pt (l.liftMap b) by rw [h])
    exact pt_injective this
  have hsurj : SurjOn l.liftMap H (points l.dom) := by
    intro w hw
    obtain ⟨p, ⟨z, hz, rfl⟩, e⟩ := hbij.surjOn (mem_image_of_mem pt hw)
    exact ⟨z, hz, pt_injective e⟩
  have hsub : half ⊆ closure half := subset_closure
  refine ⟨⟨hmap, hinj, hsurj⟩, ?_, hch, hmaps, hcl.injOn.mono hsub, ?_⟩
  · intro z hz
    have hop : IsOpen H := QuantumZipper.isOpen_H
    have := hdiff z (hmem z hz) (OnePoint.coe_ne_infty _)
    have e : localCoord (pt ∘ unpack ∘ l.chart) = l.liftMap := rfl
    rw [e] at this
    exact this.differentiableWithinAt
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, e⟩ := hsurj hw
    exact ⟨pt z, hmem z hz, by rw [hch z hz, e]⟩

theorem pocket_map_of_pair (a0 b a1 : Passage) (hs : StripData a0 b a1)
    (hd0 : Disjoint (range b.pos) (range a0.pos)) (hd1 : Disjoint (range b.pos) (range a1.pos))
    (hc0 : IsConnected (a0.gapRegion a1)) (hc : IsConnected (b.gapRegion a1))
    (j : Lens) (hj : j.incident a0 a1) (m : Lens) (hm : m.incident b a1) :
    ∃ (G : SphereMap) (g : ℂ → ℂ), ContinuousOn G (closure half) ∧ InjOn G (closure half) ∧
      MapsTo G half half ∧ MapsTo G (closure half) (closure half) ∧ G (pt 0) = pt 0 ∧
      G pole = pole ∧ (∀ z ∈ closure H \ {(0:ℂ)}, G (pt z) = pt (g z)) ∧
      MapsTo g (closure H \ {(0:ℂ)}) (closure H \ {(0:ℂ)}) ∧ DifferentiableOn ℂ g H ∧
      BijOn (j.liftMap ∘ g) H (b.gapRegion a1) ∧
      g '' {z | z.im = 0 ∧ z.re < 0} = {z | z.im = 0 ∧ z.re < 0} ∧
      j.liftMap '' (g '' {z | z.im = 0 ∧ 0 < z.re}) = range b.pos ∧
      ∀ z ∈ closure H \ {(0:ℂ)}, j.chart (pt (g z)) = m.chart (pt z) := by
  have ha0 := properLine_of_line hs.1
  have hb := properLine_of_line hs.2.1
  have ha1 := properLine_of_line hs.2.2.1
  have hup : upSet b.pos ⊆ upSet a0.pos := Above.up_subset ha0 hb (above_ab hs)
  have hinup : ∀ {f g : ℝ → ℂ}, N29_1.ProperLine f → Above f g → Disjoint (range g) (range f) →
      range g ⊆ upSet f := by
    intro f g hf h hd z hz
    have hzf : z ∉ range f := disjoint_left.1 hd hz
    have : z ∈ upSet f ∪ downSet f := by rw [hf.sides'.2.2.2.1]; exact hzf
    refine this.resolve_right fun hdn => ?_
    exact disjoint_left.1 hf.disjoint_closure_up hdn (h hz)
  have hbup : range b.pos ⊆ upSet a0.pos := hinup ha0 (above_ab hs) hd0
  have h1up : range a1.pos ⊆ upSet b.pos := hinup hb (above_bc hs) hd1.symm
  have hbdn : range b.pos ⊆ downSet a1.pos := by
    intro z hz
    have hz1 : z ∉ range a1.pos := disjoint_left.1 hd1 hz
    have : z ∈ upSet a1.pos ∪ downSet a1.pos := by rw [ha1.sides'.2.2.2.1]; exact hz1
    refine this.resolve_left fun hu => ?_
    exact disjoint_left.1 ha1.disjoint_closure_down hu (hs.2.2.2.2.1 hz).2
  have h01 : Disjoint (range a0.pos) (range a1.pos) := by
    refine disjoint_left.2 fun z h0 h1 => ?_
    exact notMem_of_mem_up ha0 (hup (h1up h1)) h0
  have hsub : b.gapRegion a1 ⊆ a0.gapRegion a1 := inter_subset_inter_left _ hup
  have hjd : points j.dom = a0.gapRegion a1 := comp_eq hj.2.1 hc0
  have hmd : points m.dom = b.gapRegion a1 := comp_eq hm.2.1 hc
  have hroom : m.room ⊆ j.room := by
    unfold Lens.room
    rw [hjd, hmd]
    exact image_mono hsub
  have ha0P : ProperLine a0 := ⟨ha0.cont, ha0.inj, ha0.lo, ha0.hi⟩
  have hbP : ProperLine b := ⟨hb.cont, hb.inj, hb.lo, hb.hi⟩
  have ha1P : ProperLine a1 := ⟨ha1.cont, ha1.inj, ha1.lo, ha1.hi⟩
  have hje := entry_exit ha0P ha1P h01 hj.1 hj.2.2
  have hme := entry_exit hbP ha1P hd1 hm.1 hm.2.2
  have hjb := (walls_iff_banks ha0P ha1P hje.1 hje.2).1 hj.2.2
  have hmb := (walls_iff_banks hbP ha1P hme.1 hme.2).1 hm.2.2
  obtain ⟨hjlift, hjdiff, hjch, hjhalf⟩ := lens_half hj.1
  obtain ⟨hmlift, hmdiff, hmch, hmhalf⟩ := lens_half hm.1
  have hjbij : BijOn j.chart (closure half) (closure j.room) := hj.1.2.2.2.1
  have hmbij : BijOn m.chart (closure half) (closure m.room) := hm.1.2.2.2.1
  have hmsub : MapsTo m.chart (closure half) (closure j.room) := fun x hx =>
    closure_mono hroom (hmbij.mapsTo hx)
  set I : Sph → Sph := Function.invFunOn j.chart (closure half) with hI
  set G : SphereMap := fun x => I (m.chart x) with hG
  have hIj : ∀ y ∈ closure half, I (j.chart y) = y := fun y hy =>
    hjbij.injOn.leftInvOn_invFunOn hy
  have hGmem : ∀ x ∈ closure half, G x ∈ closure half ∧ j.chart (G x) = m.chart x := by
    intro x hx
    have h := hjbij.surjOn (hmsub hx)
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hGval : ∀ x ∈ closure half, ∀ y ∈ closure half, j.chart y = m.chart x → G x = y := by
    intro x _ y hy h
    change I (m.chart x) = y
    rw [← h, hIj y hy]
  have hGinj : InjOn G (closure half) := by
    intro x hx y hy h
    apply hmbij.injOn hx hy
    rw [← (hGmem x hx).2, ← (hGmem y hy).2, h]
  have hG0 : G (pt 0) = pt 0 :=
    hGval _ zero_mem_closure_half _ zero_mem_closure_half (hje.1.trans hme.1.symm)
  have hGp : G pole = pole :=
    hGval _ pole_mem_closure_half _ pole_mem_closure_half (hje.2.trans hme.2.symm)
  have hGhalf : MapsTo G half half := by
    intro x hx
    obtain ⟨y, hy, e⟩ := hjhalf.surjOn (hroom (hmhalf.mapsTo hx))
    rw [hGval x (subset_closure hx) y (subset_closure hy) e]
    exact hy
  set g : ℂ → ℂ := fun z => value (G (pt z)) with hg
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz =>
    image_closure_subset_closure_image (s := H) OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hGg : ∀ z ∈ closure H \ {(0:ℂ)},
      G (pt z) = pt (g z) ∧ g z ∈ closure H \ {(0:ℂ)} := by
    intro z hz
    have hx := hcl z hz.1
    have hne : G (pt z) ≠ pole := by
      intro h
      have := hGinj hx pole_mem_closure_half (h.trans hGp.symm)
      exact OnePoint.coe_ne_infty z this
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hgz : g z = w := by
      change value (G (pt z)) = w
      rw [← hw]
      rfl
    have e : G (pt z) = pt (g z) := by rw [hgz]; exact hw.symm
    refine ⟨e, ?_, ?_⟩
    · have h1 : pt (g z) ∈ closure half := e ▸ (hGmem _ hx).1
      have h2 := N1_1.mem_closure_half h1
      have h3 : closure H = QuantumZipper.Hbar := Complex.closure_setOf_lt_im 0
      rw [h3]
      exact h2
    · intro h0
      have h0' : g z = 0 := h0
      rw [h0'] at e
      have := hGinj hx zero_mem_closure_half (e.trans hG0.symm)
      exact hz.2 (pt_injective this)
  have hHcl : ∀ z ∈ H, z ∈ closure H \ {(0:ℂ)} := by
    intro z hz
    refine ⟨subset_closure hz, fun h => ?_⟩
    have h0 : z = 0 := h
    have : (0:ℝ) < z.im := hz
    rw [h0] at this
    simp at this
  have hgH : ∀ z ∈ H, g z ∈ H ∧ j.liftMap (g z) = m.liftMap z := by
    intro z hz
    have h1 := hGhalf (mem_image_of_mem pt hz)
    rw [(hGg z (hHcl z hz)).1] at h1
    obtain ⟨w, hw, e⟩ := h1
    have hw' : w = g z := pt_injective e
    have hgz : g z ∈ H := hw' ▸ hw
    refine ⟨hgz, ?_⟩
    have h2 := (hGmem _ (hcl z (subset_closure hz))).2
    rw [(hGg z (hHcl z hz)).1, hjch _ hgz, hmch z hz] at h2
    exact packed_injective h2
  have hgd : DifferentiableOn ℂ g H := by
    have hop : IsOpen H := QuantumZipper.isOpen_H
    have hinv := IGBlueprint.Lib.N27_5.exit_differentiableOn_inv hop hjdiff hjlift.injOn
    rw [hjlift.image_eq] at hinv
    have hmm : MapsTo m.liftMap H (points j.dom) := by
      intro z hz
      rw [hjd]
      exact hsub (hmd ▸ hmlift.mapsTo hz)
    refine (hinv.comp hmdiff hmm).congr fun z hz => ?_
    obtain ⟨h1, h2⟩ := hgH z hz
    change g z = Function.invFunOn j.liftMap H (m.liftMap z)
    rw [← h2]
    exact (hjlift.injOn.leftInvOn_invFunOn h1).symm
  have hneg : ∀ y : ℝ, y < 0 → pt (y:ℂ) ∈ closure half ∧ (y:ℂ) ∈ closure H \ {(0:ℂ)} := by
    intro y hy
    have h3 : closure H = QuantumZipper.Hbar := Complex.closure_setOf_lt_im 0
    have h : (y:ℂ) ∈ closure H := by
      rw [h3]
      show (0:ℝ) ≤ (y:ℂ).im
      simp
    exact ⟨hcl _ h, h, fun e => hy.ne (Complex.ofReal_eq_zero.1 e)⟩
  have hpos : ∀ y : ℝ, 0 < y → pt (y:ℂ) ∈ closure half ∧ (y:ℂ) ∈ closure H \ {(0:ℂ)} := by
    intro y hy
    have h3 : closure H = QuantumZipper.Hbar := Complex.closure_setOf_lt_im 0
    have h : (y:ℂ) ∈ closure H := by
      rw [h3]
      show (0:ℝ) ≤ (y:ℂ).im
      simp
    exact ⟨hcl _ h, h, fun e => hy.ne' (Complex.ofReal_eq_zero.1 e)⟩
  have hreal : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz =>
    Complex.ext (by simp) (by simp [hz])
  have hbank : ∀ (l : Lens) (s : Side) (x : ℝ), x ∈ s.ray → l.chart (pt (x:ℂ)) ∈ bank l.chart s :=
    fun l s x hx => ⟨pt (x:ℂ), ⟨x, hx, rfl⟩, rfl⟩
  have hrayL : ∀ x : ℝ, x ∈ Side.left.ray ↔ x < 0 := fun x => by
    change 0 < (-1:ℝ) * x ↔ x < 0
    constructor <;> intro h <;> linarith
  have hrayR : ∀ x : ℝ, x ∈ Side.right.ray ↔ 0 < x := fun x => by
    change 0 < (1:ℝ) * x ↔ 0 < x
    rw [one_mul]
  refine ⟨G, g, ?_, hGinj, hGhalf, fun x hx => (hGmem x hx).1, hG0, hGp,
    fun z hz => (hGg z hz).1, fun z hz => (hGg z hz).2, hgd, ?_, ?_, ?_, fun z hz => by
      rw [← (hGg z hz).1]
      exact (hGmem _ (hcl z hz.1)).2⟩
  · have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
    have hinv := IGBlueprint.Lib.LiftedFuture.continuousOn_invFunOn hK hj.1.2.2.1 hjbij.injOn
    rw [hjbij.image_eq] at hinv
    exact hinv.comp hm.1.2.2.1 hmsub
  · rw [← hmd]
    exact hmlift.congr fun z hz => (hgH z hz).2.symm
  · ext w
    constructor
    · rintro ⟨z, ⟨hzi, hzr⟩, rfl⟩
      have hx := hneg z.re hzr
      rw [hreal z hzi] at hx
      have h1 : m.chart (pt z) ∈ bank m.chart .left := by
        have := hbank m .left z.re ((hrayL _).2 hzr)
        rwa [hreal z hzi] at this
      rw [← hmb.2, hjb.2] at h1
      obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h1
      have hy0 := (hrayL y).1 hy
      have hGz : G (pt z) = pt (y:ℂ) := hGval _ hx.1 _ (hneg y hy0).1 e
      have hgz : g z = y := by
        apply pt_injective
        rw [← (hGg z hx.2).1, hGz]
      rw [hgz]
      exact ⟨by simp, by simpa using hy0⟩
    · rintro ⟨hwi, hwr⟩
      have hy := hneg w.re hwr
      have h1 : j.chart (pt (w.re:ℂ)) ∈ bank j.chart .left :=
        hbank j .left w.re ((hrayL _).2 hwr)
      rw [← hjb.2, hmb.2] at h1
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h1
      have hx0 := (hrayL x).1 hx
      have hGx : G (pt (x:ℂ)) = pt (w.re:ℂ) := hGval _ (hneg x hx0).1 _ hy.1 e.symm
      refine ⟨(x:ℂ), ⟨by simp, by simpa using hx0⟩, ?_⟩
      rw [← hreal w hwi]
      apply pt_injective
      rw [← (hGg _ (hneg x hx0).2).1, hGx]
  · have hval : ∀ x : ℝ, 0 < x → j.liftMap (g x) = m.liftMap x := by
      intro x hx
      have h := hpos x hx
      have h2 := (hGmem _ h.1).2
      rw [(hGg _ h.2).1] at h2
      change unpack (j.chart (pt (g x))) = unpack (m.chart (pt (x:ℂ)))
      rw [h2]
    rw [image_image]
    ext w
    constructor
    · rintro ⟨z, ⟨hzi, hzr⟩, rfl⟩
      have h1 : m.chart (pt z) ∈ bank m.chart .right := by
        have := hbank m .right z.re ((hrayR _).2 hzr)
        rwa [hreal z hzi] at this
      rw [← hmb.1] at h1
      obtain ⟨u, hu, e⟩ := h1
      have := hval z.re hzr
      rw [hreal z hzi] at this
      show j.liftMap (g z) ∈ range b.pos
      rw [this]
      change unpack (m.chart (pt z)) ∈ range b.pos
      rw [← e, unpack_packed]
      exact hu
    · rintro ⟨t, rfl⟩
      have h1 : packed (b.pos t) ∈ bank m.chart .right := by
        rw [← hmb.1]
        exact ⟨_, mem_range_self t, rfl⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h1
      have hx0 := (hrayR x).1 hx
      refine ⟨(x:ℂ), ⟨by simp, by simpa using hx0⟩, ?_⟩
      show j.liftMap (g x) = b.pos t
      rw [hval x hx0]
      change unpack (m.chart (realPt x)) = b.pos t
      rw [e, unpack_packed]

theorem pocket_map_of_lens (a0 b a1 : Passage) (hs : StripData a0 b a1)
    (hd0 : Disjoint (range b.pos) (range a0.pos)) (hd1 : Disjoint (range b.pos) (range a1.pos))
    (hc0 : IsConnected (a0.gapRegion a1)) (hc : IsConnected (b.gapRegion a1))
    (j : Lens) (hj : j.incident a0 a1) (hm : ∃ m : Lens, m.incident b a1) :
    ∃ (G : SphereMap) (g : ℂ → ℂ), ContinuousOn G (closure half) ∧ InjOn G (closure half) ∧
      MapsTo G half half ∧ MapsTo G (closure half) (closure half) ∧ G (pt 0) = pt 0 ∧
      G pole = pole ∧ (∀ z ∈ closure H \ {(0:ℂ)}, G (pt z) = pt (g z)) ∧
      MapsTo g (closure H \ {(0:ℂ)}) (closure H \ {(0:ℂ)}) ∧ DifferentiableOn ℂ g H ∧
      BijOn (j.liftMap ∘ g) H (b.gapRegion a1) ∧
      g '' {z | z.im = 0 ∧ z.re < 0} = {z | z.im = 0 ∧ z.re < 0} ∧
      j.liftMap '' (g '' {z | z.im = 0 ∧ 0 < z.re}) = range b.pos := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨G, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ :=
    pocket_map_of_pair a0 b a1 hs hd0 hd1 hc0 hc j hj m hm
  exact ⟨G, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end IGBlueprint.Lib.N34_3
