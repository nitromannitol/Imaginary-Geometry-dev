import IGBlueprint.Lib.N78_TrlFinSed

/-!
# Node 78.1: the lens data of `N78_TrlFinSed` for two lines in weak order

`walls_of_data`, `lens_of_data`, `data_of_lens`, `lens_eq` are taken over from `N78_TrlFinSed` (written by the other group) with their proofs unchanged. There
the two lines have to share no arc (`Core`); the proofs use only the order (`Cor`). So they hold for a line and its own translate by one turn, whose lenses are
those of `stubLensAt`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Function Bornology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Mwe
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.SeedM hiding walls_of_data lens_of_data data_of_lens lens_eq

/-- Two proper lines, the first one below the second one. -/
structure Cor (f g : ℝ → ℂ) : Prop where
  lf : ProperLine f
  lg : ProperLine g
  lo : Below f g

/-- Both walls of the data. -/
theorem walls_of_data {f g : ℝ → ℂ} (h : Cor f g) {z : ℂ} {d : Dt} (hd : Data f g z d) :
    ((∀ x : ℝ, 0 < x → ∃ s ∈ Ioo d.s0 d.s1, d.c (kr x) = pt (lineArc f s)) ∧
      (∀ s ∈ Ioo d.s0 d.s1, ∃ x : ℝ, 0 < x ∧ d.c (kr x) = pt (lineArc f s))) ∧
    ((∀ x : ℝ, x < 0 → ∃ s ∈ Ioo d.t0 d.t1, d.c (kr x) = pt (lineArc g s)) ∧
      (∀ s ∈ Ioo d.t0 d.t1, ∃ x : ℝ, x < 0 ∧ d.c (kr x) = pt (lineArc g s))) := by
  constructor
  · refine wall h.lf hd.s.1 hd.s.2.1 hd.s.2.2 d.c hd.inj hd.e0.1 hd.e1.1 (Ioi 0) isOpen_Ioi isPreconnected_Ioi
      (lt_irrefl (0 : ℝ)) (by rw [closure_Ioi]; exact self_mem_Ici) atTop (Ioi_mem_atTop 0)
      (tendsto_pt_cobounded ?_) (fun x hx => ?_) (isClosed_insert_pole isClosed_closure) fun q hq => ?_
    · exact tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atTop_atTop (G := ℝ))
    · rw [closure_Ioi] at hx
      exact (eq_or_lt_of_le (mem_Ici.1 hx)).imp Eq.symm id
    · have hq' : 0 < q := by exact_mod_cast (show (0 : ℝ) < q from hq)
      exact ⟨_, (hd.right q hq').1, (hd.right q hq').2.symm⟩
  · refine wall h.lg hd.t.1 hd.t.2.1 hd.t.2.2 d.c hd.inj hd.e0.2 hd.e1.2 (Iio 0) isOpen_Iio isPreconnected_Iio
      (lt_irrefl (0 : ℝ)) (by rw [closure_Iio]; exact self_mem_Iic) atBot (Iio_mem_atBot 0)
      (tendsto_pt_cobounded ?_) (fun x hx => ?_) (isClosed_insert_pole isClosed_closure) fun q hq => ?_
    · exact tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atBot_atTop (G := ℝ))
    · rw [closure_Iio] at hx
      exact (eq_or_lt_of_le (mem_Iic.1 hx)).imp id id
    · have hq' : q < 0 := by exact_mod_cast (show (q : ℝ) < 0 from hq)
      exact ⟨_, (hd.left q hq').1, (hd.left q hq').2.symm⟩

theorem lens_of_data {f g : ℝ → ℂ} (h : Cor f g) {z : ℂ} {d : Dt} (hd : Data f g z d) :
    ∃ l : Lens, l.incident (pas f) (pas g) ∧ (∀ w : Hs, l.liftMap w = d.F w) ∧ z ∈ points l.dom := by
  obtain ⟨⟨hR1, hR2⟩, ⟨hL1, hL2⟩⟩ := walls_of_data h hd
  have hs0 : d.s0 ∈ Icc (0 : ℝ) 1 := ⟨hd.s.1, hd.s.2.1.le.trans hd.s.2.2⟩
  have hs1 : d.s1 ∈ Icc (0 : ℝ) 1 := ⟨hd.s.1.trans hd.s.2.1.le, hd.s.2.2⟩
  have ht0 : d.t0 ∈ Icc (0 : ℝ) 1 := ⟨hd.t.1, hd.t.2.1.le.trans hd.t.2.2⟩
  have ht1 : d.t1 ∈ Icc (0 : ℝ) 1 := ⟨hd.t.1.trans hd.t.2.1.le, hd.t.2.2⟩
  set c : SphereMap := fun q => if hq : q ∈ closure half then d.c ⟨q, hq⟩ else q with hcdef
  have hck : ∀ p : Kh, c p.1 = d.c p := fun p => by rw [hcdef]; exact dite_eq_left p.2
  have hcw : ∀ w : Hs, c (pt w.1) = packed (d.F w) := fun w => (hck (kh w)).trans (hd.chart w)
  have hcc : ContinuousOn c (closure half) := by
    rw [continuousOn_iff_continuous_restrict]
    have e : (closure half).domRestrict c = d.c := funext hck
    rw [e]; exact d.c.continuous
  have hci : InjOn c (closure half) := fun p hp q hq he =>
    congrArg Subtype.val (hd.inj (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩)
      ((hck ⟨p, hp⟩).symm.trans (he.trans (hck ⟨q, hq⟩))))
  have hFi : Injective d.F := fun a b hab => by
    have h1 : d.c (kh a) = d.c (kh b) := by rw [hd.chart, hd.chart, hab]
    have h2 := congrArg Subtype.val (hd.inj h1)
    exact Subtype.ext (pt_inj h2)
  set V : Set ℂ := range d.F with hVd
  have hVimg : V = ext0 d.F '' H := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, w.2, ext0_eq _ w.2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (ext0_eq _ hx).symm⟩
  have hextinj : InjOn (ext0 d.F) H := fun a ha b hb he => by
    rw [ext0_eq _ ha, ext0_eq _ hb] at he
    exact congrArg Subtype.val (hFi he)
  have hVo : IsOpen V := by
    rw [hVimg]
    exact QuantumZipper.CA.isOpen_image_of_injOn' isOpen_Hs hd.diff hextinj
  have : ConnectedSpace Hs := by
    have hH : IsConnected H :=
      ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩)
    exact isConnected_iff_connectedSpace.1 hH
  have hVc : IsConnected V := isConnected_range d.F.continuous
  set G : ℂ → ℂ := unpack ∘ c ∘ pt with hG
  have hGF : ∀ w : Hs, G w.1 = d.F w := fun w => by
    show unpack (c (pt w.1)) = _
    rw [hcw, IGBlueprint.Lib.N29_5.unpack_packed]
  have hGext : EqOn G (ext0 d.F) H := fun x hx => by
    rw [ext0_eq _ hx]; exact hGF ⟨x, hx⟩
  have hGd : DifferentiableOn ℂ G H := hd.diff.congr hGext
  -- values on the boundary
  have hbdry : ∀ x : ℝ, x ≠ 0 → ∃ w ∈ Diam, c (pt (x : ℂ)) = pt w := by
    intro x hx
    have hcx : c (pt (x : ℂ)) = d.c (kr x) := hck (kr x)
    rcases lt_or_gt_of_ne hx with hx | hx
    · obtain ⟨s, hs, he⟩ := hL1 x hx
      exact ⟨_, lineArc_mem ⟨ht0.1.trans_lt hs.1, hs.2.trans_le ht1.2⟩, hcx.trans he⟩
    · obtain ⟨s, hs, he⟩ := hR1 x hx
      exact ⟨_, lineArc_mem ⟨hs0.1.trans_lt hs.1, hs.2.trans_le hs1.2⟩, hcx.trans he⟩
  have hHbar : ∀ x ∈ closure H, 0 ≤ x.im := fun x hx =>
    closure_minimal (s := H) (t := {y : ℂ | 0 ≤ y.im}) (fun y (hy : 0 < y.im) => hy.le)
      (isClosed_le continuous_const Complex.continuous_im) hx
  set T : Set ℂ := closure H \ {0} with hTd
  have hmemT : ∀ x ∈ T, pt x ∈ closure half := fun x hx => N4_5.pt_mem_closure_half (hHbar x hx.1)
  have hval : ∀ x ∈ T, ∃ w ∈ Diam, c (pt x) = pt w := by
    intro x hx
    rcases (hHbar x hx.1).lt_or_eq with him | him
    · exact ⟨_, pk_mem _, hcw ⟨x, him⟩⟩
    · have hxr : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [← him])
      have hx0 : x.re ≠ 0 := fun h0 => hx.2 (show x = 0 by rw [hxr, h0]; simp)
      obtain ⟨w, hw, he⟩ := hbdry x.re hx0
      exact ⟨w, hw, hxr ▸ he⟩
  set v : ℂ → ℂ := fun x => value (c (pt x)) with hv
  have hvc : ∀ x ∈ T, c (pt x) = pt (v x) := fun x hx => by
    obtain ⟨w, -, he⟩ := hval x hx
    have : v x = w := by rw [hv]; show value (c (pt x)) = w; rw [he]; rfl
    rw [this, he]
  have hvD : ∀ x ∈ T, v x ∈ Diam := fun x hx => by
    obtain ⟨w, hw, he⟩ := hval x hx
    have : w = v x := pt_inj (he.symm.trans (hvc x hx))
    exact this ▸ hw
  have hGv : ∀ x ∈ T, G x = unpk (v x) := fun x hx => by
    show unpack (c (pt x)) = _
    rw [hvc x hx, unpack_eq (hvD x hx)]
  have hGc : ContinuousOn G T := by
    have h1 : ContinuousOn (fun x : ℂ => c (pt x)) T :=
      hcc.comp OnePoint.continuous_coe.continuousOn hmemT
    have h2 : ContinuousOn v T := by
      have : ContinuousOn (((↑) : ℂ → OnePoint ℂ) ∘ v) T := h1.congr fun x hx => (hvc x hx).symm
      exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 this
    exact (continuousOn_unpk.comp (t := Diam) h2 hvD).congr hGv
  have hGi : InjOn G T := by
    intro a ha b hb he
    rw [hGv a ha, hGv b hb] at he
    have h1 := congrArg pk he
    rw [pk_unpk (hvD a ha), pk_unpk (hvD b hb)] at h1
    exact pt_inj (hci (hmemT a ha) (hmemT b hb) ((hvc a ha).trans ((congrArg pt h1).trans (hvc b hb).symm)))
  have hHT : H ⊆ T := fun x hx => ⟨subset_closure hx, fun h0 => by
    have h1 : 0 < x.im := hx
    rw [show x = 0 from h0] at h1; simp at h1⟩
  obtain ⟨L, hL⟩ := exists_pairLift (g := G) (convex_halfSpace_im_gt 0) isOpen_Hs
    ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩ hHT sdiff_subset hGd hGc hGi
  set l : Lens := ⟨⟨V, hVo⟩, c, L⟩ with hld
  have hdom : points l.dom = V := rfl
  have hroom : l.room = packed '' V := rfl
  have hchalf : c '' half = packed '' V := by
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, (hcw ⟨x, hx⟩).symm⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨pt w.1, ⟨w.1, w.2, rfl⟩, hcw w⟩
  have hcclos : c '' closure half = closure (packed '' V) := by
    rw [← hchalf]
    refine Subset.antisymm hcc.image_closure ?_
    exact closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn hcc).isClosed
  have hvalid : l.valid := by
    refine ⟨⟨N1_2.isRegion_half, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, hcc, ?_, ?_⟩
    · exact ⟨OnePoint.isOpenMap_coe _ hVo, hVc.image _ OnePoint.continuous_coe.continuousOn⟩
    · rintro _ ⟨x, hx, rfl⟩
      show pt (G x) ∈ pt '' V
      rw [hGF ⟨x, hx⟩]
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
      have he : G x = G y := pt_inj he
      rw [hGF ⟨x, hx⟩, hGF ⟨y, hy⟩] at he
      exact congrArg pt (congrArg Subtype.val (hFi he))
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨pt w.1, ⟨w.1, w.2, rfl⟩, ?_⟩
      show pt (G w.1) = _
      rw [hGF]
    · rintro _ ⟨x, hx, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt G x := (hGd.differentiableAt (isOpen_Hs.mem_nhds hx)).continuousAt
      show ContinuousAt ((pt ∘ unpack ∘ c) : Sph → Sph) ((x : ℂ) : OnePoint ℂ)
      rw [OnePoint.continuousAt_coe]
      exact OnePoint.continuous_coe.continuousAt.comp h1
    · intro x hx _
      have hx : x ∈ H := by
        obtain ⟨y, hy, he⟩ := hx
        exact OnePoint.coe_injective he ▸ hy
      exact hGd.differentiableAt (isOpen_Hs.mem_nhds hx)
    · rintro _ ⟨x, hx, rfl⟩
      show c (pt x) ∈ packed '' V
      rw [hcw ⟨x, hx⟩]
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    · rw [hroom, ← hcclos]
      exact hci.bijOn_image
    · exact hL
  -- the component
  have hzV : z ∈ V := ⟨d.u, hd.seed.2⟩
  have hzG : z ∈ Gap f g := ⟨hd.up, hd.down⟩
  have hoff : ∀ y ∈ V, y ∈ (range f)ᶜ ∧ y ∈ (range g)ᶜ := by
    rintro _ ⟨w, rfl⟩
    exact ⟨fun ⟨t, ht⟩ => (hd.off w t).1 ht.symm, fun ⟨t, ht⟩ => (hd.off w t).2 ht.symm⟩
  have hVG : V ⊆ Gap f g := by
    intro y hy
    have c1 : y ∈ connectedComponentIn (range f)ᶜ z :=
      hVc.isPreconnected.subset_connectedComponentIn hzV (fun a ha => (hoff a ha).1) hy
    have c2 : y ∈ connectedComponentIn (range g)ᶜ z :=
      hVc.isPreconnected.subset_connectedComponentIn hzV (fun a ha => (hoff a ha).2) hy
    refine ⟨?_, ?_⟩
    · filter_upwards [hd.up] with t ht
      rw [connectedComponentIn_eq ht]; exact c1
    · filter_upwards [hd.down] with t ht
      rw [connectedComponentIn_eq ht]; exact c2
  have hclV : closure V ∩ Gap f g ⊆ V := by
    rintro y ⟨hy, hyG⟩
    have h1 : packed y ∈ closure (packed '' V) := by
      have hpc : Continuous packed := by
        have : (packed : ℂ → Sph) = pt ∘ pk := rfl
        rw [this]; exact OnePoint.continuous_coe.comp continuous_pk
      exact image_closure_subset_closure_image hpc ⟨y, hy, rfl⟩
    rw [← hcclos] at h1
    obtain ⟨q, hq, he⟩ := h1
    have hyf : y ∉ range f := notMem_of_up hyG.1
    have hyg : y ∉ range g := notMem_of_down hyG.2
    have harc : ∀ (k : ℝ → ℂ), y ∉ range k → ∀ s ∈ Icc (0 : ℝ) 1, pt (lineArc k s) ≠ packed y := by
      intro k hk s hs he'
      have e1 : lineArc k s = pk y := pt_inj he'
      have h2 := mem_Ioo_of_Diam (f := k) hs (e1 ▸ pk_mem y)
      rw [lineArc_mid h2] at e1
      exact hk ⟨_, pk_injective e1⟩
    have hsI : Icc d.s0 d.s1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0.1 hs1.2
    have htI : Icc d.t0 d.t1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht0.1 ht1.2
    obtain ⟨x, hx, rfl⟩ | hqb : q ∈ half ∨ q ∉ half := by
      by_cases hh : q ∈ half
      · exact Or.inl hh
      · exact Or.inr hh
    · rw [hcw ⟨x, hx⟩] at he
      exact ⟨_, packed_inj he⟩
    · exfalso
      have hqv : q ∈ insert pole ((fun x : ℝ => pt (x : ℂ)) '' univ) := by
        induction q using OnePoint.rec with
        | infty => exact Or.inl rfl
        | coe w =>
          have hw : w ∈ closure H := by
            have := (OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image H).symm
            exact this ▸ hq
          rcases (hHbar w hw).lt_or_eq with him | him
          · exact absurd ⟨w, him, rfl⟩ hqb
          · exact Or.inr ⟨w.re, mem_univ _, congrArg pt (Complex.ext (by simp) (by simp [← him]))⟩
      rcases hqv with rfl | ⟨x, -, rfl⟩
      · have h2 : c pole = d.c kp := hck kp
        rw [h2, hd.e1.1] at he
        exact harc f hyf _ hs1 he
      · have h2 : c (pt (x : ℂ)) = d.c (kr x) := hck (kr x)
        change c (pt (x : ℂ)) = packed y at he
        rw [h2] at he
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · obtain ⟨s, hs, e⟩ := hL1 x hx
          exact harc g hyg s (htI (Ioo_subset_Icc_self hs)) (e.symm.trans he)
        · rw [hd.e0.1] at he
          exact harc f hyf _ hs0 he
        · obtain ⟨s, hs, e⟩ := hR1 x hx
          exact harc f hyf s (hsI (Ioo_subset_Icc_self hs)) (e.symm.trans he)
  have hcomp : V = connectedComponentIn (Gap f g) z := by
    refine Subset.antisymm (hVc.isPreconnected.subset_connectedComponentIn hzV hVG) ?_
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo
      ⟨z, mem_connectedComponentIn hzG, hzV⟩ fun y hy => ?_
    exact hclV ⟨hy.1, connectedComponentIn_subset _ _ hy.2⟩
  refine ⟨l, ⟨hvalid, ⟨z, hzG, hcomp⟩, ?_⟩, hGF, hzV⟩
  -- the walls
  have hen : l.entry = pt (lineArc f d.s0) := (hck (kr 0)).trans hd.e0.1
  have hen' : l.entry = pt (lineArc g d.t0) := (hck (kr 0)).trans hd.e0.2
  have hex : l.exit = pt (lineArc f d.s1) := (hck kp).trans hd.e1.1
  have hex' : l.exit = pt (lineArc g d.t1) := (hck kp).trans hd.e1.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hen, hex]; exact (precedes_iff (a := pas f) h.lf hs0 hs1).2 hd.s.2.1.le
  · rw [hen', hex']; exact (precedes_iff (a := pas g) h.lg ht0 ht1).2 hd.t.2.1.le
  · rw [hen, hex]
    refine ((between_eq (a := pas f) h.lf hs0 hs1 hd.s.2.1).2).trans ?_
    show pt '' (lineArc f '' Ioo d.s0 d.s1) = c '' Side.right.physicalRay
    rw [right_ray]
    ext p
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨x, hx, e⟩ := hR2 s hs
      exact ⟨_, ⟨x, hx, rfl⟩, (hck (kr x)).trans e⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨s, hs, e⟩ := hR1 x hx
      exact ⟨_, ⟨s, hs, rfl⟩, ((hck (kr x)).trans e).symm⟩
  · rw [hen', hex']
    refine ((between_eq (a := pas g) h.lg ht0 ht1 hd.t.2.1).2).trans ?_
    show pt '' (lineArc g '' Ioo d.t0 d.t1) = c '' Side.left.physicalRay
    rw [left_ray]
    ext p
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨x, hx, e⟩ := hL2 s hs
      exact ⟨_, ⟨x, hx, rfl⟩, (hck (kr x)).trans e⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨s, hs, e⟩ := hL1 x hx
      exact ⟨_, ⟨s, hs, rfl⟩, ((hck (kr x)).trans e).symm⟩

theorem data_of_lens {f g : ℝ → ℂ} (h : Cor f g) {z : ℂ} {l : Lens} (hl : l.incident (pas f) (pas g))
    {u : ℂ} (hu : u ∈ H) (h1 : u.im = 1) (hz : l.liftMap u = z) (hzd : z ∈ points l.dom) :
    ∃ d : Dt, Data f g z d := by
  have hv := hl.1
  obtain ⟨z0, -, hU⟩ := hl.2.1
  have hsub : points l.dom ⊆ Gap f g := by
    rw [hU]; exact connectedComponentIn_subset _ _
  obtain ⟨s0, s1, t0, t1, hc, hen, hex, -⟩ :=
    IGBlueprint.Lib.N40_4Fin.cell_of_incident (a := pas f) (c := pas g) h.lf h.lg h.lo hl
  have hen1 : l.entry = pt (lineArc f s0) := hen
  have hex1 : l.exit = pt (lineArc f s1) := hex
  have hop : lineArc f s0 = lineArc g t0 := hc.opening
  have hcl : lineArc f s1 = lineArc g t1 := hc.closing
  have hen2 : l.entry = pt (lineArc g t0) := hen1.trans (congrArg pt hop)
  have hex2 : l.exit = pt (lineArc g t1) := hex1.trans (congrArg pt hcl)
  have hR := hl.2.2.2.2.1
  have hL := hl.2.2.2.2.2
  rw [hen1, hex1] at hR
  rw [hen2, hex2] at hL
  have hR' : pt '' (lineArc f '' Ioo s0 s1) = bank l.chart .right :=
    ((between_eq (a := pas f) h.lf hc.s0I hc.s1I hc.slt).2).symm.trans hR
  have hL' : pt '' (lineArc g '' Ioo t0 t1) = bank l.chart .left :=
    ((between_eq (a := pas g) h.lg hc.t0I hc.t1I hc.tlt).2).symm.trans hL
  have hright : ∀ x : ℝ, 0 < x → ∃ s ∈ Ioo s0 s1, l.chart (pt (x : ℂ)) = pt (lineArc f s) := by
    intro x hx
    have : l.chart (pt (x : ℂ)) ∈ bank l.chart .right :=
      ⟨pt (x : ℂ), by rw [right_ray]; exact ⟨x, hx, rfl⟩, rfl⟩
    rw [← hR'] at this
    obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := this
    exact ⟨s, hs, he.symm⟩
  have hleft : ∀ x : ℝ, x < 0 → ∃ s ∈ Ioo t0 t1, l.chart (pt (x : ℂ)) = pt (lineArc g s) := by
    intro x hx
    have : l.chart (pt (x : ℂ)) ∈ bank l.chart .left :=
      ⟨pt (x : ℂ), by rw [left_ray]; exact ⟨x, hx, rfl⟩, rfl⟩
    rw [← hL'] at this
    obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := this
    exact ⟨s, hs, he.symm⟩
  have hdiff := (liftMap_diff hv).1
  let F : C(Hs, ℂ) := ⟨fun w => l.liftMap w.1, hdiff.continuousOn.domRestrict⟩
  let c : C(Kh, Sph) := ⟨fun q => l.chart q.1, hv.2.2.1.domRestrict⟩
  let τ : ℚ → ℝ := fun q => if hq : (0 : ℝ) < q then Classical.choose (hright q hq) else 0
  let σ : ℚ → ℝ := fun q => if hq : (q : ℝ) < 0 then Classical.choose (hleft q hq) else 0
  have hchart : ∀ w : Hs, l.chart (pt w.1) = packed (l.liftMap w.1) := by
    intro w
    obtain ⟨y, -, he⟩ := hv.2.1 (show pt w.1 ∈ half from ⟨w.1, w.2, rfl⟩)
    show l.chart (pt w.1) = packed (unpack (l.chart (pt w.1)))
    rw [← he, IGBlueprint.Lib.N29_5.unpack_packed]
  have hF : ∀ w : Hs, F w ∈ Gap f g := fun w => hsub ((liftMap_diff hv).2.2.1 w.2)
  refine ⟨((F, c), (s0, s1, t0, t1), (τ, σ), ⟨u, hu⟩), ?_⟩
  refine ⟨?_, hchart, ?_, ?_, ⟨hc.s0I.1, hc.slt, hc.s1I.2⟩, ⟨hc.t0I.1, hc.tlt, hc.t1I.2⟩, ⟨hen1, hen2⟩,
    ⟨hex1, hex2⟩, ?_, ?_, ⟨h1, hz⟩, (hsub hzd).1, (hsub hzd).2⟩
  · refine hdiff.congr fun x hx => ?_
    exact ext0_eq _ hx
  · intro a b hab
    exact Subtype.ext (hv.2.2.2.1.injOn a.2 b.2 hab)
  · intro w t
    constructor
    · intro he
      exact notMem_of_up (hF w).1 ⟨t, he.symm⟩
    · intro he
      exact notMem_of_down (hF w).2 ⟨t, he.symm⟩
  · intro q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have e : τ q = Classical.choose (hright q hq') := dite_eq_left hq'
    have hs := Classical.choose_spec (hright q hq')
    show τ q ∈ Icc s0 s1 ∧ l.chart (pt (((q : ℝ)) : ℂ)) = pt (lineArc f (τ q))
    rw [e]
    exact ⟨Ioo_subset_Icc_self hs.1, hs.2⟩
  · intro q hq
    have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
    have e : σ q = Classical.choose (hleft q hq') := dite_eq_left hq'
    have hs := Classical.choose_spec (hleft q hq')
    show σ q ∈ Icc t0 t1 ∧ l.chart (pt (((q : ℝ)) : ℂ)) = pt (lineArc g (σ q))
    rw [e]
    exact ⟨Ioo_subset_Icc_self hs.1, hs.2⟩

theorem lens_eq {f g : ℝ → ℂ} (h : Cor f g) {z : ℂ} {l l' : Lens} (hl : l.incident (pas f) (pas g))
    (hl' : l'.incident (pas f) (pas g)) (hz : z ∈ points l.dom) (hz' : z ∈ points l'.dom) {u u' : ℂ}
    (hu : u ∈ H) (hu' : u' ∈ H) (h1 : u.im = 1) (h1' : u'.im = 1) (e : l.liftMap u = z) (e' : l'.liftMap u' = z) :
    EqOn l.chart l'.chart (closure half) := by
  have comp : ∀ m : Lens, m.incident (pas f) (pas g) → z ∈ points m.dom →
      points m.dom = connectedComponentIn (Gap f g) z := by
    intro m hm hzm
    obtain ⟨z0, -, hU⟩ := hm.2.1
    rw [hU] at hzm ⊢
    exact connectedComponentIn_eq hzm
  have hdom : points l.dom = points l'.dom := (comp l hl hz).trans (comp l' hl' hz').symm
  obtain ⟨s0, s1, t0, t1, hc, hen, hex, hroom⟩ :=
    IGBlueprint.Lib.N40_4Fin.cell_of_incident (a := pas f) (c := pas g) h.lf h.lg h.lo hl
  obtain ⟨s0', s1', t0', t1', hc', hen', hex', hroom'⟩ :=
    IGBlueprint.Lib.N40_4Fin.cell_of_incident (a := pas f) (c := pas g) h.lf h.lg h.lo hl'
  have hr : l.room = pt '' InteractingSLE.WangWu.jordanIn (loop f g s0 s1 t0 t1) := hroom
  have hr' : l'.room = pt '' InteractingSLE.WangWu.jordanIn (loop f g s0' s1' t0' t1') := hroom'
  have hrr : l.room = l'.room := by
    show packed '' points l.dom = packed '' points l'.dom
    rw [hdom]
  have hj : InteractingSLE.WangWu.jordanIn (loop f g s0 s1 t0 t1) =
      InteractingSLE.WangWu.jordanIn (loop f g s0' s1' t0' t1') :=
    (image_injective.2 pt_inj) (hr.symm.trans (hrr.trans hr'))
  have m0 : s0 ∈ Icc s0' s1' :=
    hc'.mem_times h.lf h.lf h.lg (Below.refl _) h.lo hc'.s0I hc'.s1I hc'.slt rfl rfl hc.s0I
      (hj ▸ hc.loop_closure h.lf h.lg hc.open_mem)
  have m1 : s1 ∈ Icc s0' s1' :=
    hc'.mem_times h.lf h.lf h.lg (Below.refl _) h.lo hc'.s0I hc'.s1I hc'.slt rfl rfl hc.s1I
      (hj ▸ hc.loop_closure h.lf h.lg hc.close_mem)
  obtain ⟨e0, e1, e2, e3⟩ := hc.eq_of_overlap h.lg hc' (m0.1.trans_lt hc.slt) (hc.slt.trans_le m1.2)
  have h0 : l.entry = l'.entry := by
    have a1 : l.entry = pt (lineArc f s0) := hen
    have a2 : l'.entry = pt (lineArc f s0') := hen'
    rw [a1, a2, e0]
  have h01 : l.exit = l'.exit := by
    have a1 : l.exit = pt (lineArc f s1) := hex
    have a2 : l'.exit = pt (lineArc f s1') := hex'
    rw [a1, a2, e1]
  have hR : bank l.chart .right = bank l'.chart .right :=
    hl.2.2.2.2.1.symm.trans (by rw [h0, h01]; exact hl'.2.2.2.2.1)
  have hL : bank l.chart .left = bank l'.chart .left :=
    hl.2.2.2.2.2.symm.trans (by rw [h0, h01]; exact hl'.2.2.2.2.2)
  exact chart_eq_im hl.1 hl'.1 hdom h0 h01 hR hL hu hu' h1 h1' (e.trans e'.symm)

end IGBlueprint.Lib.N78_Mwe
