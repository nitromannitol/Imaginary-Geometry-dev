import IGBlueprint.Lib.N11_4ScwLft
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N14_1FinTrcInnDom

/-! # Node 11.4, the middle of a walk, `NextStep`: the part between two gates

`mid_front`: of two gates which lie each before the other, the part between them is connected; so it lies before the second gate also in the domain with
the first gate shut. `near_all`: near an access which is off the gate a chart is on one side of the gate. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw

theorem trans_sub_long : transverse ⊆ long := fun _ h => withRails_sub_long h.1

theorem closed_trans {g : ℂ → Sph} (hc : ContinuousOn g long) : IsClosed (g '' transverse) := by
  have e : transverse = {0} ×ℂ Icc (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.2⟩
    · rintro ⟨h1, h2⟩
      have h1 : z.re = 0 := h1
      exact ⟨⟨by rw [h1]; norm_num, h2⟩, h1⟩
  have k : IsCompact transverse := e ▸ isCompact_singleton.reProdIm isCompact_Icc
  exact (k.image_of_continuousOn (hc.mono trans_sub_long)).isClosed

/-- The open rectangle with its two ends. -/
def strip : Set ℂ := {p | |p.re| ≤ 4 ∧ p.im ∈ Ioo 0 1}

theorem strip_sub : strip ⊆ long := fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩

theorem strip_conn : IsPreconnected strip := by
  have e : strip = Icc (-4 : ℝ) 4 ×ℂ Ioo 0 1 := by
    ext z; exact and_congr_left fun _ => abs_le
  rw [e]
  exact (((convex_Icc _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected

theorem front_pt : (⟨-1, 1/2⟩ : ℂ) ∈ strip := ⟨by norm_num, by norm_num⟩

theorem mid_strip : rCenter ∈ strip := ⟨(rCenter_rect.1).le, rCenter_rect.2⟩

theorem isOpen_rect : IsOpen rect :=
  (isOpen_lt (Complex.continuous_re.abs) continuous_const).inter (isOpen_Ioo.preimage Complex.continuous_im)

/-- A connected set off the middle line stays on its side. -/
theorem stay {A S : Set Sph} {b x : Sph} (hS : IsPreconnected S) (hA : S ⊆ A) (hx : x ∈ S) (hf : x ∈ connectedComponentIn A b) :
    S ⊆ connectedComponentIn A b := by
  rw [connectedComponentIn_eq hf]
  exact hS.subset_connectedComponentIn hx hA

variable {far far' : Bool} {δ δ' : ℝ} {d : ChordData} {g g' : ℂ → Sph}

theorem strip_off (c : Cuts far δ d g) (h : Disjoint (g '' long) (g' '' long)) : g '' strip ⊆ d.region \ g' '' transverse := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨c.inside p (strip_sub hp) hp.2, fun ⟨t, ht, e⟩ => disjoint_left.1 h ⟨p, strip_sub hp, rfl⟩ ⟨t, trans_sub_long ht, e⟩⟩

/-- The second gate lies before the first one. -/
theorem strip_front (c' : Cuts far' δ' d g') (a : Apart d g g') : g' '' strip ⊆ frontOf d.region g :=
  stay (strip_conn.image _ (c'.cont.mono strip_sub)) (strip_off c' a.disj.symm) ⟨_, mid_strip, rfl⟩ a.snd

/-- **The part between the gates**: its points are joined to the first gate off both middle lines. -/
theorem mid_join (hU : IsOpen d.region) (hh : d.region ⊆ half) (c : Cuts far δ d g) (c' : Cuts far' δ' d g') (a : Apart d g g')
    (one : ∀ z ∈ rect, g z ∈ frontOf d.region g → z.re < 0) {x : Sph} (hx : x ∈ frontOf d.region g) (hx' : x ∈ frontOf d.region g') :
    g ⟨-1, 1/2⟩ ∈ connectedComponentIn (frontOf d.region g' \ g '' transverse) x := by
  have oF : IsOpen (frontOf d.region g') := (hU.sdiff (closed_trans c'.cont)).connectedComponentIn
  have oA : IsOpen (frontOf d.region g' \ g '' transverse) := oF.sdiff (closed_trans c.cont)
  have sF : frontOf d.region g' ⊆ d.region := (connectedComponentIn_subset _ _).trans sdiff_subset
  have sF1 : frontOf d.region g ⊆ d.region \ g '' transverse := connectedComponentIn_subset _ _
  have xA : x ∈ frontOf d.region g' \ g '' transverse := ⟨hx', (sF1 hx).2⟩
  set K := connectedComponentIn (frontOf d.region g' \ g '' transverse) x with hK
  have oK : IsOpen K := oA.connectedComponentIn
  have kA : K ⊆ frontOf d.region g' \ g '' transverse := connectedComponentIn_subset _ _
  have xK : x ∈ K := mem_connectedComponentIn xA
  have kF : K ⊆ frontOf d.region g :=
    stay isPreconnected_connectedComponentIn (kA.trans (sdiff_subset_sdiff_left sF)) xK hx
  have gs : g '' strip ⊆ frontOf d.region g' := strip_front c a.symm
  -- the component comes to the middle line
  obtain ⟨y, hy, hyF, hyT⟩ : ∃ y ∈ closure K, y ∈ frontOf d.region g' ∧ y ∈ g '' transverse := by
    by_contra! hcon
    have h1 : frontOf d.region g' ⊆ K := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset oK ⟨x, hx', xK⟩ ?_
      rintro y ⟨hy, hyF⟩
      have hyA : y ∈ frontOf d.region g' \ g '' transverse := ⟨hyF, hcon y hy hyF⟩
      obtain ⟨u, hu, huK⟩ := mem_closure_iff.1 hy _ oA.connectedComponentIn (mem_connectedComponentIn hyA)
      exact stay isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hu huK (mem_connectedComponentIn hyA)
    exact (kA (h1 (gs ⟨_, mid_strip, rfl⟩))).2 ⟨rCenter, ⟨⟨rCenter_rect.1, rCenter_rect.2.1.le, rCenter_rect.2.2.le⟩, by simp [rCenter]⟩, rfl⟩
  obtain ⟨p, hp, rfl⟩ := hyT
  have pr : p ∈ rect := by
    by_contra hn
    exact c.rails p (trans_sub_long hp) (not_rect ⟨hp.1, hn⟩) (sF hyF)
  have oG : IsOpen (g '' rect) := by
    have hf : ∀ z ∈ rect, g z ≠ pole := fun z hz e =>
      N17_2Comp.pole_not_mem_half (e ▸ hh (c.inside z (rect_sub_long hz) hz.2))
    have h1 : IsOpen ((value ∘ g) '' rect) := by
      refine N14_1FinTrcInn.open_image isOpen_rect ?_ ?_
      · exact (N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).comp (c.cont.mono rect_sub_long) hf
      · intro u hu v hv e
        refine c.inj (rect_sub_long hu) (rect_sub_long hv) ?_
        rw [← N17_2Chart.pt_value (hf u hu), ← N17_2Chart.pt_value (hf v hv)]
        exact congrArg pt e
    have h2 : g '' rect = pt '' ((value ∘ g) '' rect) := by
      rw [image_image]
      exact image_congr fun z hz => (N17_2Chart.pt_value (hf z hz)).symm
    rw [h2]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h1
  obtain ⟨_, ⟨s, hs, rfl⟩, hsK⟩ := mem_closure_iff.1 hy _ oG ⟨p, pr, rfl⟩
  have s0 : s.re < 0 := one s hs (kF hsK)
  -- the half of the gate before the middle line
  have cL : IsPreconnected {z : ℂ | z ∈ strip ∧ z.re < 0} := by
    have e : {z : ℂ | z ∈ strip ∧ z.re < 0} = Ico (-4 : ℝ) 0 ×ℂ Ioo 0 1 := by
      ext z
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨(abs_le.1 h1).1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨abs_le.2 ⟨h1, by linarith⟩, h3⟩, h2⟩
    rw [e]
    exact (((convex_Ico _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected
  refine stay (cL.image g (c.cont.mono fun z hz => strip_sub hz.1)) ?_ ⟨s, ⟨⟨hs.1.le, hs.2⟩, s0⟩, rfl⟩ hsK ⟨_, ⟨front_pt, by norm_num⟩, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨gs ⟨z, hz.1, rfl⟩, fun ⟨t, ht, e⟩ => ?_⟩
  have h := c.inj (trans_sub_long ht) (strip_sub hz.1) e
  exact hz.2.ne (h ▸ ht.2)

/-- **The part between the gates lies before the second gate** in every domain which contains what lies before the first one. -/
theorem mid_front (hU : IsOpen d.region) (hh : d.region ⊆ half) (c : Cuts far δ d g) (c' : Cuts far' δ' d g') (a : Apart d g g')
    (one : ∀ z ∈ rect, g z ∈ frontOf d.region g → z.re < 0) {V : Region} (hV : frontOf d.region g ⊆ V) :
    frontOf d.region g ∩ frontOf d.region g' ⊆ frontOf V g' := by
  intro x hx
  have oneT : g' ⟨-1, 1/2⟩ ∈ frontOf d.region g' := by
    refine mem_connectedComponentIn ⟨c'.inside _ (strip_sub front_pt) front_pt.2, fun ⟨t, ht, e⟩ => ?_⟩
    have h := c'.inj (trans_sub_long ht) (strip_sub front_pt) e
    have h2 := ht.2
    rw [h] at h2
    norm_num at h2
  have y1 := strip_front c' a ⟨_, front_pt, rfl⟩
  have k1 := mid_join hU hh c c' a one hx.1 hx.2
  have k2 := mid_join hU hh c c' a one y1 oneT
  have e : connectedComponentIn (frontOf d.region g' \ g '' transverse) (g' ⟨-1, 1/2⟩) =
      connectedComponentIn (frontOf d.region g' \ g '' transverse) x := (connectedComponentIn_eq k2).trans (connectedComponentIn_eq k1).symm
  have s1 : frontOf d.region g' ⊆ d.region \ g' '' transverse := connectedComponentIn_subset _ _
  have s2 : frontOf d.region g ⊆ d.region \ g '' transverse := connectedComponentIn_subset _ _
  have yA : g' ⟨-1, 1/2⟩ ∈ connectedComponentIn (frontOf d.region g' \ g '' transverse) (g' ⟨-1, 1/2⟩) :=
    mem_connectedComponentIn ⟨oneT, (s2 y1).2⟩
  have kF := stay (S := connectedComponentIn (frontOf d.region g' \ g '' transverse) (g' ⟨-1, 1/2⟩)) isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_left (s1.trans sdiff_subset))) yA y1
  have kV : connectedComponentIn (frontOf d.region g' \ g '' transverse) (g' ⟨-1, 1/2⟩) ⊆ V \ g' '' transverse := fun u hu =>
    ⟨hV (kF hu), (s1 (connectedComponentIn_subset _ _ hu).1).2⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn yA kV ?_
  rw [e]; exact mem_connectedComponentIn ⟨hx.2, (s2 hx.1).2⟩

theorem front_mono {U V : Region} (h : V ⊆ U) : frontOf V g ⊆ frontOf U g := connectedComponentIn_mono _ (sdiff_subset_sdiff_left h)

/-- Near an access off the gate the chart is before the gate, if it is so at points as near as one likes. -/
theorem near_all (hd : d.good) (hc : ContinuousOn g long) {u : Sph} (hu : u ∈ closure half) (hn : d.f u ∉ g '' long)
    (h : u ∈ closure (half ∩ d.f ⁻¹' frontOf d.region g)) : ∀ᶠ z in 𝓝[half] u, d.f z ∈ frontOf d.region g := by
  have h1 : (d.f ⁻¹' (g '' transverse)ᶜ) ∈ 𝓝[half] u :=
    ((hd.2.1.2 u hu).mono subset_closure).preimage_mem_nhdsWithin
      ((closed_trans hc).isOpen_compl.mem_nhds fun h => hn (image_mono trans_sub_long h))
  obtain ⟨W, hW, hWn, hWc, hWh⟩ := N11_4.half_local h1
  obtain ⟨O, hO, hOW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hWn
  obtain ⟨y, hy, hyh, hyf⟩ := mem_closure_iff_nhds.1 h O hO
  have h2 : d.f '' W ⊆ frontOf d.region g := by
    refine stay (hWc.image _ (hd.2.1.2.mono (hWh.trans subset_closure))) ?_ ⟨y, hOW ⟨hy, hyh⟩, rfl⟩ hyf
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hWh hz, rfl⟩, hW hz⟩
  filter_upwards [hWn] with z hz using h2 ⟨z, hz, rfl⟩

end IGBlueprint.Lib.N11_4Sqb
