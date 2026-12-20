import IGBlueprint.Lib.N5_3PhysicalHolder
import IGBlueprint.Lib.N6_4Retime

/-! Node 6.4: two simple chords with the same nonconstant end arcs and middle
portions off the closed shore have the same pockets on that side, except the
one pocket containing the middles. The pocket laws of the common pockets
agree. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib N5_3

/-- A pocket with new holder times. -/
def retimed (p : Pocket) (φ : ℝ → ℝ) : Pocket :=
  ⟨p.side, φ p.first, φ p.last, p.dom, p.chart, p.arg⟩

theorem pocketWord_congr {p q : Pocket} (hs : p.side = q.side) (hc : p.chart = q.chart)
    (w : Word) (b : ℝ) : pocketWord p w b = pocketWord q w b := by
  unfold pocketWord pocketRadius Pocket.atReal
  rw [hs, hc]

section
variable {c d : Curve} {p : Pocket}

theorem dom_disjoint_of (hp : p.ofChord c) {M : Set Sph} (hM : IsPreconnected M)
    (hcov : d.trace ⊆ c.trace ∪ M) (hMb : Disjoint M p.base)
    (hMa : Disjoint M (c.run '' Icc p.first p.last)) {m : Sph} (hm : m ∈ M) (hmc : m ∈ c.trace) :
    Disjoint (onSphere p.dom) d.trace := by
  refine disjoint_left.2 fun y hy hyd => ?_
  have hyM : y ∈ M := (hcov hyd).resolve_left (N6_6Region.dom_in hp hy).2
  have hcl : closure (onSphere p.dom) ∩ M ⊆ onSphere p.dom := by
    rintro z ⟨hz, hzM⟩
    rcases N6_6Region.closed_cases hp hz with h | h | h
    · exact h
    · exact (disjoint_left.1 hMb hzM h).elim
    · exact (disjoint_left.1 hMa hzM h).elim
  have hsub := hM.subset_of_closure_inter_subset (N6_6Region.dom_region hp).1 ⟨y, hyM, hy⟩ hcl
  exact (N6_6Region.dom_in hp (hsub hm)).2 hmc

theorem base_disjoint_of (hp : p.ofChord c) {M : Set Sph} (hcov : d.trace ⊆ c.trace ∪ M)
    (hMb : Disjoint M p.base) : Disjoint p.base d.trace := by
  refine disjoint_left.2 fun y hy hyd => ?_
  rcases hcov hyd with h | h
  · exact disjoint_left.1 hp.2.2.2.2.2.2.1 hy h
  · exact disjoint_left.1 hMb h hy

theorem isComp_transfer (hp : p.ofChord c) (hdom : Disjoint (onSphere p.dom) d.trace)
    (harc : c.run '' Icc p.first p.last ⊆ d.trace) :
    IsComp (H \ d.finiteTrace) (points p.dom) := by
  obtain ⟨z, hz, hdz⟩ := hp.2.2.2.1
  have hzd : z ∈ points p.dom := hdz ▸ mem_connectedComponentIn hz
  have hsub : points p.dom ⊆ H \ d.finiteTrace := fun y hy =>
    ⟨(N9_8.dom_subset hp hy).1, fun hyd => disjoint_left.1 hdom ⟨y, hy, rfl⟩ hyd⟩
  have hpre : IsPreconnected (points p.dom) := hdz ▸ isPreconnected_connectedComponentIn
  refine ⟨z, hsub hzd, Subset.antisymm (hpre.subset_connectedComponentIn hzd hsub) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset p.dom.isOpen
    ⟨z, mem_connectedComponentIn (hsub hzd), hzd⟩ ?_
  rintro y ⟨hycl, hyA⟩
  have hyA' := connectedComponentIn_subset _ _ hyA
  have hpt : pt y ∈ closure (onSphere p.dom) := by
    have h := image_closure_subset_closure_image (s := points p.dom) OnePoint.continuous_coe
      ⟨y, hycl, rfl⟩
    exact h
  rcases N6_6Region.closed_cases hp hpt with h | h | h
  · obtain ⟨y', hy', e⟩ := h
    have e' : y' = y := OnePoint.coe_injective e
    exact e' ▸ hy'
  · obtain ⟨t, -, e⟩ := hp.2.2.2.2.2.1 h
    have e' : (t : ℂ) = y := OnePoint.coe_injective e
    have hy : 0 < y.im := hyA'.1
    rw [← e'] at hy
    simp at hy
  · exact (hyA'.2 (harc h)).elim

/-- **Retimed pockets.** A pocket of `c` whose arc is an equal part of `d`,
whose domain and base miss `d`, is a pocket of `d` with the corresponding
times. -/
theorem retimed_ofChord (hc : c.Simple) (hd : d.Simple) (hp : p.ofChord c)
    {s₁ s₂ t₁ t₂ : ℝ} {φ : ℝ → ℝ} (hm : StrictMonoOn φ (Icc s₁ s₂))
    (hmaps : MapsTo φ (Icc s₁ s₂) (Icc t₁ t₂)) (hsurj : SurjOn φ (Icc s₁ s₂) (Icc t₁ t₂))
    (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ≤ 1) (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ 1)
    (hrun : ∀ σ ∈ Icc s₁ s₂, d.run (φ σ) = c.run σ) (hf : s₁ ≤ p.first) (hl : p.last ≤ s₂)
    (hdom : Disjoint (onSphere p.dom) d.trace) (hbase : Disjoint p.base d.trace) :
    (retimed p φ).ofChord d := by
  obtain ⟨hpart, htr⟩ := retime_part hc hd hm hmaps hsurj ht₁ ht₂ hs₁ hs₂ hrun hf hp.2.1 hl
  have hfI : p.first ∈ Icc s₁ s₂ := ⟨hf, hp.2.1.le.trans hl⟩
  have hlI : p.last ∈ Icc s₁ s₂ := ⟨hf.trans hp.2.1.le, hl⟩
  have harc : c.run '' Icc p.first p.last ⊆ d.trace := by
    rw [htr]
    exact image_mono (Icc_subset_Icc (ht₁.trans (hmaps hfI).1) ((hmaps hlI).2.trans ht₂))
  refine ⟨ht₁.trans (hmaps hfI).1, hm hfI hlI hp.2.1, (hmaps hlI).2.trans ht₂,
    isComp_transfer (p := p) hp hdom harc, ?_, hp.2.2.2.2.2.1, hbase, ?_, ?_, hp.2.2.2.2.2.2.2.2.2⟩
  · show StripChart p.chart (onSphere p.dom) (d.run (φ p.first)) (d.run (φ p.last))
    rw [hrun _ hfI, hrun _ hlI]
    exact hp.2.2.2.2.1
  · show bank p.chart p.side.opp = (d.part (φ p.first) (φ p.last)).openTrace
    rw [hpart]
    exact hp.2.2.2.2.2.2.2.1
  · show (d.part (φ p.first) (φ p.last)).Simple
    rw [hpart]
    exact hp.2.2.2.2.2.2.2.2.1

end

/-- The data of two chords with the same end arcs, with the corresponding
times of the initial and final arcs. -/
structure EndsData (s : Side) (c d : Curve) where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  ha : 0 < a
  hab : a ≤ b
  hb : b < 1
  hu : 0 < u
  huv : u ≤ v
  hv : v < 1
  φ : ℝ → ℝ
  ψ : ℝ → ℝ
  φmono : StrictMonoOn φ (Icc 0 a)
  φmaps : MapsTo φ (Icc 0 a) (Icc 0 u)
  φsurj : SurjOn φ (Icc 0 a) (Icc 0 u)
  φa : φ a = u
  φrun : ∀ σ ∈ Icc 0 a, d.run (φ σ) = c.run σ
  ψmono : StrictMonoOn ψ (Icc b 1)
  ψmaps : MapsTo ψ (Icc b 1) (Icc v 1)
  ψsurj : SurjOn ψ (Icc b 1) (Icc v 1)
  ψb : ψ b = v
  ψrun : ∀ σ ∈ Icc b 1, d.run (ψ σ) = c.run σ
  midc : Disjoint (c.run '' Icc a b) (sideShore s)
  midd : Disjoint (d.run '' Icc u v) (sideShore s)

theorem exists_endsData {s : Side} {c d : Curve} (hc : c.Simple) (hd : d.Simple) {a b u v : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hu : 0 < u) (huv : u ≤ v) (hv : v < 1)
    (hpre : c.part 0 a = d.part 0 u) (hsuf : c.part b 1 = d.part v 1)
    (hmid : Disjoint ((c.part a b).trace ∪ (d.part u v).trace) (closure s.physicalRay)) :
    ∃ E : EndsData s c d, E.a = a ∧ E.b = b ∧ E.u = u ∧ E.v = v := by
  obtain ⟨φ, hφm, hφmaps, hφs, -, hφa, hφr⟩ :=
    retime hc hd le_rfl ha (hab.trans hb.le) le_rfl hu (huv.trans hv.le) hpre
  obtain ⟨ψ, hψm, hψmaps, hψs, hψb, -, hψr⟩ :=
    retime hc hd (ha.le.trans hab) hb le_rfl (hu.le.trans huv) hv le_rfl hsuf
  have hmc : Disjoint (c.run '' Icc a b) (sideShore s) := by
    rw [← N15_1.trace_part c ha.le hab (hb.le)]
    exact hmid.mono_left subset_union_left
  have hmd : Disjoint (d.run '' Icc u v) (sideShore s) := by
    rw [← N15_1.trace_part d hu.le huv (hv.le)]
    exact hmid.mono_left subset_union_right
  exact ⟨⟨a, b, u, v, ha, hab, hb, hu, huv, hv, φ, ψ, hφm, hφmaps, hφs, hφa, hφr, hψm, hψmaps,
    hψs, hψb, hψr, hmc, hmd⟩, rfl, rfl, rfl, rfl⟩

namespace EndsData
variable {s : Side} {c d : Curve} (E : EndsData s c d)

theorem a_le_one : E.a ≤ 1 := E.hab.trans E.hb.le
theorem u_le_one : E.u ≤ 1 := E.huv.trans E.hv.le

theorem run_u : d.run E.u = c.run E.a := by
  rw [← E.φa]
  exact E.φrun _ ⟨E.ha.le, le_rfl⟩

theorem cov : d.trace ⊆ c.trace ∪ d.run '' Icc E.u E.v := by
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total t E.u with h | h
  · obtain ⟨σ, hσ, rfl⟩ := E.φsurj ⟨ht.1, h⟩
    left
    rw [E.φrun σ hσ]
    exact N9_8.run_mem_trace c σ
  · rcases le_total t E.v with h' | h'
    · exact Or.inr ⟨t, ⟨h, h'⟩, rfl⟩
    · obtain ⟨σ, hσ, rfl⟩ := E.ψsurj ⟨h', ht.2⟩
      left
      rw [E.ψrun σ hσ]
      exact N9_8.run_mem_trace c σ

theorem contacts_c {t : ℝ} (ht : t ∈ sideContacts s c) : t < E.a ∨ E.b < t := by
  by_contra h
  push_neg at h
  exact disjoint_left.1 E.midc ⟨t, h, rfl⟩ ht.2

theorem contacts_d {t : ℝ} (ht : t ∈ sideContacts s d) : t < E.u ∨ E.v < t := by
  by_contra h
  push_neg at h
  exact disjoint_left.1 E.midd ⟨t, h, rfl⟩ ht.2

/-- **Transfer of an unchanged pocket.** -/
theorem transfer (hc : c.Simple ∧ halfChord c) (hd : d.Simple ∧ halfChord d) {p : Pocket}
    (hp : p.ofChord c) (hs : p.side = s) (h : p.last < E.a ∨ E.b < p.first) :
    ∃ q : Pocket, q.ofChord d ∧ q.side = s ∧ q.dom = p.dom ∧ q.chart = p.chart ∧
      (q.last < E.u ∨ E.v < q.first) := by
  have hM : IsPreconnected (d.run '' Icc E.u E.v) :=
    isPreconnected_Icc.image _ ((N1_2.continuousOn_run d).mono
      (Icc_subset_Icc E.hu.le E.hv.le))
  have hMb : Disjoint (d.run '' Icc E.u E.v) p.base := E.midd.mono_right (side_base hp hs)
  have hm : d.run E.u ∈ d.run '' Icc E.u E.v := ⟨E.u, ⟨le_rfl, E.huv⟩, rfl⟩
  have hmc : d.run E.u ∈ c.trace := by
    rw [E.run_u]
    exact N9_8.run_mem_trace c _
  rcases h with h | h
  · have hfI : p.first ∈ Icc 0 E.a := ⟨hp.1, hp.2.1.le.trans h.le⟩
    have hlI : p.last ∈ Icc 0 E.a := ⟨hp.1.trans hp.2.1.le, h.le⟩
    have hlt : E.φ p.last < E.u := by
      rw [← E.φa]
      exact E.φmono hlI ⟨E.ha.le, le_rfl⟩ h
    have htr := (retime_part hc.1 hd.1 E.φmono E.φmaps E.φsurj le_rfl E.u_le_one le_rfl
      E.a_le_one E.φrun hp.1 hp.2.1 h.le).2
    have hMa : Disjoint (d.run '' Icc E.u E.v) (c.run '' Icc p.first p.last) := by
      rw [htr, Set.disjoint_left]
      rintro _ ⟨τ', hτ', rfl⟩ ⟨τ, hτ, e⟩
      have hτI : τ ∈ unitInterval :=
        ⟨(E.φmaps hfI).1.trans hτ.1, hτ.2.trans (hlt.le.trans E.u_le_one)⟩
      have hτ'I : τ' ∈ unitInterval := ⟨E.hu.le.trans hτ'.1, hτ'.2.trans E.hv.le⟩
      have := hd.1 hτI hτ'I e
      linarith [hτ.2, hτ'.1]
    exact ⟨retimed p E.φ, retimed_ofChord hc.1 hd.1 hp E.φmono E.φmaps E.φsurj le_rfl
      E.u_le_one le_rfl E.a_le_one E.φrun hp.1 h.le
      (dom_disjoint_of hp hM E.cov hMb hMa hm hmc) (base_disjoint_of hp E.cov hMb),
      hs, rfl, rfl, Or.inl hlt⟩
  · have hfI : p.first ∈ Icc E.b 1 := ⟨h.le, hp.2.1.le.trans hp.2.2.1⟩
    have hlI : p.last ∈ Icc E.b 1 := ⟨h.le.trans hp.2.1.le, hp.2.2.1⟩
    have hgt : E.v < E.ψ p.first := by
      rw [← E.ψb]
      exact E.ψmono ⟨le_rfl, E.hb.le⟩ hfI h
    have htr := (retime_part hc.1 hd.1 E.ψmono E.ψmaps E.ψsurj (E.hu.le.trans E.huv) le_rfl
      (E.ha.le.trans E.hab) le_rfl E.ψrun h.le hp.2.1 hp.2.2.1).2
    have hMa : Disjoint (d.run '' Icc E.u E.v) (c.run '' Icc p.first p.last) := by
      rw [htr, Set.disjoint_left]
      rintro _ ⟨τ', hτ', rfl⟩ ⟨τ, hτ, e⟩
      have hτI : τ ∈ unitInterval :=
        ⟨(E.hu.le.trans E.huv).trans (hgt.le.trans hτ.1), hτ.2.trans (E.ψmaps hlI).2⟩
      have hτ'I : τ' ∈ unitInterval := ⟨E.hu.le.trans hτ'.1, hτ'.2.trans E.hv.le⟩
      have := hd.1 hτI hτ'I e
      linarith [hτ.1, hτ'.2]
    exact ⟨retimed p E.ψ, retimed_ofChord hc.1 hd.1 hp E.ψmono E.ψmaps E.ψsurj
      (E.hu.le.trans E.huv) le_rfl (E.ha.le.trans E.hab) le_rfl E.ψrun h.le hp.2.2.1
      (dom_disjoint_of hp hM E.cov hMb hMa hm hmc) (base_disjoint_of hp E.cov hMb),
      hs, rfl, rfl, Or.inr hgt⟩

/-- **The changed pocket** containing the middle portion of `c`. -/
theorem changed (hc : c.Simple ∧ halfChord c) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.first < E.a ∧ E.b < p.last := by
  have hna : E.a ∉ sideContacts s c := fun h => by
    rcases E.contacts_c h with h' | h'
    · exact lt_irrefl _ h'
    · exact absurd E.hab (not_le.2 h')
  obtain ⟨p, hp, hs, hap⟩ := interval_exists hc ⟨E.ha.le, E.a_le_one⟩ hna
  refine ⟨p, hp, hs, hap.1, lt_of_not_ge fun h => ?_⟩
  rcases E.contacts_c (side_contacts hp hs).2 with h' | h'
  · exact absurd hap.2 (not_lt.2 h'.le)
  · exact absurd h (not_le.2 h')

theorem unchanged (hc : c.Simple ∧ halfChord c) {p p' : Pocket} (hp : p.ofChord c)
    (hs : p.side = s) (ha : p.first < E.a) (hb : E.b < p.last) (hp' : p'.ofChord c)
    (hs' : p'.side = s) (hne : p'.dom ≠ p.dom) : p'.last < E.a ∨ E.b < p'.first := by
  obtain ⟨hf, hl⟩ := side_contacts hp' hs'
  have hno : ¬ (p'.first < E.a ∧ E.a < p'.last) := fun h =>
    hne (dom_of_overlap hc hp' hs' hp hs h ⟨ha, lt_of_le_of_lt E.hab hb⟩)
  rcases E.contacts_c hl with h | h
  · exact Or.inl h
  · rcases E.contacts_c hf with h' | h'
    · exact absurd ⟨h', lt_of_le_of_lt E.hab h⟩ hno
    · exact Or.inr h'

end EndsData

section
variable {s : Side} {c d : Curve}

/-- The disk map: identity on the windows of unchanged disks, and the changed
disk of `c` to the changed disk of `d`. -/
def diskMap {C : SideDisks s c} {D : SideDisks s d}
    (hf : ∀ i : SideDisks s c, i ≠ C → ∃ q : Pocket, q.ofChord d ∧ q.side = s ∧ q.dom = i.val)
    (i : SideDisks s c) : SideDisks s d :=
  if h : i = C then D else ⟨i.val, hf i h⟩

theorem diskMap_self {C : SideDisks s c} {D : SideDisks s d}
    (hf : ∀ i : SideDisks s c, i ≠ C → ∃ q : Pocket, q.ofChord d ∧ q.side = s ∧ q.dom = i.val) :
    diskMap (D := D) hf C = D := by
  unfold diskMap
  exact dif_pos rfl

theorem diskMap_ne {C : SideDisks s c} {D : SideDisks s d}
    (hf : ∀ i : SideDisks s c, i ≠ C → ∃ q : Pocket, q.ofChord d ∧ q.side = s ∧ q.dom = i.val)
    {i : SideDisks s c} (h : i ≠ C) : diskMap (D := D) hf i = ⟨i.val, hf i h⟩ := by
  unfold diskMap
  exact dif_neg h

/-- The disk bijection. -/
def diskEquiv {C : SideDisks s c} {D : SideDisks s d}
    (hf : ∀ i : SideDisks s c, i ≠ C → ∃ q : Pocket, q.ofChord d ∧ q.side = s ∧ q.dom = i.val)
    (hg : ∀ j : SideDisks s d, j ≠ D → ∃ q : Pocket, q.ofChord c ∧ q.side = s ∧ q.dom = j.val)
    (hfD : ∀ i : SideDisks s c, i ≠ C → i.val ≠ D.val)
    (hgC : ∀ j : SideDisks s d, j ≠ D → j.val ≠ C.val) : SideDisks s c ≃ SideDisks s d where
  toFun := diskMap (D := D) hf
  invFun := diskMap (D := C) hg
  left_inv i := by
    by_cases h : i = C
    · rw [h, diskMap_self, diskMap_self]
    · have h' : (⟨i.val, hf i h⟩ : SideDisks s d) ≠ D := fun e => hfD i h (congrArg Subtype.val e)
      apply Subtype.ext
      rw [diskMap_ne hf h, diskMap_ne hg h']
  right_inv j := by
    by_cases h : j = D
    · rw [h, diskMap_self, diskMap_self]
    · have h' : (⟨j.val, hg j h⟩ : SideDisks s c) ≠ C := fun e => hgC j h (congrArg Subtype.val e)
      apply Subtype.ext
      rw [diskMap_ne hg h, diskMap_ne hf h']

theorem diskEquiv_apply {C : SideDisks s c} {D : SideDisks s d}
    (hf : ∀ i : SideDisks s c, i ≠ C → ∃ q : Pocket, q.ofChord d ∧ q.side = s ∧ q.dom = i.val)
    (hg : ∀ j : SideDisks s d, j ≠ D → ∃ q : Pocket, q.ofChord c ∧ q.side = s ∧ q.dom = j.val)
    (hfD : ∀ i : SideDisks s c, i ≠ C → i.val ≠ D.val)
    (hgC : ∀ j : SideDisks s d, j ≠ D → j.val ≠ C.val) (i : SideDisks s c) :
    diskEquiv hf hg hfD hgC i = diskMap (D := D) hf i := rfl

/-- The laws of corresponding unchanged disks agree. -/
theorem sideDiskLaw_transfer {k b : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) (hb : -2 < b)
    (hd : d.Simple ∧ halfChord d) {i : SideDisks s c} {j : SideDisks s d} (hij : j.val = i.val)
    {q : Pocket} (hq : q.ofChord d) (hqs : q.side = s) (hqd : q.dom = i.val)
    (hqc : q.chart = (sideRepresentative i).chart) :
    sideDiskLaw k w b i = sideDiskLaw k w b j := by
  obtain ⟨-, hrs, -⟩ := side_rep_info i
  obtain ⟨hr', hrs', hrd'⟩ := side_rep_info j
  have hpw : pocketWord q w b = pocketWord (sideRepresentative i) w b :=
    pocketWord_congr (hqs.trans hrs.symm) hqc w b
  unfold sideDiskLaw
  rw [← hqc, ← hpw]
  exact pocket_chart_law hk hd hq hr' (hqd.trans (hrd'.trans hij).symm) (hqs.trans hrs'.symm)
    (pocketWord_legal_reads hq (pocket_atReal_strictMono hq) hw hb).2
    (pocketWord_legal_reads hr' (pocket_atReal_strictMono hr') hw hb).2

/-- **The disk correspondence.** For two holders with the same end arcs and
middle portions off the closed shore, the disks of the two chords correspond
bijectively, the changed disks containing the middle portions, and all other
disks being the same windows with equal laws. -/
theorem disk_correspondence (hc : c.Simple ∧ halfChord c) (hd : d.Simple ∧ halfChord d)
    (E : EndsData s c d) (E' : EndsData s d c) (h1 : E'.a = E.u) (h2 : E'.b = E.v)
    (h3 : E'.u = E.a) (h4 : E'.v = E.b) :
    ∃ (C : SideDisks s c) (D : SideDisks s d) (e : SideDisks s c ≃ SideDisks s d),
      e C = D ∧
      (sideRepresentative C).first < E.a ∧ E.b < (sideRepresentative C).last ∧
      (sideRepresentative D).first < E.u ∧ E.v < (sideRepresentative D).last ∧
      ∀ i, i ≠ C → (e i).val = i.val ∧
        ∃ q : Pocket, q.ofChord d ∧ q.side = s ∧ q.dom = i.val ∧
          q.chart = (sideRepresentative i).chart := by
  obtain ⟨p0, hp0, hs0, ha0, hb0⟩ := E.changed hc
  obtain ⟨r0, hr0, hsr0, hu0', hv0'⟩ := E'.changed hd
  have hu0 : r0.first < E.u := by rw [← h1]; exact hu0'
  have hv0 : E.v < r0.last := by rw [← h2]; exact hv0'
  let C : SideDisks s c := sideDiskOf hp0 hs0
  let D : SideDisks s d := sideDiskOf hr0 hsr0
  have hCt : (sideRepresentative C).first = p0.first ∧ (sideRepresentative C).last = p0.last :=
    times_of_dom hc (side_rep_info C).1 hp0 (side_rep_info C).2.2
  have hDt : (sideRepresentative D).first = r0.first ∧ (sideRepresentative D).last = r0.last :=
    times_of_dom hd (side_rep_info D).1 hr0 (side_rep_info D).2.2
  have hfwd : ∀ i : SideDisks s c, i ≠ C →
      (∃ q : Pocket, q.ofChord d ∧ q.side = s ∧ q.dom = i.val ∧
        q.chart = (sideRepresentative i).chart) ∧ i.val ≠ D.val := by
    intro i hi
    obtain ⟨hr, hrs, hrd⟩ := side_rep_info i
    have hne : (sideRepresentative i).dom ≠ p0.dom := fun e =>
      hi (Subtype.ext (hrd.symm.trans e))
    obtain ⟨q, hq, hqs, hqd, hqc, hqt⟩ :=
      E.transfer hc hd hr hrs (E.unchanged hc hp0 hs0 ha0 hb0 hr hrs hne)
    refine ⟨⟨q, hq, hqs, hqd.trans hrd, hqc⟩, fun e => ?_⟩
    have hqr : q.dom = r0.dom := (hqd.trans hrd).trans e
    obtain ⟨hf, hl⟩ := times_of_dom hd hq hr0 hqr
    rcases hqt with h | h
    · rw [hl] at h
      linarith [E.huv]
    · rw [hf] at h
      linarith [E.huv]
  have hbwd : ∀ j : SideDisks s d, j ≠ D →
      (∃ q : Pocket, q.ofChord c ∧ q.side = s ∧ q.dom = j.val) ∧ j.val ≠ C.val := by
    intro j hj
    obtain ⟨hr, hrs, hrd⟩ := side_rep_info j
    have hne : (sideRepresentative j).dom ≠ r0.dom := fun e =>
      hj (Subtype.ext (hrd.symm.trans e))
    have hun := E'.unchanged hd hr0 hsr0 hu0' hv0' hr hrs hne
    obtain ⟨q, hq, hqs, hqd, -, hqt⟩ := E'.transfer hd hc hr hrs hun
    refine ⟨⟨q, hq, hqs, hqd.trans hrd⟩, fun e => ?_⟩
    have hqp : q.dom = p0.dom := (hqd.trans hrd).trans e
    obtain ⟨hf, hl⟩ := times_of_dom hc hq hp0 hqp
    rw [h3, h4] at hqt
    rcases hqt with h | h
    · rw [hl] at h
      linarith [E.hab]
    · rw [hf] at h
      linarith [E.hab]
  let e := diskEquiv (C := C) (D := D) (fun i hi => (hfwd i hi).1.elim fun q hq =>
      ⟨q, hq.1, hq.2.1, hq.2.2.1⟩) (fun j hj => (hbwd j hj).1)
    (fun i hi => (hfwd i hi).2) (fun j hj => (hbwd j hj).2)
  refine ⟨C, D, e, (diskEquiv_apply _ _ _ _ C).trans (diskMap_self _), by rw [hCt.1]; exact ha0, by rw [hCt.2]; exact hb0,
    by rw [hDt.1]; exact hu0, by rw [hDt.2]; exact hv0, fun i hi => ⟨?_, (hfwd i hi).1⟩⟩
  rw [diskEquiv_apply, diskMap_ne _ hi]

end

end IGBlueprint.Lib.N6_4
