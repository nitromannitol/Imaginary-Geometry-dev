import IGBlueprint.Lib.N5_3GeneralPaste
import Mathlib.Topology.Sequences

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N3_2
open IGBlueprint N5_3 N6_6Region
attribute [local instance] CurveBorel.sphMetric

/-- The holder's genuine contacts on one shore. -/
def shoreContactTrace (s : Side) (c : Curve) := c.trace ∩ sideShore s

/-- The genuine contacts together with the closed disks of any selection
of physical pockets. -/
def closedPocketFamily (s : Side) (c : Curve) (D : Set Pocket) :=
  shoreContactTrace s c ∪ ⋃ p∈D,closure (onSphere p.dom)

theorem isClosed_shoreContactTrace (s : Side) (c : Curve) : IsClosed (shoreContactTrace s c) :=
  (N9_8.isClosed_trace c).inter isClosed_closure

/-- Accumulation of distinct physical disks can only occur at a genuine
shore contact. No finiteness hypothesis on the family is needed. -/
theorem isClosed_closedPocketFamily {s : Side} {c : Curve} (hc : c.Simple ∧ halfChord c)
    {D : Set Pocket} (hD : ∀ p∈D,p.ofChord c ∧ p.side=s) :
    IsClosed (closedPocketFamily s c D) := by
  apply IsSeqClosed.isClosed
  intro z w hw hzw
  by_cases hfr : ∃ᶠ n in atTop,z n∈shoreContactTrace s c
  · exact Or.inl ((isClosed_shoreContactTrace s c).mem_of_frequently_of_tendsto hfr hzw)
  have hev : ∀ᶠ n in atTop,z n∉shoreContactTrace s c := not_frequently.mp hfr
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  have hn (n : ℕ) : ∃ p∈D,z (n+N)∈closure (onSphere p.dom) := by
    have hu := (hw (n+N)).resolve_left (hN _ (by omega))
    obtain ⟨p,hp⟩ := mem_iUnion.1 hu
    obtain ⟨hDp,hp⟩ := mem_iUnion.1 hp
    exact ⟨p,hDp,hp⟩
  choose p hp hz using hn
  let A := sideContacts s c ×ˢ sideContacts s c
  have hAc : IsCompact A := (sideContacts_compact s c).prod (sideContacts_compact s c)
  let f := fun n=>( (p n).first,(p n).last)
  have hf (n : ℕ) : f n∈A := side_contacts (hD _ (hp n)).1 (hD _ (hp n)).2
  obtain ⟨ab,hab,φ,hφ,hlim⟩ := hAc.tendsto_subseq hf
  have h1 : Tendsto (fun n=>(p (φ n)).first) atTop (𝓝 ab.1) := continuous_fst.continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun n=>(p (φ n)).last) atTop (𝓝 ab.2) := continuous_snd.continuousAt.tendsto.comp hlim
  have hle : ab.1≤ab.2 := le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n=>(hD _ (hp (φ n))).1.2.1.le)
  have hzw' : Tendsto (fun n=>z (φ n+N)) atTop (𝓝 w) :=
    hzw.comp (tendsto_atTop_mono (fun n=>show φ n≤φ n+N by omega) hφ.tendsto_atTop)
  rcases hle.eq_or_lt with he|he
  · have ht : Tendsto (fun n=>z (φ n+N)) atTop (𝓝 (c.run ab.1)) := by
      apply tendsto_def.2
      intro U hu
      obtain ⟨δ,hδ,hsmall⟩ := N5_3.small_disk hc hab.1 hu
      have hl := h1.eventually (Ioi_mem_nhds (show ab.1-δ<ab.1 by linarith))
      have hr := h2.eventually (Iio_mem_nhds (show ab.2<ab.1+δ by linarith))
      filter_upwards [hl,hr] with n hn hl'
      exact hsmall _ (hD _ (hp (φ n))).1 (hD _ (hp (φ n))).2 hn hl' (hz (φ n))
    have hw' : w=c.run ab.1 := tendsto_nhds_unique hzw' ht
    exact Or.inl ⟨hw'.symm ▸ N9_8.run_mem_trace c ab.1,hw'.symm ▸ hab.1.2⟩
  · obtain ⟨t,ht₁,ht₂⟩ := exists_between he
    have h := (h1.eventually (Iio_mem_nhds ht₁)).and (h2.eventually (Ioi_mem_nhds ht₂))
    obtain ⟨m,hm⟩ := h.exists
    have hq : ∀ᶠ n in atTop,(p (φ n)).dom=(p (φ m)).dom := by
      filter_upwards [h] with n hn
      exact N5_3.dom_of_overlap hc (hD _ (hp (φ n))).1 (hD _ (hp (φ n))).2
        (hD _ (hp (φ m))).1 (hD _ (hp (φ m))).2 hn hm
    have hz' : ∀ᶠ n in atTop,z (φ n+N)∈closure (onSphere (p (φ m)).dom) := by
      filter_upwards [hq] with n he
      rw [←he]
      exact hz (φ n)
    exact Or.inr (mem_iUnion.2 ⟨p (φ m),mem_iUnion.2 ⟨hp _,isClosed_closure.mem_of_tendsto hzw' hz'⟩⟩)

/-- Distinct closed disks on one shore meet only at genuine contacts. -/
theorem disks_eq_of_common_noncontact {s : Side} {c : Curve} (hc : c.Simple ∧ halfChord c)
    {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c) (hs : p.side=s) (ht : q.side=s)
    {z : Sph} (hz : z∉shoreContactTrace s c)
    (h₁ : z∈closure (onSphere p.dom)) (h₂ : z∈closure (onSphere q.dom)) : p.dom=q.dom := by
  by_cases h : z∈c.trace
  · obtain ⟨t,ht',rfl⟩ := h
    have hnc : t∉sideContacts s c := fun ht=>hz ⟨N9_8.run_mem_trace c t,ht.2⟩
    have h₁' := (run_mem hp hc.1 ht').1 h₁
    have h₂' := (run_mem hq hc.1 ht').1 h₂
    have hopen {r : Pocket} (hr : r.ofChord c) (hsr : r.side=s) (ht : t∈Icc r.first r.last) :
        t∈Ioo r.first r.last := by
      obtain ⟨hf,hl⟩ := side_contacts hr hsr
      exact ⟨lt_of_le_of_ne ht.1 (fun h=>hnc (h ▸ hf)),lt_of_le_of_ne ht.2 (fun h=>hnc (h.symm ▸ hl))⟩
    exact N5_3.dom_of_overlap hc hp hs hq ht (hopen hp hs h₁') (hopen hq ht h₂')
  · exact disks_eq_off_trace hp hq h h₁ h₂

/-- A connected set between genuine contacts belongs to one physical disk
as soon as it meets that disk and avoids every genuine contact. -/
theorem connected_in_one_pocket {s : Side} {c : Curve} (hc : c.Simple ∧ halfChord c)
    {A : Set Sph} (hA : IsPreconnected A) (hn : Disjoint A (shoreContactTrace s c))
    (hcover : A⊆shoreContactTrace s c ∪ ⋃ p : Pocket,⋃ (_ : p.ofChord c ∧ p.side=s),closure (onSphere p.dom))
    {p : Pocket} (hp : p.ofChord c) (hs : p.side=s) (hi : (A∩closure (onSphere p.dom)).Nonempty) :
    A⊆closure (onSphere p.dom) := by
  let D := {q : Pocket | q.ofChord c ∧ q.side=s ∧ q.dom≠p.dom}
  let U := closedPocketFamily s c D
  have hU : IsClosed U := isClosed_closedPocketFamily hc (fun _ h=>⟨h.1,h.2.1⟩)
  have hsub : A⊆closure (onSphere p.dom) ∪ U := by
    intro z hz
    rcases hcover hz with h|h
    · exact Or.inr (Or.inl h)
    obtain ⟨q,hq⟩ := mem_iUnion.1 h
    obtain ⟨⟨hq,ht⟩,hzq⟩ := mem_iUnion.1 hq
    by_cases he : q.dom=p.dom
    · exact Or.inl (he ▸ hzq)
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨q,mem_iUnion.2 ⟨⟨hq,ht,he⟩,hzq⟩⟩))
  by_contra h
  obtain ⟨z,hz,hnz⟩ := not_subset.mp h
  have hUmeet : (A∩U).Nonempty := ⟨z,hz,(hsub hz).resolve_left hnz⟩
  obtain ⟨w,hw,hwP,hwU⟩ := isPreconnected_closed_iff.1 hA _ _ isClosed_closure hU hsub hi hUmeet
  have hnc := Set.disjoint_left.1 hn hw
  obtain h|h := hwU
  · exact hnc h
  obtain ⟨q,hq⟩ := mem_iUnion.1 h
  obtain ⟨⟨hq,ht,hne⟩,hwq⟩ := mem_iUnion.1 hq
  exact hne (disks_eq_of_common_noncontact hc hq hp ht hs hnc hwq hwP)

end IGBlueprint.Lib.N3_2
