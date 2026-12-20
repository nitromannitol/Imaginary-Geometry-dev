import IGBlueprint.Lib.N3_2ShoreTime

/-! Left pocket bases exhaust exactly the open intervals between successive
contacts, in the bounded shore coordinate. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

theorem between_limits {A : Set ℝ} (h : IsPreconnected A) {a b : ℝ}
    (ha : a ∈ closure A) (hb : b ∈ closure A) : Ioo a b ⊆ A := by
  intro x hx
  obtain ⟨u,hu,huA⟩ := mem_closure_iff.mp ha (Iio x) isOpen_Iio hx.1
  obtain ⟨v,hv,hvA⟩ := mem_closure_iff.mp hb (Ioi x) isOpen_Ioi hx.2
  exact h.ordConnected.out huA hvA ⟨le_of_lt hu,le_of_lt hv⟩

theorem open_interval_of_ends {A : Set ℝ} (h : IsPreconnected A) {a b : ℝ} (hab : a < b)
    (ha : a ∈ closure A) (hb : b ∈ closure A) (hna : a ∉ A) (hnb : b ∉ A) :
    A = Ioo a b := by
  refine Subset.antisymm (fun x hx => ⟨?_,?_⟩) (between_limits h ha hb)
  · rcases lt_trichotomy a x with hl|he|hg
    · exact hl
    · exact (hna (he.symm ▸ hx)).elim
    · exact (hna (between_limits h (subset_closure hx) hb ⟨hg,hab⟩)).elim
  · rcases lt_trichotomy x b with hl|he|hg
    · exact hl
    · exact (hnb (he ▸ hx)).elim
    · exact (hnb (between_limits h ha (subset_closure hx) ⟨hab,hg⟩)).elim

variable {c : Curve} {p : Pocket}

theorem left_limits (hp : p.ofChord c) (hs : p.side = .left) :
    c.run p.first ∈ closure p.base ∧ c.run p.last ∈ closure p.base := by
  have hsc := hp.2.2.2.2.1.1
  have hsub : Side.left.physicalRay ⊆ closure half := subset_closure.trans negative_subset
  unfold Pocket.base bank
  rw [hs,← hsc.2.1,← hsc.2.2]
  exact ⟨((hsc.1.2 _ (N9_8.realPt_mem_closure_half 0)).mono hsub).mem_closure_image
    (N14_1.zero_mem_closure_ray _),
    ((hsc.1.2 _ N17_2Chart.pole_mem).mono hsub).mem_closure_image
      (N14_1.pole_mem_closure_ray _)⟩

theorem left_base (hp : p.ofChord c) (hs : p.side = .left) : p.base ⊆ negativeShore :=
  (show p.base ⊆ Side.left.physicalRay by rw [← hs];exact hp.2.2.2.2.2.1).trans subset_closure

theorem left_contacts (hp : p.ofChord c) (hs : p.side = .left) :
    p.first ∈ contacts c ∧ p.last ∈ contacts c := by
  have he := left_limits hp hs
  have h := closure_minimal (left_base hp hs) isClosed_closure
  exact ⟨⟨⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩,h he.1⟩,
    ⟨⟨hp.1.trans hp.2.1.le,hp.2.2.1⟩,h he.2⟩⟩

theorem height_not_base (hp : p.ofChord c) (hs : p.side = .left)
    {t : ℝ} (ht : t ∈ contacts c) : heightOf (c.run t) ∉ heightOf '' p.base := by
  rintro ⟨q,hq,he⟩
  have e := height_inj (left_base hp hs hq) ht.2 he
  exact disjoint_left.1 hp.2.2.2.2.2.2.1 hq (e.symm ▸ N9_8.run_mem_trace c t)

theorem height_base (hc : Free c) (hp : p.ofChord c) (hs : p.side = .left) :
    heightOf '' p.base = Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) := by
  obtain ⟨hf,hl⟩ := left_contacts hp hs
  have hsub := (left_base hp hs).trans negative_subset
  have hcont := height_cont.mono hsub
  have hr : Side.left.ray = Iio 0 := by ext x; simp [Side.ray,Side.sign]
  have hconn : IsPreconnected Side.left.physicalRay := by
    unfold Side.physicalRay
    rw [hr]
    exact isPreconnected_Iio.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  have hb : IsPreconnected p.base := by
    unfold Pocket.base bank
    rw [hs]
    exact hconn.image _ (hp.2.2.2.2.1.1.1.2.mono (subset_closure.trans negative_subset))
  have he := left_limits hp hs
  exact open_interval_of_ends (hb.image _ hcont) (contact_order hc hf hl hp.2.1)
    (((height_cont _ (negative_subset hf.2)).mono hsub).mem_closure_image he.1)
    (((height_cont _ (negative_subset hl.2)).mono hsub).mem_closure_image he.2)
    (height_not_base hp hs hf) (height_not_base hp hs hl)

theorem gap_left (hc : Free c) (hp : p.ofChord c) (hs : p.side = .left) :
    Disjoint (Ioo p.first p.last) (contacts c) := by
  obtain ⟨hf,hl⟩ := left_contacts hp hs
  refine disjoint_left.2 fun t ht htc => height_not_base hp hs htc ?_
  rw [height_base hc hp hs]
  exact ⟨contact_order hc hf htc ht.1,contact_order hc htc hl ht.2⟩

end IGBlueprint.Lib.N3_2
