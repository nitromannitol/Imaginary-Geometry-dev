import IGBlueprint.Lib.N37_4FinVal

/-!
# Node 37.4: the decomposition of the domain by the first ray

`Rays.of_valid_none`: a valid face without a closing is the last one, and its opening is the last pinch. `Rays.exists_valid`: each component is
a valid face. `Rays.order`: two different valid faces are ordered. `Rays.decomposition`: the first clause of `FaceStep`; `Rays.closes_ne`: the
second one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin

variable {e : PlaneRay} {T s₀ s₁ t₀ t₁ : ℝ} {z : ℂ} {U : Window} {a : Ray} {p : Seed} {d b : SlitFace}

namespace Rays
variable (r : Rays U a)
include r

omit r in
theorem exists_two {t s : ℝ} (ht : t ∈ Alive U a) (hs : s ∈ Alive U a) : ∃ T ∈ Alive U a, t ≤ T ∧ s ≤ T := by
  rcases le_total t s with h | h
  · exact ⟨s, hs, h, le_rfl⟩
  · exact ⟨t, ht, le_rfl, h⟩

omit r in
theorem face_ne (hd : d.valid p U a) : (points d.C).Nonempty := by
  obtain ⟨⟨z, hz, h⟩, -⟩ := hd
  exact ⟨z, h ▸ mem_connectedComponentIn hz⟩

omit r in
/-- **A valid face without a closing**, with the last pinch as opening. -/
theorem of_valid_none (hd : d.valid p U a) (hv : d.closes = none) (m : Mate U a T e)
    (hT : ∀ v, pinchAt U a v → v.1 ≤ T ∧ v.2 ≤ T) :
    points d.C = Out U a ∧ ∃ s₀ t₀, Lst e T s₀ t₀ ∧ d.opens = opn s₀ t₀ := by
  obtain ⟨-, k1, -, k3, k4⟩ := hd
  refine ⟨k4 hv, ?_⟩
  obtain ⟨s₀, t₀, L⟩ := m.ln.last T
  refine ⟨s₀, t₀, L, ?_⟩
  have hbt : ∀ (e' : Side) (x : ℝ), ∀ w, d.closes = some w → x < SlitFace.time e' w := fun _ _ w hw => by rw [hv] at hw; simp at hw
  have hlast : s₀ ≠ 0 → s₀ ∈ Ioo (0 : ℝ) 1 ∧ t₀ ∈ Ioo (0 : ℝ) 1 ∧ pinchAt U a (lt s₀, lt t₀) := fun h0 => by
    have hs : 0 < s₀ := L.s0.1.lt_of_ne' h0
    have ht : 0 < t₀ := L.t0.1.lt_of_ne' fun h' => h0 ((L.zero_iff m.ln).2 h')
    exact ⟨⟨hs, L.s0.2⟩, ⟨ht, L.t0.2⟩, (m.pinch_iff ⟨hs, L.s0.2⟩ ⟨ht, L.t0.2⟩ (L.st hs) (L.tt ht)).2 L.hit⟩
  rcases ho : d.opens with _ | ⟨u1, u2⟩
  · by_cases h0 : s₀ = 0
    · exact (ite_eq_left h0).symm
    · exact absurd ⟨_, (hlast h0).2.2, ⟨fun u hu => by rw [ho] at hu; simp at hu, hbt _ _⟩, ⟨fun u hu => by rw [ho] at hu; simp at hu,
        hbt _ _⟩⟩ k3
  · obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u1
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt u2
    have hp := k1 _ ho
    obtain ⟨hsT, htT⟩ := hT _ hp
    have hc := (m.pinch_iff hs ht hsT htT).1 hp
    obtain ⟨h1, h2⟩ := L.max s hs t ht hsT htT hc
    obtain ⟨hs0, ht0, hp0⟩ := hlast (hs.1.trans_le h1).ne'
    have h3 : s = s₀ := by
      by_contra hne
      have h4 : s < s₀ := lt_of_le_of_ne h1 hne
      have h5 : t < t₀ := contact_lt m.ln.fine.line m.ln.line' m.ln.below (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
        (Ioo_subset_Icc_self hs0) (Ioo_subset_Icc_self ht0) hc L.hit h4
      refine k3 ⟨_, hp0, ⟨fun u hu => ?_, hbt _ _⟩, ⟨fun u hu => ?_, hbt _ _⟩⟩
      · obtain rfl := Option.some.inj (ho.symm.trans hu)
        simpa [SlitFace.time, Side.select] using (lt_lt_iff hs hs0).2 h4
      · obtain rfl := Option.some.inj (ho.symm.trans hu)
        simpa [SlitFace.time, Side.select] using (lt_lt_iff ht ht0).2 h5
    subst h3
    have h4 : t = t₀ := lineArc_injOn m.ln.line' (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht0) (hc.symm.trans L.hit)
    subst h4
    exact (ite_eq_right hs.1.ne').symm

/-- **Each component is a valid face.** -/
theorem exists_valid (p : Seed) {C : Window} (hC : Face U a C) : ∃ d : SlitFace, d.C = C ∧ d.valid p U a := by
  obtain ⟨z, hz, hCz⟩ := hC
  by_cases hout : z ∈ Out U a
  · obtain ⟨o, ho⟩ := r.valid_out p hout (hCz.trans (r.comp_out hout))
    exact ⟨_, rfl, ho⟩
  · obtain ⟨s, hs, hsz⟩ : ∃ s, Ray.live U a s ∧ z ∉ (Ray.atClock U a s).exterior s := by
      by_contra! h; exact hout ⟨hz.1, h⟩
    obtain ⟨e, m⟩ := r.mate s hs
    rw [r.clock_ext m le_rfl] at hsz
    obtain ⟨s₀, s₁, t₀, t₁, P, hzP⟩ := pocket m.ln p (fun h => hz.2 (r.trace_range m h)) hsz
    have h1 : points C = reg e s₀ s₁ t₀ t₁ ∩ points U := hCz.trans (r.comp m P ⟨hzP, hz.1⟩)
    exact ⟨_, rfl, r.valid m P p h1 ⟨z, h1 ▸ ⟨hzP, hz.1⟩⟩⟩

/-- **The last face is not inside the domain.** -/
theorem closes_ne (hd : d.valid p U a) (hi : insideCompactly d.C U) : d.closes ≠ none := by
  intro hv
  have h1 : points d.C = Out U a := hd.2.2.2.2 hv
  obtain ⟨z, hz⟩ := face_ne hd
  refine r.out_not_inside (z := z) (by rw [← h1]; exact hz) ?_
  rw [← h1]; exact hi

/-- **Two different valid faces are ordered.** -/
theorem order (hd : d.valid p U a) (hb : b.valid p U a) (hne : points d.C ≠ points b.C) : d.inOrder b ∨ b.inOrder d := by
  have key : ∀ {d b : SlitFace}, d.valid p U a → b.valid p U a → ∀ v, d.closes = some v → b.closes = none → d.inOrder b := by
    intro d b hd hb v hv hbn
    obtain ⟨z, hz⟩ := face_ne hb
    have hbC : points b.C = Out U a := hb.2.2.2.2 hbn
    have hzo : z ∈ Out U a := by rw [← hbC]; exact hz
    obtain ⟨T, hT, h1⟩ := r.no_late hzo
    obtain ⟨e, m⟩ := r.mate T hT
    obtain ⟨-, s₀, t₀, L, ho⟩ := of_valid_none hb hbn m h1
    have hp := (hd.2.2.1 v hv).1
    obtain ⟨h2, h3⟩ := h1 v hp
    obtain ⟨s₀', s₁', t₀', t₁', P, -, rfl, -⟩ := r.of_valid hd hv m h2 h3
    have hs1 : s₁' ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
    have ht1 : t₁' ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.t0.trans_lt P.cell.tlt, P.t1⟩
    obtain ⟨h4, h5⟩ := L.max _ hs1 _ ht1 h2 h3 P.cell.closing
    have hs0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨hs1.1.trans_le h4, L.s0.2⟩
    have ht0 : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨ht1.1.trans_le h5, L.t0.2⟩
    refine ⟨_, (lt s₀, lt t₀), hv, by rw [ho]; exact ite_eq_right hs0.1.ne', ?_⟩
    rcases h4.eq_or_lt with h6 | h6
    · subst h6
      have h7 : t₁' = t₀ := lineArc_injOn m.ln.line' (Ioo_subset_Icc_self ht1) (Ioo_subset_Icc_self ht0) (P.cell.closing.symm.trans L.hit)
      exact Or.inl (by rw [h7])
    · refine Or.inr ⟨(lt_lt_iff hs1 hs0).2 h6, (lt_lt_iff ht1 ht0).2 ?_⟩
      exact contact_lt m.ln.fine.line m.ln.line' m.ln.below (Ioo_subset_Icc_self hs1) (Ioo_subset_Icc_self ht1) (Ioo_subset_Icc_self hs0)
        (Ioo_subset_Icc_self ht0) P.cell.closing L.hit h6
  rcases hv : d.closes with _ | v
  · rcases hw : b.closes with _ | w
    · exact absurd ((hd.2.2.2.2 hv : points d.C = _).trans (hb.2.2.2.2 hw : points b.C = _).symm) hne
    · exact Or.inr (key hb hd w hw hv)
  · rcases hw : b.closes with _ | w
    · exact Or.inl (key hd hb v hv hw)
    · obtain ⟨p1, p2, -⟩ := (hd.2.2.1 v hv).1
      obtain ⟨q1, q2, -⟩ := (hb.2.2.1 w hw).1
      obtain ⟨T₁, hT₁, a1, a2⟩ := exists_two p1 p2
      obtain ⟨T₂, hT₂, b1, b2⟩ := exists_two q1 q2
      obtain ⟨T, hT, c1, c2⟩ := exists_two hT₁ hT₂
      obtain ⟨e, m⟩ := r.mate T hT
      obtain ⟨s₀, s₁, t₀, t₁, P, ho, hv', hC⟩ := r.of_valid hd hv m (a1.trans c1) (a2.trans c1)
      obtain ⟨s₀', s₁', t₀', t₁', P', ho', hw', hC'⟩ := r.of_valid hb hw m (b1.trans c2) (b2.trans c2)
      have step : ∀ {d b : SlitFace} {v : ℝ × ℝ} {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : ℝ}, Pck e T s₀ s₁ t₀ t₁ → Pck e T s₀' s₁' t₀' t₁' →
          d.closes = some v → v = (lt s₁, lt t₁) → b.opens = opn s₀' t₀' → s₁ ≤ s₀' → d.inOrder b := by
        intro d b v s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' P P' hv hv' ho' hle
        have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
        have ht1 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.t0.trans_lt P.cell.tlt, P.t1⟩
        obtain ⟨hs0, ht0, -⟩ := P'.pinch₀ m.ln (hs1.1.trans_le hle).ne'
        refine ⟨_, (lt s₀', lt t₀'), hv, by rw [ho']; exact ite_eq_right hs0.1.ne', ?_⟩
        rw [hv']
        rcases hle.eq_or_lt with h6 | h6
        · subst h6
          have h7 : t₁ = t₀' := lineArc_injOn m.ln.line' (Ioo_subset_Icc_self ht1) (Ioo_subset_Icc_self ht0)
            (P.cell.closing.symm.trans P'.cell.opening)
          exact Or.inl (by rw [h7])
        · refine Or.inr ⟨(lt_lt_iff hs1 hs0).2 h6, (lt_lt_iff ht1 ht0).2 ?_⟩
          exact contact_lt m.ln.fine.line m.ln.line' m.ln.below (Ioo_subset_Icc_self hs1) (Ioo_subset_Icc_self ht1)
            (Ioo_subset_Icc_self hs0) (Ioo_subset_Icc_self ht0) P.cell.closing P'.cell.opening h6
      rcases le_or_gt s₁ s₀' with h1 | h1
      · exact Or.inl (step P P' hv hv' ho' h1)
      · rcases le_or_gt s₁' s₀ with h2 | h2
        · exact Or.inr (step P' P hw hw' ho h2)
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := P.cell.eq_of_overlap m.ln.line' P'.cell h1 h2
          exact absurd (hC.trans hC'.symm) hne

/-- **The decomposition of the domain.** -/
theorem decomposition (p : Seed) : ∃ D₀, SlitFace.decomposition p U a D₀ := by
  classical
  choose f hf1 hf2 using fun C : {C : Window // Face U a C} => r.exists_valid p C.2
  refine ⟨fun C => if h : Face U a C then f ⟨C, h⟩ else default, fun C => ⟨fun h => ?_, fun h => ?_⟩, fun C B hC hB hne => ?_⟩
  · have h : Face U a C := h
    simp only [h, dite_true]
    exact ⟨hf1 _, hf2 _⟩
  · have h1 := h.2.1
    rw [h.1] at h1
    exact h1
  · have hC : Face U a C := hC
    have hB : Face U a B := hB
    simp only [hC, hB, dite_true]
    refine r.order (hf2 _) (hf2 _) fun h => hne ?_
    rw [hf1, hf1] at h
    exact TopologicalSpace.Opens.ext h

end Rays
end IGBlueprint.Lib.N37_4Fin
