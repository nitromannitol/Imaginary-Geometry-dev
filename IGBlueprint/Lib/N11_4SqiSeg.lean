import IGBlueprint.Lib.N11_4SqiVal
import IGBlueprint.Lib.N11_4SqiOne
import IGBlueprint.Lib.N11_4TffGat

/-! # Node 11.4, the chart of a face: the interval between two strands

`seg`: `f` is a chart of a face, `x₀ < x < y`; over `x` lies a point of a strand of `a`, over `x₀` a later one, over `y` a point of a strand of `b`.
Then over `[x, y]` lie: the strand of `a` back to `N`, `N` with its turns, the strand of `b` from `N`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

variable {N C : Set Sph} {a b : ℝ → Sph} {O : Region} {f : SphereMap}

namespace Cfg
variable (G : Cfg N C a b)
include G

/-- The cut without a point of `a` off `N` and `C` is connected. -/
theorem punct {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ho : a u ∉ N ∪ C) : IsPreconnected (cut N C a b \ {a u}) := by
  have hlow : a u ∉ pt '' {z : ℂ | z.im < 0} := by
    rintro ⟨z, hz, e⟩
    exact not_le.2 hz (im_nonneg_of_mem_closure_half (e ▸ G.aSub u hu))
  obtain ⟨n, hn, hnh⟩ := G.nL
  obtain ⟨c, hc, hch⟩ := G.cL
  have nN : ∀ q ∈ N, q ≠ a u := fun q hq e => ho (Or.inl (e ▸ hq))
  have nC : ∀ q ∈ C, q ≠ a u := fun q hq e => ho (Or.inr (e ▸ hq))
  have key : Reach (a u) (N ∪ C ∪ a '' Icc 0 1 ∪ b '' Icc 0 1) := by
    rintro y (((h | h) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) hne
    · exact ⟨N, fun q hq => ⟨Or.inl (Or.inl (Or.inl hq)), nN q hq⟩, G.nCo, h, n, hn, hnh⟩
    · exact ⟨C, fun q hq => ⟨Or.inl (Or.inl (Or.inr hq)), nC q hq⟩, G.cCo, h, c, hc, hch⟩
    · rcases lt_or_gt_of_ne (fun e : w = u => hne (e ▸ rfl)) with k | k
      · refine ⟨N ∪ a '' Icc 0 w, ?_, G.nCo.union _ G.a0 ⟨0, ⟨le_rfl, hw.1⟩, rfl⟩ (isPreconnected_Icc.image _ (G.ac.mono (Icc_subset_Icc_right hw.2))),
          Or.inr ⟨w, ⟨hw.1, le_rfl⟩, rfl⟩, n, Or.inl hn, hnh⟩
        rintro q (hq | ⟨v, hv, rfl⟩)
        · exact ⟨Or.inl (Or.inl (Or.inl hq)), nN q hq⟩
        · have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hw.2⟩
          exact ⟨Or.inl (Or.inr ⟨v, hv', rfl⟩), fun e => absurd (G.ai hv' hu e) (hv.2.trans_lt k).ne⟩
      · refine ⟨C ∪ a '' Icc w 1, ?_, G.cCo.union _ G.a1 ⟨1, ⟨hw.2, le_rfl⟩, rfl⟩ (isPreconnected_Icc.image _ (G.ac.mono (Icc_subset_Icc_left hw.1))),
          Or.inr ⟨w, ⟨le_rfl, hw.2⟩, rfl⟩, c, Or.inl hc, hch⟩
        rintro q (hq | ⟨v, hv, rfl⟩)
        · exact ⟨Or.inl (Or.inl (Or.inr hq)), nC q hq⟩
        · have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hw.1.trans hv.1, hv.2⟩
          exact ⟨Or.inl (Or.inr ⟨v, hv', rfl⟩), fun e => absurd (G.ai hv' hu e) (k.trans_le hv.1).ne'⟩
    · refine ⟨N ∪ b '' Icc 0 1, ?_, G.nCo.union _ G.b0 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (isPreconnected_Icc.image _ G.bc), Or.inr ⟨w, hw, rfl⟩, n, Or.inl hn, hnh⟩
      rintro q (hq | ⟨v, hv, rfl⟩)
      · exact ⟨Or.inl (Or.inl (Or.inl hq)), nN q hq⟩
      · exact ⟨Or.inr ⟨v, hv, rfl⟩, fun e => ho (G.meet u hu v hv e.symm)⟩
  have h := punctured_preconnected hlow (fun _ : Unit => N ∪ C ∪ a '' Icc 0 1 ∪ b '' Icc 0 1) fun _ => key
  rw [iUnion_const] at h
  have e : halfᶜ ∪ (N ∪ C ∪ a '' Icc 0 1 ∪ b '' Icc 0 1) = cut N C a b := by unfold cut; simp only [union_assoc]
  rwa [e] at h

/-- **A point of `a` off `N` and `C` is seen once.** -/
theorem once (hO : IsComp (cut N C a b)ᶜ O) (hf : Extended f half O) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ho : a u ∉ N ∪ C) {y z : ℝ}
    (hy : f (realPt y) = a u) (hz : f (realPt z) = a u) : z = y := by
  have h := preimage_unique G.cut_closed hO hf (Or.inl (Or.inr ⟨u, hu, rfl⟩)) (G.punct hu ho) (line_mem z) (line_mem y) hz hy
  exact Complex.ofReal_injective (OnePoint.coe_injective h)

theorem on_cut (hO : IsComp (cut N C a b)ᶜ O) (hf : Extended f half O) (z : ℝ) : f (realPt z) ∈ cut N C a b := by
  by_contra h
  have h1 : f (realPt z) ∈ closure O := N77_3Fin.closure_eq hf ▸ mem_image_of_mem _ (line_mem z)
  obtain ⟨q, hq, rfl⟩ := hO
  exact out hf z (N11_4Tff.comp_closed G.cut_closed.isOpen_compl h1 h)

/-- **On the side of `N` lies `Ne`.** -/
theorem val (hO : IsComp (cut N C a b)ᶜ O) (hf : Extended f half O) {s₀ s₁ s s' t₀ t₁ t : ℝ} (ha : St N C a s₀ s₁) (hb : St N C b t₀ t₁)
    (hs : s ∈ Ioo s₀ s₁) (hs' : s' ∈ Ioo s s₁) (ht : t ∈ Ioo t₀ t₁) {x₀ x y : ℝ} (h0 : x₀ < x) (e0 : f (realPt x₀) = a s') (ex : f (realPt x) = a s)
    (ey : f (realPt y) = b t) {z : ℝ} (hz : z ∈ Ioo x y) : f (realPt z) ∈ Ne N C a b s₀ s t₀ t := by
  by_contra hn
  obtain ⟨B, h1, h2, h3, h4, h5⟩ := G.joined ha hb hs ht (G.on_cut hO hf z) hn
  have hcO : ∀ S ⊆ cut N C a b, Disjoint S O := fun S hS => by
    obtain ⟨q, hq, rfl⟩ := hO
    exact disjoint_left.2 fun p hp k => connectedComponentIn_subset _ _ k (hS hp)
  have i1 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨ha.lo.trans ha.lt.le, ha.hi⟩
  have i2 : s' ∈ Icc (0 : ℝ) 1 := ⟨ha.lo.trans (hs.1.trans hs'.1).le, hs'.2.le.trans ha.hi⟩
  have hp := G.piece ha hb hs ht i2 i1 ha.inC (fun w hw => by
    rw [uIcc_of_le hs'.2.le] at hw
    rcases hw.2.eq_or_lt with rfl | k
    · exact disjoint_right.1 G.disj ha.inC
    · exact fun e => ha.off w ⟨(hs.1.trans hs'.1).trans_le hw.1, k⟩ (Or.inl e)) fun k => not_le.2 hs'.1 k.2
  have hI : uIcc s' s₁ ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc i2 i1
  refine unlinked hf (A := Ne N C a b s₀ s t₀ t) (B := B ∪ a '' uIcc s' s₁) (G.Ne_closed ha hb hs ht) (G.Ne_conn ha hb hs ht) (hcO _ (Ne_cut ha hb hs ht))
    (h1.union _ (h2 ha.inC) ⟨s₁, right_mem_uIcc, rfl⟩ (isPreconnected_uIcc.image _ (G.ac.mono hI)))
    (hcO _ (union_subset h4 fun p hp => Or.inl (Or.inr (image_mono hI hp))))
    (disjoint_union_right.2 ⟨h5, hp.mono_right subset_union_right⟩) h0 hz.1 hz.2 (Or.inr ⟨s', left_mem_uIcc, e0.symm⟩)
    (ex ▸ Or.inl (Or.inr ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩)) (Or.inl h3) (ey ▸ Or.inr ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩)

omit G in
theorem _root_.IGBlueprint.Lib.N11_4Sqi.St.Ioc_off {c : ℝ → Sph} {s₀ s₁ s : ℝ} (h : St N C c s₀ s₁) (hs : s ∈ Ioo s₀ s₁) : ∀ r ∈ Ioc s₀ s, c r ∉ N ∪ C :=
  fun r hr => h.off r ⟨hr.1, hr.2.trans_lt hs.2⟩

/-- A point of the strand of `a` off `N` is not in the rest. -/
theorem rest {s₀ s₁ s t₀ t₁ t : ℝ} (ha : St N C a s₀ s₁) (hb : St N C b t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) :
    ∀ r ∈ Ioc s₀ s, a r ∉ (N ∪ tr N C a) ∪ (N ∪ tr N C b) ∪ b '' Icc t₀ t := by
  intro r hr
  have h1 := ha.Ioc_off hs r hr
  have i1 : r ∈ Icc (0 : ℝ) 1 := ha.sub hs (Ioc_subset_Icc_self hr)
  rintro (((h | ⟨r', y, t', g0, g1, g2, g3, e, m1, m2, h⟩) | (h | h)) | ⟨y, hy, e⟩)
  · exact h1 (Or.inl h)
  · obtain rfl := G.ai ⟨g0.trans g1, g2.trans g3⟩ i1 e
    -- the turn would run beyond the end of the strand
    have k : t' < s₁ := not_le.1 fun k => h s₁ ⟨g1.trans (hr.2.trans hs.2.le), k⟩ ha.inC
    exact ha.off t' ⟨hr.1.trans_le g2, k⟩ (Or.inl m2)
  · exact h1 (Or.inl h)
  · obtain ⟨y, hy, e⟩ := tr_sub b h
    exact h1 (G.meet r i1 y hy e.symm)
  · exact h1 (G.meet r i1 y (hb.sub ht hy) e.symm)

/-- **The interval between two strands.** -/
theorem seg (hO : IsComp (cut N C a b)ᶜ O) (hf : Extended f half O) {s₀ s₁ s s' t₀ t₁ t : ℝ} (ha : St N C a s₀ s₁) (hb : St N C b t₀ t₁)
    (hs : s ∈ Ioo s₀ s₁) (hs' : s' ∈ Ioo s s₁) (ht : t ∈ Ioo t₀ t₁) {x₀ x y : ℝ} (h0 : x₀ < x) (hxy : x < y) (e0 : f (realPt x₀) = a s')
    (ex : f (realPt x) = a s) (ey : f (realPt y) = b t) :
    ∃ q₁ q₂ : ℝ, x < q₁ ∧ q₁ ≤ q₂ ∧ q₂ < y ∧ f (realPt q₁) = a s₀ ∧ f (realPt q₂) = b t₀ ∧ (∀ z ∈ Ico x q₁, f (realPt z) ∈ a '' Ioc s₀ s) ∧
      (∀ z ∈ Ioc q₂ y, f (realPt z) ∈ b '' Ioc t₀ t) ∧ ∀ z ∈ Icc q₁ q₂, f (realPt z) ∈ N ∪ tr N C a ∪ tr N C b := by
  have hNe : ∀ z ∈ Icc x y, f (realPt z) ∈ Ne N C a b s₀ s t₀ t := fun z hz => by
    rcases hz.1.eq_or_lt with rfl | k
    · exact ex ▸ Or.inl (Or.inr ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩)
    rcases hz.2.eq_or_lt with rfl | k'
    · exact ey ▸ Or.inr ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩
    exact G.val hO hf ha hb hs hs' ht h0 e0 ex ey ⟨k, k'⟩
  have hg : ContinuousOn (fun z : ℝ => f (realPt z)) (Icc x y) :=
    hf.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun z _ => line_mem z
  have la : ∀ r ∈ Icc s₀ s, a r ∈ a '' Ioc s₀ s ∨ a r ∈ N := fun r hr => hr.1.eq_or_lt.elim (fun e => Or.inr (e ▸ ha.inN)) fun k => Or.inl ⟨r, ⟨k, hr.2⟩, rfl⟩
  have lb : ∀ r ∈ Icc t₀ t, b r ∈ b '' Ioc t₀ t ∨ b r ∈ N := fun r hr => hr.1.eq_or_lt.elim (fun e => Or.inr (e ▸ hb.inN)) fun k => Or.inl ⟨r, ⟨k, hr.2⟩, rfl⟩
  have sa : Icc s₀ s ⊆ Icc (0 : ℝ) 1 := ha.sub hs
  have sb : Icc t₀ t ⊆ Icc (0 : ℝ) 1 := hb.sub ht
  have hT := G.tr_closed.union G.swap.tr_closed
  have ra := G.rest ha hb hs ht
  have rb := G.swap.rest hb ha ht hs
  have oa : ∀ z ∈ Icc x y, ∀ z' ∈ Icc x y, f (realPt z) ∈ a '' Ioc s₀ s → f (realPt z') = f (realPt z) → z' = z := by
    rintro z - z' - ⟨r, hr, e⟩ e'
    exact G.once hO hf (sa (Ioc_subset_Icc_self hr)) (ha.Ioc_off hs r hr) e.symm (e'.trans e.symm)
  have ob : ∀ z ∈ Icc x y, ∀ z' ∈ Icc x y, f (realPt z) ∈ b '' Ioc t₀ t → f (realPt z') = f (realPt z) → z' = z := by
    rintro z - z' - ⟨r, hr, e⟩ e'
    exact G.swap.once (cut_swap (N := N) ▸ hO) hf (sb (Ioc_subset_Icc_self hr)) (hb.Ioc_off ht r hr) e.symm (e'.trans e.symm)
  obtain ⟨q₁, hq₁, a1, a2, a3⟩ := run (g := fun z => f (realPt z)) hxy.le hg hs.1.le (G.ac.mono sa) (G.ai.mono sa)
    (hT.union (isCompact_Icc.image_of_continuousOn (G.bc.mono sb)).isClosed) ra (fun z hz => by
      rcases hNe z hz with (h | ⟨r, hr, e⟩) | h
      · exact Or.inl (Or.inl h)
      · exact (la r hr).elim (fun k => Or.inr (e ▸ k)) fun k => Or.inl (Or.inl (Or.inl (Or.inl (e ▸ k))))
      · exact Or.inl (Or.inr h)) ⟨s, ⟨hs.1, le_rfl⟩, ex.symm⟩ ex (Or.inr ⟨t, ⟨ht.1.le, le_rfl⟩, ey.symm⟩) oa
  obtain ⟨q₂, hq₂, b1, b2, b3⟩ := run' (g := fun z => f (realPt z)) hxy.le hg ht.1.le (G.bc.mono sb) (G.bi.mono sb)
    ((G.swap.tr_closed.union G.tr_closed).union (isCompact_Icc.image_of_continuousOn (G.ac.mono sa)).isClosed) rb (fun z hz => by
      rcases hNe z hz with (h | h) | ⟨r, hr, e⟩
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inl (Or.inr h)
      · exact (lb r hr).elim (fun k => Or.inr (e ▸ k)) fun k => Or.inl (Or.inl (Or.inl (Or.inl (e ▸ k))))) ⟨t, ⟨ht.1, le_rfl⟩, ey.symm⟩ ey
    (Or.inr ⟨s, ⟨hs.1.le, le_rfl⟩, ex.symm⟩) ob
  refine ⟨q₁, q₂, hq₁.1, not_lt.1 fun k => ?_, hq₂.2, a1, b1, a2, b2, fun z hz => ?_⟩
  · have h1 := a2 ((q₂ + q₁) / 2) ⟨by linarith [hq₂.1], by linarith⟩
    obtain ⟨r, hr, e⟩ := b2 ((q₂ + q₁) / 2) ⟨by linarith, by linarith [hq₁.2]⟩
    exact rb r hr (Or.inr (e ▸ image_mono Ioc_subset_Icc_self h1))
  · rcases a3 z ⟨hz.1, hz.2.trans hq₂.2.le⟩ with ((h | h) | (h | h)) | ⟨r, hr, e⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · rcases lb r hr with ⟨r', hr', e'⟩ | k
      · exact absurd (b3 z ⟨hq₁.1.le.trans hz.1, hz.2⟩) (by rw [show f (realPt z) = b r' from e.symm.trans e'.symm]; exact rb r' hr')
      · exact Or.inl (Or.inl (show f (realPt z) ∈ N from e ▸ k))

end Cfg

end IGBlueprint.Lib.N11_4Sqi
