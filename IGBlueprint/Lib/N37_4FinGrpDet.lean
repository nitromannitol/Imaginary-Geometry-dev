import IGBlueprint.Lib.N37_4FinGrpLoc
import IGBlueprint.Lib.N37_4FinOrd

/-!
# Node 37.4, `LocalStep`: a change of the field in another face does not change the part in a face

Let the second rays `q`, `q'` be linked in all windows, with a set `K`. `resp_later`: if `K` is in faces after `C`, both rays have the same
past at each visit of `C`, so that they have the same part in `C`. `resp_earlier`: if `K` is in faces before `C` and both rays visit `C`, the
part is also the same: these faces are closed pockets when `C` opens, and `glue` gives the change of clock.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real Classical
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)
open IGBlueprint.Lib.N28_4Fin (Nice)

variable {p : Seed} {θ φ : ℝ} {U W C V : Window} {K : Set ℂ} {a q q' : Ray} {t T : ℝ} {e E E' : PlaneRay} {D₀ : Window → SlitFace}

/-- The visits of the earlier face are over at each closed visit of the later one. -/
theorem before_visit (h : Fine U q) (hd : Disjoint (points C) (points V))
    (ho : ∀ s ∈ Ray.inFace U q C, ∀ t ∈ Ray.inFace U q V, s < t) (ht : t ∈ Ray.visitTimes U q C) : ∀ s ≤ t, posAt U q s ∉ points V := by
  intro s hs hV
  have hsV : s ∈ Ray.inFace U q V := mem_inFace.2 ⟨low_alive ht.2 hs, hV⟩
  obtain ⟨x, hx, hxs⟩ := exists_below (inFace_open h) hsV
  rcases hs.eq_or_lt with rfl | hlt
  · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 ht.1 _ (inFace_open (C := V) h) hsV
    exact disjoint_left.1 hd (mem_inFace.1 hy2).2 (mem_inFace.1 hy1).2
  · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 ht.1 _ isOpen_Ioi hlt
    exact absurd (ho y hy2 s hsV) (not_lt.2 (le_of_lt hy1))

section Case2
variable (r : Rays U a) (h : Fine U q) (h' : Fine U q') {b : SlitFace} (hb : b.valid p U a) {c : ℝ × ℝ} (hc : b.opens = some c)
  (hKd : ∀ z ∈ K, ∃ (d : SlitFace) (v : ℝ × ℝ), d.valid p U a ∧ d.closes = some v ∧ v.1 ≤ c.1 ∧ v.2 ≤ c.2 ∧ z ∈ points d.C)
  (L : ∀ M ⊆ points U, IsCompact M → ∃ W, M ⊆ points W ∧ Linked p θ φ U W K a q q')
include r h h' hb hc hKd L

/-- **After the opening of the face `b` the two rays differ by a change of clock**, if `K` is in faces which are closed before. -/
theorem clk_after {t₀ t₀' : ℝ} (ht₀ : t₀ ∈ Ray.inFace U q b.C) (ht₀' : t₀' ∈ Ray.inFace U q' b.C) {w : ℝ} (hw : w ∈ Alive U q) (h0w : t₀ ≤ w) :
    Clk U b.C q q' w := by
  set T := max c.1 c.2 with hTdef
  have hpc := hb.2.1 c hc
  have hTa : T ∈ Alive U a := by
    rcases max_choice c.1 c.2 with h1 | h1 <;> rw [hTdef, h1]
    · exact hpc.1
    · exact hpc.2.1
  obtain ⟨M₁, m1, m2, m3⟩ := past_cpt r.fine r.zero hTa
  obtain ⟨M₂, m4, m5, m6⟩ := past_cpt h r.zero hw
  obtain ⟨M₃, m7, m8, m9⟩ := past_cpt h' r.zero (mem_inFace.1 ht₀').1
  obtain ⟨W, hMW, e, E, E', hn, Le, sa, sq, sq', -, hpair⟩ := L (M₁ ∪ M₂ ∪ M₃) (union_subset (union_subset m1 m4) m7) ((m2.union m5).union m8)
  have ea := same_fwd (t := T) sa fun s hs => hMW (Or.inl (Or.inl (m3 s hs)))
  have eq := same_fwd (t := w) sq fun s hs => hMW (Or.inl (Or.inr (m6 s hs)))
  have eq' := same_fwd (t := t₀') sq' fun s hs => hMW (Or.inr (m9 s hs))
  have hcT : c.1 ≤ T := le_max_left _ _
  have hcT' : c.2 ≤ T := le_max_right _ _
  have hpin := pinch_plane r.fine hn Le ea hpc hTa hcT hcT'
  have hF2 := after_ext r hb hc hTa ea
  have htrR : e.trace T ⊆ Ray.rangeAt U 0 a := by
    rintro _ (rfl | ⟨s, hs, rfl⟩)
    · exact r.range_iff.2 (Or.inl rfl)
    · exact r.range_iff.2 (Or.inr ⟨s, low_alive hTa hs, ea s hs⟩)
  have hKoff : ∀ z ∈ K, z ∉ e.trace T ∧ z ∉ e.exterior T := fun z hz => by
    obtain ⟨d, v, hd, hv, h1, h2, hzd⟩ := hKd z hz
    refine ⟨fun hz' => ?_, disjoint_left.1 (before_ext r hd hv hTa (h1.trans hcT) (h2.trans hcT') ea) hzd⟩
    obtain ⟨x, -, hdC⟩ := hd.1
    rw [hdC] at hzd
    exact (connectedComponentIn_subset _ _ hzd).2 (htrR hz')
  have hKp : ∀ z ∈ K, ∃ s₀ s₁ t₀ t₁, Pck e T s₀ s₁ t₀ t₁ ∧ lt s₁ ≤ c.1 ∧ z ∈ reg e s₀ s₁ t₀ t₁ := fun z hz => by
    obtain ⟨s₀, s₁, t₁, t₂, P, hzP⟩ := pocket Le p (hKoff z hz).1 (hKoff z hz).2
    refine ⟨s₀, s₁, t₁, t₂, P, ?_, hzP⟩
    have g1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
    have g2 : t₂ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.t0.trans_lt P.cell.tlt, P.t1⟩
    rcases max_choice c.1 c.2 with h1 | h1
    · have := P.st; rwa [hTdef, h1] at this
    · have h2 := P.tt
      rw [hTdef, h1] at h2
      have h3 : t₂ ≤ il c.2 := by rwa [← lt_strictMono.le_iff_le g2 (il_mem _), lt_il]
      have h4 : lineArc e.tipLog (il c.1) = lineArc (deck 1 ∘ e.tipLog) (il c.2) := by rw [arc_il, arc_il, hpin]; rfl
      have h5 := (contact_le_iff Le.fine.line Le.line' Le.below P.cell.s1I P.cell.t1I (il_I _) (il_I _) P.cell.closing h4).2 h3
      rwa [← lt_strictMono.le_iff_le g1 (il_mem _), lt_il] at h5
  have hKe : ∀ T', K ⊆ (e.trace T')ᶜ := fun T' x hx => by
    rintro (rfl | ⟨s, -, hs⟩)
    · exact (hKoff _ hx).1 (Or.inl rfl)
    · exact off_later Le (hKoff x hx).1 (hKoff x hx).2 s hs.symm
  obtain ⟨i, j, k1, k2, k3⟩ := hpair hKe
  obtain ⟨u, u', Φ, hu, hu', hm, hi, he⟩ := glue k1 k2 hpin hKp k3
  have xE : ∀ τ, Complex.exp ((E.addIndex i).tipLog τ) = E.η τ := fun τ => k1.new.exp τ
  have xE' : ∀ τ, Complex.exp ((E'.addIndex j).tipLog τ) = E'.η τ := fun τ => k2.new.exp τ
  have low : ∀ t ∈ Ray.inFace U q b.C, t ≤ w → u ≤ t := fun t ht htw =>
    late k1 hpin hcT hcT' hu (by rw [xE, eq t htw]; exact hF2 (mem_inFace.1 ht).2)
  have low' : ∀ t ∈ Ray.inFace U q' b.C, t ≤ t₀' → u' ≤ t := fun t ht htw =>
    late k2 hpin hcT hcT' hu' (by rw [xE', eq' t htw]; exact hF2 (mem_inFace.1 ht).2)
  have huw : u ≤ w := (low t₀ ht₀ h0w).trans h0w
  have hu0 : u' ≤ t₀' := low' t₀' ht₀' le_rfl
  have hpos : ∀ t, u ≤ t → E'.η (Φ t) = E.η t := fun t ht => by rw [← xE, ← xE', he t ht]
  have hwI : w ∈ Ici u := huw
  have himg : Φ '' Icc u w = Icc u' (Φ w) := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨t, ht, rfl⟩
      have h1 : Φ t ∈ Ici u' := hi ▸ mem_image_of_mem Φ (show t ∈ Ici u from ht.1)
      exact ⟨h1, hm.monotoneOn ht.1 hwI ht.2⟩
    · obtain ⟨t, ht, rfl⟩ : y ∈ Φ '' Ici u := hi ▸ hy.1
      exact ⟨t, ⟨ht, (hm.le_iff_le ht hwI).1 hy.2⟩, rfl⟩
  have hback : ∀ s ≤ Φ w, E'.η s ∈ points W := fun s hs => by
    rcases le_total s t₀' with h1 | h1
    · rw [eq' s h1]; exact hMW (Or.inr (m9 s h1))
    · obtain ⟨t, ht, rfl⟩ : s ∈ Φ '' Icc u w := himg ▸ ⟨hu0.trans h1, hs⟩
      rw [hpos t ht.1, eq t ht.2]; exact hMW (Or.inl (Or.inr (m6 t ht.2)))
  obtain ⟨n1, n2⟩ := same_back sq' hback
  refine ⟨Φ, u, u', Φ w, huw, hm.mono fun t ht => ht.1, himg, fun t ht => ?_, n1, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : Φ t ≤ Φ w := hm.monotoneOn ht.1 hwI ht.2
    rw [n2 _ h1, hpos t ht.1, eq t ht.2]
  · rcases le_total t w with h1 | h1
    · exact low t ht h1
    · exact huw.trans h1
  · rcases le_total t t₀' with h1 | h1
    · exact low' t ht h1
    · exact hu0.trans h1

end Case2

section Resp
variable (r : Rays U a) (h : Fine U q) (h' : Fine U q') (hD : SlitFace.decomposition p U a D₀) (hq : Passes U a q D₀)
  (hq' : Passes U a q' D₀) (hC : Face U a C)
  (L : ∀ M ⊆ points U, IsCompact M → ∃ W, M ⊆ points W ∧ Linked p θ φ U W K a q q')
include r h h' hD hq hq' hC L

/-- **A change in later faces** changes neither the visit of a face nor the part there. -/
theorem resp_later (hK : ∀ z ∈ K, ∃ V, Face U a V ∧ z ∈ points V ∧ (D₀ C).inOrder (D₀ V)) (he : Enters U q C) :
    Enters U q' C ∧ resp U q C = resp U q' C := by
  have h0 : (0 : ℂ) ∉ K := fun hx => by
    obtain ⟨V, ⟨z, -, hz⟩, h1, -⟩ := hK _ hx
    rw [hz] at h1
    exact (connectedComponentIn_subset _ _ h1).2 (r.range_iff.2 (Or.inl rfl))
  have key : ∀ {q q' : Ray}, Fine U q → Passes U a q D₀ → (∀ M ⊆ points U, IsCompact M → ∃ W, M ⊆ points W ∧ Linked p θ φ U W K a q q') →
      ∀ t ∈ Ray.visitTimes U q C, Agr U q q' t := fun {q q'} h hq L t ht => by
    obtain ⟨M, m1, m2, m3⟩ := past_cpt h r.zero ht.2
    obtain ⟨W, hMW, l⟩ := L M m1 m2
    refine agr_of_link l h0 (fun s hs => hMW (m3 s hs)) fun s hs hsK => ?_
    obtain ⟨V, hV, hzV, ho⟩ := hK _ hsK
    have hne : C ≠ V := (ord_ne hD hV ho)
    exact before_visit h (Face.disjoint hC hV hne) (hq.order C V hC hV ho) ht s hs hzV
  refine ⟨?_, resp_of_same h h' (key h hq L) (key h' hq' fun M m1 m2 => by
    obtain ⟨W, k1, k2⟩ := L M m1 m2; exact ⟨W, k1, k2.symm⟩) he⟩
  obtain ⟨t, ht⟩ := he
  obtain ⟨h1, h2⟩ := key h hq L t (inFace_visit ht)
  exact ⟨t, mem_inFace.2 ⟨h1, by rw [h2 t le_rfl]; exact (mem_inFace.1 ht).2⟩⟩

omit hq hq' in
/-- **A change in earlier faces** does not change the part in a face which both rays visit. -/
theorem resp_earlier (hK : ∀ z ∈ K, ∃ V, Face U a V ∧ z ∈ points V ∧ (D₀ V).inOrder (D₀ C)) (hne : K.Nonempty) (he : Enters U q C)
    (he' : Enters U q' C) : resp U q C = resp U q' C := by
  obtain ⟨eC, vC⟩ := (hD.1 C).1 hC
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨V₀, -, -, v₀, c, -, hc, -⟩ := hK z₀ hz₀
  have hKd : ∀ z ∈ K, ∃ (d : SlitFace) (v : ℝ × ℝ), d.valid p U a ∧ d.closes = some v ∧ v.1 ≤ c.1 ∧ v.2 ≤ c.2 ∧ z ∈ points d.C :=
    fun z hz => by
      obtain ⟨V, hV, hzV, v, c', hv, hc', hvc⟩ := hK z hz
      obtain ⟨eV, vV⟩ := (hD.1 V).1 hV
      obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
      refine ⟨D₀ V, v, vV, hv, ?_, ?_, by rw [eV]; exact hzV⟩
      · rcases hvc with rfl | hvc
        · exact le_rfl
        · exact hvc.1.le
      · rcases hvc with rfl | hvc
        · exact le_rfl
        · exact hvc.2.le
  obtain ⟨t₀, ht₀⟩ := id he
  obtain ⟨t₀', ht₀'⟩ := id he'
  rw [← eC] at ht₀ ht₀'
  refine resp_of_clk h h' he he' (fun w hw ⟨t, ht, htw⟩ => ?_) fun w hw ⟨t, ht, htw⟩ => ?_
  · rw [← eC] at ht ⊢
    exact clk_after r h h' vC hc hKd L ht ht₀' hw htw
  · rw [← eC] at ht ⊢
    exact clk_after r h' h vC hc hKd (fun M m1 m2 => by
      obtain ⟨W, k1, k2⟩ := L M m1 m2; exact ⟨W, k1, k2.symm⟩) ht ht₀ hw htw

end Resp

end IGBlueprint.Lib.N37_4Fin
