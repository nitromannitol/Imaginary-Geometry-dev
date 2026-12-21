import IGBlueprint.Lib.N23_1FrontierSeparator

/-! Q011 B. The injective boundary traversal between two attachments
must traverse the intervening real segment in increasing order. -/

set_option autoImplicit false
noncomputable section
open Set Topology

namespace IGBlueprint.Lib.N28_1BankSegment

open N23_1

/-- The first attachment is read by the current force. Connectedness
forces a unique later visit to the second attachment, and simplicity
forces the arc between them to be exactly the real segment. -/
theorem real_segment_after_force {G : ℝ→ℂ} {f e a b : ℝ} (hfe : f<e) (hab : a<b)
    (hc : ContinuousOn G (Icc f e)) (hi : InjOn G (Icc f e))
    {A C : Set ℂ} (hA : IsClosed A) (hC : IsClosed C)
    (hcover : MapsTo G (Icc f e) (A ∪ (Complex.ofReal '' Icc a b) ∪ C))
    (hleft : A∩((Complex.ofReal '' Icc a b)∪C)⊆{(a:ℂ)})
    (hright : (A∪(Complex.ofReal '' Icc a b))∩C⊆{(b:ℂ)})
    (hforce : G f=(a:ℂ)) (hend : G e∈C) (hendb : G e≠(b:ℂ)) :
    ∃ v ∈ Ioo f e,G v=(b:ℂ) ∧
      MapsTo G (Icc f v) (Complex.ofReal '' Icc a b) ∧
      StrictMonoOn (fun t=>(G t).re) (Icc f v) ∧
      (fun t=>(G t).re) '' Icc f v=Icc a b := by
  let B := Complex.ofReal '' Icc a b
  have hB : IsClosed B := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hfB : G f∈B := ⟨a,⟨le_rfl,hab.le⟩,hforce.symm⟩
  have hpre := isPreconnected_Icc.image G hc
  obtain ⟨z,⟨v,hv,rfl⟩,hz⟩ := isPreconnected_closed_iff.1 hpre (A∪B) C
    (hA.union hB) hC (image_subset_iff.2 hcover)
    ⟨G f,⟨f,⟨le_rfl,hfe.le⟩,rfl⟩,Or.inr hfB⟩
    ⟨G e,⟨e,⟨hfe.le,le_rfl⟩,rfl⟩,hend⟩
  have hvB : G v=(b:ℂ) := hright hz
  have hfV : f<v := lt_of_le_of_ne hv.1 (fun h=>hab.ne (Complex.ofReal_injective (by rw [←hforce,h,hvB])))
  have hvE : v<e := lt_of_le_of_ne hv.2 (fun h=>hendb (h ▸ hvB))
  have hbefore := frontier_before_separator hfV hv.2 hc hi (hA.union hB) hC hcover
    (by rw [hvB];exact hright) (Or.inr hfB)
  have hAavoid : ∀ x∈Ioc f e,G x∉A := by
    have hmap : MapsTo G (Icc f e) (A∪(B∪C)) := by
      rw [←union_assoc];exact hcover
    have hsep := frontier_after_separator le_rfl hfe hc hi hA (hB.union hC) hmap
      (by rw [hforce];exact hleft) (Or.inr hend)
    exact fun x hx=>(hsep hx).2
  have hmid : MapsTo G (Icc f v) B := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl|hxf
    · exact hfB
    rcases eq_or_lt_of_le hx.2 with rfl|hxv
    · exact ⟨b,⟨hab.le,le_rfl⟩,hvB.symm⟩
    exact (hbefore ⟨hxf.le,hxv⟩).1.resolve_left (hAavoid x ⟨hxf,hx.2.trans hv.2⟩)
  have hreal (x : ℝ) (hx : x∈Icc f v) : ((G x).re:ℂ)=G x := by
    obtain ⟨z,hz,he⟩ := hmid hx
    rw [←he,Complex.ofReal_re]
  have hci : ContinuousOn (fun t=>(G t).re) (Icc f v) :=
    Complex.continuous_re.comp_continuousOn (hc.mono (Icc_subset_Icc_right hv.2))
  have hii : InjOn (fun t=>(G t).re) (Icc f v) := by
    intro x hx y hy he
    apply hi ⟨hx.1,hx.2.trans hv.2⟩ ⟨hy.1,hy.2.trans hv.2⟩
    change (G x).re=(G y).re at he
    rw [←hreal x hx,←hreal y hy,he]
  have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc hfV.le
    (show (G f).re≤(G v).re by simpa [hforce,hvB] using hab.le) hci hii
  refine ⟨v,⟨hfV,hvE⟩,hvB,hmid,hmono,subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,he⟩ := hmid hx
    change (G x).re∈Icc a b
    rwa [←he,Complex.ofReal_re]
  · rw [←show (G f).re=a by simp [hforce],←show (G v).re=b by simp [hvB]]
    exact intermediate_value_Icc hfV.le hci

end IGBlueprint.Lib.N28_1BankSegment

#print axioms IGBlueprint.Lib.N28_1BankSegment.real_segment_after_force
