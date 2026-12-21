import IGBlueprint.Lib.N4_1CommonInitialChart
import IGBlueprint.Lib.N4_1CommonWord
import IGBlueprint.Lib.N4_1RetainedLabels

/-! The two actual buffered launches have a common reference chordal
law in the normalized passive-target coordinate. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Classical
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem common_target_words_data {N : Nest} {A B : Launch} {q : ℝ}
    (hq : 0<q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l<L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hmL : A.wall L∉A.word.marks ∧ B.wall L∉B.word.marks)
    (hmR : A.wall R∉A.word.marks ∧ B.wall R∉B.word.marks)
    {φ ψ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hF : IsHPHull (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hψ : IsMapOut (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) ψ) :
    ∃ (c : ℝ) (nAL nAR nBL nBR : ℕ) (hAL : nAL≤A.word.left.length) (hAR : nAR≤A.word.right.length)
      (hBL : nBL≤B.word.left.length) (hBR : nBR≤B.word.right.length),
      0<c ∧
      let u := prefixWord A.word hAL hAR (initialRealChart (A.wall x) φ)
      let v := prefixWord B.word hBL hBR (fun y => initialRealChart (B.wall x) ψ y/c)
      u.ready ∧ v.ready ∧ (∀ s r,u.cum s r=v.cum s r) ∧ chordal q u=chordal q v ∧
      (∀ i : Fin nAL, A.word.xL (Fin.castLE hAL i)∈Ioo (A.wall L) (A.wall R)) ∧
      (∀ i : Fin nAR, A.word.xR (Fin.castLE hAR i)∈Ioo (A.wall L) (A.wall R)) ∧
      (∀ i : Fin nBL, B.word.xL (Fin.castLE hBL i)∈Ioo (B.wall L) (B.wall R)) ∧
      (∀ i : Fin nBR, B.word.xR (Fin.castLE hBR i)∈Ioo (B.wall L) (B.wall R)) ∧
      (∀ i, i∉range (Fin.castLEEmb hAL) → A.word.xL i<A.wall L) ∧
      (∀ i, i∉range (Fin.castLEEmb hAR) → A.wall R<A.word.xR i) ∧
      (∀ i, i∉range (Fin.castLEEmb hBL) → B.word.xL i<B.wall L) ∧
      (∀ i, i∉range (Fin.castLEEmb hBR) → B.wall R<B.word.xR i) ∧
      (∀ z∈closure (points N.inner.inside), targetInitialChart (B.wall x) ψ (localCoord B.embed z)=
        (c:ℂ)*targetInitialChart (A.wall x) φ (localCoord A.embed z)) := by
  obtain ⟨c,hc,hagree,hchart⟩ := common_initial_chart hN hA hB hx hL.le hLi hRi hRx hE hF hφ hψ
  obtain ⟨ha,halr,hara,_,_,_,_,_,hclearA⟩ := launch_initial_chart_data hN hA hx hL.le hLi hRi hRx
  obtain ⟨hb,hblr,hbra,_,_,_,_,_,hclearB⟩ := launch_initial_chart_data hN hB hx hL.le hLi hRi hRx
  obtain ⟨hgcA,hgmA⟩ := initialRealChart_order ha halr hara hE hφ hclearA
  obtain ⟨hgcB,hgmB⟩ := initialRealChart_order hb hblr hbra hF hψ hclearB
  have hL0 : L<0 := hLi.trans hN.1.1
  have hR0 : 0<R := hN.1.2.1.trans hRi
  have hI : Icc L R⊆Ioo N.outer.l N.outer.r := fun y hy =>
    ⟨(hN.2.2.2.2.1.trans hL).trans_le hy.1,hy.2.trans_lt (hRx.trans (hx.2.trans hN.2.2.2.2.2.1))⟩
  have hleft (E : Launch) (hE : E.valid N) : E.wall L<0 := by
    rw [← wall_origin hE]
    exact hE.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self (hI ⟨le_rfl,(hL0.trans hR0).le⟩))
      (Ioo_subset_Icc_self (hI ⟨hL0.le,hR0.le⟩)) hL0
  have hright (E : Launch) (hE : E.valid N) : 0<E.wall R := by
    rw [← wall_origin hE]
    exact hE.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self (hI ⟨hL0.le,hR0.le⟩))
      (Ioo_subset_Icc_self (hI ⟨(hL0.trans hR0).le,le_rfl⟩)) hR0
  obtain ⟨nAL,nAR,hAL,hAR,hmAL,hmAR,hoAL,hoAR⟩ :=
    exists_retained_labels hA.1.1 (hleft A hA) (hright A hA) hmL.1 hmR.1
  obtain ⟨nBL,nBR,hBL,hBR,hmBL,hmBR,hoBL,hoBR⟩ :=
    exists_retained_labels hB.1.1 (hleft B hB) (hright B hB) hmL.2 hmR.2
  let gA := initialRealChart (A.wall x) φ
  let gB := fun y => initialRealChart (B.wall x) ψ y/c
  have hgmB' : StrictMonoOn gB (Icc (B.wall L) (B.wall R)) :=
    fun i hi j hj hij => div_lt_div_of_pos_right (hgmB hi hj hij) hc
  obtain ⟨hu,hv,hcum,hlaw⟩ := common_image_word_law hq hN hA hB hAB hL0 hR0 hI hAL hAR hBL hBR
    hgmA hgmB' (initialRealChart_zero _ _) (by simp [gB]) hgcA
    (fun y hy => (hagree y hy).symm)
    (fun i => Ioo_subset_Icc_self (hmAL i)) (fun i => Ioo_subset_Icc_self (hmAR i))
    (fun i => Ioo_subset_Icc_self (hmBL i)) (fun i => Ioo_subset_Icc_self (hmBR i))
    hoAL hoAR hoBL hoBR
  exact ⟨c,nAL,nAR,nBL,nBR,hAL,hAR,hBL,hBR,hc,hu,hv,hcum,hlaw,hmAL,hmAR,hmBL,hmBR,hoAL,hoAR,hoBL,hoBR,hchart⟩

theorem common_target_words_wrapper_trial {N : Nest} {A B : Launch} {q : ℝ}
    (hq : 0<q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l<L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hmL : A.wall L∉A.word.marks ∧ B.wall L∉B.word.marks)
    (hmR : A.wall R∉A.word.marks ∧ B.wall R∉B.word.marks)
    {φ ψ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hF : IsHPHull (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hψ : IsMapOut (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) ψ) :
    ∃ (c : ℝ) (nAL nAR nBL nBR : ℕ) (hAL : nAL≤A.word.left.length) (hAR : nAR≤A.word.right.length)
      (hBL : nBL≤B.word.left.length) (hBR : nBR≤B.word.right.length),
      0<c ∧
      let u := prefixWord A.word hAL hAR (initialRealChart (A.wall x) φ)
      let v := prefixWord B.word hBL hBR (fun y => initialRealChart (B.wall x) ψ y/c)
      u.ready ∧ v.ready ∧ chordal q u=chordal q v ∧
      (∀ i : Fin nAL, A.word.xL (Fin.castLE hAL i)∈Ioo (A.wall L) (A.wall R)) ∧
      (∀ i : Fin nAR, A.word.xR (Fin.castLE hAR i)∈Ioo (A.wall L) (A.wall R)) ∧
      (∀ i : Fin nBL, B.word.xL (Fin.castLE hBL i)∈Ioo (B.wall L) (B.wall R)) ∧
      (∀ i : Fin nBR, B.word.xR (Fin.castLE hBR i)∈Ioo (B.wall L) (B.wall R)) ∧
      (∀ i, i∉range (Fin.castLEEmb hAL) → A.word.xL i<A.wall L) ∧
      (∀ i, i∉range (Fin.castLEEmb hAR) → A.wall R<A.word.xR i) ∧
      (∀ i, i∉range (Fin.castLEEmb hBL) → B.word.xL i<B.wall L) ∧
      (∀ i, i∉range (Fin.castLEEmb hBR) → B.wall R<B.word.xR i) ∧
      (∀ z∈closure (points N.inner.inside), targetInitialChart (B.wall x) ψ (localCoord B.embed z)=
        (c:ℂ)*targetInitialChart (A.wall x) φ (localCoord A.embed z)) := by
  obtain ⟨c,nAL,nAR,nBL,nBR,hAL,hAR,hBL,hBR,hc,hu,hv,_,hlaw,hmAL,hmAR,hmBL,hmBR,hoAL,hoAR,hoBL,hoBR,hchart⟩ :=
    common_target_words_data hq hN hA hB hAB hx hL hLi hRi hRx hmL hmR hE hF hφ hψ
  exact ⟨c,nAL,nAR,nBL,nBR,hAL,hAR,hBL,hBR,hc,hu,hv,hlaw,hmAL,hmAR,hmBL,hmBR,hoAL,hoAR,hoBL,hoBR,hchart⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.common_target_words_data
