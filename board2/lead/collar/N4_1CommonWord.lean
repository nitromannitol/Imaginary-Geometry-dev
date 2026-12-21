import IGBlueprint.Lib.N4_1CommonBankImage
import IGBlueprint.Lib.N4_1PrefixReady
import IGBlueprint.Lib.N4_1WallWeights
import IGBlueprint.Lib.N14_1Cum

/-! For two matching launches, the retained image words have identical
cumulatives once their real charts use a common normalization. -/
set_option autoImplicit false
noncomputable section
open Set Finset
open scoped Classical
namespace IGBlueprint.Lib.N4_1

theorem common_image_word_law {N : Nest} {A B : Launch} {q : ℝ}
    (hq : 0<q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B)
    {L R : ℝ} (hL : L<0) (hR : 0<R) (hI : Icc L R⊆Ioo N.outer.l N.outer.r)
    {nAL nAR nBL nBR : ℕ}
    (hAL : nAL≤A.word.left.length) (hAR : nAR≤A.word.right.length)
    (hBL : nBL≤B.word.left.length) (hBR : nBR≤B.word.right.length)
    {gA gB : ℝ → ℝ}
    (hgA : StrictMonoOn gA (Icc (A.wall L) (A.wall R)))
    (hgB : StrictMonoOn gB (Icc (B.wall L) (B.wall R)))
    (hgA0 : gA 0=0) (hgB0 : gB 0=0)
    (hgcA : ContinuousOn gA (Icc (A.wall L) (A.wall R)))
    (hagree : ∀ y∈Icc L R, gA (A.wall y)=gB (B.wall y))
    (hmAL : ∀ i : Fin nAL, A.word.xL (Fin.castLE hAL i)∈Icc (A.wall L) (A.wall R))
    (hmAR : ∀ i : Fin nAR, A.word.xR (Fin.castLE hAR i)∈Icc (A.wall L) (A.wall R))
    (hmBL : ∀ i : Fin nBL, B.word.xL (Fin.castLE hBL i)∈Icc (B.wall L) (B.wall R))
    (hmBR : ∀ i : Fin nBR, B.word.xR (Fin.castLE hBR i)∈Icc (B.wall L) (B.wall R))
    (hoAL : ∀ i, i∉range (Fin.castLEEmb hAL) → A.word.xL i<A.wall L)
    (hoAR : ∀ i, i∉range (Fin.castLEEmb hAR) → A.wall R<A.word.xR i)
    (hoBL : ∀ i, i∉range (Fin.castLEEmb hBL) → B.word.xL i<B.wall L)
    (hoBR : ∀ i, i∉range (Fin.castLEEmb hBR) → B.wall R<B.word.xR i) :
    let u := prefixWord A.word hAL hAR gA
    let v := prefixWord B.word hBL hBR gB
    u.ready ∧ v.ready ∧ (∀ s r, u.cum s r=v.cum s r) ∧ chordal q u=chordal q v := by
  intro u v
  have hzero : (0:ℝ)∈Icc L R := ⟨hL.le,hR.le⟩
  have hLR := hL.trans hR
  have hleft : L∈Icc L R := ⟨le_rfl,hLR.le⟩
  have hright : R∈Icc L R := ⟨hLR.le,le_rfl⟩
  have hm (E : Launch) (hE : E.valid N) : StrictMonoOn E.wall (Icc L R) :=
    hE.2.2.2.2.2.2.2.2.1.mono (fun _ hz => Ioo_subset_Icc_self (hI hz))
  have hAL0 : A.wall L<0 := (hm A hA hleft hzero hL).trans_eq (wall_origin hA)
  have hAR0 : 0<A.wall R := (wall_origin hA).symm.trans_lt (hm A hA hzero hright hR)
  have hBL0 : B.wall L<0 := (hm B hB hleft hzero hL).trans_eq (wall_origin hB)
  have hBR0 : 0<B.wall R := (wall_origin hB).symm.trans_lt (hm B hB hzero hright hR)
  have hread (E : Launch) (hE : E.valid N) : MapsTo E.wall (Icc L R) (Icc (E.wall L) (E.wall R)) :=
    fun x hx => ⟨(hm E hE).monotoneOn hleft hx hx.1,(hm E hE).monotoneOn hx hright hx.2⟩
  have hgc : ContinuousOn (gA ∘ A.wall) (Icc L R) :=
    hgcA.comp (fun y hy => (wall_continuous hN hA (hI hy)).continuousWithinAt) (hread A hA)
  have hmonoA : StrictMonoOn (gA ∘ A.wall) (Icc L R) :=
    hgA.comp (hm A hA) (hread A hA)
  have hc0 : (gA ∘ A.wall) 0=0 := by simp [Function.comp_def,wall_origin hA,hgA0]
  have hu : u.ready := prefixWord_ready hA.1 hAL hAR hAL0 hAR0 hgA hgA0 hmAL hmAR hoAL hoAR
  have hv : v.ready := prefixWord_ready hB.1 hBL hBR hBL0 hBR0 hgB hgB0 hmBL hmBR hoBL hoBR
  have hright' : Icc (0:ℝ) R ⊆ Icc L R := fun x hx => ⟨hL.le.trans hx.1,hx.2⟩
  have hneg : ∀ y∈Icc (0:ℝ) (-L), -y∈Icc L R := fun y hy =>
    ⟨by linarith [hy.2], (neg_nonpos.2 hy.1).trans hR.le⟩
  have hmR (E : Launch) (hE : E.valid N) (y : ℝ) (hy : y∈Icc 0 R) :
      E.wall y∈Icc 0 (E.wall R) := by
    refine ⟨(wall_origin hE ▸ (hm E hE).monotoneOn hzero (hright' hy) hy.1),
      (hread E hE (hright' hy)).2⟩
  have hc (s : Side) (r : ℝ) : u.cum s r=v.cum s r := by
    by_cases hr : 0≤r
    · cases s with
      | right =>
        have hAimg (i : Fin nAR) : 0≤gA (A.word.xR (Fin.castLE hAR i)) := by
          rw [←hgA0]
          exact hgA.monotoneOn ⟨hAL0.le,hAR0.le⟩ (hmAR i) (hA.1.1.2.2.2 _)
        have hBimg (i : Fin nBR) : 0≤gB (B.word.xR (Fin.castLE hBR i)) := by
          rw [←hgB0]
          exact hgB.monotoneOn ⟨hBL0.le,hBR0.le⟩ (hmBR i) (hB.1.1.2.2.2 _)
        have he := common_bank_image (Fin.castLEEmb hAR) (Fin.castLEEmb hBR) A.word.xR A.word.ρR B.word.xR B.word.ρR
          hR.le ((hm A hA).monotoneOn.mono hright') ((hm B hB).monotoneOn.mono hright')
          (wall_origin hA) (wall_origin hB) (hgc.mono hright') hc0
          (hc0 ▸ hmonoA.monotoneOn hzero hright hR.le)
          (hgA.mono (fun y hy => ⟨hAL0.le.trans hy.1,hy.2⟩))
          (hgB.mono (fun y hy => ⟨hBL0.le.trans hy.1,hy.2⟩))
          (fun _ _ => rfl) (fun y hy => (hagree y (hright' hy)).symm)
          (fun i => ⟨hA.1.1.2.2.2 _,(hmAR i).2⟩) (fun i => ⟨hB.1.1.2.2.2 _,(hmBR i).2⟩)
          hoAR hoBR (fun y hy => (matched_right_sums hq hN hA hB hAB (hI (hright' hy)) hy.1).1) r hr
        dsimp [u,v]
        rw [prefixWord_cum_right,prefixWord_cum_right]
        simp_rw [abs_of_nonneg (hAimg _),abs_of_nonneg (hBimg _)]
        rw [← Finset.sum_filter,← Finset.sum_filter]
        convert he using 1 <;> apply Finset.sum_congr
        · ext i
          simp [Fin.coe_castLEEmb]
        · intro i hi
          rfl
        · ext i
          simp [Fin.coe_castLEEmb]
        · intro i hi
          rfl
      | left =>
        let a := fun y : ℝ => -A.wall (-y)
        let b := fun y : ℝ => -B.wall (-y)
        let c := fun y : ℝ => -(gA (A.wall (-y)))
        let fA := fun y : ℝ => -gA (-y)
        let fB := fun y : ℝ => -gB (-y)
        have hnA : MonotoneOn a (Icc 0 (-L)) := fun x hx y hy hxy =>
          neg_le_neg ((hm A hA).monotoneOn (hneg y hy) (hneg x hx) (neg_le_neg hxy))
        have hnB : MonotoneOn b (Icc 0 (-L)) := fun x hx y hy hxy =>
          neg_le_neg ((hm B hB).monotoneOn (hneg y hy) (hneg x hx) (neg_le_neg hxy))
        have ha0 : a 0=0 := by simp [a,wall_origin hA]
        have hb0 : b 0=0 := by simp [b,wall_origin hB]
        have hc0' : c 0=0 := by simp [c,wall_origin hA,hgA0]
        have hc' : ContinuousOn c (Icc 0 (-L)) := (hgc.comp continuous_neg.continuousOn hneg).neg
        have hcL : 0≤c (-L) := by
          have h := hmonoA.monotoneOn hleft hzero hL.le
          rw [hc0] at h
          simpa [c,Function.comp_def,wall_origin hA,hgA0] using neg_nonneg.mpr h
        have hFA : StrictMonoOn fA (Icc 0 (a (-L))) := by
          intro x hx y hy hxy
          apply neg_lt_neg
          apply hgA
          · exact ⟨by simpa [a] using neg_le_neg hy.2,(neg_nonpos.2 hy.1).trans hAR0.le⟩
          · exact ⟨by simpa [a] using neg_le_neg hx.2,(neg_nonpos.2 hx.1).trans hAR0.le⟩
          · exact neg_lt_neg hxy
        have hFB : StrictMonoOn fB (Icc 0 (b (-L))) := by
          intro x hx y hy hxy
          apply neg_lt_neg
          apply hgB
          · exact ⟨by simpa [b] using neg_le_neg hy.2,(neg_nonpos.2 hy.1).trans hBR0.le⟩
          · exact ⟨by simpa [b] using neg_le_neg hx.2,(neg_nonpos.2 hx.1).trans hBR0.le⟩
          · exact neg_lt_neg hxy
        have hAimg (i : Fin nAL) : gA (A.word.xL (Fin.castLE hAL i))≤0 := by
          rw [←hgA0]
          exact hgA.monotoneOn (hmAL i) ⟨hAL0.le,hAR0.le⟩ (hA.1.1.2.1 _)
        have hBimg (i : Fin nBL) : gB (B.word.xL (Fin.castLE hBL i))≤0 := by
          rw [←hgB0]
          exact hgB.monotoneOn (hmBL i) ⟨hBL0.le,hBR0.le⟩ (hB.1.1.2.1 _)
        have he := common_bank_image (Fin.castLEEmb hAL) (Fin.castLEEmb hBL)
          (fun i => -A.word.xL i) A.word.ρL (fun i => -B.word.xL i) B.word.ρL
          (neg_nonneg.2 hL.le) hnA hnB ha0 hb0 hc' hc0' hcL hFA hFB
          (fun y _ => by simp [fA,a,c]) (fun y hy => by simp [fB,b,c,hagree (-y) (hneg y hy)])
          (fun i => ⟨neg_nonneg.2 (hA.1.1.2.1 _),by simpa [a] using neg_le_neg (hmAL i).1⟩)
          (fun i => ⟨neg_nonneg.2 (hB.1.1.2.1 _),by simpa [b] using neg_le_neg (hmBL i).1⟩)
          (fun i hi => by simpa [a] using neg_lt_neg (hoAL i hi))
          (fun i hi => by simpa [b] using neg_lt_neg (hoBL i hi))
          (fun y hy => by simpa only [a,b,neg_le_neg_iff] using
            (matched_left_sums hq hN hA hB hAB (hI (hneg y hy)) (neg_nonpos.2 hy.1)).1) r hr
        dsimp [u,v]
        rw [prefixWord_cum_left,prefixWord_cum_left]
        simp_rw [abs_of_nonpos (hAimg _),abs_of_nonpos (hBimg _)]
        rw [← Finset.sum_filter,← Finset.sum_filter]
        convert he using 1 <;> apply Finset.sum_congr
        · ext i
          simp [Fin.coe_castLEEmb,fA,neg_neg]
        · intro i hi
          rfl
        · ext i
          simp [Fin.coe_castLEEmb,fB,neg_neg]
        · intro i hi
          rfl
    · have hr' := lt_of_not_ge hr
      have hzero' (w : Word) : w.cum s r=0 := by
        cases s <;> unfold Word.cum <;> simp [Word.atSide,Side.select,show ∀ a : ℝ, ¬ |a|≤r from
          fun a h => hr'.not_ge ((abs_nonneg a).trans h)]
      rw [hzero' u,hzero' v]
  exact ⟨hu,hv,hc,N14_1.chordal_eq_of_cum hq hu.1 hv.1 (fun s r _ => hc s r)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.common_image_word_law
