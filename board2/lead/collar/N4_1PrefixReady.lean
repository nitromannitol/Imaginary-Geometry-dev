import IGBlueprint.Lib.N4_1PrefixWord

/-! The initial continuation threshold is preserved by retaining
the nearby labels and using an injective real chart fixing zero. -/
set_option autoImplicit false
noncomputable section
open Set
open InteractingSLE
namespace IGBlueprint.Lib.N4_1

theorem prefixWord_ready {w : Word} (hw : w.ready) {nL nR : ℕ}
    (hL : nL≤w.left.length) (hR : nR≤w.right.length) {g : ℝ → ℝ}
    {l r : ℝ} (hl : l<0) (hr : 0<r) (hg : StrictMonoOn g (Icc l r)) (hg0 : g 0=0)
    (hmL : ∀ i : Fin nL, w.xL (Fin.castLE hL i)∈Icc l r)
    (hmR : ∀ i : Fin nR, w.xR (Fin.castLE hR i)∈Icc l r)
    (hoL : ∀ i, i∉range (Fin.castLEEmb hL) → w.xL i<l)
    (hoR : ∀ i, i∉range (Fin.castLEEmb hR) → r<w.xR i) :
    (prefixWord w hL hR g).ready := by
  let u := prefixWord w hL hR g
  have h0 : (0:ℝ)∈Icc l r := ⟨hl.le,hr.le⟩
  have hlenL : u.left.length=nL := prefixWord_left_length
  have hlenR : u.right.length=nR := prefixWord_right_length
  let eL : Fin u.left.length ↪ Fin w.left.length := (Fin.castLEEmb (hlenL.le.trans hL))
  let eR : Fin u.right.length ↪ Fin w.right.length := (Fin.castLEEmb (hlenR.le.trans hR))
  have hcastL (i : Fin u.left.length) : eL i=Fin.castLE hL (Fin.cast hlenL i) := rfl
  have hcastR (i : Fin u.right.length) : eR i=Fin.castLE hR (Fin.cast hlenR i) := rfl
  have hxL (i : Fin u.left.length) : u.xL i=g (w.xL (eL i)) := by
    rw [hcastL]
    exact congrArg Prod.fst (List.get_ofFn (fun j : Fin nL => (g (w.xL (Fin.castLE hL j)),w.ρL (Fin.castLE hL j))) i)
  have hxR (i : Fin u.right.length) : u.xR i=g (w.xR (eR i)) := by
    rw [hcastR]
    exact congrArg Prod.fst (List.get_ofFn (fun j : Fin nR => (g (w.xR (Fin.castLE hR j)),w.ρR (Fin.castLE hR j))) i)
  have hρL : u.ρL=w.ρL ∘ eL := by
    funext i
    change u.ρL i=w.ρL (eL i)
    rw [hcastL]
    have he := congrArg Prod.snd (List.get_ofFn (fun j : Fin nL => (g (w.xL (Fin.castLE hL j)),w.ρL (Fin.castLE hL j))) i)
    exact he
  have hρR : u.ρR=w.ρR ∘ eR := by
    funext i
    change u.ρR i=w.ρR (eR i)
    rw [hcastR]
    have he := congrArg Prod.snd (List.get_ofFn (fun j : Fin nR => (g (w.xR (Fin.castLE hR j)),w.ρR (Fin.castLE hR j))) i)
    exact he
  have heL : range eL=range (Fin.castLEEmb hL) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨Fin.cast hlenL j,(hcastL j).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨Fin.cast hlenL.symm j,Fin.ext rfl⟩
  have heR : range eR=range (Fin.castLEEmb hR) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨Fin.cast hlenR j,(hcastR j).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨Fin.cast hlenR.symm j,Fin.ext rfl⟩
  refine ⟨prefixWord_ordered hw.1 h0 hg.monotoneOn hg0 hmL hmR,?_⟩
  change ¬ ForceWord.ThresholdCondition u.ρL u.ρR 0 u.xL u.xR
  rw [hρL,hρR]
  refine fun h => hw.2 ((retained_threshold_iff eL eR w.ρL w.xL w.ρR w.xR u.xL u.xR 0 0 ?_ ?_ ?_ ?_).2 h)
  · intro i hi
    exact ((hoL i (heL ▸ hi)).trans hl).ne
  · intro i hi
    exact ((hoR i (heR ▸ hi)).trans' hr).ne'
  · intro i
    rw [hxL]
    constructor
    · intro h
      rw [h,hg0]
    · intro h
      apply hg.injOn (by rw [hcastL]; exact hmL _) h0
      rwa [hg0]
  · intro i
    rw [hxR]
    constructor
    · intro h
      rw [h,hg0]
    · intro h
      apply hg.injOn (by rw [hcastR]; exact hmR _) h0
      rwa [hg0]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.prefixWord_ready
