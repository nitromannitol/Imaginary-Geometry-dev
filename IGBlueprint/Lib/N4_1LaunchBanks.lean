import IGBlueprint.Lib.N4_1GroupLoss
import IGBlueprint.Lib.N4_1WallAtoms

/-! Estimate both banks using equality of the initial atomic weights.
The prescribed readings can agree even for different numbers of labels. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace IGBlueprint.Lib.N4_1

variable {N : Nest} {A B : Launch} {q D : ℝ} {S : Finset ℝ}

theorem wall_injOn_labels (hA : A.valid N)
    (hS : ∀ x ∈ S, x ∈ Ioo N.outer.l N.outer.r) : InjOn A.wall (S : Set ℝ) :=
  hA.2.2.2.2.2.2.2.2.1.injOn.mono (fun x hx => Ioo_subset_Icc_self (hS x hx))

theorem left_bank_bound (hq : 0 < q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hAB : A.matchesOn N q B) (hS : ∀ x ∈ S, x ∈ Ioo N.outer.l N.outer.r)
    (hs : ∀ x ∈ S, x ≤ 0) (P : Fin A.word.left.length → ℝ) (Q : Fin B.word.left.length → ℝ)
    (p p' : ℝ → ℝ) (hD : 0 ≤ D)
    (hp : ∀ x ∈ S, ∀ i, A.word.xL i = A.wall x → P i = p x)
    (hp' : ∀ x ∈ S, ∀ i, B.word.xL i = B.wall x → Q i = p' x)
    (hb : ∀ x ∈ S, |p x - p' x| ≤ D)
    (hu : ∀ i, A.word.xL i ∉ S.image A.wall → |P i| ≤ D)
    (hv : ∀ i, B.word.xL i ∉ S.image B.wall → |Q i| ≤ D) :
    |(∑ i, A.word.ρL i * P i) - ∑ i, B.word.ρL i * Q i| ≤
      (2 * (∑ i, |A.word.ρL i|) + ∑ i, |B.word.ρL i|) * D :=
  aligned_bank_bound S A.wall B.wall A.word.xL A.word.ρL P B.word.xL B.word.ρL Q p p'
    (wall_injOn_labels hA hS) (wall_injOn_labels hB hS)
    (fun x hx => (matched_wall_atoms hq hN hA hB hAB (hS x hx)).1 (hs x hx))
    hp hp' hD hb hu hv

theorem right_bank_bound (hq : 0 < q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hAB : A.matchesOn N q B) (hS : ∀ x ∈ S, x ∈ Ioo N.outer.l N.outer.r)
    (hs : ∀ x ∈ S, 0 ≤ x) (P : Fin A.word.right.length → ℝ) (Q : Fin B.word.right.length → ℝ)
    (p p' : ℝ → ℝ) (hD : 0 ≤ D)
    (hp : ∀ x ∈ S, ∀ i, A.word.xR i = A.wall x → P i = p x)
    (hp' : ∀ x ∈ S, ∀ i, B.word.xR i = B.wall x → Q i = p' x)
    (hb : ∀ x ∈ S, |p x - p' x| ≤ D)
    (hu : ∀ i, A.word.xR i ∉ S.image A.wall → |P i| ≤ D)
    (hv : ∀ i, B.word.xR i ∉ S.image B.wall → |Q i| ≤ D) :
    |(∑ i, A.word.ρR i * P i) - ∑ i, B.word.ρR i * Q i| ≤
      (2 * (∑ i, |A.word.ρR i|) + ∑ i, |B.word.ρR i|) * D :=
  aligned_bank_bound S A.wall B.wall A.word.xR A.word.ρR P B.word.xR B.word.ρR Q p p'
    (wall_injOn_labels hA hS) (wall_injOn_labels hB hS)
    (fun x hx => (matched_wall_atoms hq hN hA hB hAB (hS x hx)).2 (hs x hx))
    hp hp' hD hb hu hv

end IGBlueprint.Lib.N4_1
