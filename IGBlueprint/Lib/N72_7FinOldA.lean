import IGBlueprint.Lib.N72_7FinOld
import IGBlueprint.Lib.N72_7FinAsm

/-!
# Node 72.7: almost surely the banks beyond the collision follow clear walks

`banks_clear`: in the frame of the collision, for the current disk of the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T reflected reverseDriver collisionTime)
open IGBlueprint.Lib.N72_5Fin (Facts Reflects)
open IGBlueprint.Lib.N72_6Fin (Clear)

/-- Beyond the seam each bank follows clear walks, off countably many times. -/
def BeyondSeam (S : WalkTests) (p : ConeProfile) (x : DiskPair) : Prop :=
  ∃ d : ConeCollision, Cur p S x d ∧ ∀ s : Side, ∃ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s ∧ ∃ E : Set ℝ, E.Countable ∧
    ∀ t ∈ Ioo c 1, t ∉ E → ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Clear p S x (s.θ+π) (banks p x s) l r

/-- **The banks beyond the seam**, almost surely, in the frame of the collision. -/
theorem banks_clear (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (p : ConeProfile) (hp : Fit p) (S : WalkTests)
    (hS : Full (dual p.K) S) : ∀ᵐ x ∂markedLaw p, oriented p x (BeyondSeam S) := by
  have key : ∀ q, Fit q → Full (dual q.K) S → ∀ᵐ x ∂markedLaw q, x.1.fullFusion (markedWord q) (T q x.1) → Facts q S x ∧ LateC q S x := fun q hq hS => by
    filter_upwards [N72_5Fin.facts_ae N72_5Fin.tipStep (N72_5Fin.nullStep h42) (N72_5Fin.walkStep h42) hq hS, lateClear h42 q hq S hS] with x a b hf
    exact ⟨a hf, b⟩
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, Reflects p x g →
      (shape (reflected p) (reverseDriver p x.1, g) (banks (reflected p) (reverseDriver p x.1, g)) ∧
        ((reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) →
          Facts (reflected p) S (reverseDriver p x.1, g) ∧ LateC (reflected p) S (reverseDriver p x.1, g))) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (((N72_6Fin.seamed h42 N72_3Fin.used72 hO hR _ hf).mono fun x hx => hx.1).and
        (key _ hf hS))] with x hx _ using hx
    · exact ae_of_all _ fun x h' => (h h').elim
  filter_upwards [N72_6Fin.seamed h42 N72_3Fin.used72 hO hR p hp, key p hp hS, hq] with x ⟨h0, h1⟩ h2 h3
  rcases h1 with ⟨a, d, hd, hr, hg⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, hr, hg⟩
  · obtain ⟨f, L⟩ := h2 a
    have hc : Cur p S x d := ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f hd, hg, hr⟩
    exact Or.inl ⟨a, d, hc, bank_clear_at f.good hp h0 hc L⟩
  · obtain ⟨h4, h5⟩ := h3 b1 g hφ
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    obtain ⟨f, L⟩ := h5 (by rw [e]; exact b3)
    have hc : Cur (reflected p) S (reverseDriver p x.1, g) d := ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f hd, hg, hr⟩
    exact Or.inr ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hc, bank_clear_at f.good (N72_5Fin.fit_reflected hp b1) h4 hc L⟩

end IGBlueprint.Lib.N72_7Fin
