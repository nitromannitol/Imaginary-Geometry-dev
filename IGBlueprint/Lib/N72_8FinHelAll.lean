import IGBlueprint.Lib.N72_8FinHelCur
import IGBlueprint.Lib.N72_8FinMirGeo

/-!
# Node 72.8: the banks are held at all inner times

`rich'_ae`, `held'_of`: at the increasing collision, from `SeamStep'`, `InnerStep'` and beyond the seam from the tail of the old side. `allHeld_of`: both collisions, with `MirStep'`.
(ADAPTED COPY of `N72_8FinNar`, with `Held'` for `Held`.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T reflected reverseDriver collisionTime)
open IGBlueprint.Lib.N72_5Fin (Reflects Facts)
open IGBlueprint.Lib.N72_7Fin (Cur seam)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {C : Set Sample} {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- What is used of one sample at the increasing collision. -/
structure Rich' (C : Set Sample) (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop where
  facts : Facts p S x
  late : LateF p S x
  rid : ∀ (s : Side) (X : Curve), X.Simple → ∀ t ∈ Ioo (0 : ℝ) 1, SeenP p S x s X t → Rid C p x s X t
  seam : shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x s).run t = seam d s → Kept C p S x s (banks p x s) t
  inner : shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = N72_7Fin.seam d s → ∀ t ∈ Ioo (0 : ℝ) c, Kept C p S x s (banks p x s) t

/-- **At the increasing collision each bank is held** (not random). -/
theorem held'_of (h : Rich' C p S x) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (s : Side) : Held' C p S x s (banks p x s) := by
  obtain ⟨c, hc, e, h1⟩ := tail_follows h.facts.good hp hs hd h.late s
  obtain ⟨hb, hh⟩ := bank_half hs s
  refine held_of_kept hb hh fun t ht => ?_
  rcases lt_trichotomy t c with h2 | rfl | h2
  · exact h.inner hs d hd s c hc e t ⟨ht.1, h2⟩
  · exact h.seam hs d hd s t ht e
  · have h3 := SeenP.of_seen (seen_of_follows hc.1.le h1 ⟨h2, ht.2⟩)
    exact ⟨h.rid s _ hb t ht h3, fun _ _ => h3⟩

/-- For each full family of tests there is a smaller one which gives `Rich'`. -/
theorem rich'_ae (h42 : N72_2Fin.Open42_2L) (g1 : RidOfSeen) (s1 : SeamStep') (s2 : InnerStep') (hp : Fit p) (hC : Rig (dual p.K) C) (hS : Full (dual p.K) S) :
    ∃ S₁ : WalkTests, (∀ b u, S₁ b u ⊆ S b u) ∧ ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Rich' C p S₁ x := by
  obtain ⟨S₁, hS₁, hR⟩ := g1 p hp.1 C hC
  have h2 := full_inter hS hS₁
  refine ⟨fun b u => S b u ∩ S₁ b u, fun _ _ => inter_subset_left, ?_⟩
  filter_upwards [facts_all h42 hp h2, lateF h42 hp h2, s1 p hp C hC _ h2, s2 p hp C hC _ h2] with x a b c d hf
  exact ⟨a hf, b, fun s X hX t ht h => hR x s X hX t ht (h.mono fun _ _ => inter_subset_right), c hf, d hf⟩

/-- **For `c < avoid K` each bank is held.** -/
theorem allHeld_of (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (g1 : RidOfSeen) (s1 : SeamStep') (s2 : InnerStep') (s3 : MirStep')
    (hp : Fit p) (hC : Rig (dual p.K) C) : AllHeld C p := by
  intro S hS
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, Reflects p x g →
      (shape (reflected p) (reverseDriver p x.1, g) (banks (reflected p) (reverseDriver p x.1, g)) ∧
        ((reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) →
          ∃ C' S', Rich' C' (reflected p) S' (reverseDriver p x.1, g) ∧ ∀ (s : Side) (X : Curve), X.Simple → halfChord X →
            Held' C' (reflected p) S' (reverseDriver p x.1, g) s.opp (X.map mirror) → Held' C p S x s X)) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      obtain ⟨C', hC', hM⟩ := s3 p hp hf C hC
      obtain ⟨S', hS', hM⟩ := hM S hS
      obtain ⟨S₁, hle, hr⟩ := rich'_ae h42 g1 s1 s2 hf hC' hS'
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (((N72_6Fin.seamed h42 N72_3Fin.used72 hO hR _ hf).mono fun x hx => hx.1).and hr)] with x hx _ g hg
      refine ⟨(hx g hg).1, fun hu => ⟨C', S₁, (hx g hg).2 hu, fun s X hX hX' h => ⟨hX, hX', fun t ht => (hM x g hg s X hX hX' t ht).1 (h.inner t ht), fun t ht y hy => ?_⟩⟩⟩
      refine (hM x g hg s X hX hX' t ht).2 ((h.real t ht (-y) ?_).mono hle)
      rw [Mi.mir_eq, N9_4Fin.mir_run, hy, N8_4Fin.mirror_real]
    · exact ae_of_all _ fun x h' => (h h').elim
  obtain ⟨S₁, hle, hr⟩ := rich'_ae h42 g1 s1 s2 hp hC hS
  filter_upwards [N72_6Fin.seamed h42 N72_3Fin.used72 hO hR p hp, hr, hq] with x ⟨h0, h1⟩ h2 h3
  rcases h1 with ⟨a, d, hd, hr, hg⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, hr, hg⟩
  · have f := h2 a
    exact fun s => (held'_of f hp h0 ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f.facts hd, hg, hr⟩ s).mono hle
  · obtain ⟨h4, h5⟩ := h3 b1 g hφ
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    obtain ⟨C', S', f, hM⟩ := h5 (by rw [e]; exact b3)
    intro s
    obtain ⟨hb, hh⟩ := bank_half h0 s
    have h6 := held'_of f (N72_5Fin.fit_reflected hp b1) h4 ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f.facts hd, hg, hr⟩ s.opp
    have e1 : banks (reflected p) (reverseDriver p x.1, g) s.opp = (banks p x s).map mirror := by
      have := b5 s.opp
      rwa [show s.opp.opp = s by cases s <;> rfl] at this
    rw [e1] at h6
    exact hM s _ hb hh h6

end IGBlueprint.Lib.N72_8Fin
