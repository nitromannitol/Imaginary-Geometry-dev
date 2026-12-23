import IGBlueprint.Lib.N72_8FinDefs
import IGBlueprint.Lib.N72_8FinWid

/-!
# Node 72.8: all inner times, for `c < avoid K`

`tail_seen`: beyond the seam each bank is a clear walk between any two of its points (it has the tail of the old side, and this has the tail of late bands).
`held_of`: at the increasing collision, with `SeamStep` and `InnerStep`, each bank is seen at all inner times. `allSeen_of`: the same for both collisions, with `MirStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good LiftAt reflected reverseDriver collisionTime)
open IGBlueprint.Lib.N72_5Fin (Reflects Facts DenseB late_tail rec_old pole_sec chord_sec)
open IGBlueprint.Lib.N72_6Fin (Clear)
open IGBlueprint.Lib.N72_7Fin (Cur seam bank_tail)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- Bands whose sides are clear walks between any two of their points, at a dense set of times before the collision. -/
def LateF (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop :=
  ∀ s t : ℝ≥0, s < t → t ≤ T p x.1 → ∃ v ∈ Ioo s t, ∃ (X : Curve) (W : BankPair), LiftAt x.1 v X ∧ W.encloses X ∧ ∀ i, Follows p S x i (W i) 0

theorem before {r : Radial} {t q : ℝ≥0} (ht : t ≤ T p r) (hq : q < t) : ¬r.allFused (N72_2Fin.markedWord p) q := fun hf => by
  have h1 : N72_3Fin.fusionTime p r ≤ q := sInf_le ⟨q, rfl, hf⟩
  have h2 : T p r ≤ q := by
    have := ENNReal.toNNReal_mono ENNReal.coe_ne_top h1
    rwa [ENNReal.toNNReal_coe] at this
  exact absurd (ht.trans h2) (not_le.2 hq)

theorem lateF (h42 : N72_2Fin.Open42_2L) (hp : Fit p) (hS : Full (dual p.K) S) : ∀ᵐ x ∂markedLaw p, LateF p S x := by
  filter_upwards [bandAll h42 hp.1 (N72_3Fin.low hp) hS] with x h s t hst ht
  exact h s t hst fun q hq => before ht hq

/-- **The old sides** are clear walks between any two of their points. -/
theorem old_all (h : Good p x.1) (hd : d.record p x) (hL : LateF p S x) (s : Side) : Follows p S x s (d.old s) 0 := by
  intro t ht v hv'
  obtain ⟨hZ, hZf⟩ := rec_old h hd
  have hl := h.old_lift
  have hB : DenseB p x.1 := fun a b hab hb => by
    obtain ⟨v, hv, X, W, h1, h2, -⟩ := hL a b hab hb
    exact ⟨v, hv, X, W, h1, h2⟩
  have hθ : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  obtain ⟨t₀, ht₀, h1⟩ := late_tail h hB hZ s hθ
  obtain ⟨w, hw, X, W, hX, hW, hC⟩ := hL t₀ _ ht₀ le_rfl
  obtain ⟨a, ha, e⟩ := h1 w hw X W hX hW
  have hc : (d.old s).trace ⊆ closure half := fun y hy => hZ.2.2.1 (Or.inr (N57_2Fin.rim_of hy))
  have h0 : (d.old s).start ≠ pt 0 := by
    rw [(hZ.1.1 s).2.1]
    exact fun e1 => hl.zero (e1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have hf := (hZ.1.1 s).2.2.trans hl.start
  exact tail_all (hZ.1.1 s).1 (hW.1.1 s).1 (pole_sec (hZ.1.1 s).1 hc hf h0) hf ((hW.1.1 s).2.2.trans hX.start) ⟨hθ.1.le, hθ.2⟩ ha e.symm
    ⟨by linarith [ht.1], ht.2⟩ hv' (hC s)

/-- **Beyond the seam** each bank is a clear walk between any two of its points. -/
theorem tail_follows (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hL : LateF p S x) (s : Side) :
    ∃ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s ∧ Follows p S x s (banks p x s) c := by
  obtain ⟨c, hc, e, a, ha, h1⟩ := bank_tail hg hp hs hd s
  obtain ⟨hZ, -⟩ := rec_old hg hd.rcd
  obtain ⟨hb, hh⟩ := bank_half hs s
  obtain ⟨β, hβ, -⟩ := chord_sec hb hh
  exact ⟨c, hc, e, fun t ht v hv => tail_all hb (hZ.1.1 s).1 ⟨β, hβ⟩ hh.2.1 ((hZ.1.1 s).2.2.trans hg.old_lift.start) ⟨hc.1.le, hc.2⟩ ha h1 ht hv
    (old_all hg hd.rcd hL s)⟩

theorem seen_of_follows {s : Side} {X : Curve} {c t : ℝ} (hc : 0 ≤ c) (h : Follows p S x s X c) (ht : t ∈ Ioo c 1) : Seen p S x s X t := by
  obtain ⟨l, hl⟩ := exists_between ht.1
  obtain ⟨r, hr⟩ := exists_between ht.2
  exact ⟨l, ⟨hc.trans_lt hl.1, hl.2⟩, r, hr, h l ⟨hl.1, hl.2.trans ht.2⟩ r ⟨hl.2.trans hr.1, hr.2⟩⟩

/-- What is used of one sample at the increasing collision. -/
structure Rich (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop where
  facts : Facts p S x
  late : LateF p S x
  seam : shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x s).run t = seam d s → Seen p S x s (banks p x s) t
  inner : shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = N72_7Fin.seam d s → ∀ t ∈ Ioo (0 : ℝ) c, Seen p S x s (banks p x s) t

/-- **At the increasing collision each bank is seen at all inner times** (not random). -/
theorem held_of (h : Rich p S x) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (s : Side) : Held p S x s (banks p x s) := by
  obtain ⟨c, hc, e, h1⟩ := tail_follows h.facts.good hp hs hd h.late s
  obtain ⟨hb, hh⟩ := bank_half hs s
  refine ⟨hb, hh, fun t ht => ?_⟩
  rcases lt_trichotomy t c with h2 | rfl | h2
  · exact h.inner hs d hd s c hc e t ⟨ht.1, h2⟩
  · exact h.seam hs d hd s t ht e
  · exact seen_of_follows hc.1.le h1 ⟨h2, ht.2⟩

theorem rich_ae (h42 : N72_2Fin.Open42_2L) (s1 : SeamStep) (s2 : InnerStep) (hp : Fit p) (hS : Full (dual p.K) S) :
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Rich p S x := by
  filter_upwards [N72_5Fin.facts_ae N72_5Fin.tipStep (N72_5Fin.nullStep h42) (N72_5Fin.walkStep h42) hp hS, lateF h42 hp hS, s1 p hp S hS, s2 p hp S hS] with x a b c d hf
  exact ⟨a hf, b, c hf, d hf⟩

theorem mirror_twice {X : Curve} : (X.map mirror).map mirror = X := by
  rw [N60_4Fin.map_comp N1_1.iso_mirror.continuous.continuousOn N1_1.iso_mirror.continuous.continuousOn]
  have : mirror ∘ mirror = id := funext N1_1.mirror_mirror
  rw [this]
  exact N62_7Fin.ofFun_run X

/-- **For `c < avoid K` each bank is seen at all inner times.** -/
theorem allSeen_of (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (s1 : SeamStep) (s2 : InnerStep) (s3 : MirStep) (hp : Fit p) :
    AllSeen p := by
  intro S hS
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, Reflects p x g →
      (shape (reflected p) (reverseDriver p x.1, g) (banks (reflected p) (reverseDriver p x.1, g)) ∧
        ((reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) →
          ∃ S', Rich (reflected p) S' (reverseDriver p x.1, g) ∧ ∀ (s : Side) (X : Curve), X.Simple → halfChord X → ∀ l ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo l 1,
            Clear (reflected p) S' (reverseDriver p x.1, g) (s.opp.θ+π) (X.map mirror) l r → Clear p S x (s.θ+π) X l r)) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      obtain ⟨S', hS', hC⟩ := s3 p hp hf S hS
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (((N72_6Fin.seamed h42 N72_3Fin.used72 hO hR _ hf).mono fun x hx => hx.1).and
        (rich_ae h42 s1 s2 hf (S := S') hS'))] with x hx _ g hg
      exact ⟨(hx g hg).1, fun hu => ⟨S', (hx g hg).2 hu, fun s X hX hX' l hl r hr => (hC x g hg s X hX hX' l hl r hr).1⟩⟩
    · exact ae_of_all _ fun x h' => (h h').elim
  filter_upwards [N72_6Fin.seamed h42 N72_3Fin.used72 hO hR p hp, rich_ae h42 s1 s2 hp hS, hq] with x ⟨h0, h1⟩ h2 h3
  rcases h1 with ⟨a, d, hd, hr, hg⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, hr, hg⟩
  · have f := h2 a
    exact held_of f hp h0 ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f.facts hd, hg, hr⟩
  · obtain ⟨h4, h5⟩ := h3 b1 g hφ
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    obtain ⟨S', f, hC⟩ := h5 (by rw [e]; exact b3)
    intro s
    obtain ⟨hb, hh⟩ := bank_half h0 s
    have h6 := held_of f (N72_5Fin.fit_reflected hp b1) h4 ⟨hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f.facts hd, hg, hr⟩ s.opp
    have e1 : banks (reflected p) (reverseDriver p x.1, g) s.opp = (banks p x s).map mirror := by
      have := b5 s.opp
      rwa [show s.opp.opp = s by cases s <;> rfl] at this
    refine ⟨hb, hh, fun t ht => ?_⟩
    obtain ⟨l, hl, r, hr, h7⟩ := h6.seen t ht
    rw [e1] at h7
    exact ⟨l, hl, r, hr, hC s _ hb hh l ⟨hl.1, hl.2.trans ht.2⟩ r ⟨hl.2.trans hr.1, hr.2⟩ h7⟩

end IGBlueprint.Lib.N72_8Fin
