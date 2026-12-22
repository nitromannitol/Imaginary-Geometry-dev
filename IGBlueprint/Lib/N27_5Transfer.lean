import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.N27_5_Reclock
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N27_1_FromFrame

/-!
# Transfer of the local rule along equal readings
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

variable {k s r t w : ℝ} {a u b v : Passage}

/-- A shared piece starting at the two visits, in given directions. -/
def Share (a b : Passage) (p q σ τ : ℝ) :=
  ∃ x ∈ a.I, ∃ y ∈ b.I, 0 < σ * (x - p) ∧ 0 < τ * (y - q) ∧ a.piece p x = b.piece q y

/-- The contact clause of `Passage.agreesOn` on two parameter sets. -/
def Clause (a b : Passage) (k : ℝ) (A B : Set ℝ) :=
  ∀ x ∈ A, ∀ y ∈ B, a.pos x = b.pos y →
    ∀ᶠ z in 𝓝 ((x, y), (x, y)),
      z.1.1 ∈ A → z.1.2 ∈ B → z.2.1 ∈ A → z.2.2 ∈ B →
      z.1.1 < z.2.1 → z.1.2 < z.2.2 → a.pos z.1.1 = b.pos z.1.2 → a.pos z.2.1 = b.pos z.2.2 →
      a.offset + chi k * a.arg z.1.1 z.2.1 = b.offset + chi k * b.arg z.1.2 z.2.2

theorem agreesOn_iff {x y x' y' : ℝ} : a.agreesOn b k x y x' y' ↔
    a.piece x y = b.piece x' y' ∧ Clause a b k (Icc x y) (Icc x' y') := Iff.rfl

theorem Clause.mono {A A' B B' : Set ℝ} (h : Clause a b k A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    Clause a b k A' B' := by
  intro x hx y hy he
  filter_upwards [h x (hA hx) y (hB hy) he] with z hz h1 h2 h3 h4
  exact hz (hA h1) (hB h2) (hA h3) (hB h4)

namespace Germ

theorem back (g : Germ k a u s r) {α β y : ℝ} (hα : α ∈ g.J) (hβ : β ∈ g.J)
    (hy : y ∈ Icc (g.φ α) (g.φ β)) : y ∈ g.K ∧ g.ψ y ∈ Icc α β := by
  have hyK : y ∈ g.K := g.oK.out (g.mφ hα) (g.mφ hβ) hy
  refine ⟨hyK, ?_, ?_⟩
  · have := g.sψ.monotoneOn (g.mφ hα) hyK hy.1
    rwa [g.ψφ α hα] at this
  · have := g.sψ.monotoneOn hyK (g.mφ hβ) hy.2
    rwa [g.ψφ β hβ] at this

theorem clause (g : Germ k a u s r) (h : Germ k b v t w) {α β γ δ : ℝ}
    (hA : ∀ z ∈ Icc α β, g.J ∈ 𝓝 z) (hB : ∀ z ∈ Icc γ δ, h.J ∈ 𝓝 z)
    (hα : α ∈ g.J) (hβ : β ∈ g.J) (hγ : γ ∈ h.J) (hδ : δ ∈ h.J)
    (c : Clause a b k (Icc α β) (Icc γ δ)) :
    Clause u v k (Icc (g.φ α) (g.φ β)) (Icc (h.φ γ) (h.φ δ)) := by
  intro y1 hy1 y2 hy2 hpos
  obtain ⟨hK1, hx1⟩ := g.back hα hβ hy1
  obtain ⟨hK2, hx2⟩ := h.back hγ hδ hy2
  have e1 : ∀ y ∈ g.K, a.pos (g.ψ y) = u.pos y := fun y hy => by
    rw [← g.pos _ (g.mψ hy), g.φψ y hy]
  have e2 : ∀ y ∈ h.K, b.pos (h.ψ y) = v.pos y := fun y hy => by
    rw [← h.pos _ (h.mψ hy), h.φψ y hy]
  have n1 : g.K ∈ 𝓝 y1 := by
    have := g.image_mem_nhds (hA _ hx1)
    rwa [g.φψ y1 hK1] at this
  have n2 : h.K ∈ 𝓝 y2 := by
    have := h.image_mem_nhds (hB _ hx2)
    rwa [h.φψ y2 hK2] at this
  have c1 := g.continuousAt_ψ n1
  have c2 := h.continuousAt_ψ n2
  let Θ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun z =>
    ((g.ψ z.1.1, h.ψ z.1.2), (g.ψ z.2.1, h.ψ z.2.2))
  have hΘ : Tendsto Θ (𝓝 ((y1, y2), (y1, y2)))
      (𝓝 ((g.ψ y1, h.ψ y2), (g.ψ y1, h.ψ y2))) := by
    have m1 : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1) (𝓝 ((y1, y2), (y1, y2))) (𝓝 y1) :=
      (continuous_fst.comp continuous_fst).tendsto _
    have m2 : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.2) (𝓝 ((y1, y2), (y1, y2))) (𝓝 y2) :=
      (continuous_snd.comp continuous_fst).tendsto _
    have m3 : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1) (𝓝 ((y1, y2), (y1, y2))) (𝓝 y1) :=
      (continuous_fst.comp continuous_snd).tendsto _
    have m4 : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2) (𝓝 ((y1, y2), (y1, y2))) (𝓝 y2) :=
      (continuous_snd.comp continuous_snd).tendsto _
    exact ((c1.tendsto.comp m1).prodMk_nhds (c2.tendsto.comp m2)).prodMk_nhds
      ((c1.tendsto.comp m3).prodMk_nhds (c2.tendsto.comp m4))
  have hab : a.pos (g.ψ y1) = b.pos (h.ψ y2) := by rw [e1 y1 hK1, e2 y2 hK2, hpos]
  filter_upwards [hΘ.eventually (c _ hx1 _ hx2 hab)] with z hz h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨k1, i1⟩ := g.back hα hβ h1
  obtain ⟨k2, i2⟩ := h.back hγ hδ h2
  obtain ⟨k3, i3⟩ := g.back hα hβ h3
  obtain ⟨k4, i4⟩ := h.back hγ hδ h4
  have l1 := g.sψ k1 k3 h5
  have l2 := h.sψ k2 k4 h6
  have res := hz i1 i2 i3 i4 l1 l2 (by rw [e1 _ k1, e2 _ k2]; exact h7)
    (by rw [e1 _ k3, e2 _ k4]; exact h8)
  dsimp only [Θ] at res
  have o1 := g.off (g.mψ k1) (g.mψ k3) l1
  have o2 := h.off (h.mψ k2) (h.mψ k4) l2
  rw [g.φψ _ k1, g.φψ _ k3] at o1
  rw [h.φψ _ k2, h.φψ _ k4] at o2
  rw [← o1, ← o2]
  exact res

theorem share (g : Germ k a u s r) (h : Germ k b v t w) {p q σ τ : ℝ} (hp : g.J ∈ 𝓝 p)
    (hq : h.J ∈ 𝓝 q) (hs : Share a b p q σ τ) : Share u v (g.φ p) (h.φ q) σ τ := by
  obtain ⟨x, hx, y, hy, hσ, hτ, he⟩ := hs
  obtain ⟨x1, y1, s1, -, t1, -, hA, hB, e⟩ := g.trim h hp hq hx hy hσ hτ he
  have hpJ := mem_of_mem_nhds hp
  have hqJ := mem_of_mem_nhds hq
  have hxJ : x1 ∈ g.J := mem_of_mem_nhds (hA _ right_mem_uIcc)
  have hyJ : y1 ∈ h.J := mem_of_mem_nhds (hB _ right_mem_uIcc)
  have sg : ∀ {a u : Passage} {k s r : ℝ} (g : Germ k a u s r) {σ p x : ℝ}, p ∈ g.J → x ∈ g.J →
      0 < σ * (x - p) → 0 < σ * (g.φ x - g.φ p) ∧ p ≠ x := by
    intro a u k s r g σ p x hp hx hσ
    rcases mul_pos_iff.1 hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt : p < x := sub_pos.1 h2
      exact ⟨mul_pos h1 (sub_pos.2 (g.sφ hp hx hlt)), hlt.ne⟩
    · have hlt : x < p := sub_neg.1 h2
      exact ⟨mul_pos_of_neg_of_neg h1 (sub_neg.2 (g.sφ hx hp hlt)), hlt.ne'⟩
  obtain ⟨S, ne1⟩ := sg g hpJ hxJ s1
  obtain ⟨T, ne2⟩ := sg h hqJ hyJ t1
  refine ⟨g.φ x1, g.KI (g.mφ hxJ), h.φ y1, h.KI (h.mφ hyJ), S, T, ?_⟩
  rw [← g.piece_eq hpJ hxJ ne1, ← h.piece_eq hqJ hyJ ne2]
  exact e

theorem sameOut_iff (p q : ℝ) : a.sameOut b p q ↔ Share a b p q 1 1 := by
  simp only [Passage.sameOut, Share, one_mul, sub_pos]

/-- Pieces ending at the visits are the reverses of pieces starting there. -/
theorem sameIn_iff (g : Germ k a u s r) (h : Germ k b v t w) :
    a.sameIn b s t ↔ Share a b s t (-1) (-1) := by
  have hs := g.JI g.sJ
  have ht := h.JI h.sJ
  have key : ∀ x ∈ a.I, ∀ y ∈ b.I, (a.piece x s = b.piece y t ↔ a.piece s x = b.piece t y) := by
    intro x hx y hy
    constructor
    · intro e
      rw [← g.piece_rev hx hs, ← h.piece_rev hy ht, e]
    · intro e
      rw [← g.piece_rev hs hx, ← h.piece_rev ht hy, e]
  simp only [Passage.sameIn, Share, neg_one_mul, neg_sub, sub_pos]
  constructor
  · rintro ⟨x, hx, y, hy, h1, h2, e⟩
    exact ⟨x, hx, y, hy, h1, h2, (key x hx y hy).1 e⟩
  · rintro ⟨x, hx, y, hy, h1, h2, e⟩
    exact ⟨x, hx, y, hy, h1, h2, (key x hx y hy).2 e⟩

theorem sameIn (g : Germ k a u s r) (h : Germ k b v t w) (hs : a.sameIn b s t) :
    u.sameIn v r w := by
  have := g.share h g.hJ h.hJ ((g.sameIn_iff h).1 hs)
  rw [g.φs, h.φs] at this
  exact (g.symm.sameIn_iff h.symm).2 this

theorem matchedOut (g : Germ k a u s r) (h : Germ k b v t w) (hm : a.matchedOut b k s t) :
    u.matchedOut v k r w := by
  obtain ⟨x, hx, y, hy, hsx, hty, hag⟩ := hm
  obtain ⟨he, hc⟩ := agreesOn_iff.1 hag
  obtain ⟨x1, y1, s1, s2, t1, t2, hA, hB, e⟩ := g.trim h (σ := 1) (τ := 1) g.hJ h.hJ hx hy
    (by rw [one_mul]; exact sub_pos.2 hsx) (by rw [one_mul]; exact sub_pos.2 hty) he
  rw [one_mul] at s1 s2 t1 t2
  have l1 : s < x1 := sub_pos.1 s1
  have l2 : t < y1 := sub_pos.1 t1
  have m1 : x1 ∈ g.J := mem_of_mem_nhds (hA _ right_mem_uIcc)
  have m2 : y1 ∈ h.J := mem_of_mem_nhds (hB _ right_mem_uIcc)
  have c' := g.clause h (fun z hz => hA z (by rwa [uIcc_of_le l1.le]))
    (fun z hz => hB z (by rwa [uIcc_of_le l2.le])) g.sJ m1 h.sJ m2
    (hc.mono (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_right (by linarith)))
  have p1 := g.sφ g.sJ m1 l1
  have p2 := h.sφ h.sJ m2 l2
  have pe := g.piece_eq g.sJ m1 l1.ne
  have qe := h.piece_eq h.sJ m2 l2.ne
  rw [g.φs] at p1 c' pe
  rw [h.φs] at p2 c' qe
  refine ⟨g.φ x1, g.KI (g.mφ m1), h.φ y1, h.KI (h.mφ m2), p1, p2, agreesOn_iff.2 ⟨?_, c'⟩⟩
  rw [← pe, ← qe]
  exact e

theorem matchedIn (g : Germ k a u s r) (h : Germ k b v t w) (hm : a.matchedIn b k s t) :
    u.matchedIn v k r w := by
  obtain ⟨x, hx, y, hy, hsx, hty, hag⟩ := hm
  obtain ⟨he, hc⟩ := agreesOn_iff.1 hag
  have hs := g.JI g.sJ
  have ht := h.JI h.sJ
  have he' : a.piece s x = b.piece t y := by
    rw [← g.piece_rev hx hs, ← h.piece_rev hy ht, he]
  obtain ⟨x1, y1, s1, s2, t1, t2, hA, hB, e⟩ := g.trim h (σ := -1) (τ := -1) g.hJ h.hJ hx hy
    (by rw [neg_one_mul, neg_sub]; exact sub_pos.2 hsx)
    (by rw [neg_one_mul, neg_sub]; exact sub_pos.2 hty) he'
  rw [neg_one_mul, neg_sub] at s1 s2 t1 t2
  rw [neg_one_mul, neg_sub] at s2 t2
  have l1 : x1 < s := sub_pos.1 s1
  have l2 : y1 < t := sub_pos.1 t1
  have m1 : x1 ∈ g.J := mem_of_mem_nhds (hA _ right_mem_uIcc)
  have m2 : y1 ∈ h.J := mem_of_mem_nhds (hB _ right_mem_uIcc)
  have c' := g.clause h (fun z hz => hA z (by rwa [uIcc_of_ge l1.le]))
    (fun z hz => hB z (by rwa [uIcc_of_ge l2.le])) m1 g.sJ m2 h.sJ
    (hc.mono (Icc_subset_Icc_left (by linarith)) (Icc_subset_Icc_left (by linarith)))
  have p1 := g.sφ m1 g.sJ l1
  have p2 := h.sφ m2 h.sJ l2
  have pe := g.piece_eq m1 g.sJ l1.ne
  have qe := h.piece_eq m2 h.sJ l2.ne
  rw [g.φs] at p1 c' pe
  rw [h.φs] at p2 c' qe
  refine ⟨g.φ x1, g.KI (g.mφ m1), h.φ y1, h.KI (h.mφ m2), p1, p2, agreesOn_iff.2 ⟨?_, c'⟩⟩
  rw [← pe, ← qe, ← g.piece_rev hs (g.JI m1), ← h.piece_rev ht (h.JI m2), e]

theorem ev (g : Germ k a u s r) {l l' : Filter ℝ} {P Q : ℝ → Prop} (hψ : Tendsto g.ψ l' l)
    (hK : ∀ᶠ y in l', y ∈ g.K) (hP : ∀ᶠ x in l, P x) (hPQ : ∀ x ∈ g.J, P x → Q (g.φ x)) :
    ∀ᶠ y in l', Q y := by
  filter_upwards [hψ.eventually hP, hK] with y h1 h2
  have := hPQ _ (g.mψ h2) h1
  rwa [g.φψ y h2] at this

theorem fr (g : Germ k a u s r) {l l' : Filter ℝ} {P Q : ℝ → Prop} (hφ : Tendsto g.φ l l')
    (hJ : ∀ᶠ x in l, x ∈ g.J) (hP : ∃ᶠ x in l, P x) (hPQ : ∀ x ∈ g.J, P x → Q (g.φ x)) :
    ∃ᶠ y in l', Q y :=
  hφ.frequently ((hP.and_eventually hJ).mono fun x hx => hPQ x hx.2 hx.1)

theorem tendsto_gt (g : Germ k a u s r) : Tendsto g.φ (𝓝[>] s) (𝓝[>] r) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (g.continuousAt_φ g.hJ).tendsto
    rw [g.φs] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds g.hJ, self_mem_nhdsWithin] with x h1 h2
    have := g.sφ g.sJ h1 h2
    rwa [g.φs] at this

theorem tendsto_lt (g : Germ k a u s r) : Tendsto g.φ (𝓝[<] s) (𝓝[<] r) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (g.continuousAt_φ g.hJ).tendsto
    rw [g.φs] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds g.hJ, self_mem_nhdsWithin] with x h1 h2
    have := g.sφ h1 g.sJ h2
    rwa [g.φs] at this

theorem tendsto_nhds (g : Germ k a u s r) : Tendsto g.φ (𝓝 s) (𝓝 r) := by
  have h := (g.continuousAt_φ g.hJ).tendsto
  rwa [g.φs] at h

theorem straight (g : Germ k a u s r) {f : Flattening} (hf : f.straight a s) : f.straight u r := by
  obtain ⟨hL, h0, N, hN, hm, him⟩ := hf
  have e : ∀ y ∈ g.K, u.pos y = a.pos (g.ψ y) := fun y hy => by
    rw [← g.pos _ (g.mψ hy), g.φψ y hy]
  refine ⟨hL, ?_, g.K ∩ g.ψ ⁻¹' N, inter_mem g.hK ?_, ?_, ?_⟩
  · have h := g.pos s g.sJ
    rw [g.φs] at h
    rw [h, h0]
  · refine (g.continuousAt_ψ g.hK).preimage_mem_nhds ?_
    rwa [g.ψr]
  · intro x hx y hy hxy
    dsimp only
    rw [e x hx.1, e y hy.1]
    exact hm hx.2 hy.2 (g.sψ hx.1 hy.1 hxy)
  · intro y hy
    rw [e y hy.1]
    exact him _ hy.2

theorem height (g : Germ k a u s r) (f : Flattening) (e : Side) {x : ℝ} (hx : x ∈ g.J) :
    f.height e u (g.φ x) = f.height e a x := by
  unfold Flattening.height
  rw [g.pos x hx]

theorem onSide (g : Germ k a u s r) (h : Germ k b v t w) {e : Side} (hp : u.pairedAt v r w)
    (ho : a.onSide b s t e) : u.onSide v r w e := by
  obtain ⟨-, f, hf, hev⟩ := ho
  refine ⟨hp, f, g.straight hf, h.ev h.symm.tendsto_nhds h.hK hev fun x hx hh => ?_⟩
  rwa [h.height f e hx]

theorem crossesAt (g : Germ k a u s r) (h : Germ k b v t w) {e : Side} (hp : u.pairedAt v r w)
    (hc : a.crossesAt b s t e) : u.crossesAt v r w e := by
  obtain ⟨-, f, hf, h1, h2⟩ := hc
  refine ⟨hp, f, g.straight hf, ?_, ?_⟩
  · refine h.fr h.tendsto_lt (nhdsWithin_le_nhds h.hJ) h1 fun x hx hh => ?_
    rwa [h.height f e hx]
  · refine h.fr h.tendsto_gt (nhdsWithin_le_nhds h.hJ) h2 fun x hx hh => ?_
    rwa [h.height f e.opp hx]

theorem signed (g : Germ k a u s r) (h : Germ k b v t w) {e : Side} {d : ℝ}
    (hp : u.pairedAt v r w) (hs : a.signed b k s t e d) : u.signed v k r w e d := by
  obtain ⟨-, f, hf, ⟨h1, h2⟩, m, n, ⟨b1, b2⟩, hd⟩ := hs
  obtain ⟨ja, oa, aa⟩ := g.arg
  obtain ⟨jb, ob, ab⟩ := h.arg
  have hturn : (ja : ℝ) * fullTurn + fullTurn * m = fullTurn * ((m + ja : ℤ) : ℝ) := by
    push_cast
    ring
  refine ⟨hp, f, g.straight hf, ⟨?_, ?_⟩, m + ja, n + jb, ⟨?_, ?_⟩, ?_⟩
  · refine h.ev h.symm.tendsto_lt (nhdsWithin_le_nhds h.hK) h1 fun x hx hh => ?_
    rwa [h.height f e hx]
  · refine h.fr h.tendsto_lt (nhdsWithin_le_nhds h.hJ) h2 fun x hx hh => ?_
    rwa [h.height f e hx]
  · refine g.ev (P := fun x => f.angle a s x = fullTurn * m ∧ s < x) g.symm.tendsto_gt
      (nhdsWithin_le_nhds g.hK) (b1.and self_mem_nhdsWithin) fun x hx hh => ?_
    have h' := hh.1
    unfold Flattening.angle at h' ⊢
    have q1 := aa s g.sJ x hx hh.2
    have q2 := g.pos s g.sJ
    rw [g.φs] at q1 q2
    rw [q1, q2, g.pos x hx, ← hturn, ← h']
    ring
  · refine h.ev (P := fun x => f.angle b x t =
        Flattening.halfArg e (-f.F (b.pos x)) + fullTurn * n ∧ x < t) h.symm.tendsto_lt
      (nhdsWithin_le_nhds h.hK) (b2.and self_mem_nhdsWithin) fun x hx hh => ?_
    have h' := hh.1
    unfold Flattening.angle at h' ⊢
    have q1 := ab x hx t h.sJ hh.2
    have q2 := h.pos t h.sJ
    rw [h.φs] at q1 q2
    rw [q1, q2, h.pos x hx]
    push_cast
    linear_combination h'
  · rw [hd, oa, ob]
    push_cast
    ring

theorem raises (g : Germ k a u s r) (h : Germ k b v t w) {d : ℝ} (hr : a.raises b k d) :
    u.raises v k d := by
  obtain ⟨j, hj⟩ := hr
  obtain ⟨ja, oa, -⟩ := g.arg
  obtain ⟨jb, ob, -⟩ := h.arg
  refine ⟨j + jb - ja, ?_⟩
  rw [hj, oa, ob]
  push_cast
  ring

theorem noCommonNear (g : Germ k a u s r) (h : Germ k b v t w) (hn : a.noCommonNear b s t) :
    u.noCommonNear v r w := by
  obtain ⟨N, hN, V, hV, hno⟩ := hn
  have nb : ∀ {a u : Passage} {k s r : ℝ} (g : Germ k a u s r), ∀ N ∈ 𝓝 s,
      {y | g.ψ y ∈ N ∧ g.K ∈ 𝓝 y} ∈ 𝓝 r := by
    intro a u k s r g N hN
    refine inter_mem (s := g.ψ ⁻¹' N) (t := {y | g.K ∈ 𝓝 y}) ?_ (eventually_mem_nhds_iff.2 g.hK)
    refine (g.continuousAt_ψ g.hK).preimage_mem_nhds ?_
    rwa [g.ψr]
  refine ⟨_, nb g N hN, _, nb h V hV, fun p hp q hq hso => ?_⟩
  refine hno _ hp.1 _ hq.1 ((sameOut_iff _ _).2 ?_)
  exact g.symm.share h.symm hp.2 hq.2 ((sameOut_iff _ _).1 hso)

end Germ

theorem transfer {T : GatePair → Set HField} (hk : flowing k) {O : Window} {H : Fld O}
    {a b : Passage} {s t : ℝ} (hf : a.pairedAt b s t) (hc : Copy k T H a b s t) :
    LocalRule k T H a b s t := by
  obtain ⟨D, u, v, r, w, hD, hfr, hsu, htv, hsameIn, hdiff, hraise, hno⟩ := hc
  obtain ⟨g⟩ := Germ.nonempty hk hsu hf.1 hfr.1.1
  obtain ⟨h⟩ := Germ.nonempty hk htv hf.2.1 hfr.2.1.1
  have huv : u.pairedAt v r w := ⟨hfr.1.1, hfr.2.1.1, hfr.2.2⟩
  refine ⟨fun hs => ?_, fun hs => ?_, fun hr => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hsameIn (g.sameIn h hs)
    exact ⟨g.symm.matchedIn h.symm h1, g.symm.matchedOut h.symm h2⟩
  · obtain ⟨⟨gp, H', C, hg, hT, hC, hco, ⟨u1, hu1⟩, ⟨v1, hv1⟩⟩, ⟨e0, d0, hs0⟩, hall, hcr⟩ :=
      hdiff fun hs' => hs (g.symm.sameIn h.symm hs')
    constructor
    · obtain ⟨hV, hVc, hCd, hCi, hCm, hlift, hpl, htend⟩ := hC
      have hDO : points D ⊆ points O := hD
      refine ⟨gp, H', C, hg, hT, ⟨hV, hVc, hCd, hCi, hCm.mono_right hDO, hlift, hpl, htend⟩,
        ?_, ⟨u1, ?_⟩, ⟨v1, ?_⟩⟩
      · have e0 : restrictField D H = pullAdd D id (fun _ => 0) H := by
          ext φ
          rw [IGBlueprint.Lib.N2_3R.restrictField_apply hD,
            IGBlueprint.Lib.N27_1.Q025.Items.Transfer.pullAdd_id_apply hD continuousOn_const]
          simp
        have hb : ContinuousOn (fun z => -chi k * C.arg z) (points C.cap) :=
          continuousOn_const.mul hlift.1
        have e1 : coordField C.cap C.map C.arg (chi k) (restrictField D H) =
            coordField C.cap C.map C.arg (chi k) H := by
          unfold coordField
          rw [e0, IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _)
            (fun z hz => hDO hz) continuousOn_const hCd hCi hCm hb]
          simp only [Function.id_comp, zero_add]
        rw [← e1]
        exact hco
      · exact reclock hu1 g.hJ g.JI g.φs g.sφ g.cφ g.pos fun x hx y hy hxy => g.off hx hy hxy
      · exact reclock hv1 h.hJ h.JI h.φs h.sφ h.cφ h.pos fun x hx y hy hxy => h.off hx hy hxy
    · refine ⟨⟨e0, d0, g.symm.signed h.symm hf hs0⟩, fun e d hsg => ?_, fun e hx => ?_⟩
      · obtain ⟨hΔ, hrd, hlt, heq, hgt⟩ := hall e d (g.signed h huv hsg)
        refine ⟨hΔ, g.symm.raises h.symm hrd, ?_, ?_, ?_⟩
        · exact hlt.trans ⟨g.symm.crossesAt h.symm hf, g.crossesAt h huv⟩
        · exact heq.trans ⟨g.symm.matchedOut h.symm, g.matchedOut h⟩
        · exact hgt.trans (and_congr ⟨g.symm.onSide h.symm hf, g.onSide h huv⟩
            ⟨g.symm.noCommonNear h.symm, g.noCommonNear h⟩)
      · obtain ⟨d, hd1, hd2⟩ := hcr e (g.crossesAt h huv hx)
        exact ⟨d, g.symm.signed h.symm hf hd1, hd2⟩
  · rcases hraise (g.raises h hr) with hm | ⟨e, he⟩
    · exact Or.inl (g.symm.matchedOut h.symm hm)
    · exact Or.inr ⟨e, g.symm.onSide h.symm hf he⟩
  · rintro ⟨x, hx, y, hy, hsx, hyt, he⟩
    have S : Share a b s t 1 (-1) := ⟨x, hx, y, hy, by rw [one_mul]; exact sub_pos.2 hsx,
      by rw [neg_one_mul, neg_sub]; exact sub_pos.2 hyt, he⟩
    have S' := g.share h g.hJ h.hJ S
    rw [g.φs, h.φs] at S'
    obtain ⟨x', hx', y', hy', s1, t1, e⟩ := S'
    rw [one_mul] at s1
    rw [neg_one_mul, neg_sub] at t1
    exact hno ⟨x', hx', y', hy', sub_pos.1 s1, sub_pos.1 t1, e⟩

end IGBlueprint.Lib.N27_5
