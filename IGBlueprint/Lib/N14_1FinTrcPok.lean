import IGBlueprint.Lib.N14_1FinTrcPokWrd
import IGBlueprint.Lib.N14_1FinTrcLstTop

/-!
# The pocket step

`pocketK`: the text of `PocketS` with the energy `K * E` in the conclusion, `K` an absolute constant (the function of the gate lemma is `ψ ∘ u`, which is
`0` near the path of `Way0` and not only on it). `chainS_of_arcs`: with `lastS` the chain of cuts follows from the arcs, `ArcsS s → ChainS s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcPok
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht ext)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- **`PocketS` with an absolute factor of the energy.** -/
def PocketK : Prop := ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (B E B₁ ρ : ℝ) (R : Region) (d : ChordData) (q : Side → Pok) (u v : ℂ → ℝ) (x : ChordData)
  (φ : SphereMap), 0 < B → Tfn u E → Tfn v E → (∀ z, ‖fderiv ℝ v z‖ ≤ B₁) → (∀ z ∈ tsupport v, ‖z‖ ≤ ρ) → (∀ p ∈ R, ext u p = 0) →
    Poks N B d q u v → Rmd d q u N B x φ → Way0 u x → ∃ b, N14_1FinTrc.Ends b ∧ Link N B (K * E) B₁ ρ R d b ∧ Link N B (K * E) B₁ ρ R b x

variable {N : ℕ} {B : ℝ} {d x : ChordData} {q : Side → Pok} {u v : ℂ → ℝ} {φ : SphereMap}

/-- **The data between.** The two cuts, one for each bank. -/
theorem between (P : Poks N B d q u v) (R : Rmd d q u N B x φ) (W : Way0 u x) : ∃ (b : ChordData) (φ₁ φ₂ : SphereMap) (κ κ' : ℝ → ℂ) (b₀ c₀ b₁ c₁ : ℝ),
    N14_1FinTrc.Ends b ∧ b.bounded N B ∧ One .left (q .left).κ (q .left).κ' (q .left).b (q .left).c (q .left).b' (q .left).c' d b φ₁ u v ∧
      One .right κ κ' b₀ c₀ b₁ c₁ b x φ₂ u v := by
  have L := P.ok .left
  have T := P.ok .right
  obtain ⟨φ₁, h1, o1⟩ := och_of L.sct'
  obtain ⟨-, h0, -⟩ := och_of T.sct'
  have far : ∀ j, ∀ r ∈ j.opp.ray, realPt r ∉ (q j).far := by
    rintro j r hr ⟨_, ⟨t, ht, rfl⟩, e⟩
    rcases (P.ok j).sct'.real_ends ht (OnePoint.coe_injective e) with rfl | rfl
    · exact ray_opp_not (P.ok j).sct'.out (.inr hr)
    · exact ray_opp_not (P.ok j).sct'.inn (.inr hr)
  have far0 : ∀ j, pt 0 ∉ (q j).far := fun j => by obtain ⟨_, h, -⟩ := och_of (P.ok j).sct'; exact h.n0
  have hr : ∀ r ∈ Side.right.ray, realPt r ∉ (q .left).far := far .left
  have hl : ∀ r ∈ Side.left.ray, realPt r ∉ (q .right).far := far .right
  have sp := disjoint_left.1 P.sep
  -- the pocket of the right bank before the chart
  obtain ⟨κ, b₀, c₀, s0, s1, s2, s3⟩ := pull h1 T.sct (by
    rintro t ht ⟨_, h, e⟩; exact sp (.inr h) (.inl ⟨t, ht, (OnePoint.coe_injective e).symm⟩)) hr
  obtain ⟨κ', b₁, c₁, t0, t1, t2, t3⟩ := pull h1 T.sct' (by
    rintro t ht ⟨_, h, e⟩; exact sp (.inr h) (.inr ⟨t, ht, (OnePoint.coe_injective e).symm⟩)) hr
  -- the factor
  obtain ⟨φ₂, c2, e2⟩ := h1.facto R.cht (fun p hp h => disjoint_left.1 (R.off .left) ⟨p, hp, rfl⟩ h) ⟨pt 0, closed_pt (z := 0) le_rfl, R.zero⟩
  have pz : pt 0 ∈ closure half := closed_pt (z := 0) le_rfl
  have hC : ∀ p ∈ closure half, p ∈ pt '' (κ' '' I) ↔ φ₁ p ∈ (q .right).far := fun p hp => by
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [t1 t ht]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
      exact ⟨_, ⟨t, ht, rfl⟩, h1.cht.inj (closed_pt (t0.im_nonneg ht)) hp ((t1 t ht).trans e)⟩
  have h2 : Och φ₂ (pt '' (κ' '' I)) := by
    obtain ⟨_, h3, -⟩ := och_of t0
    refine ⟨c2, h1.cht.inj (c2.maps pz) pz (by rw [e2 _ pz, R.zero, h1.zero]),
      h1.cht.inj (c2.maps N17_2Chart.pole_mem) N17_2Chart.pole_mem (by rw [e2 _ N17_2Chart.pole_mem, R.top, h1.top]), h3.cl, h3.n0, h3.np, fun y hy => ?_⟩
    rw [hC _ (subset_closure hy), e2 _ (real_closed y)]
    obtain ⟨j, hj⟩ := R.bd y (by rw [← e2 _ (real_closed y)]; exact h1.cht.up hy)
    cases j
    · exact absurd (by rw [e2 _ (real_closed y)]; exact hj) (o1 _ hy)
    · exact hj
  have hl2 : ∀ r ∈ Side.left.ray, realPt r ∉ pt '' (κ' '' I) := by
    rintro r hr' ⟨_, ⟨t, ht, rfl⟩, e⟩
    rcases t0.real_ends ht (OnePoint.coe_injective e) with rfl | rfl
    · exact ray_opp_not t0.out (.inr hr')
    · exact ray_opp_not t0.inn (.inr hr')
  -- the maps of the marks
  obtain ⟨g₂, m2, z2, G2⟩ := mono_of .left (fun t r => φ₂ (realPt t) = realPt r) (fun t ht => h2.real_on hl2 ht)
    fun t ht t' ht' r r' a1 a2 a3 => (h2.mono_iff ht ht' a1 a2).2 a3
  obtain ⟨g₁, m1, z1, G1⟩ := mono_of .right (fun t r => φ₁ (realPt r) = realPt t) (fun t ht => h1.real_in ht fun y hy _ => hr y hy)
    fun t ht t' ht' r r' a1 a2 a3 => (h1.mono_iff (h1.pre_sign ht a1) (h1.pre_sign ht' a2) a1 a2).1 a3
  set b : ChordData := ⟨mix (push g₂ x.w) (push g₁ d.w), d.f ∘ φ₁⟩ with hb
  have bl : b.w.legal := mix_legal (push_legal m2 z2 R.legal) (push_legal m1 z1 P.legal)
  have bg : b.good := good_comp P.good h1.cht bl fun _ _ => rfl
  have xg : x.good := good_comp P.good R.cht R.legal R.eq
  have cl : ∀ r ∈ Side.left.ray, b.w.cum .left |g₂ r| = x.w.cum .left |r| := fun r hr' => by
    show (push g₂ x.w).cum .left |g₂ r| = _
    refine push_cum fun m hm => ?_
    rcases mark_ray R.legal.1 hm with h | h
    · rw [h, z2, abs_zero]; exact ⟨fun _ => abs_nonneg _, fun _ => abs_nonneg _⟩
    · exact h2.mono_iff h hr' (G2 _ h).2 (G2 _ hr').2
  have cr : ∀ r ∈ Side.right.ray, b.w.cum .right |g₁ r| = d.w.cum .right |r| := fun r hr' => by
    show (push g₁ d.w).cum .right |g₁ r| = _
    refine push_cum fun m hm => ?_
    rcases mark_ray P.legal.1 hm with h | h
    · rw [h, z1, abs_zero]; exact ⟨fun _ => abs_nonneg _, fun _ => abs_nonneg _⟩
    · exact (h1.mono_iff (G1 _ h).1 (G1 _ hr').1 (G1 _ h).2 (G1 _ hr').2).symm
  have val : ∀ r ∈ Side.right.ray, ∃ s ∈ Side.right.ray, φ₁ (realPt r) = realPt s := fun r hr' => h1.real_on hr hr'
  have lt1 : ∀ {r s r' s' : ℝ}, r ∈ Side.right.ray → s ∈ Side.right.ray → φ₁ (realPt r) = realPt r' → φ₁ (realPt s) = realPt s' → (|r| < |s| ↔ |r'| < |s'|) :=
    fun a1 a2 a3 a4 => by rw [← not_le, ← not_le]; exact not_congr (h1.mono_iff a2 a1 a4 a3).symm
  have mk0 : ∀ j, ∀ m ∈ x.w.atSide j, m.1 ∈ j.ray := fun j m hm => (mark_ray R.legal.1 hm).resolve_left fun h => by
    rcases R.mark j m hm with a | ⟨y, a1, -, a2, -⟩
    · rw [h, realPt_zero, R.zero] at a; exact far0 j a
    · rw [h, realPt_zero, R.zero, ← realPt_zero] at a2; exact ray_ne a1 (realPt_inj a2).symm
  obtain ⟨γ, w1, w2, w3, w4, w5⟩ := W
  refine ⟨b, φ₁, φ₂, κ, κ', b₀, c₀, b₁, c₁, fun p hp => ?_, ?_, ?_, ?_⟩
  · show d.f (φ₁ p) = pole ↔ _
    rw [P.ends _ (h1.cht.maps hp)]
    exact ⟨fun e => h1.cht.inj hp N17_2Chart.pole_mem (e.trans h1.top.symm), fun e => by rw [e, h1.top]⟩
  · exact mix_bdd (f₁ := x.f) (f₂ := d.f) (push_bdd m2 z2 R.legal.1 (f := x.f) R.bdd) (push_bdd m1 z1 P.legal.1 (f := d.f) P.bdd)
  · refine ⟨P.good, P.legal, bg, bl, h1, fun _ _ => rfl, L.sct, L.sct', L.inn, L.out, L.off, L.one, L.high, L.low, L.mark, fun m hm => ?_, fun i r hr' hf => ?_, ?_⟩
    · have hm : m ∈ (push g₂ x.w).atSide .left := hm
      rw [push_side] at hm
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      have e : φ₁ (realPt (g₂ n.1)) = φ (realPt n.1) := by rw [← (G2 _ (mk0 _ n hn)).2, e2 _ (real_closed _)]
      show φ₁ (realPt (g₂ n.1)) ∈ _ ∨ ∃ r ∈ _, _ ∧ φ₁ (realPt (g₂ n.1)) = _ ∧ _
      rw [e]; exact R.mark .left n hn
    · cases i
      · obtain ⟨y, a1, a2, a3⟩ := R.read .left r ⟨hr', hf rfl⟩
        refine ⟨g₂ y, (G2 y a1).1, ?_, (cl y a1).trans a3⟩
        rw [← (G2 y a1).2, e2 _ (real_closed _), a2]
      · exact ⟨g₁ r, (G1 r hr').1, (G1 r hr').2, cr r hr'⟩
    · exact ⟨φ ∘ γ, R.cht.cont.comp w1 w2, fun t ht => R.cht.maps (w2 ht), by show φ (γ 0) = _; rw [w3, R.zero], by show φ (γ 1) = _; rw [w4, R.top],
        fun t ht => by show ext u (d.f (φ (γ t))) = 0; rw [← R.eq _ (w2 ht)]; exact w5 t ht⟩
  · refine ⟨bg, bl, xg, R.legal, h2, fun p hp => ?_, s0, t0, (lt1 s0.inn t0.inn s3 t3).2 T.inn, (lt1 t0.out s0.out t2 s2).2 T.out, ?_, fun t ht => ?_,
      fun r hr' hle => ?_, fun r hr' hle => ?_, fun m hm => ?_, fun m hm => ?_, fun i r hr' hf => ?_, ?_⟩
    · show _ = d.f (φ₁ (φ₂ p)); rw [e2 p hp]; exact R.eq p hp
    · refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, e⟩
      have h3 : pt ((q .right).κ' s) = pt ((q .right).κ t) := by rw [← t1 s hs, ← s1 t ht, e]
      exact disjoint_left.1 T.off ⟨t, ht, rfl⟩ ⟨s, hs, OnePoint.coe_injective h3⟩
    · show ext u (d.f (φ₁ _)) = 1; rw [s1 t ht]; exact T.one t ht
    · obtain ⟨s, a1, a2⟩ := val r hr'
      show ext v (d.f (φ₁ _)) = 1; rw [a2]
      exact T.high s a1 ((h1.mono_iff hr' s0.inn a2 s3).2 hle)
    · obtain ⟨s, a1, a2⟩ := val r hr'
      show ext v (d.f (φ₁ _)) = 0; rw [a2]
      exact T.low s a1 ((h1.mono_iff s0.out hr' s2 a2).2 hle)
    · have hm : m ∈ (push g₁ d.w).atSide .right := hm
      rw [push_side] at hm
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      have hn0 : n.1 ∈ Side.right.ray := (mark_ray P.legal.1 hn).resolve_left fun h => by
        have hb := abs_pos.2 (ray_ne T.sct.out)
        rcases T.mark n hn with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [h, abs_zero] at a
        · linarith [abs_nonneg (q .right).c']
        · linarith
      obtain ⟨g, hg⟩ := G1 _ hn0
      rcases T.mark n hn with ⟨a, a'⟩ | ⟨a, a'⟩
      · exact .inl ⟨(lt1 t0.inn g t3 hg).2 a, (lt1 g t0.out hg t2).2 a'⟩
      · refine .inr ⟨(h1.mono_iff s0.out g s2 hg).1 a, fun r hr' hle => ?_⟩
        obtain ⟨s, a1, a2⟩ := val r hr'
        show ext u (d.f (φ₁ _)) = 0; rw [a2]
        exact a' s a1 ((h1.mono_iff g hr' hg a2).2 hle)
    · have cm := c2.maps (real_closed m.1)
      rcases R.mark .right m hm with a | ⟨y, a1, a2, a3, a4⟩
      · left; rw [hC _ cm, e2 _ (real_closed _)]; exact a
      · obtain ⟨g, hg⟩ := G1 _ a1
        refine .inr ⟨g₁ y, g, (h1.mono_iff s0.out g s2 hg).1 a2, h1.cht.inj cm (real_closed _) (by rw [e2 _ (real_closed _), a3, hg]), fun r hr' hle => ?_⟩
        obtain ⟨s, b1, b2⟩ := val r hr'
        show ext u (d.f (φ₁ _)) = 0; rw [b2]
        exact a4 s b1 ((h1.mono_iff g hr' hg b2).2 hle)
    · cases i
      · obtain ⟨y, a1, a2⟩ := h2.real_in hr' fun z hz _ => hl2 z hz
        refine ⟨y, a1, a2, ?_⟩
        rw [← cl y a1, show g₂ y = r from realPt_inj ((G2 y a1).2.symm.trans a2)]
      · obtain ⟨s, a1, a2⟩ := val r hr'
        have hs : (q .right).free .right s := ⟨a1, (hf rfl).imp (lt1 hr' t0.inn a2 t3).1 (lt1 t0.out hr' t2 a2).1⟩
        obtain ⟨y, b1, b2, b3⟩ := R.read .right s hs
        refine ⟨y, b1, h1.cht.inj (c2.maps (real_closed _)) (real_closed _) (by rw [e2 _ (real_closed _), b2, a2]), ?_⟩
        rw [b3, ← cr s a1, show g₁ s = r from h1.inj_real (G1 s a1).2 a2]
    · exact ⟨φ₂ ∘ γ, c2.cont.comp w1 w2, fun t ht => c2.maps (w2 ht), by show φ₂ (γ 0) = _; rw [w3, h2.zero], by show φ₂ (γ 1) = _; rw [w4, h2.top],
        fun t ht => by show ext u (d.f (φ₁ (φ₂ (γ t)))) = 0; rw [e2 _ (w2 ht), ← R.eq _ (w2 ht)]; exact w5 t ht⟩

/-- **The pocket step.** -/
theorem pocketK : PocketK := by
  obtain ⟨K, hK, H⟩ := flat
  refine ⟨max K 1, lt_max_of_lt_left hK, fun N B E B₁ ρ S d q u v x φ _ tu tv v1 v2 hu P R W => ?_⟩
  obtain ⟨u', tu', f1, f2⟩ := H u E tu
  have hE := tu.nonneg
  have tu'' : Tfn u' (max K 1 * E) := ⟨tu'.smooth, tu'.supp, tu'.cost.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)⟩
  have tv' : Tfn v (max K 1 * E) := ⟨tv.smooth, tv.supp, tv.cost.trans (le_mul_of_one_le_left hE (le_max_right _ _))⟩
  have hS : ∀ p ∈ S, ext u' p = 0 := fun p hp => f1 p (by rw [hu p hp]; norm_num)
  obtain ⟨b, φ₁, φ₂, κ, κ', b₀, c₀, b₁, c₁, e, bb, O1, O2⟩ := between P R W
  obtain ⟨h, m, m', U, σ, C⟩ := O1.cut P.bdd bb tu tu'' f1 f2 tv' v1 v2
  obtain ⟨h', n, n', U', σ', C'⟩ := O2.cut bb R.bdd tu tu'' f1 f2 tv' v1 v2
  exact ⟨b, e, ⟨h, m, m', u', U, v, σ, C, hS⟩, ⟨h', n, n', u', U', v, σ', C', hS⟩⟩

/-- **The chain of cuts from the last region and the arcs.** -/
theorem chainS_of_two {s : Side} (h2 : LastS) (h3 : ArcsS s) : ChainS s := by
  obtain ⟨K, -, h1⟩ := pocketK
  intro L B hB
  obtain ⟨a₀, b0, h⟩ := h3 L B hB
  refine ⟨L, B, hB, a₀, b0, fun a ha θ i0 i1 e γ hγ G hG => ?_⟩
  obtain ⟨σ₀, s0, h⟩ := h a ha θ i0 i1 e γ hγ G hG
  refine ⟨σ₀, s0, fun σ j0 j1 => ?_⟩
  obtain ⟨E, B₁, ρ, u, v, tu, tv, v1, v2, hu, h⟩ := h σ j0 j1
  refine ⟨K * E, B₁, ρ, fun X Z d d' hT c t c' t' ℓ ℓ' hA hA' hℓ hℓ' hcr hw => ?_⟩
  obtain ⟨q, q', p, p', hm⟩ := h X Z d d' hT c t c' t' ℓ ℓ' hA hA' hℓ hℓ' hcr
  obtain ⟨x, φ, φ', r, r', w⟩ := h2 L B E _ _ q q' u v hB tu p p' hm (way0_of hw p.good hu)
  obtain ⟨b, e1, l1, l2⟩ := h1 L B E B₁ ρ _ _ q u v x φ hB tu tv v1 v2 hu p r w
  obtain ⟨b', e2, l3, l4⟩ := h1 L B E B₁ ρ _ _ q' u v x φ' hB tu tv v1 v2 hu p' r' w
  exact ⟨b, x, b', e1, r.ends p.ends, e2, l1, l2, l4.symm, l3.symm⟩

/-- **The chain of cuts rests on the arcs only.** -/
theorem chainS_of_arcs {s : Side} (h : ArcsS s) : ChainS s := chainS_of_two N14_1FinTrcLst.lastS h

end IGBlueprint.Lib.N14_1FinTrcPok
