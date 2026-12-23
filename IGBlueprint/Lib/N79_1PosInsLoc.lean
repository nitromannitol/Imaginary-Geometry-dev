import IGBlueprint.Lib.N79_1PosIds
import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N61_4FinGer

/-!
# `InsideStep`, the general lemma: two curves which follow two arcs of rays go on together

No band and no field: two simple curves with the same past, each of which runs near the common tip along an arc of a ray. When
simple pieces of the two rays do not branch (`NoBranch`), the curves have a longer common part (`Further`).
-/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib.N79_1Nest

/-- Simple pieces of the two curves do not branch. -/
def ApartRays (R S : Curve) : Prop := ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
  (R.part u v).Simple → (S.part u' v').Simple → NoBranch (R.part u v) (S.part u' v')

theorem subarc_eq {A R : Curve} (hA : A.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : (A.part a b).subarc R) : ∃ p q : ℝ, 0 ≤ p ∧ p < q ∧ q ≤ 1 ∧ R.part p q = A.part a b := by
  have hs := N4_5B.simple_part hA ha hab hb
  obtain ⟨p, hp, q, hq, e⟩ := h
  refine ⟨p, q, hp.1, hq.1.lt_of_ne fun h => ?_, hq.2, e⟩
  subst h
  have h1 := congrArg Curve.start e
  have h2 := congrArg Curve.finish e
  rw [N1_1J.part_start, N1_1J.part_start] at h1
  rw [N31_6.finish_part, N31_6.finish_part] at h2
  exact hab.ne (hA ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ (h1.symm.trans h2))

/-- A strict clock of a part of a simple curve: `C.run (k y) = A.run y`. -/
theorem part_time {A : Curve} (hA : A.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ k : ℝ → ℝ, k a = 0 ∧ k b = 1 ∧ ContinuousOn k (Icc a b) ∧ StrictMonoOn k (Icc a b) ∧
      (∀ y ∈ Icc a b, (A.part a b).run (k y) = A.run y) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → (A.part a b).run '' Icc (k x) (k y) = A.run '' Icc x y := by
  have hs := N4_5B.simple_part hA ha hab hb
  have ht : A.run '' Icc a b = (A.part a b).run '' Icc 0 1 := by
    rw [← N15_1.trace_part A ha hab.le hb]; rfl
  obtain ⟨k, h1, h2, h3, h4, -, h5, -⟩ := arc_change hA hs ha hab.le hb le_rfl zero_le_one le_rfl ht
    (N1_1J.part_start A a b).symm
  refine ⟨k, h1, h2, h3, h4, h5, fun x hx y hy hxy => ?_⟩
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  rw [← (h3.mono hsub).image_Icc_of_monotoneOn hxy (h4.monotoneOn.mono hsub), image_image]
  exact image_congr fun z hz => h5 z (hsub hz)

/-- **The curves go on together.** -/
theorem further_of_noBranch {A G : Curve} (hA : A.Simple) (hG : G.Simple) {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (he : A.part 0 t = G.part 0 u) {a b a' b' : ℝ} (ha : 0 ≤ a) (hat : a < t) (htb : t < b) (hb : b ≤ 1)
    (ha' : 0 ≤ a') (hau : a' < u) (hub : u < b') (hb' : b' ≤ 1) (hn : NoBranch (A.part a b) (G.part a' b')) : Further A G t u := by
  have him : A.run '' Icc 0 t = G.run '' Icc 0 u := by
    rw [← N15_1.trace_part A le_rfl ht.1.le ht.2.le, he, N15_1.trace_part G le_rfl hu.1.le hu.2.le]
  have h0 : A.run 0 = G.run 0 := by
    have h1 := congrArg Curve.start he
    rwa [N1_1J.part_start, N1_1J.part_start] at h1
  obtain ⟨σ, hσ0, hσt, hσc, hσm, hσmap, hσG, -⟩ := arc_change hA hG le_rfl ht.1.le ht.2.le le_rfl hu.1.le hu.2.le him h0
  have htI : t ∈ Icc (0:ℝ) t := ⟨ht.1.le, le_rfl⟩
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, max a 0 < x ∧ x < t ∧ a' < σ x := by
    have h1 : ∀ᶠ x in 𝓝[Icc 0 t] t, a' < σ x := (hσc t htI).eventually (lt_mem_nhds (hσt.symm ▸ hau))
    have h2 : ∀ᶠ x in 𝓝[<] t, a' < σ x ∧ max a 0 < x := by
      refine Eventually.and ?_ (Ioo_mem_nhdsLT (max_lt hat ht.1) |> fun h => by filter_upwards [h] with x hx using hx.1)
      rw [← nhdsWithin_Ioo_eq_nhdsLT ht.1]
      exact h1.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
    obtain ⟨x, hx, hx'⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨x, hx.2, hx', hx.1⟩
  have hx0 : 0 < x := (le_max_right _ _).trans_lt hx1
  have hxa : a < x := (le_max_left _ _).trans_lt hx1
  have hxI : x ∈ Icc (0:ℝ) t := ⟨hx0.le, hx2.le⟩
  have hσx : σ x < u := hσt ▸ hσm hxI htI hx2
  have hcom : A.run '' Icc x t = G.run '' Icc (σ x) u := by
    have h1 : σ '' Icc x t = Icc (σ x) (σ t) := (hσc.mono (Icc_subset_Icc_left hx0.le)).image_Icc_of_monotoneOn hx2.le
      (hσm.monotoneOn.mono (Icc_subset_Icc_left hx0.le))
    rw [← hσt, ← h1, image_image]
    exact image_congr fun y hy => (hσG y ⟨hx0.le.trans hy.1, hy.2⟩).symm
  have hab := hat.trans htb
  have hab' := hau.trans hub
  obtain ⟨k, k0, k1, kc, km, kr, ki⟩ := part_time hA ha hab hb
  obtain ⟨l, l0, l1, lc, lm, lr, li⟩ := part_time hG ha' hab' hb'
  have mx : x ∈ Icc a b := ⟨hxa.le, (hx2.trans htb).le⟩
  have mt : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have nx : σ x ∈ Icc a' b' := ⟨hx3.le, (hσx.trans hub).le⟩
  have nu : u ∈ Icc a' b' := ⟨hau.le, hub.le⟩
  have na : a' ∈ Icc a' b' := ⟨le_rfl, hab'.le⟩
  have nb : b' ∈ Icc a' b' := ⟨hab'.le, le_rfl⟩
  obtain ⟨r, hr, s, hs, hrs⟩ := hn (k x) (k t) (l (σ x)) (l u)
    (k0 ▸ km.monotoneOn ma mx mx.1) (km mx mt hx2) (k1 ▸ km mt mb htb) (l0 ▸ lm.monotoneOn na nx nx.1)
    (lm nx nu hσx) (l1 ▸ lm nu nb hub) (by rw [ki x mx t mt hx2.le, li _ nx u nu hσx.le, hcom])
    (by rw [kr x mx, lr _ nx, hσG x hxI])
  -- back to the times of the curves
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Icc a b, k y = r := by
    have h1 := kc.image_Icc_of_monotoneOn hab.le km.monotoneOn
    rw [k0, k1] at h1
    have h2 : r ∈ k '' Icc a b := by rw [h1]; exact ⟨(k0 ▸ km.monotoneOn ma mt mt.1).trans hr.1.le, hr.2⟩
    exact h2
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Icc a' b', l z = s := by
    have h1 := lc.image_Icc_of_monotoneOn hab'.le lm.monotoneOn
    rw [l0, l1] at h1
    have h2 : s ∈ l '' Icc a' b' := by rw [h1]; exact ⟨(l0 ▸ lm.monotoneOn na nu nu.1).trans hs.1.le, hs.2⟩
    exact h2
  have hty : t < y := (km.lt_iff_lt mt hy).1 hr.1
  have huz : u < z := (lm.lt_iff_lt nu hz).1 hs.1
  rw [ki t mt y hy hty.le, li u nu z hz huz.le] at hrs
  refine ⟨y, ⟨hty, hy.2.trans hb⟩, z, ⟨huz, hz.2.trans hb'⟩, ?_⟩
  refine part_eq_part hA hG ⟨ht.1.trans hty, hy.2.trans hb⟩ ⟨hu.1.trans huz, hz.2.trans hb'⟩ ?_ h0
  rw [image_split _ ht.1.le hty.le, image_split _ hu.1.le huz.le, him, hrs]

/-- **The general lemma.** Near the common tip the curves run along arcs of two rays whose simple pieces do not branch. -/
theorem further_of_rays {A G R S : Curve} (hA : A.Simple) (hG : G.Simple) {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (he : A.part 0 t = G.part 0 u) {a b a' b' : ℝ} (ha : 0 ≤ a) (hat : a < t) (htb : t < b) (hb : b ≤ 1)
    (ha' : 0 ≤ a') (hau : a' < u) (hub : u < b') (hb' : b' ≤ 1) (hAR : (A.part a b).subarc R) (hGS : (G.part a' b').subarc S)
    (hn : ApartRays R S) : Further A G t u := by
  obtain ⟨p, q, hp, hpq, hq, e⟩ := subarc_eq hA ha (hat.trans htb) hb hAR
  obtain ⟨p', q', hp', hpq', hq', e'⟩ := subarc_eq hG ha' (hau.trans hub) hb' hGS
  refine further_of_noBranch hA hG ht hu he ha hat htb hb ha' hau hub hb' ?_
  rw [← e, ← e']
  exact hn p q p' q' hp hpq hq hp' hpq' hq' (e ▸ N4_5B.simple_part hA ha (hat.trans htb) hb)
    (e' ▸ N4_5B.simple_part hG ha' (hau.trans hub) hb')

end IGBlueprint.Lib.N79_1Pos
