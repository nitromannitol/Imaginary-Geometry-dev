import IGBlueprint.Lib.N43_4FinMrg

/-!
# Node 43.4: from pieces to whole excursions

`helped_of_same`: if every compact piece of a simple curve in the half-plane is a piece of one of the curves `R i`, and these
curves go on together after a common point, then each excursion is followed by one curve up to its end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint

local notation "𝕀" => unitInterval

/-- The first part of a common stretch. -/
theorem Same.init {c d : Curve} {a b a' b' : ℝ} (h : Same c a b d a' b') (hc : c.Simple) (hd : d.Simple) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (ha' : 0 ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ 1) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ t' ∈ Icc a' b', Same c a t d a' t' ∧ Same c t b d t' b' := by
  obtain ⟨φ, -, hm, h0, h1, hB, hd'⟩ := h.clock hc hd ha hab hb ha' hab' hb'
  have ha0 : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb0 : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine ⟨φ t, hB.mapsTo ht, ⟨h.1, Subset.antisymm ?_ ?_⟩, ⟨(hd' t ht).symm, Subset.antisymm ?_ ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.trans ht.2⟩
    exact ⟨φ x, ⟨(hB.mapsTo hx').1, hm.monotoneOn hx' ht hx.2⟩, hd' x hx'⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hB.surjOn ⟨hy.1, hy.2.trans (hB.mapsTo ht).2⟩
    exact ⟨x, ⟨hx.1, (hm.le_iff_le hx ht).1 hy.2⟩, (hd' x hx).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Icc a b := ⟨ht.1.trans hx.1, hx.2⟩
    exact ⟨φ x, ⟨hm.monotoneOn ht hx' hx.1, (hB.mapsTo hx').2⟩, hd' x hx'⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hB.surjOn ⟨(hB.mapsTo ht).1.trans hy.1, hy.2⟩
    exact ⟨x, ⟨(hm.le_iff_le ht hx).1 hy.1, hx.2⟩, (hd' x hx).symm⟩

/-- Compact pieces of `c` are pieces of the curves `R i`, whose seeds are near the start of the piece. -/
def Pieces (c : Curve) (d : ℕ → ℂ) (R : ℕ → Curve) : Prop :=
  ∀ r u v : ℝ, 0 < r → r < u → u < v → v < 1 → c.run '' Icc r v ⊆ half → ∀ O ∈ 𝓝 (c.run r),
    ∃ i, ∃ t ∈ Ioo r u, ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧ pt (d i) ∈ O ∧ Same c t v (R i) q q'

/-- **From pieces to excursions.** -/
theorem helped_of_same {c : Curve} {d : ℕ → ℂ} {R : ℕ → Curve} (hc : c.Simple) (h1 : c.finish ∉ half) (hP : Pieces c d R)
    (hR : ∀ i, (R i).Simple ∧ (R i).start ∈ half ∧ (R i).openTrace ⊆ half ∧ (R i).finish ∉ half)
    (hJ : ∀ i j, ∀ p ∈ 𝕀, ∀ q ∈ 𝕀, (R i).run p = (R j).run q → (R i).run p ∈ half → Joins (R i) p (R j) q) : Helped c d R := by
  intro r t hr hrt ht hin O hO
  have hop : IsOpen half := N17_2Far.isOpen_half
  -- the end of the excursion
  obtain ⟨e, he, hein, heout⟩ : ∃ e ∈ Ioc t 1, c.run '' Ico t e ⊆ half ∧ c.run e ∉ half := by
    have hcl : IsClosed (Icc t 1 ∩ c.run ⁻¹' halfᶜ) := isClosed_Icc.inter (hop.isClosed_compl.preimage (cont c))
    have hne : (Icc t 1 ∩ c.run ⁻¹' halfᶜ).Nonempty := ⟨1, ⟨ht.le, le_rfl⟩, h1⟩
    have hbd : BddBelow (Icc t 1 ∩ c.run ⁻¹' halfᶜ) := ⟨t, fun x hx => hx.1.1⟩
    have hm := hcl.csInf_mem hne hbd
    have htin : c.run t ∈ half := hin ⟨t, ⟨hrt, le_rfl⟩, rfl⟩
    refine ⟨_, ⟨hm.1.1.lt_of_ne fun e => hm.2 (e ▸ htin), hm.1.2⟩, ?_, hm.2⟩
    rintro _ ⟨x, hx, rfl⟩
    by_contra hcon
    exact absurd (csInf_le hbd ⟨⟨hx.1, hx.2.le.trans hm.1.2⟩, hcon⟩) (not_le.2 hx.2)
  -- the first time
  obtain ⟨r₁, hr₁, hO₁⟩ : ∃ r₁ ∈ Ioo r t, O ∈ 𝓝 (c.run r₁) := by
    have h2 : ∀ᶠ x in 𝓝 r, O ∈ 𝓝 (c.run x) := (cont c).continuousAt.eventually (eventually_mem_nhds_iff.2 hO)
    have h3 : ∀ᶠ x in 𝓝[>] r, x ∈ Ioo r t := Ioo_mem_nhdsGT hrt
    exact ((h3.and (h2.filter_mono nhdsWithin_le_nhds)).exists).imp fun x hx => hx
  have hr₁0 : 0 < r₁ := hr.trans_lt hr₁.1
  set u := (r₁ + t) / 2 with hu
  have hu1 : r₁ < u := by rw [hu]; linarith [hr₁.2]
  have hu2 : u < t := by rw [hu]; linarith [hr₁.2]
  have hall : ∀ v ∈ Ico t e, c.run '' Icc r₁ v ⊆ half := by
    rintro v hv _ ⟨x, hx, rfl⟩
    rcases le_total x t with h2 | h2
    · exact hin ⟨x, ⟨hr₁.1.trans_le hx.1, h2⟩, rfl⟩
    · exact hein ⟨x, ⟨h2, hx.2.trans_lt hv.2⟩, rfl⟩
  have huI : c.run u ∈ half := hall t ⟨le_rfl, he.1⟩ ⟨u, ⟨hu1.le, hu2.le⟩, rfl⟩
  obtain ⟨i, t', ht', q, q', hq0, hqq, hq1, hdi, hS⟩ := hP r₁ u t hr₁0 hu1 hu2 ht (hall t ⟨le_rfl, he.1⟩) O hO₁
  have ht'0 : 0 < t' := hr₁0.trans ht'.1
  have ht't : t' < t := ht'.2.trans hu2
  obtain ⟨hRs, hR0, hRo, hR1⟩ := hR i
  obtain ⟨p, hp, hS1, hS2⟩ := hS.init hc hRs ht'0.le ht't.le ht.le hq0 hqq hq1 (t := u) ⟨ht'.2.le, hu2.le⟩
  have hpI : p ∈ 𝕀 := ⟨hq0.trans hp.1, hp.2.trans hq1⟩
  -- the same curve follows up to every later time of the excursion
  have key : ∀ v ∈ Ico t e, ∃ x ∈ Icc p 1, Same c u v (R i) p x := fun v hv => by
    have hv1 : v < 1 := hv.2.trans_le he.2
    obtain ⟨j, s, hs, y, y', hy0, hyy, hy1, -, hT⟩ := hP r₁ u v hr₁0 hu1 (hu2.trans_le hv.1) hv1 (hall v hv) univ univ_mem
    have hs0 : 0 ≤ s := (hr₁0.trans hs.1).le
    have huv : u ≤ v := hu2.le.trans hv.1
    obtain ⟨m, hm, -, hT2⟩ := hT.init hc (hR j).1 hs0 (hs.2.le.trans huv) hv1.le hy0 hyy hy1 (t := u) ⟨hs.2.le, huv⟩
    have hmI : m ∈ 𝕀 := ⟨hy0.trans hm.1, hm.2.trans hy1⟩
    have h2 : (R j).run m = (R i).run p := hT2.1.symm.trans hS2.1
    have h3 := hJ j i m hmI p hpI h2 (hT2.1 ▸ huI)
    obtain ⟨x, hx, h4, -⟩ := Same.init h3 (hR j).1 hRs hmI.1 hmI.2 le_rfl hpI.1 hpI.2 le_rfl (t := y') ⟨hm.2, hy1⟩
    exact ⟨x, hx, hT2.trans h4⟩
  choose! x hx hxS using key
  have hu0 : 0 ≤ u := (hr₁0.trans hu1).le
  have hxmono : MonotoneOn x (Ico t e) := fun v hv v' hv' hvv => by
    have huv : u ≤ v := hu2.le.trans hv.1
    obtain ⟨y, hy, h4, -⟩ := (hxS v' hv').init hc hRs hu0 (hu2.le.trans hv'.1) (hv'.2.trans_le he.2).le hpI.1 (hx v' hv').1
      (hx v' hv').2 (t := v) ⟨huv, hvv⟩
    have h5 : (R i).run (x v) = (R i).run y := by
      rw [← Same.finish (hxS v hv) hc hRs hu0 huv (hv.2.trans_le he.2).le hpI.1 (hx v hv).1 (hx v hv).2,
        ← Same.finish h4 hc hRs hu0 huv (hv.2.trans_le he.2).le hpI.1 hy.1 (hy.2.trans (hx v' hv').2)]
    rw [hRs ⟨hpI.1.trans (hx v hv).1, (hx v hv).2⟩ ⟨hpI.1.trans hy.1, hy.2.trans (hx v' hv').2⟩ h5]
    exact hy.2
  have hfin : ∀ v ∈ Ico t e, c.run v = (R i).run (x v) := fun v hv =>
    Same.finish (hxS v hv) hc hRs hu0 (hu2.le.trans hv.1) (hv.2.trans_le he.2).le hpI.1 (hx v hv).1 (hx v hv).2
  -- the limit
  set X := x '' Ico t e with hX
  have hXne : X.Nonempty := ⟨x t, t, ⟨le_rfl, he.1⟩, rfl⟩
  have hXb : BddAbove X := ⟨1, by rintro _ ⟨v, hv, rfl⟩; exact (hx v hv).2⟩
  set z := sSup X with hz
  have hz1 : z ≤ 1 := csSup_le hXne (by rintro _ ⟨v, hv, rfl⟩; exact (hx v hv).2)
  have hpz : p ≤ z := (hx t ⟨le_rfl, he.1⟩).1.trans (le_csSup hXb ⟨t, ⟨le_rfl, he.1⟩, rfl⟩)
  have hlim : Tendsto x (𝓝[<] e) (𝓝 z) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨v, hv, rfl⟩, hav⟩ := exists_lt_of_lt_csSup hXne ha
      filter_upwards [Ioo_mem_nhdsLT hv.2] with v' hv'
      exact hav.trans_le (hxmono hv ⟨hv.1.trans hv'.1.le, hv'.2⟩ hv'.1.le)
    · filter_upwards [Ioo_mem_nhdsLT he.1] with v' hv'
      exact (le_csSup hXb ⟨v', ⟨hv'.1.le, hv'.2⟩, rfl⟩).trans_lt ha
  have hze : (R i).run z = c.run e := by
    have l1 : Tendsto (fun v => (R i).run (x v)) (𝓝[<] e) (𝓝 ((R i).run z)) := ((cont (R i)).tendsto z).comp hlim
    have l2 : Tendsto c.run (𝓝[<] e) (𝓝 (c.run e)) := ((cont c).tendsto e).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique l1 (l2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT he.1] with v hv
    exact hfin v ⟨hv.1.le, hv.2⟩
  have hz' : z = 1 := by
    by_contra hcon
    refine heout (hze ▸ ?_)
    rcases (hpI.1.trans hpz).eq_or_lt with h0 | h0
    · rw [← h0]; exact hR0
    · exact hRo ⟨z, ⟨h0, lt_of_le_of_ne hz1 hcon⟩, rfl⟩
  rw [hz'] at hze
  have hmain : Same c u e (R i) p 1 := by
    refine ⟨hS2.1, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases hy.2.eq_or_lt with h2 | h2
      · exact ⟨1, ⟨hpI.2, le_rfl⟩, by rw [h2, hze]⟩
      · have hv : max y t ∈ Ico t e := ⟨le_max_right _ _, max_lt h2 he.1⟩
        obtain ⟨y', hy', hy2⟩ := (hxS _ hv).2.subset ⟨y, ⟨hy.1, le_max_left _ _⟩, rfl⟩
        exact ⟨y', ⟨hy'.1, hy'.2.trans (hx _ hv).2⟩, hy2⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases hy.2.eq_or_lt with h2 | h2
      · exact ⟨e, ⟨hu2.le.trans he.1.le, le_rfl⟩, by rw [h2, hze]⟩
      · obtain ⟨_, ⟨v, hv, rfl⟩, hyv⟩ := exists_lt_of_lt_csSup hXne (h2.trans_eq hz'.symm)
        obtain ⟨y', hy', hy2⟩ := (hxS v hv).2.symm.subset ⟨y, ⟨hy.1, hyv.le⟩, rfl⟩
        exact ⟨y', ⟨hy'.1, hy'.2.trans hv.2.le⟩, hy2⟩
  have hfull := hS1.append hmain ht'.2.le (hu2.le.trans he.1.le) hp.1 hpI.2
  have hin' : c.run '' Ico t' e ⊆ half := by
    rintro _ ⟨y, hy, rfl⟩
    rcases le_total y t with h2 | h2
    · exact hin ⟨y, ⟨hr₁.1.trans (ht'.1.trans_le hy.1), h2⟩, rfl⟩
    · exact hein ⟨y, ⟨h2, hy.2⟩, rfl⟩
  have hq2 : q < 1 := (hqq.trans hq1).lt_of_ne fun h2 => by
    refine hR1 ?_
    show (R i).run 1 ∈ half
    rw [← h2, ← hfull.1]
    exact hin' ⟨t', ⟨le_rfl, ht't.trans he.1⟩, rfl⟩
  exact ⟨i, t', ⟨hr₁.1.trans ht'.1, ht't⟩, q, ⟨hq0, hq2⟩, e, he, hdi, hin', heout, hfull.1, hfull.2⟩

end IGBlueprint.Lib.N43_4Fin
