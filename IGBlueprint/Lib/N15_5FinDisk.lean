import IGBlueprint.Lib.N5_2FinN
import IGBlueprint.Lib.N5_3FinShore
import IGBlueprint.Lib.N3_2Enclosure
import IGBlueprint.Lib.N6_6Pocket

/-!
# Node 15.5: the second line joins the first one in the pocket and follows it to its closing side

Let the good chord `A` visit the positive real points `v₁ < v₂` at the times `t₁ < t₂`, and let the
curve `B` start at a real point `x` between them, off `A`, and end at the pole. If the two curves
join at their first contact, or do not meet, then `B` visits `v₂`, and the part of `B` up to this visit
lies in every spherical disk that contains the arc of `A` between the times `t₁`, `t₂` and the real
segment `[v₁,v₂]` (**`follow_disk`**).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_5Fin

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N4_5D (Tsph)
open IGBlueprint.Lib.N3_2 (heightOf)

local notation "I" => unitInterval

theorem height_lt_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    heightOf (realPt a) < heightOf (realPt b) ↔ a < b := by
  constructor
  · intro h
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h1 | h1
    · exact lt_asymm h (height_abs (by rwa [abs_of_nonneg ha, abs_of_nonneg hb]))
    · rw [h1] at h
      exact lt_irrefl _ h
  · intro h
    exact height_abs (by rwa [abs_of_nonneg ha, abs_of_nonneg hb])

theorem fol_zero {F G : ℝ → Sph} (h : Fol F G) : G 0 = F 0 := by
  obtain ⟨s, hs, -, hr⟩ := h 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨r', hr', e⟩ := hr 0 ⟨le_rfl, hs.1⟩
  rwa [le_antisymm hr'.2 hr'.1] at e

/-- Equal tails follow one another. -/
theorem fol_part {A B : Curve} {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (h : A.part s 1 = B.part t 1) :
    Fol (fun x => A.run (s + (1 - s) * x)) (fun x => B.run (t + (1 - t) * x)) := by
  have hc : ∀ (C : Curve) {r : ℝ}, r ∈ I → ContinuousOn (fun x => C.run (r + (1 - r) * x)) I :=
    fun C r hr => (continuousOn_run C).comp (by fun_prop) fun x hx =>
      ⟨by nlinarith [hr.1, hr.2, hx.1, hx.2], by nlinarith [hr.1, hr.2, hx.1, hx.2]⟩
  have h1 := (fol_run (hc A hs)).1
  have h2 := (fol_run (hc B ht)).2
  have e : Curve.ofFun (fun x => A.run (s + (1 - s) * x)) =
      Curve.ofFun (fun x => B.run (t + (1 - t) * x)) := h
  rw [e] at h1
  exact h1.trans h2

variable {A B : Curve} {t₁ t₂ v₁ v₂ x : ℝ}

/-- The pocket over a real point between two positive contacts. -/
theorem pocket_between (hA : Good A) (h1 : t₁ ∈ I) (h2 : t₂ ∈ I)
    (e1 : A.run t₁ = realPt v₁) (e2 : A.run t₂ = realPt v₂) (hv : 0 < v₁) (hx1 : v₁ < x)
    (hx2 : x < v₂) (hxA : realPt x ∉ A.trace) :
    ∃ p : Pocket, p.ofChord A ∧ realPt x ∈ p.base ∧ t₁ ≤ p.first ∧ p.last ≤ t₂ ∧
      p.base ⊆ realPt '' Icc v₁ v₂ := by
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hxA
  have hpo := hp.1
  have hxb := hp.2.1
  have hx0 : 0 < x := hv.trans hx1
  have hside : p.side = .right := by
    have h := N9_8.mem_physicalRay.1 (hpo.2.2.2.2.2.1 hxb)
    cases hs : p.side with
    | right => rfl
    | left =>
      rw [hs] at h
      have h' : 0 < (-1 : ℝ) * x := h
      linarith
  have hshore : ∀ y : ℝ, 0 < y → realPt y ∈ shore .right := fun y hy =>
    subset_closure ⟨y, by show 0 < (1 : ℝ) * y; linarith, rfl⟩
  have c1 : t₁ ∈ contacts .right A := ⟨h1, by
    rw [mem_preimage, e1]; exact hshore _ hv⟩
  have c2 : t₂ ∈ contacts .right A := ⟨h2, by
    rw [mem_preimage, e2]; exact hshore _ (hx0.trans hx2)⟩
  obtain ⟨cf, cl⟩ := left_contacts hpo hside
  have hord := contact_order (σ := .right) hA
  have hbase := height_base hA hpo hside
  have hgap := gap_left hA hpo hside
  have hxh : heightOf (realPt x) ∈ Ioo (heightOf (A.run p.first)) (heightOf (A.run p.last)) := by
    rw [← hbase]; exact mem_image_of_mem _ hxb
  have hh1 : heightOf (A.run t₁) < heightOf (realPt x) := by
    rw [e1]; exact (height_lt_iff hv.le hx0.le).2 hx1
  have hh2 : heightOf (realPt x) < heightOf (A.run t₂) := by
    rw [e2]; exact (height_lt_iff hx0.le (hx0.trans hx2).le).2 hx2
  have hf : t₁ ≤ p.first := by
    by_contra hn
    have hl : p.last ≤ t₁ := by
      by_contra hn'
      exact disjoint_left.1 hgap ⟨not_le.1 hn, not_le.1 hn'⟩ c1
    exact absurd (hord.monotoneOn cl c1 hl) (not_le.2 (hh1.trans hxh.2))
  have hl : p.last ≤ t₂ := by
    by_contra hn
    have hf' : t₂ ≤ p.first := by
      by_contra hn'
      exact disjoint_left.1 hgap ⟨not_le.1 hn', not_le.1 hn⟩ c2
    exact absurd (hord.monotoneOn c2 cf hf') (not_le.2 (hxh.1.trans hh2))
  refine ⟨p, hpo, hxb, hf, hl, fun q hq => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hpo.2.2.2.2.2.1 hq
  rw [hside] at hy
  have hy0 : 0 < y := by
    have : 0 < (1 : ℝ) * y := hy
    linarith
  have hyh : heightOf (realPt y) ∈ Ioo (heightOf (A.run p.first)) (heightOf (A.run p.last)) := by
    rw [← hbase]; exact mem_image_of_mem _ hq
  have k1 := (hord.monotoneOn c1 cf hf).trans_lt hyh.1
  have k2 := hyh.2.trans_le (hord.monotoneOn cl c2 hl)
  simp only [Function.comp_apply, e1, e2] at k1 k2
  exact ⟨y, ⟨((height_lt_iff hv.le hy0.le).1 k1).le,
    ((height_lt_iff hy0.le (hx0.trans hx2).le).1 k2).le⟩, rfl⟩

/-- **The second line follows the first one to the far side of the pocket, inside a disk.** -/
theorem follow_disk (hA : Good A) (h1 : t₁ ∈ I) (h2 : t₂ ∈ I)
    (e1 : A.run t₁ = realPt v₁) (e2 : A.run t₂ = realPt v₂) (hv : 0 < v₁) (hx1 : v₁ < x)
    (hx2 : x < v₂) (hxA : realPt x ∉ A.trace) {z : ℂ} {ρ : ℝ}
    (harc : ∀ t ∈ Icc t₁ t₂, dist (Tsph (A.run t)) z < ρ)
    (hseg : ∀ v ∈ Icc v₁ v₂, dist (Tsph (realPt v)) z < ρ)
    (hpole : ¬dist (Tsph pole) z < ρ) (hB : B.Simple) (hB0 : B.run 0 = realPt x)
    (hB1 : B.run 1 = pole) (hBt : B.trace ⊆ closure half) (hJ : NoMeeting A B ∨ FirstJoin A B) :
    ∃ t ∈ I, B.run t = realPt v₂ ∧ ∀ u ∈ Icc 0 t, dist (Tsph (B.run u)) z < ρ := by
  obtain ⟨p, hp, hxb, hf, hl, hbs⟩ := pocket_between hA h1 h2 e1 e2 hv hx1 hx2 hxA
  have hdisk : ∀ w ∈ closure (onSphere p.dom), dist (Tsph w) z < ρ :=
    N3_2.disk_estimate hp (fun w hw => by
      obtain ⟨y, hy, rfl⟩ := hbs hw
      exact hseg y hy) fun t ht => harc t ⟨hf.trans ht.1, ht.2.trans hl⟩
  have h0b : B.run 0 ∈ p.base := by rw [hB0]; exact hxb
  have hin : ∀ t ∈ I, B.run t ∈ closure half := fun t ht => hBt ⟨t, ht, rfl⟩
  have hstay : ∀ {s : ℝ}, s ∈ I → (∀ r ∈ Ico 0 s, B.run r ∉ A.trace) →
      B.run s ∈ closure (onSphere p.dom) := fun hs hav =>
    stay hp (continuousOn_run B) h0b hin hs hav
  rcases hJ with hN | ⟨s, t, hs, ht, hsH, hdis, hpart⟩
  · -- no contact: the second line cannot leave the pocket
    refine absurd (hdisk _ (hstay (s := 1) ⟨zero_le_one, le_rfl⟩ fun r hr hrA => ?_)) (by
      rwa [hB1])
    have hrI : r ∈ I := ⟨hr.1, hr.2.le⟩
    have hne : B.run r ≠ pole := fun h =>
      hr.2.ne (hB hrI ⟨zero_le_one, le_rfl⟩ (h.trans hB1.symm))
    rcases closure_half_cases (hin r hrI) with h | ⟨w, -, h⟩
    · exact hne h
    · rw [h] at hrA
      exact disjoint_left.1 hN hrA (show pt w ∈ B.trace from h ▸ ⟨r, hrI, rfl⟩)
  · have hsI : s ∈ I := ⟨hs.1.le, hs.2.le⟩
    have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
    have hfol := fol_part hsI htI hpart
    -- the second line does not meet the first one before the join
    have hav : ∀ r ∈ Ico 0 t, B.run r ∉ A.trace := by
      rintro r hr ⟨u, hu, hur⟩
      rcases lt_or_ge u s with hus | hus
      · exact disjoint_left.1 hdis ⟨u, ⟨hu.1, hus⟩, hur⟩ ⟨r, hr, rfl⟩
      · have h1s : 0 < 1 - s := by linarith [hs.2]
        obtain ⟨u', hu', he, -⟩ := hfol ((u - s) / (1 - s))
          ⟨div_nonneg (by linarith) h1s.le, (div_le_one h1s).2 (by linarith [hu.2])⟩
        simp only at he
        rw [mul_div_cancel₀ _ h1s.ne', show s + (u - s) = u by ring, hur] at he
        have h3 : t + (1 - t) * u' ∈ I :=
          ⟨by nlinarith [ht.1, ht.2, hu'.1], by nlinarith [ht.1, ht.2, hu'.2]⟩
        have := hB h3 ⟨hr.1, hr.2.le.trans ht.2.le⟩ he
        nlinarith [hr.2, hu'.1, ht.2]
    have hjoin : B.run t = A.run s := by
      have := fol_zero hfol
      simpa using this
    have hst := hstay htI hav
    -- the join is in the arc of the pocket
    have hsl : s ∈ Icc p.first p.last := by
      rw [hjoin] at hst
      rcases N6_6Region.closed_cases hp hst with h | h | ⟨u, hu, hus⟩
      · exact absurd ⟨s, hsI, rfl⟩ (N6_6Region.dom_in hp h).2
      · obtain ⟨y, -, hy⟩ := hp.2.2.2.2.2.1 h
        rw [← hy] at hsH
        exact absurd hsH (N4_5B.realPt_mem_frontier y).2
      · rwa [← hA.1 ⟨hp.1.trans hu.1, hu.2.trans hp.2.2.1⟩ hsI hus]
    have hst2 : s ≤ t₂ := hsl.2.trans hl
    have h1s : 0 < 1 - s := by linarith [hs.2]
    obtain ⟨u, hu, hue, hub⟩ := hfol ((t₂ - s) / (1 - s))
      ⟨div_nonneg (by linarith) h1s.le, (div_le_one h1s).2 (by linarith [h2.2])⟩
    simp only at hue hub
    rw [mul_div_cancel₀ _ h1s.ne', show s + (t₂ - s) = t₂ by ring, e2] at hue
    have h1t : 0 < 1 - t := by linarith [ht.2]
    refine ⟨t + (1 - t) * u, ⟨by nlinarith [ht.1, hu.1], by nlinarith [hu.2]⟩, hue, fun r hr => ?_⟩
    rcases le_total r t with hrt | hrt
    · refine hdisk _ (hstay ⟨hr.1, hrt.trans ht.2.le⟩ fun r' hr' => ?_)
      exact hav r' ⟨hr'.1, hr'.2.trans_le hrt⟩
    · obtain ⟨u', hu', he⟩ := hub ((r - t) / (1 - t))
        ⟨div_nonneg (by linarith) h1t.le, (div_le_iff₀ h1t).2 (by linarith [hr.2])⟩
      rw [mul_div_cancel₀ _ h1t.ne', show t + (r - t) = r by ring] at he
      rw [he]
      refine harc _ ⟨(hf.trans hsl.1).trans ?_, ?_⟩
      · nlinarith [hu'.1]
      · have := (le_div_iff₀ h1s).1 hu'.2
        linarith

end IGBlueprint.Lib.N15_5Fin
