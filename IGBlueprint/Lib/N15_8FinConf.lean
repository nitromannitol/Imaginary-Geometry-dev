import IGBlueprint.Lib.N15_8FinCorr

/-!
# Node 15.8: the configuration of two half-plane pairs and two strip pairs

`t = (L,R)` is the pair from the first seed, `s` the strip pair in the pocket of `R`, `t'` the reflected
pair from the second seed and `s'` the reflected strip pair in the pocket over the first seed.
`turnover z = 1 - conj z` exchanges the two seeds. `Cfg.unique`: `t` and `s` determine `s'`.
`Cfg.free`: on the event of node 15.7 `t` alone determines `s'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-- The reflection which exchanges the seeds. -/
def turnover : SphereMap := mirror ∘ down

theorem cont_turnover : Continuous turnover := N3_2.continuous_mirror.comp cont_down
theorem inj_turnover : Function.Injective turnover := N15_3S.mirror_injective.comp inj_down
theorem turnover_real (x : ℝ) : turnover (realPt x) = realPt (1 - x) := by
  show mirror (down (realPt x)) = _
  rw [down_real, N5_4.mirror_realPt, neg_sub]

/-- The times of a configuration. -/
structure Times (t s t' s' : Arms) (c α σ d e : ℝ) : Prop where
  hc : c ∈ Ioo (0 : ℝ) 1
  hα : α ∈ Ioo (0 : ℝ) 1
  hσ : σ ∈ Ioo (0 : ℝ) 1
  hd : d ∈ Ioo (0 : ℝ) 1
  he : e ∈ Ioo (0 : ℝ) 1
  lt : α < σ
  lt' : d < e
  land : out t.2 s.1.finish = t.2.run σ
  meet : t.1.run c = t.2.run α
  off : ∀ w ∈ Ioc α σ, t.2.run w ∉ t.1.trace
  mark : t'.2.run d = turnover (t.2.run σ)
  mark' : t'.2.run e = turnover (t.2.run α)
  one : t'.2.run '' Icc 0 d = turnover '' (out t.2 '' s.2.trace)
  two : t'.2.run '' Icc d e = turnover '' (t.2.run '' Icc α σ)
  three : t'.2.run '' Icc e 1 = turnover '' (t.1.run '' Icc c 1)
  low : out t'.2 '' s'.1.trace = turnover '' (t.1.run '' Icc 0 c)
  high : out t'.2 '' s'.2.trace = turnover '' (t.2.run '' Icc 0 α)

/-- The configuration. -/
structure Cfg (t s t' s' : Arms) : Prop where
  good : Good t.2
  one : realPt 1 ∉ t.2.trace
  good' : Good t'.2
  one' : realPt 1 ∉ t'.2.trace
  over' : overOne t'.2
  simple : t.1.Simple
  finish : s.1.finish ∈ realPt '' Iio (-1)
  simple1 : s'.1.Simple
  sub1 : s'.1.trace ⊆ closure half
  start1 : s'.1.start = pt 0
  simple2 : s'.2.Simple
  sub2 : s'.2.trace ⊆ closure half
  start2 : s'.2.start = s'.1.finish
  times : ∃ c α σ d e, Times t s t' s' c α σ d e

theorem image_strip {F G : SphereMap} (he : EqOn F G (closure half)) (hi : InjOn F (closure half))
    {A B C D : Set Sph} (hA : A ⊆ closure half) (hB : B ⊆ closure half) (h1 : F '' A = C)
    (h2 : G '' B = D) (h : C = D) : A = B := by
  rw [← h1, ← h2, ← (he.mono hB).image_eq] at h
  exact (hi.image_eq_image_iff hA hB).1 h

variable {t s t' s' s₂ t₂' s₂' : Arms}

/-- The meeting points agree if the paths agree off the first pair. -/
theorem Times.same {c α σ d e c₂ α₂ σ₂ d₂ e₂ : ℝ} (h : Times t s t' s' c α σ d e)
    (k : Times t s₂ t₂' s₂' c₂ α₂ σ₂ d₂ e₂) (hs : t.1.Simple)
    (hoff : ∀ w ∈ Icc (min σ σ₂) (max σ σ₂), w ∈ I → t.2.run w ∉ t.1.trace) : α = α₂ ∧ c = c₂ := by
  have key : ∀ {s t' s' s₂ t₂' s₂' : Arms} {c α σ d e c₂ α₂ σ₂ d₂ e₂ : ℝ},
      Times t s t' s' c α σ d e → Times t s₂ t₂' s₂' c₂ α₂ σ₂ d₂ e₂ →
      (∀ w ∈ Icc (min σ σ₂) (max σ σ₂), w ∈ I → t.2.run w ∉ t.1.trace) → α₂ ≤ α := by
    intro s t' s' s₂ t₂' s₂' c α σ d e c₂ α₂ σ₂ d₂ e₂ h k hoff
    by_contra hn
    have hm : t.2.run α₂ ∈ t.1.trace := by rw [← k.meet]; exact ⟨c₂, ⟨k.hc.1.le, k.hc.2.le⟩, rfl⟩
    rcases le_total α₂ σ with h1 | h1
    · exact h.off α₂ ⟨not_le.1 hn, h1⟩ hm
    · exact hoff α₂ ⟨(min_le_left _ _).trans h1, k.lt.le.trans (le_max_right _ _)⟩
        ⟨k.hα.1.le, k.hα.2.le⟩ hm
  have e1 : α = α₂ := le_antisymm (key k h (by rwa [min_comm, max_comm])) (key h k hoff)
  refine ⟨e1, hs ⟨h.hc.1.le, h.hc.2.le⟩ ⟨k.hc.1.le, k.hc.2.le⟩ ?_⟩
  rw [h.meet, k.meet, e1]

/-- The strip pair is determined by the chart and the two meeting points. -/
theorem Cfg.strip (h : Cfg t s t' s') (k : Cfg t s₂ t₂' s₂') {c α σ d e σ₂ d₂ e₂ : ℝ}
    (ht : Times t s t' s' c α σ d e) (kt : Times t s₂ t₂' s₂' c α σ₂ d₂ e₂)
    (he : EqOn (out t'.2) (out t₂'.2) (closure half)) : s' = s₂' := by
  have hi := (exists_out h.good' h.one').inj
  have e1 : s'.1 = s₂'.1 := ext_trace h.simple1 k.simple1 (h.start1.trans k.start1.symm)
    (image_strip he hi h.sub1 k.sub1 ht.low kt.low rfl)
  refine Prod.ext e1 (ext_trace h.simple2 k.simple2 ?_
    (image_strip he hi h.sub2 k.sub2 ht.high kt.high rfl))
  rw [h.start2, k.start2, e1]

/-- **`t` and `s` determine `s'`.** -/
theorem Cfg.unique (h : Cfg t s t' s') (k : Cfg t s t₂' s₂') : s' = s₂' := by
  obtain ⟨c, α, σ, d, e, ht⟩ := h.times
  obtain ⟨c₂, α₂, σ₂, d₂, e₂, kt⟩ := k.times
  have hσ : σ = σ₂ := h.good.1 ⟨ht.hσ.1.le, ht.hσ.2.le⟩ ⟨kt.hσ.1.le, kt.hσ.2.le⟩
    (ht.land.symm.trans kt.land)
  subst hσ
  obtain ⟨rfl, rfl⟩ := ht.same kt h.simple (by
    rw [min_self, max_self]
    intro w hw _
    rw [Icc_self, mem_singleton_iff] at hw
    rw [hw]
    exact ht.off σ ⟨ht.lt, le_rfl⟩)
  have hsplit : ∀ {t' s' : Arms} {d e : ℝ}, Times t s t' s' c α σ d e → t'.2.trace =
      turnover '' (out t.2 '' s.2.trace) ∪ turnover '' (t.2.run '' Icc α σ) ∪
        turnover '' (t.1.run '' Icc c 1) := by
    intro t' s' d e ht
    rw [← ht.one, ← ht.two, ← ht.three, ← image_union, Icc_union_Icc_eq_Icc ht.hd.1.le ht.lt'.le,
      ← image_union, Icc_union_Icc_eq_Icc ht.he.1.le ht.he.2.le]
    rfl
  have e2 : t'.2 = t₂'.2 := ext_trace h.good'.1 k.good'.1 (h.good'.2.1.trans k.good'.2.1.symm)
    ((hsplit ht).trans (hsplit kt).symm)
  exact h.strip k ht kt (by rw [e2]; exact fun _ _ => rfl)

/-- **On the event of node 15.7 the pair `t` alone determines `s'`.** -/
theorem Cfg.free (h : Cfg t s t' s') (k : Cfg t s₂ t₂' s₂') (ho : overOne t.2) (hf : freeArc t) :
    s' = s₂' := by
  obtain ⟨c, α, σ, d, e, ht⟩ := h.times
  obtain ⟨c₂, α₂, σ₂, d₂, e₂, kt⟩ := k.times
  have hO := exists_out h.good h.one
  set J := incident t.2 1 with hJ
  have hp := hO.spec.1
  have hJI : J.first ∈ I ∧ J.last ∈ I :=
    ⟨⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩, ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩⟩
  have harc : ∀ w ∈ Icc J.first J.last, t.2.run w ∉ t.1.trace := by
    obtain ⟨C, -, -, hd⟩ := hf
    intro w hw
    refine Set.disjoint_left.1 hd ?_
    show t.2.run w ∈ (J.arc t.2).trace
    rw [N6_5Fin.arc_trace hp]
    exact ⟨w, hw, rfl⟩
  -- the landing lies on the arc
  have hin : ∀ {s t' s' : Arms} {c α σ d e : ℝ}, Cfg t s t' s' → Times t s t' s' c α σ d e →
      σ ∈ Ioo J.first J.last := by
    intro s t' s' c α σ d e h ht
    obtain ⟨y, hy, hye⟩ := h.finish
    obtain ⟨w, hw, hwe⟩ := hO.on hy
    have : σ = w := h.good.1 ⟨ht.hσ.1.le, ht.hσ.2.le⟩
      ⟨hJI.1.1.trans hw.1.le, hw.2.le.trans hJI.2.2⟩ (by rw [← ht.land, ← hye, hwe])
    rwa [this]
  have hs1 := hin h ht
  have hs2 := hin k kt
  obtain ⟨rfl, rfl⟩ := ht.same kt h.simple (fun w hw _ => harc w
    ⟨(le_min hs1.1.le hs2.1.le).trans hw.1, hw.2.trans (max_le hs1.2.le hs2.2.le)⟩)
  have hα : α < J.first := by
    by_contra hn
    refine harc α ⟨not_lt.1 hn, (ht.lt.trans hs1.2).le⟩ ?_
    rw [← ht.meet]
    exact ⟨c, ⟨ht.hc.1.le, ht.hc.2.le⟩, rfl⟩
  -- the entry of the arc on the other path
  have hent : t.2.run J.first ∈ realPt '' Ioo 0 1 := by rw [← N5_3Fin.chart_zero hp]; exact ho.2.2.1
  have hcut : ∀ {s t' s' : Arms} {σ d e : ℝ}, Cfg t s t' s' → Times t s t' s' c α σ d e →
      σ ∈ Ioo J.first J.last → ∃ θ ∈ Ioo (0 : ℝ) 1, t'.2.run θ = turnover (t.2.run J.first) ∧
        t'.2.run '' Icc θ 1 = turnover '' (t.2.run '' Icc α J.first) ∪
          turnover '' (t.1.run '' Icc c 1) := by
    intro s t' s' σ d e h ht hs
    -- the arc between the marks, run backwards
    have hγ : ContinuousOn (fun r => turnover (t.2.run (-r))) (Icc (-σ) (-α)) :=
      cont_turnover.comp_continuousOn ((run_cont t.2).comp continuous_neg.continuousOn fun r hr =>
        ⟨by linarith [hr.2, ht.hα.1], by linarith [hr.1, ht.hσ.2]⟩)
    have hγi : InjOn (fun r => turnover (t.2.run (-r))) (Icc (-σ) (-α)) := by
      intro r hr r' hr' he
      have := h.good.1 (show -r ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hr.2, ht.hα.1], by linarith [hr.1, ht.hσ.2]⟩)
        (show -r' ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hr'.2, ht.hα.1], by linarith [hr'.1, ht.hσ.2]⟩)
        (inj_turnover he)
      linarith
    have himg : ∀ {u v : ℝ}, (fun r => turnover (t.2.run (-r))) '' Icc (-v) (-u) =
        turnover '' (t.2.run '' Icc u v) := by
      intro u v
      rw [← Set.image_neg_Icc, image_image, image_image]
      simp only [neg_neg]
    obtain ⟨θ, hθ, hθe, -, hθ2⟩ := corr h.good'.1 hγ hγi ht.hd.1.le ht.he.2.le
      (by rw [himg]; exact ht.two) (by rw [neg_neg]; exact ht.mark) (by rw [neg_neg]; exact ht.mark')
      (w := -J.first) ⟨by linarith [hs.1], by linarith⟩
    rw [himg] at hθ2
    rw [neg_neg] at hθe
    refine ⟨θ, ⟨ht.hd.1.trans_le hθ.1, hθ.2.trans_lt ht.he.2⟩, hθe, ?_⟩
    rw [← hθ2, ← ht.three, ← image_union, Icc_union_Icc_eq_Icc hθ.2 ht.he.2.le]
  obtain ⟨θ, h1, h2, h3⟩ := hcut h ht hs1
  obtain ⟨θ', k1, k2, k3⟩ := hcut k kt hs2
  refine h.strip k ht kt (out_tail h.good' k.good' h.one' k.one' h.over' k.over' h1 k1
    (part_eq_of h.good'.1 k.good'.1 h1.1.le h1.2 le_rfl k1.1.le k1.2 le_rfl (h2.trans k2.symm)
      (h3.trans k3.symm)) ?_)
  obtain ⟨x, hx, hxe⟩ := hent
  rw [h2, ← hxe, turnover_real]
  exact ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩

end IGBlueprint.Lib.N15_8Fin
