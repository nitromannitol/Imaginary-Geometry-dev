import IGBlueprint.Lib.N43_4FinMrg

/-!
# Node 43.4: two arms of one colour (deterministic)

`merge`: after a common interior point two arms are the same. `merge_shore`: at a common point of the wrong shore they have
joined before.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint

variable {s : Side} {a b : Curve} {d : ℕ → ℂ} {R : ℕ → Curve} {L : ℚ → Curve} {w : Word}

/-- A full arm in the picture: its shape, the rays which follow it, and the relays. -/
structure Armed (w : Word) (s : Side) (d : ℕ → ℂ) (R : ℕ → Curve) (L : ℚ → Curve) (a : Curve) : Prop extends Arm s a where
  help : Helped a d R
  turn : Turns w s a L
  polar : ∀ i, pt (d i) ≠ a.start → a.start ∉ (R i).trace

/-- After a common end of excursions the arms are the same. -/
theorem after_shore (ha : Armed w s d R L a) (hb : Armed w s d R L b) (hLs : ∀ q : ℚ, (q : ℝ) ∈ s.opp.ray → (q : ℝ) ∉ w.breaks →
      (L q).Simple) {t t' x : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (hx : x ∈ s.opp.ray) (h : a.run t = realPt x) (h' : b.run t' = realPt x)
    (hl : Lands a t) (hl' : Lands b t') : Same a t 1 b t' 1 := by
  have hI := Ioo_subset_Icc_self ht
  have hI' := Ioo_subset_Icc_self ht'
  -- arbitrarily early common tails
  have key : ∀ ε : ℝ, 0 < ε → ∃ τ ∈ Ioo t (t + ε), ∃ τ' ∈ Ioo t' (t' + ε), τ ≤ 1 ∧ τ' ≤ 1 ∧ Joins a τ b τ' := by
    intro ε hε
    obtain ⟨O, hO, h1⟩ := near_time ha.simple hI hε
    obtain ⟨O', hO', h1'⟩ := near_time hb.simple hI' hε
    have hev : ∀ᶠ r in 𝓝 t, a.run r ∈ O' := (cont a).continuousAt.eventually (by rwa [h, ← h'])
    have hev' : ∀ᶠ r in 𝓝 t', b.run r ∈ O := (cont b).continuousAt.eventually (by rwa [h', ← h])
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨η', hη', h2'⟩ := Metric.eventually_nhds_iff.1 hev'
    obtain ⟨m, hm, m1, m2, m3⟩ : ∃ m > 0, m ≤ ε ∧ m ≤ η ∧ m ≤ η' :=
      ⟨min ε (min η η'), lt_min hε (lt_min hη hη'), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨δ, hδ, h3⟩ := ha.turn t ht x hx h m hm
    obtain ⟨δ', hδ', h3'⟩ := hb.turn t' ht' x hx h' m hm
    obtain ⟨q, hq, hq1, hq2, hq3⟩ := ahead_near hx (lt_min hδ hδ') w.breaks _ (ahead_cases w s x)
    obtain ⟨t₁, ht₁, v, hv, h4, h5⟩ := (h3 q (hq.trans_le (min_le_left _ _))).1 hl hq1
    obtain ⟨t₂, ht₂, v', hv', h4', h5'⟩ := (h3' q (hq.trans_le (min_le_right _ _))).1 hl' hq1
    have e1 : t₁ < 1 := by
      by_contra hc
      exact shore_not_half ha.finish (by
        have hle : 1 ≤ t₁ := not_lt.1 hc
        have : a.run t₁ = a.finish := by
          show a.run t₁ = a.run 1
          unfold Curve.run
          rcases eq_or_lt_of_le hle with e | e
          · rw [← e]
          · rw [dite_eq_right (fun h => absurd h.2 (not_le.2 e)), ite_eq_right (by linarith), dite_eq_left ⟨zero_le_one, le_rfl⟩]
            rfl
        rwa [← this])
    have e2 : t₂ < 1 := by
      by_contra hc
      exact shore_not_half hb.finish (by
        have hle : 1 ≤ t₂ := not_lt.1 hc
        have : b.run t₂ = b.finish := by
          show b.run t₂ = b.run 1
          unfold Curve.run
          rcases eq_or_lt_of_le hle with e | e
          · rw [← e]
          · rw [dite_eq_right (fun h => absurd h.2 (not_le.2 e)), ite_eq_right (by linarith), dite_eq_left ⟨zero_le_one, le_rfl⟩]
            rfl
        rwa [← this])
    have i1 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, ht₁.1], e1.le⟩
    have i2 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht'.1, ht₂.1], e2.le⟩
    have near1 : a.run t₁ ∈ O' := h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2])
    have near2 : b.run t₂ ∈ O := h2' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht₂.1, ht₂.2])
    rcases le_total v v' with hvv | hvv
    · obtain ⟨τ, hτ, h6⟩ := relayed ha.simple (hLs q hq2 hq3) i1 ⟨hv.1, hv.2.le⟩ ⟨hv'.1, hv'.2.le⟩ h5 h5' hvv
      have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨i1.1.trans hτ.1, hτ.2⟩
      have := h1 τ hτI (by rw [h6.1]; exact near2)
      rw [abs_lt] at this
      exact ⟨τ, ⟨ht₁.1.trans_le hτ.1, by linarith [this.2]⟩, t₂, ⟨ht₂.1, by linarith [ht₂.2]⟩, hτ.2, e2.le, h6⟩
    · obtain ⟨τ, hτ, h6⟩ := relayed hb.simple (hLs q hq2 hq3) i2 ⟨hv'.1, hv'.2.le⟩ ⟨hv.1, hv.2.le⟩ h5' h5 hvv
      have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨i2.1.trans hτ.1, hτ.2⟩
      have := h1' τ hτI (by rw [h6.1]; exact near1)
      rw [abs_lt] at this
      exact ⟨t₁, ⟨ht₁.1, by linarith [ht₁.2]⟩, τ, ⟨ht₂.1.trans_le hτ.1, by linarith [this.2]⟩, e1.le, hτ.2, Same.symm h6⟩
  refine ⟨h.trans h'.symm, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    rcases eq_or_lt_of_le hr.1 with e | e
    · exact ⟨t', ⟨le_rfl, ht'.2.le⟩, by rw [← e, h, h']⟩
    · obtain ⟨τ, hτ, τ', hτ', -, -, h1⟩ := key (r - t) (by linarith)
      have : a.run r ∈ b.run '' Icc τ' 1 := h1.2 ▸ ⟨r, ⟨by linarith [hτ.2], hr.2⟩, rfl⟩
      exact image_mono (Icc_subset_Icc_left hτ'.1.le) this
  · rintro _ ⟨r, hr, rfl⟩
    rcases eq_or_lt_of_le hr.1 with e | e
    · exact ⟨t, ⟨le_rfl, ht.2.le⟩, by rw [← e, h, h']⟩
    · obtain ⟨τ, hτ, τ', hτ', -, -, h1⟩ := key (r - t') (by linarith)
      have : b.run r ∈ a.run '' Icc τ 1 := h1.2 ▸ ⟨r, ⟨by linarith [hτ'.2], hr.2⟩, rfl⟩
      exact image_mono (Icc_subset_Icc_left hτ.1.le) this

/-- **After a common interior point two arms of one colour are the same.** -/
theorem merge (hF : Fam d R) (ha : Armed w s d R L a) (hb : Armed w s d R L b) (hLs : ∀ q : ℚ, (q : ℝ) ∈ s.opp.ray →
      (q : ℝ) ∉ w.breaks → (L q).Simple) (hab : a.start ≠ b.start) {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : a.run t = b.run t') (hh : a.run t ∈ half) : Same a t 1 b t' 1 := by
  have hh' : b.run t' ∈ half := h ▸ hh
  have h1 : t < 1 := ha.lt_one ht fun h => shore_not_half h hh
  have h1' : t' < 1 := hb.lt_one ht' fun h => shore_not_half h hh'
  -- the common point is not a seed
  have h0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun e => ?_
    subst e
    have h0' : 0 < t' := lt_of_le_of_ne ht'.1 fun e => hab (h.trans (by rw [← e]; rfl))
    obtain ⟨i, hi, t₁, ht₁, e, he, -, -, q, hq, h2⟩ := help_in hb.help hb.simple hF.simple ⟨h0', h1'⟩ hh' a.start
    exact ha.polar i hi ⟨q, ⟨hq.1, hq.2.le⟩, h2.1.symm.trans h.symm⟩
  have h0' : 0 < t' := by
    refine lt_of_le_of_ne ht'.1 fun e => ?_
    subst e
    obtain ⟨i, hi, t₁, ht₁, e, he, -, -, q, hq, h2⟩ := help_in ha.help ha.simple hF.simple ⟨h0, h1⟩ hh b.start
    exact hb.polar i hi ⟨q, ⟨hq.1, hq.2.le⟩, h2.1.symm.trans h⟩
  obtain ⟨i, -, t₁, ht₁, e, he, g1, g2, q, hq, g3⟩ := help_in ha.help ha.simple hF.simple ⟨h0, h1⟩ hh pole
  obtain ⟨j, hj, t₁', ht₁', e', he', g1', g2', q', hq', g3'⟩ := help_in hb.help hb.simple hF.simple ⟨h0', h1'⟩ hh' (pt (d i))
  have hij : d i ≠ d j := fun e => hj (by rw [e])
  have g4 : Same (R i) q 1 (R j) q' 1 := hF.same i j hij q ⟨hq.1, hq.2.le⟩ q' ⟨hq'.1, hq'.2.le⟩
    (g3.1.symm.trans (h.trans g3'.1)) (g3.1 ▸ hh)
  have g5 : Same a t e b t' e' := (g3.trans g4).trans g3'.symm
  have g6 : a.run e = b.run e' := g5.finish ha.simple hb.simple ht.1 he.1.le he.2 ht'.1 he'.1.le he'.2
  have eI : e ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans he.1.le, he.2⟩
  have eI' : e' ∈ Icc (0 : ℝ) 1 := ⟨ht'.1.trans he'.1.le, he'.2⟩
  rcases ha.mem eI g2 with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> rcases hb.mem eI' g2' with ⟨m1', m2'⟩ | ⟨m1', m2'⟩
  · rw [m1, m1'] at g5; exact g5
  · exact absurd (g6 ▸ m2') (shore_disj m2)
  · exact absurd (g6 ▸ m2) (shore_disj m2')
  · obtain ⟨x, hx, hxe⟩ := m2
    refine g5.append (after_shore ha hb hLs ⟨h0.trans he.1, m1⟩ ⟨h0'.trans he'.1, m1'⟩ hx hxe.symm (g6.symm.trans hxe.symm)
      ⟨t, ⟨ht.1, he.1⟩, ?_⟩ ⟨t', ⟨ht'.1, he'.1⟩, ?_⟩) he.1.le he.2 he'.1.le he'.2
    · exact (image_mono (show Ioo t e ⊆ Ico t₁ e from fun u hu => ⟨ht₁.2.le.trans hu.1.le, hu.2⟩)).trans g1
    · exact (image_mono (show Ioo t' e' ⊆ Ico t₁' e' from fun u hu => ⟨ht₁'.2.le.trans hu.1.le, hu.2⟩)).trans g1'

end IGBlueprint.Lib.N43_4Fin
