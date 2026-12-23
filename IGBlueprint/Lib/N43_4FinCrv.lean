import IGBlueprint.Lib.N43_4FinDefs
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N17_2Far

/-!
# Node 43.4: simple curves with the same trace

`Same c a b d a' b'`: the piece of `c` on `[a,b]` and the piece of `d` on `[a',b']` have the same start and the same points.
For simple curves they are then the same piece in another clock (`Same.clock`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint

/-- The same start and the same points. -/
def Same (c : Curve) (a b : ℝ) (d : Curve) (a' b' : ℝ) : Prop :=
  c.run a = d.run a' ∧ c.run '' Icc a b = d.run '' Icc a' b'

theorem joins_iff {c d : Curve} {t t' : ℝ} : Joins c t d t' ↔ Same c t 1 d t' 1 := Iff.rfl

theorem cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

variable {c d f : Curve} {a b a' b' : ℝ}

theorem Same.symm (h : Same c a b d a' b') : Same d a' b' c a b := ⟨h.1.symm, h.2.symm⟩

theorem Same.trans {a'' b'' : ℝ} (h : Same c a b d a' b') (h' : Same d a' b' f a'' b'') : Same c a b f a'' b'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- **The change of clock.** -/
theorem Same.clock (h : Same c a b d a' b') (hc : c.Simple) (hd : d.Simple) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ha' : 0 ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ 1) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc a b) ∧ StrictMonoOn φ (Icc a b) ∧ φ a = a' ∧ φ b = b' ∧
      BijOn φ (Icc a b) (Icc a' b') ∧ ∀ t ∈ Icc a b, d.run (φ t) = c.run t := by
  have ic : InjOn c.run (Icc a b) := InjOn.mono (Icc_subset_Icc ha hb) hc
  have id' : InjOn d.run (Icc a' b') := InjOn.mono (Icc_subset_Icc ha' hb') hd
  have key : ∀ t ∈ Icc a b, ∃ t' ∈ Icc a' b', d.run t' = c.run t := fun t ht => by
    have : c.run t ∈ d.run '' Icc a' b' := h.2 ▸ ⟨t, ht, rfl⟩
    exact this
  choose! φ hφ hφd using key
  have emb : IsClosedEmbedding (fun t : Icc a' b' => d.run t) :=
    ((cont d).comp continuous_subtype_val).isClosedEmbedding fun x y e => Subtype.ext (id' x.2 y.2 e)
  have hcont : ContinuousOn φ (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun t : Icc a b => (⟨φ t, hφ t t.2⟩ : Icc a' b') := by
      rw [emb.isInducing.continuous_iff]
      exact ((cont c).comp continuous_subtype_val).congr fun t => (hφd t t.2).symm
    exact continuous_subtype_val.comp h1
  have hinj : InjOn φ (Icc a b) := fun x hx y hy e => ic hx hy (by rw [← hφd x hx, ← hφd y hy, e])
  have h0 : φ a = a' := id' (hφ a ⟨le_rfl, hab⟩) ⟨le_rfl, hab'⟩ (by rw [hφd a ⟨le_rfl, hab⟩, h.1])
  have hsurj : SurjOn φ (Icc a b) (Icc a' b') := fun t' ht' => by
    have : d.run t' ∈ c.run '' Icc a b := h.2 ▸ ⟨t', ht', rfl⟩
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, ht, id' (hφ t ht) ht' (by rw [hφd t ht, e])⟩
  have hmono : StrictMonoOn φ (Icc a b) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc hab (h0 ▸ (hφ b ⟨hab, le_rfl⟩).1) hcont hinj
  have h1 : φ b = b' := by
    obtain ⟨t, ht, e⟩ := hsurj ⟨hab', le_rfl⟩
    exact le_antisymm (hφ b ⟨hab, le_rfl⟩).2 (e ▸ hmono.monotoneOn ht ⟨hab, le_rfl⟩ ht.2)
  exact ⟨φ, hcont, hmono, h0, h1, ⟨hφ, hinj, hsurj⟩, hφd⟩

/-- **The rest of the piece** from a common point. -/
theorem Same.sub (h : Same c a b d a' b') (hc : c.Simple) (hd : d.Simple) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ha' : 0 ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ 1) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ t' ∈ Icc a' b', Same c t b d t' b' ∧ (a < t → a' < t') ∧ (t < b → t' < b') := by
  obtain ⟨φ, -, hm, h0, h1, hB, hd'⟩ := h.clock hc hd ha hab hb ha' hab' hb'
  refine ⟨φ t, hB.mapsTo ht, ⟨(hd' t ht).symm, ?_⟩, fun e => h0 ▸ hm ⟨le_rfl, hab⟩ ht e, fun e => h1 ▸ hm ht ⟨hab, le_rfl⟩ e⟩
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : r ∈ Icc a b := ⟨ht.1.trans hr.1, hr.2⟩
    exact ⟨φ r, ⟨hm.monotoneOn ht hr' hr.1, (hB.mapsTo hr').2⟩, hd' r hr'⟩
  · rintro ⟨r', hr', rfl⟩
    obtain ⟨r, hr, rfl⟩ := hB.surjOn ⟨(hB.mapsTo ht).1.trans hr'.1, hr'.2⟩
    exact ⟨r, ⟨(hm.le_iff_le ht hr).1 hr'.1, hr.2⟩, (hd' r hr).symm⟩

theorem Same.finish (h : Same c a b d a' b') (hc : c.Simple) (hd : d.Simple) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ha' : 0 ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ 1) : c.run b = d.run b' := by
  obtain ⟨φ, -, -, -, h1, -, hd'⟩ := h.clock hc hd ha hab hb ha' hab' hb'
  rw [← hd' b ⟨hab, le_rfl⟩, h1]

theorem Same.append (h : Same c a b d a' b') {e e' : ℝ} (h' : Same c b e d b' e') (hab : a ≤ b) (hbe : b ≤ e)
    (hab' : a' ≤ b') (hbe' : b' ≤ e') : Same c a e d a' e' :=
  ⟨h.1, by rw [← Icc_union_Icc_eq_Icc hab hbe, ← Icc_union_Icc_eq_Icc hab' hbe', image_union, image_union, h.2, h'.2]⟩

/-- **Curves which join are the same curve from there on.** -/
theorem Joins.part {t t' : ℝ} (h : Joins c t d t') (hc : c.Simple) (hd : d.Simple) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) : c.part t 1 = d.part t' 1 := by
  obtain ⟨φ, hφ, hm, h0, h1, hB, hd'⟩ := Same.clock h hc hd ht.1 ht.2 le_rfl ht'.1 ht'.2 le_rfl
  have hs : ∀ u : unitInterval, t + (1 - t) * (u : ℝ) ∈ Icc t 1 := fun u =>
    ⟨by nlinarith [u.2.1, ht.2], by nlinarith [u.2.2, ht.2]⟩
  rcases eq_or_lt_of_le ht'.2 with e | e
  · have e' : t = 1 := by
      have := hB.injOn ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ (by rw [h0, h1, e])
      exact this
    subst e' e
    rw [N4_5B.part_eq, N4_5B.part_eq]
    congr 1
    ext u
    show c.run _ = d.run _
    simp only [sub_self, zero_mul, add_zero]
    exact h.1
  · have hpos : 0 < 1 - t' := by linarith
    let ψ : unitInterval → unitInterval := fun u => ⟨(φ (t + (1 - t) * u) - t') / (1 - t'), by
      have := hB.mapsTo (hs u)
      constructor
      · exact div_nonneg (by linarith [this.1]) hpos.le
      · rw [div_le_one hpos]; linarith [this.2]⟩
    rw [N4_5B.part_eq, N4_5B.part_eq]
    refine N6_3.ofRaw_comp_mono (ψ := ψ) ?_ ?_ ?_ ?_ fun u => ?_
    · refine Continuous.subtype_mk ?_ _
      have h2 : Continuous fun u : unitInterval => φ (t + (1 - t) * (u : ℝ)) :=
        hφ.comp_continuous (by fun_prop) hs
      exact (h2.sub continuous_const).div_const _
    · intro u v huv
      refine Subtype.mk_le_mk.2 (div_le_div_of_nonneg_right ?_ hpos.le)
      have : φ (t + (1 - t) * u) ≤ φ (t + (1 - t) * v) := hm.monotoneOn (hs u) (hs v) (by
        have : (u : ℝ) ≤ v := huv
        nlinarith [ht.2])
      linarith
    · apply Subtype.ext; simp [ψ, h0]
    · apply Subtype.ext
      show (φ (t + (1 - t) * 1) - t') / (1 - t') = 1
      rw [mul_one, add_sub_cancel, h1, div_self hpos.ne']
    · show c.run (t + (1 - t) * u) = d.run (t' + (1 - t') * ((φ (t + (1 - t) * u) - t') / (1 - t')))
      rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel, hd' _ (hs u)]

/-- Points of a simple curve near `c.run t` have times near `t`. -/
theorem near_time (hc : c.Simple) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ O ∈ 𝓝 (c.run t), ∀ r ∈ Icc (0 : ℝ) 1, c.run r ∈ O → |r - t| < ε := by
  have hK : IsCompact (c.run '' (Icc (0 : ℝ) 1 ∩ {r | ε ≤ |r - t|})) :=
    (isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).image (cont c)
  refine ⟨_, hK.isClosed.isOpen_compl.mem_nhds ?_, fun r hr h => ?_⟩
  · rintro ⟨r, ⟨hr, h1⟩, e⟩
    have := hc hr ht e
    rw [this] at h1
    have h2 : ε ≤ |t - t| := h1
    rw [sub_self, abs_zero] at h2
    exact absurd h2 (not_le.2 hε)
  · by_contra h1
    exact h ⟨r, ⟨hr, not_lt.1 h1⟩, rfl⟩

end IGBlueprint.Lib.N43_4Fin
