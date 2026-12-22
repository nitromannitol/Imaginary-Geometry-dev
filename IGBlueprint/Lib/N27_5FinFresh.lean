import IGBlueprint.Lib.N27_5FinRegion
import IGBlueprint.Lib.N27_5FinLocal
import IGBlueprint.Lib.N28_2FinAtlas

/-!
# Node 27.5: fresh intervals, last entries and short helpers

`isolated_of_fresh`, `exists_freshInterval`: freshness on small intervals. `exists_last_entry`: the last
entry of an arc into an open set. `exists_off_in`: without a common incoming piece the arc of the first passage
leaves every short incoming arc of the second one. `Help`: the first clause of 27.3 read as a track.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

variable {a b c : Passage} {k r s t u v p q x : ℝ} {σ : ℝ → ℝ}

theorem fresh_mem (h : a.fresh s) : s ∈ a.I := h.2.1.1

theorem Path.contAt (pa : IsPath a) (hs : s ∈ a.I) : ContinuousAt a.pos s := localArc_cont (pa.arc s hs)

theorem isolated_of_fresh (pa : IsPath a) (h : a.freshInterval u v) (hs : s ∈ Icc u v) :
    a.isolatedIn (a.I ∩ Iic v) s := by
  have hsI := h.2.1 hs
  refine ⟨pa.arc s hsI, ⟨hsI, hs.2⟩, fun N hN hc => ?_⟩
  have h1 : a.pos '' ((a.I ∩ Iic v) \ N) ⊆
      a.pos '' ((a.I ∩ Iic s) \ N) ∪ a.pos '' (Icc s v \ interior N) := by
    rintro _ ⟨r, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    rcases le_total r s with h4 | h4
    · exact Or.inl ⟨r, ⟨⟨h1, h4⟩, h3⟩, rfl⟩
    · exact Or.inr ⟨r, ⟨⟨h4, h2⟩, fun h5 => h3 (interior_subset h5)⟩, rfl⟩
  have h2 := closure_mono h1 hc
  have hK : IsCompact (Icc s v \ interior N) := isCompact_Icc.diff isOpen_interior
  rw [closure_union, (hK.image_of_continuousOn
    ((pa.contIcc hsI (h.2.1 ⟨h.1.le, le_rfl⟩)).mono sdiff_subset)).isClosed.closure_eq] at h2
  rcases h2 with h2 | ⟨y, hy, h3⟩
  · exact (h.2.2 s hs).2.2 N hN h2
  · have h4 : y = s := injOn_fresh h ⟨hs.1.trans hy.1.1, hy.1.2⟩ hs h3
    exact hy.2 (h4 ▸ mem_interior_iff_mem_nhds.2 hN)

theorem fresh_sub (h : a.freshInterval u v) (hu : u ≤ r) (hrs : r < s) (hv : s ≤ v) :
    a.freshInterval r s :=
  ⟨hrs, (Icc_subset_Icc hu hv).trans h.2.1, fun y hy => h.2.2 y (Icc_subset_Icc hu hv hy)⟩

/-- Fresh visits are interior points of fresh intervals. -/
theorem exists_freshInterval (pa : IsPath a) (h : a.fresh s) (hr : r < s) (hv : s < v) :
    ∃ p q, r < p ∧ p < s ∧ s < q ∧ q < v ∧ a.freshInterval p q := by
  have hsI := fresh_mem h
  obtain ⟨d, hd, hI, hc, hi, -⟩ := pa.arc s hsI
  set p := max ((r + s) / 2) (s - d) with hp
  have h1 : r < p := by have := le_max_left ((r + s) / 2) (s - d); linarith
  have h2 : p < s := max_lt (by linarith) (by linarith)
  have hpd : s - d ≤ p := le_max_right _ _
  have hpI : p ∈ a.I := hI ⟨hpd, by linarith⟩
  have h0 : a.I ∩ Iic p ⊆ (a.I ∩ Iic s) \ Ioi p := fun y hy =>
    ⟨⟨hy.1, le_trans hy.2 h2.le⟩, fun h => lt_irrefl p (lt_of_lt_of_le h hy.2)⟩
  have h3 : a.pos s ∉ a.earlier p := fun h4 => h.2.2 (Ioi p) (Ioi_mem_nhds h2)
    (closure_mono (image_mono h0) h4)
  have h4 : ∀ᶠ y in 𝓝 s, a.pos y ∉ a.earlier p :=
    (localArc_cont (pa.arc s hsI)).eventually ((isClosed_earlier (a := a)).isOpen_compl.mem_nhds h3)
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 h4
  set δ := min (ε / 2) (min (d / 2) (min ((v - s) / 2) ((s - p) / 2))) with hδ
  have k1 : δ ≤ ε / 2 := min_le_left _ _
  have k2 : δ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : δ ≤ (v - s) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : δ ≤ (s - p) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hsub : ∀ y ∈ Icc (s - δ) (s + δ), y ∈ Icc (s - d) (s + d) ∧ p < y := fun y hy =>
    ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hy.1]⟩
  refine ⟨s - δ, s + δ, by linarith, by linarith, by linarith, by linarith, by linarith,
    fun y hy => hI (hsub y hy).1, fun y hy => ?_⟩
  refine fresh_of pa (hsub y hy).2 hpI (hI (hsub y hy).1)
    (hi.mono (Icc_subset_Icc hpd (hsub y hy).1.2)) (h5 ?_)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-- The last entry into an open set. -/
theorem exists_last_entry {α : ℝ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hps : p ≤ s)
    (hc : ContinuousOn α (Icc p s)) (hp : α p ∉ D) (hs : α s ∈ D) :
    ∃ y ∈ Ico p s, α y ∉ D ∧ ∀ r ∈ Ioc y s, α r ∈ D := by
  set Z : Set ℝ := Icc p s ∩ α ⁻¹' Dᶜ with hZ
  have hZc : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hD.isClosed_compl) inter_subset_left
  have hpZ : p ∈ Z := ⟨⟨le_rfl, hps⟩, hp⟩
  have h1 := hZc.sSup_mem ⟨p, hpZ⟩
  refine ⟨sSup Z, ⟨h1.1.1, lt_of_le_of_ne h1.1.2 fun h => h1.2 (h ▸ hs)⟩, h1.2, fun r hr => ?_⟩
  by_contra h2
  exact absurd (le_csSup hZc.bddAbove ⟨⟨h1.1.1.trans hr.1.le, hr.2⟩, h2⟩) (not_le.2 hr.1)

/-- Without a common incoming piece the incoming arc leaves the other one. -/
theorem exists_off_in (pa : IsPath a) (pb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I)
    (hst : a.pos s = b.pos t) (hnot : ¬ a.sameIn b s t) (hp : p < s) (hpI : p ∈ a.I) (hq : q < t)
    (hqI : q ∈ b.I) (ia : InjOn a.pos (Icc p s)) (ib : InjOn b.pos (Icc q t)) :
    ∃ r ∈ Ioo p s, ∀ y ∈ Icc q t, a.pos r ≠ b.pos y := by
  by_contra! hcon
  refine hnot ((sameIn_iff pa pb hs ht).2 ?_)
  set p' := (p + s) / 2 with hp'
  have h1 : p < p' := by linarith
  have h2 : p' < s := by linarith
  have hneg : ∀ {z : ℝ}, z ∈ Icc (-t) (-q) → -z ∈ Icc q t := fun h =>
    ⟨by linarith [h.2], by linarith [h.1]⟩
  have hsub : ∀ z ∈ Icc (-s) (-p'), -z ∈ Icc p s := fun z hz =>
    ⟨by linarith [hz.2], by linarith [hz.1]⟩
  obtain ⟨ρ, h3, h4, h5, -, h6⟩ := follow_of_subset (α := neg a.pos) (β := neg b.pos)
    (show -s < -p' by linarith) (show -t ≤ -q by linarith)
    ((pa.contIcc hpI hs).comp (by fun_prop) hsub) ((pb.contIcc hqI ht).comp (by fun_prop) fun z hz => hneg hz)
    (fun x hx y hy h => neg_injective (ia (hsub x hx) (hsub y hy) h))
    (fun x hx y hy h => neg_injective (ib (hneg hx) (hneg hy) h))
    (by show a.pos (- -s) = b.pos (- -t); rw [neg_neg, neg_neg]; exact hst) (fun z hz => by
      rcases hz.1.eq_or_lt with rfl | hz1
      · exact ⟨-t, ⟨le_rfl, by linarith⟩, by
          show b.pos (- -t) = a.pos (- -s); rw [neg_neg, neg_neg]; exact hst.symm⟩
      · obtain ⟨y, hy, h7⟩ := hcon (-z) ⟨by linarith [hz.2], by linarith⟩
        exact ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by
          show b.pos (- -y) = a.pos (-z); rw [neg_neg]; exact h7.symm⟩)
  exact ⟨-p', by linarith, ρ, h5, h3, h4, h6⟩

/-- **Short helpers**, read as tracks, on the time interval `(α, β)` of the receiver: some passage of the list has its
history in `O` up to a time in `(r, u)` of the receiver and follows the receiver until `v`. -/
def Help (a : Passage) (c : ℕ → Passage) (k α β : ℝ) : Prop :=
  ∀ r u v, α < r → v < β → r < u → u < v → a.freshInterval r v → ∀ O ∈ 𝓝 (a.pos r), ∃ i, ∃ s ∈ Ioo r u, ∃ σ,
    Track a (c i) k s v σ ∧ (c i).offset = a.offset ∧ (c i).earlier (σ s) ⊆ O ∧
      (c i).freshInterval (σ s) (σ v) ∧
      Disjoint ((c i).pos '' ((c i).I ∩ Iio (σ s))) (a.earlier v)

theorem Help.mono {c : ℕ → Passage} {α β α' β' : ℝ} (h : Help a c k α β) (hα : α ≤ α') (hβ : β' ≤ β) :
    Help a c k α' β' := fun r u v hr hv => h r u v (hα.trans_lt hr) (hv.trans_le hβ)

theorem help_of_confined {c : ℕ → Passage} {α β : ℝ} (pa : IsPath a) (pc : ∀ i, IsPath (c i))
    (ho : ∀ i, (c i).offset = a.offset)
    (h : ∀ r u v, α < r → v < β → r < u → u < v → a.freshInterval r v → ∀ O ∈ 𝓝 (a.pos r),
      ∃ i, a.confinedHelper (c i) k r u v O) : Help a c k α β := by
  intro r u v hα hβ hru huv hf O hO
  obtain ⟨i, s, hs, t, ht, w, hw, htw, h1, h2, h3, h4⟩ := h r u v hα hβ hru huv hf O hO
  have hsv : s < v := hs.2.trans huv
  obtain ⟨σ, rfl, rfl, h5⟩ := exists_track hsv htw
    (pa.contIcc (hf.2.1 ⟨hs.1.le, hsv.le⟩) (hf.2.1 ⟨hru.le.trans huv.le, le_rfl⟩)) ((pc i).contIcc ht hw)
    ((injOn_fresh hf).mono (Icc_subset_Icc hs.1.le le_rfl)) (injOn_fresh h3) h2
  exact ⟨i, s, hs, σ, h5, ho i, h1, h3, h4⟩

/-- Along a track with equal offsets the inner visits are the same visits. -/
theorem Twin.along (hk : chi k ≠ 0) (h : Track a b k s v σ) (ho : b.offset = a.offset) (hx : x ∈ Ioo s v)
    (pa : IsPath a) (pb : IsPath b) (ha : a.freshInterval r v) (hrs : r ≤ s)
    (hb : b.freshInterval (σ s) (σ v)) : N28_2Fin.Twin a b x (σ x) :=
  N28_2Fin.Twin.ofInterior hk h ho.symm hx pa pb ((Icc_subset_Icc hrs le_rfl).trans ha.2.1)
    fun _ hy => hb.2.1 (h.maps hy)

end IGBlueprint.Lib.N27_5Fin
