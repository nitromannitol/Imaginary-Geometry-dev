import IGBlueprint.Lib.N11_4SdmLat

/-! # Node 11.4, seen twins: two stages with one record

`Pre`: two paths `a₀`, `a` whose pictures under `f` have the same beginning. `Pre.same`: they are equal, with their drivers, up to the time `t` where the
second one is cut. Only the points of the open half plane are read, since `f` need not be injective on the line. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Sdm

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinGeo (pt_inj)
open IGBlueprint.Lib.N11_4Rno (Visit)

theorem bar {z : ℂ} (h : z ∈ QuantumZipper.H) : z ∈ QuantumZipper.Hbar := le_of_lt (show 0 < z.im from h)

/-- The hull at a time is read off the points of the half plane. -/
theorem hull_of {a b : Stage} {s t : ℝ≥0} (ha : IsGeneratingTrace a.W a.life a.η) (hb : IsGeneratingTrace b.W b.life b.η)
    (hs : (s : ℝ≥0∞) < a.life) (ht : (t : ℝ≥0∞) < b.life) (h : (a.η '' Icc 0 s) ∩ QuantumZipper.H = (b.η '' Icc 0 t) ∩ QuantumZipper.H) :
    QuantumZipper.fwdHull (fun u : ℝ => a.W u.toNNReal) s = QuantumZipper.fwdHull (fun u : ℝ => b.W u.toNNReal) t := by
  have h1 := Restart.FlowStopIdentCMI.isFilling_of_inter_H h (ha.2.2 s hs)
  have hB : IsCompact (b.η '' Icc 0 t) := isCompact_Icc.image_of_continuousOn
    (hb.2.1.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans ht.le)
  exact ((fillH_eq_iff_isFilling_of_isClosed hB.isBounded hB.isClosed fun z hz => hz.1).1 h1).trans
    (Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb ht).symm

theorem hull_time {W V : ℝ≥0 → ℝ} (hW : Continuous W) (hV : Continuous V) (hW0 : W 0 = 0) (hV0 : V 0 = 0) {s t : ℝ≥0}
    (h : QuantumZipper.fwdHull (fun u : ℝ => W u.toNNReal) s = QuantumZipper.fwdHull (fun u : ℝ => V u.toNNReal) t) : s = t := by
  have hWc : Continuous fun u : ℝ => W u.toNNReal := hW.comp continuous_real_toNNReal
  have hVc : Continuous fun u : ℝ => V u.toNNReal := hV.comp continuous_real_toNNReal
  have he' : (⟨QuantumZipper.fwdHull (fun u : ℝ => W u.toNNReal) s, isHPHull_fwdHull hWc s.coe_nonneg⟩ : HPHull) =
      ⟨QuantumZipper.fwdHull (fun u : ℝ => V u.toNNReal) t, isHPHull_fwdHull hVc t.coe_nonneg⟩ := Subtype.ext h
  have hcap := congrArg HPHull.hcap he'
  rw [hcap_fwdHull hWc (by simpa using hW0) s.coe_nonneg, hcap_fwdHull hVc (by simpa using hV0) t.coe_nonneg] at hcap
  exact Subtype.ext (show (s : ℝ) = t by linarith only [hcap])

/-- Two paths and the common beginning of their pictures: `c` is the picture of the first one up to `T`, its part up to `θ` that of the second one up to `t`. -/
structure Pre (f : SphereMap) (R : Set Sph) (w w' : Word) (a₀ a : Stage) (T : ℝ≥0∞) (t : ℝ≥0) (θ : ℝ) (c : Curve) (κ₀ κ : ℝ≥0 → ℝ) : Prop where
  fine₀ : Fine w a₀
  fine : Fine w' a
  le₀ : T ≤ a₀.life
  le : (t : ℝ≥0∞) ≤ a.life
  pos : 0 < t
  th : θ ∈ unitInterval
  vis₀ : Visit c a₀ T f κ₀
  vis : Visit (c.part 0 θ) a t f κ
  -- the picture of the half plane is read
  reg : ∀ z ∈ QuantumZipper.H, f (pt z) ∈ R
  inj : ∀ z ∈ QuantumZipper.H, ∀ z' : ℂ, z' ∈ QuantumZipper.Hbar → f (pt z') = f (pt z) → z' = z
  pole : f pole ∉ R

namespace Pre

variable {f : SphereMap} {R : Set Sph} {w w' : Word} {a₀ a : Stage} {T : ℝ≥0∞} {t : ℝ≥0} {θ : ℝ} {c : Curve} {κ₀ κ : ℝ≥0 → ℝ}
  (h : Pre f R w w' a₀ a T t θ c κ₀ κ)
include h

theorem run {u : ℝ} (hu : u ∈ unitInterval) : (c.part 0 θ).run u = c.run (θ * u) := N1_1.part_run c h.th hu

theorem dense {u v : ℝ≥0} (huv : u < v) (hv : v ≤ t) : ∃ s, u < s ∧ s < v ∧ a.η s ∈ QuantumZipper.H :=
  N7_3Fin.interior_time' h.fine.traced.generated h.fine.traced.frozen.1 h.fine.traced.zero huv ((ENNReal.coe_le_coe.2 hv).trans h.le)

theorem dense₀ {u v : ℝ≥0} (huv : u < v) (hv : (v : ℝ≥0∞) ≤ T) : ∃ s, u < s ∧ s < v ∧ a₀.η s ∈ QuantumZipper.H :=
  N7_3Fin.interior_time' h.fine₀.traced.generated h.fine₀.traced.frozen.1 h.fine₀.traced.zero huv (hv.trans h.le₀)

theorem ne {u v : ℝ≥0} (huv : u < v) (hv : v < t) : a.η u ≠ a.η v := fun e => by
  have h1 : (v : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hv).trans_le h.le
  exact huv.ne (h.fine.simple.1 (show ((u : ℝ≥0) : ℝ≥0∞) < a.life from (ENNReal.coe_lt_coe.2 huv).trans h1) h1 e)

theorem ne₀ {u v : ℝ≥0} (huv : u < v) (hv : (v : ℝ≥0∞) < T) : a₀.η u ≠ a₀.η v := fun e => by
  have h1 : (v : ℝ≥0∞) < a₀.life := hv.trans_le h.le₀
  exact huv.ne (h.fine₀.simple.1 (show ((u : ℝ≥0) : ℝ≥0∞) < a₀.life from (ENNReal.coe_lt_coe.2 huv).trans h1) h1 e)

/-- The parameter of an inner point on the second path. -/
theorem to₀ {s : ℝ≥0} (hs : s ≤ t) (hi : a.η s ∈ QuantumZipper.H) : ∃ s₀ : ℝ≥0, (s₀ : ℝ≥0∞) ≤ T ∧ a₀.η s₀ = a.η s ∧
    (κ₀ s₀ = θ * κ s ∨ (s₀ : ℝ≥0∞) = T ∧ κ₀ s₀ ≤ θ * κ s) := by
  have h1 := h.vis.mem s
  have h2 : c.run (θ * κ s) = f (pt (a.η s)) := by rw [← h.run h1]; exact h.vis.run s (ENNReal.coe_le_coe.2 hs)
  rcases h.vis₀.surj (θ * κ s) ⟨mul_nonneg h.th.1 h1.1, (mul_le_of_le_one_right h.th.1 h1.2).trans h.th.2⟩ with ⟨s₀, h3, h4, h5⟩ | h3
  · exact ⟨s₀, h3, h.inj _ hi _ (h.fine₀.traced.generated.2.1 s₀ (h3.trans h.le₀)) (h4.symm.trans h2), h5⟩
  · exact absurd (h3 ▸ h2 ▸ h.reg _ hi) h.pole

theorem th_pos : 0 < θ := by
  refine lt_of_le_of_ne h.th.1 fun e => ?_
  obtain ⟨s, -, h2, h3⟩ := h.dense h.pos le_rfl
  obtain ⟨u, h4, h5, h6⟩ := h.dense h2 le_rfl
  have key : ∀ v ≤ t, f (pt (a.η v)) = c.run 0 := fun v hv => by
    rw [← h.vis.run v (ENNReal.coe_le_coe.2 hv), h.run (h.vis.mem v), ← e, zero_mul]
  exact h.ne h4 h5 (h.inj _ h6 _ (bar h3) ((key s h2.le).trans (key u h5.le).symm))

/-- The parameter of an inner point on the first path. -/
theorem back {s₀ : ℝ≥0} (hs : (s₀ : ℝ≥0∞) ≤ T) (hk : κ₀ s₀ ≤ θ) (hi : a₀.η s₀ ∈ QuantumZipper.H) : ∃ s ≤ t, a.η s = a₀.η s₀ ∧
    (θ * κ s = κ₀ s₀ ∨ s = t ∧ θ * κ s ≤ κ₀ s₀) := by
  have hθ := h.th_pos
  have h1 := h.vis₀.mem s₀
  have hu : κ₀ s₀ / θ ∈ unitInterval := ⟨div_nonneg h1.1 hθ.le, (div_le_one hθ).2 hk⟩
  have e : θ * (κ₀ s₀ / θ) = κ₀ s₀ := mul_div_cancel₀ _ hθ.ne'
  have h2 : (c.part 0 θ).run (κ₀ s₀ / θ) = f (pt (a₀.η s₀)) := by rw [h.run hu, e]; exact h.vis₀.run s₀ hs
  rcases h.vis.surj _ hu with ⟨s, h3, h4, h5⟩ | h3
  · refine ⟨s, ENNReal.coe_le_coe.1 h3, h.inj _ hi _ (h.fine.traced.generated.2.1 s (h3.trans h.le)) (h4.symm.trans h2), ?_⟩
    rcases h5 with h5 | ⟨h5, h6⟩
    · exact Or.inl (by rw [h5, e])
    · exact Or.inr ⟨ENNReal.coe_injective h5, (mul_le_mul_of_nonneg_left h6 hθ.le).trans e.le⟩
  · exact absurd (h3 ▸ h2 ▸ h.reg _ hi) h.pole

/-- Inner points before the end come in the same order. -/
theorem order {s u s₀ u₀ : ℝ≥0} (hsu : s < u) (hu : u < t) (hs₀ : (s₀ : ℝ≥0∞) ≤ T) (_hu₀ : (u₀ : ℝ≥0∞) ≤ T) (iu : a.η u ∈ QuantumZipper.H)
    (es : a₀.η s₀ = a.η s) (eu : a₀.η u₀ = a.η u) (ks : κ₀ s₀ = θ * κ s ∨ (s₀ : ℝ≥0∞) = T ∧ κ₀ s₀ ≤ θ * κ s)
    (ku : κ₀ u₀ = θ * κ u ∨ (u₀ : ℝ≥0∞) = T ∧ κ₀ u₀ ≤ θ * κ u) (is : a.η s ∈ QuantumZipper.H) : s₀ < u₀ := by
  have hne := h.ne hsu hu
  have hk : κ s < κ u := lt_of_le_of_ne (h.vis.mono _ _ hsu.le) fun e => hne (h.inj _ iu _ (bar is) (by
    rw [← h.vis.run s (ENNReal.coe_le_coe.2 (hsu.trans hu).le), ← h.vis.run u (ENNReal.coe_le_coe.2 hu.le), e]))
  have hk' : θ * κ s < θ * κ u := mul_lt_mul_of_pos_left hk h.th_pos
  by_contra hn
  have hle : u₀ ≤ s₀ := not_lt.1 hn
  have hm := h.vis₀.mono _ _ hle
  have hs' : κ₀ s₀ ≤ θ * κ s := ks.elim (fun e => e.le) fun e => e.2
  rcases ku with ku | ⟨ku, -⟩
  · linarith
  · have e : u₀ = s₀ := le_antisymm hle (ENNReal.coe_le_coe.1 (hs₀.trans ku.ge))
    exact hne (by rw [← es, ← eu, e])

/-- **An inner time is the same for both paths.** -/
theorem time {s : ℝ≥0} (hs : s < t) (hi : a.η s ∈ QuantumZipper.H) : (s : ℝ≥0∞) < T ∧ a₀.η s = a.η s ∧ κ₀ s = θ * κ s ∧
    QuantumZipper.fwdHull (fun u : ℝ => a₀.W u.toNNReal) s = QuantumZipper.fwdHull (fun u : ℝ => a.W u.toNNReal) s := by
  obtain ⟨s₀, h1, h2, h3⟩ := h.to₀ hs.le hi
  obtain ⟨u, u1, u2, u3⟩ := h.dense hs le_rfl
  obtain ⟨u₀, v1, v2, v3⟩ := h.to₀ u2.le u3
  have h4 : s₀ < u₀ := h.order u1 u2 h1 v1 u3 h2 v2 h3 v3 hi
  have h5 : (s₀ : ℝ≥0∞) < T := (ENNReal.coe_lt_coe.2 h4).trans_le v1
  have h6 : κ₀ s₀ = θ * κ s := h3.resolve_right fun e => h5.ne e.1
  have h7 : θ * κ s ≤ θ := mul_le_of_le_one_right h.th.1 (h.vis.mem s).2
  have hsl : (s : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hs).trans_le h.le
  have hH := hull_of h.fine₀.traced.generated.1 h.fine.traced.generated.1 (h5.trans_le h.le₀) hsl (by
    ext z
    constructor
    · rintro ⟨⟨r₀, hr, rfl⟩, hz⟩
      refine ⟨?_, hz⟩
      rcases hr.2.eq_or_lt with e | hlt
      · exact ⟨s, ⟨zero_le, le_rfl⟩, by rw [e, h2]⟩
      · have k1 : κ₀ r₀ ≤ κ₀ s₀ := h.vis₀.mono _ _ hlt.le
        have hr₀ : (r₀ : ℝ≥0∞) ≤ T := (ENNReal.coe_lt_coe.2 hlt).le.trans h1
        have k2 : κ₀ r₀ < κ₀ s₀ := lt_of_le_of_ne k1 fun e => h.ne₀ hlt h5 (h.inj _ (h2 ▸ hi) _ (bar hz) (by
          rw [← h.vis₀.run r₀ hr₀, ← h.vis₀.run s₀ h1, e]))
        obtain ⟨r, r1, r2, r3⟩ := h.back hr₀ (by linarith) hz
        refine ⟨r, ⟨zero_le, ?_⟩, r2⟩
        by_contra hn
        have h8 : θ * κ s ≤ θ * κ r := mul_le_mul_of_nonneg_left (h.vis.mono _ _ (not_le.1 hn).le) h.th.1
        have h9 : θ * κ r ≤ κ₀ r₀ := r3.elim (fun e => e.le) fun e => e.2
        linarith
    · rintro ⟨⟨r, hr, rfl⟩, hz⟩
      refine ⟨?_, hz⟩
      rcases hr.2.eq_or_lt with e | hlt
      · exact ⟨s₀, ⟨zero_le, le_rfl⟩, by rw [e, h2]⟩
      · obtain ⟨r₀, r1, r2, r3⟩ := h.to₀ (hlt.trans hs).le hz
        exact ⟨r₀, ⟨zero_le, (h.order hlt hs r1 h1 hi r2 h2 r3 h3 hz).le⟩, r2⟩)
  have he := hull_time h.fine₀.traced.frozen.1 h.fine.traced.frozen.1 h.fine₀.traced.zero h.fine.traced.zero hH
  rw [he] at h5 h2 h6 hH
  exact ⟨h5, h2, h6, hH⟩

theorem t_le : (t : ℝ≥0∞) ≤ T := by
  by_contra hn
  obtain ⟨v, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hn)
  obtain ⟨s, h3, h4, h5⟩ := h.dense (ENNReal.coe_lt_coe.1 h2) le_rfl
  exact absurd ((h1.trans (ENNReal.coe_lt_coe.2 h3)).trans (h.time h4 h5).1) (lt_irrefl _)

/-- A closed condition on the times holds up to `t` when it holds at the inner times. -/
theorem clo {X : Type*} [TopologicalSpace X] [T2Space X] {F G : ℝ≥0 → X} (hF : ContinuousOn F (Iic t)) (hG : ContinuousOn G (Iic t))
    (he : ∀ s < t, a.η s ∈ QuantumZipper.H → F s = G s) {s : ℝ≥0} (hs : s ≤ t) : F s = G s := by
  have h1 : Iic t ⊆ closure {s | s < t ∧ a.η s ∈ QuantumZipper.H} := fun v hv => by
    rw [mem_closure_iff_nhds]
    intro U hU
    rcases (show v ≤ t from hv).eq_or_lt with rfl | hlt
    · obtain ⟨l, h2, h3⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨0, h.pos⟩
      obtain ⟨r, r1, r2, r3⟩ := h.dense h2 le_rfl
      exact ⟨r, h3 ⟨r1, r2.le⟩, r2, r3⟩
    · obtain ⟨l, h2, h3⟩ := exists_Ico_subset_of_mem_nhds hU ⟨t, hlt⟩
      obtain ⟨r, r1, r2, r3⟩ := h.dense (lt_min h2 hlt) (min_le_right _ _)
      exact ⟨r, h3 ⟨r1.le, r2.trans_le (min_le_left _ _)⟩, r2.trans_le (min_le_right _ _), r3⟩
  exact (show EqOn F G {s | s < t ∧ a.η s ∈ QuantumZipper.H} from fun v hv => he v hv.1 hv.2).of_subset_closure hF hG (fun v hv => hv.1.le) h1 hs

/-- **The two paths are equal up to `t`.** -/
theorem same : ∀ s ≤ t, a₀.η s = a.η s ∧ a₀.W s = a.W s := by
  have h1 : ContinuousOn a₀.η (Iic t) := h.fine₀.traced.generated.1.2.1.mono fun s hs => (ENNReal.coe_le_coe.2 hs).trans (h.t_le.trans h.le₀)
  have h2 : ContinuousOn a.η (Iic t) := h.fine.traced.generated.1.2.1.mono fun s hs => (ENNReal.coe_le_coe.2 hs).trans h.le
  have h3 : ∀ s ≤ t, a₀.η s = a.η s := fun s hs => h.clo h1 h2 (fun u hu hi => (h.time hu hi).2.1) hs
  refine fun s hs => ⟨h3 s hs, h.clo (F := a₀.W) (G := a.W) h.fine₀.traced.frozen.1.continuousOn h.fine.traced.frozen.1.continuousOn (fun u hu _ => ?_) hs⟩
  have h4 := Sec6.eqOn_of_fwdHull_eq (W := fun r : ℝ => a₀.W r.toNNReal) (W' := fun r : ℝ => a.W r.toNNReal)
    (h.fine₀.traced.frozen.1.comp continuous_real_toNNReal) (h.fine.traced.frozen.1.comp continuous_real_toNNReal)
    (by simpa using h.fine₀.traced.zero) (by simpa using h.fine.traced.zero) u.coe_nonneg fun r hr => by
      have hr' : r.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hr.2
      have h5 := hull_of (s := r.toNNReal) (t := r.toNNReal) h.fine₀.traced.generated.1 h.fine.traced.generated.1
        ((ENNReal.coe_lt_coe.2 (hr'.trans_lt hu)).trans_le (h.t_le.trans h.le₀)) ((ENNReal.coe_lt_coe.2 (hr'.trans_lt hu)).trans_le h.le)
        (by rw [image_congr fun v hv => h3 v ((hv.2.trans hr').trans hu.le)])
      rwa [Real.coe_toNNReal _ hr.1] at h5
  simpa using h4 (show (u : ℝ) ∈ Icc (0 : ℝ) u from ⟨u.coe_nonneg, le_rfl⟩)

theorem before {s : ℝ≥0} (hs : s < t) : κ₀ s ≤ θ := by
  obtain ⟨u, u1, u2, u3⟩ := h.dense hs le_rfl
  exact (h.vis₀.mono _ _ u1.le).trans ((h.time u2 u3).2.2.1.le.trans (mul_le_of_le_one_right h.th.1 (h.vis.mem u).2))

theorem after {s : ℝ≥0} (hs : t < s) (hT : (s : ℝ≥0∞) ≤ T) : θ ≤ κ₀ s := by
  by_contra hn
  obtain ⟨u, u1, u2, u3⟩ := h.dense₀ hs hT
  have huT : (u : ℝ≥0∞) < T := (ENNReal.coe_lt_coe.2 u2).trans_le hT
  obtain ⟨r, r1, r2, -⟩ := h.back huT.le ((h.vis₀.mono _ _ u2.le).trans (not_le.1 hn).le) u3
  exact h.ne₀ (r1.trans_lt u1) huT ((h.same r r1).1.trans r2)

/-- The record at the cut. -/
theorem at_cut (hfin : (c.part 0 θ).run 1 = f (pt (a.η t))) : c.run θ = f (pt (a₀.η t)) := by
  rw [(h.same t le_rfl).1, ← hfin, h.run ⟨zero_le_one, le_rfl⟩, mul_one]

end Pre

end IGBlueprint.Lib.N11_4Sdm
