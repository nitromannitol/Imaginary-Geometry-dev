import IGBlueprint.Lib.N78_MvmJoi

/-!
# Node 78.1, `CornerStep`: times

`time_lim`: the time of a line tends to the time of a point which it passes once. `cover`: a continuous function on a connected set which tends to `t` takes
all values between. `glue`: two runs along one line, before and after a point, are one run.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem time_lim {c : Curve} {t : ℝ} (honce : ∀ v ∈ I, c.run v = c.run t → v = t) {X : Type*} {l : Filter X} {f : X → Sph} {τ : X → ℝ}
    (hf : Tendsto f l (𝓝 (c.run t))) (hτ : ∀ᶠ x in l, τ x ∈ I ∧ f x = c.run (τ x)) : Tendsto τ l (𝓝 t) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  obtain ⟨v, hv, hUv⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map τ) (le_principal_iff.2 (hU (hτ.mono fun x hx => hx.1)))
  have h1 : Tendsto (fun x => c.run (τ x)) (U : Filter X) (𝓝 (c.run v)) := ((N17_2Window.continuous_run c).tendsto v).comp hUv
  have h2 := tendsto_nhds_unique (h1.congr' (hU (hτ.mono fun x hx => hx.2.symm))) (hf.mono_left hU)
  exact honce v hv h2 ▸ hUv

theorem cover {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {T : X → ℝ} (hT : ContinuousOn T S) {l : Filter X} [l.NeBot]
    (hl : ∀ᶠ x in l, x ∈ S) {t : ℝ} (ht : Tendsto T l (𝓝 t)) {x₁ : X} (h1 : x₁ ∈ S) :
    (∀ v ∈ Ioo (T x₁) t, ∃ x ∈ S, T x = v) ∧ ∀ v ∈ Ioo t (T x₁), ∃ x ∈ S, T x = v := by
  have hp := hS.image T hT
  constructor
  · intro v hv
    obtain ⟨x₂, h2, h3⟩ := (hl.and (ht.eventually (lt_mem_nhds hv.2))).exists
    exact hp.Icc_subset (mem_image_of_mem T h1) (mem_image_of_mem T h2) ⟨hv.1.le, h3.le⟩
  · intro v hv
    obtain ⟨x₂, h2, h3⟩ := (hl.and (ht.eventually (gt_mem_nhds hv.1))).exists
    exact hp.Icc_subset (mem_image_of_mem T h2) (mem_image_of_mem T h1) ⟨h3.le, hv.2.le⟩

/-- One side: a strictly increasing function, extended to the end by its limit. -/
theorem end_mono {m : ℝ → ℝ} {a b y : ℝ} (hm : StrictMonoOn m (Ioc a b)) (hc : ContinuousOn m (Ioc a b)) (hl : Tendsto m (𝓝[>] a) (𝓝 y)) (hab : a < b) :
    ∃ m' : ℝ → ℝ, m' a = y ∧ (∀ x ∈ Ioc a b, m' x = m x) ∧ StrictMonoOn m' (Icc a b) ∧ ContinuousOn m' (Icc a b) := by
  have h1 : ∀ x ∈ Ioc a b, y < m x := fun x hx => by
    obtain ⟨x', h2, h3⟩ := exists_between hx.1
    have hx' : x' ∈ Ioc a b := ⟨h2, h3.le.trans hx.2⟩
    refine (le_of_tendsto hl ?_).trans_lt (hm hx' hx h3)
    filter_upwards [Ioo_mem_nhdsGT h2] with z hz using (hm ⟨hz.1, hz.2.le.trans hx'.2⟩ hx' hz.2).le
  refine ⟨fun x => if x = a then y else m x, by simp, fun x hx => by simp [hx.1.ne'], fun x hx z hz hxz => ?_, fun x hx => ?_⟩
  · have hz' : z ∈ Ioc a b := ⟨hx.1.trans_lt hxz, hz.2⟩
    simp only [hz'.1.ne', if_false]
    split_ifs with h
    · exact h1 z hz'
    · exact hm ⟨lt_of_le_of_ne hx.1 (Ne.symm h), hx.2⟩ hz' hxz
  · have hins : Icc a b = insert a (Ioc a b) := (Ioc_insert_left hab.le).symm
    rcases hx.1.eq_or_lt with h | h
    · subst h
      rw [hins, continuousWithinAt_insert_self]
      show Tendsto _ _ _
      rw [show (fun x => if x = a then y else m x) a = y by simp]
      refine (hl.mono_left (nhdsWithin_mono _ fun z hz => hz.1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [hz.1.ne']
    · have h2 : ContinuousWithinAt m (Icc a b) x := by
        refine (hc x ⟨h, hx.2⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with z h3 h4 using ⟨h4, h3.2⟩
      refine h2.congr_of_eventuallyEq ?_ (by simp [h.ne'])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with z hz
      simp [hz.ne']

/-- **Two runs along one line are one run.** `m₁`, `T₁` to the right of the point, `m₂`, `T₂` to the left. -/
theorem glue {f : ℝ → Sph} {c : Curve} {a b a' b' y t : ℝ} {m₁ T₁ m₂ T₂ : ℝ → ℝ} (hab : a < b) (hab' : a' < b')
    (k1 : StrictMonoOn m₁ (Icc a b)) (k2 : ContinuousOn m₁ (Icc a b)) (k3 : StrictAntiOn T₁ (Icc a b)) (k4 : ContinuousOn T₁ (Icc a b))
    (k5 : ∀ x ∈ Icc a b, T₁ x ∈ I ∧ f (m₁ x) = c.run (T₁ x)) (e1 : m₁ a = y) (e2 : T₁ a = t)
    (j1 : StrictMonoOn m₂ (Icc a' b')) (j2 : ContinuousOn m₂ (Icc a' b')) (j3 : StrictAntiOn T₂ (Icc a' b')) (j4 : ContinuousOn T₂ (Icc a' b'))
    (j5 : ∀ x ∈ Icc a' b', T₂ x ∈ I ∧ f (m₂ x) = c.run (T₂ x)) (e3 : m₂ b' = y) (e4 : T₂ b' = t) :
    m₂ a' < y ∧ y < m₁ b ∧ ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc (m₂ a') (m₁ b)) ∧ StrictAntiOn τ (Icc (m₂ a') (m₁ b)) ∧
      ∀ x ∈ Icc (m₂ a') (m₁ b), τ x ∈ I ∧ f x = c.run (τ x) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have ha' : a' ∈ Icc a' b' := ⟨le_rfl, hab'.le⟩
  have hb' : b' ∈ Icc a' b' := ⟨hab'.le, le_rfl⟩
  have y1 : m₂ a' < y := e3 ▸ j1 ha' hb' hab'
  have y2 : y < m₁ b := e1 ▸ k1 ha hb hab
  set Z : ℝ → ℝ := fun s => if 0 ≤ s then m₁ (a + s) else m₂ (b' + s) with hZ
  set S : ℝ → ℝ := fun s => if 0 ≤ s then T₁ (a + s) else T₂ (b' + s) with hS
  have R1 : MapsTo (fun s => a + s) (Icc 0 (b - a)) (Icc a b) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have R2 : MapsTo (fun s => b' + s) (Icc (a' - b') 0) (Icc a' b') := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have Z1 : ∀ s ∈ Icc 0 (b - a), Z s = m₁ (a + s) ∧ S s = T₁ (a + s) := fun s hs => ⟨if_pos hs.1, if_pos hs.1⟩
  have Z2 : ∀ s ∈ Icc (a' - b') 0, Z s = m₂ (b' + s) ∧ S s = T₂ (b' + s) := fun s hs => by
    rcases hs.2.eq_or_lt with h | h
    · subst h; simp [hZ, hS, e1, e2, e3, e4]
    · exact ⟨if_neg (not_le.2 h), if_neg (not_le.2 h)⟩
  have hun : Icc (a' - b') 0 ∪ Icc 0 (b - a) = Icc (a' - b') (b - a) := Icc_union_Icc_eq_Icc (by linarith) (by linarith)
  have g1 : IsGreatest (Icc (a' - b') 0) 0 := isGreatest_Icc (by linarith)
  have g2 : IsLeast (Icc 0 (b - a)) 0 := isLeast_Icc (by linarith)
  have mZ : StrictMonoOn Z (Icc (a' - b') (b - a)) := by
    rw [← hun]
    refine StrictMonoOn.union (fun s hs r hr h => ?_) (fun s hs r hr h => ?_) g1 g2
    · rw [(Z2 s hs).1, (Z2 r hr).1]; exact j1 (R2 hs) (R2 hr) (by linarith)
    · rw [(Z1 s hs).1, (Z1 r hr).1]; exact k1 (R1 hs) (R1 hr) (by linarith)
  have mS : StrictAntiOn S (Icc (a' - b') (b - a)) := by
    rw [← hun]
    refine StrictAntiOn.union (fun s hs r hr h => ?_) (fun s hs r hr h => ?_) g1 g2
    · rw [(Z2 s hs).2, (Z2 r hr).2]; exact j3 (R2 hs) (R2 hr) (by linarith)
    · rw [(Z1 s hs).2, (Z1 r hr).2]; exact k3 (R1 hs) (R1 hr) (by linarith)
  have cZ : ContinuousOn Z (Icc (a' - b') (b - a)) := by
    rw [← hun]
    exact ((j2.comp (by fun_prop) R2).congr fun s hs => (Z2 s hs).1).union_of_isClosed ((k2.comp (by fun_prop) R1).congr fun s hs => (Z1 s hs).1)
      isClosed_Icc isClosed_Icc
  have cS : ContinuousOn S (Icc (a' - b') (b - a)) := by
    rw [← hun]
    exact ((j4.comp (by fun_prop) R2).congr fun s hs => (Z2 s hs).2).union_of_isClosed ((k4.comp (by fun_prop) R1).congr fun s hs => (Z1 s hs).2)
      isClosed_Icc isClosed_Icc
  have hle : a' - b' ≤ b - a := by linarith
  have eL : Z (a' - b') = m₂ a' := by rw [(Z2 _ ⟨le_rfl, by linarith⟩).1]; congr 1; ring
  have eR : Z (b - a) = m₁ b := by rw [(Z1 _ ⟨by linarith, le_rfl⟩).1]; congr 1; ring
  have him : Icc (m₂ a') (m₁ b) ⊆ Z '' Icc (a' - b') (b - a) := by
    rw [← eL, ← eR]; exact intermediate_value_Icc hle cZ
  set N := Function.invFunOn Z (Icc (a' - b') (b - a)) with hN
  have hNm : ∀ x ∈ Icc (m₂ a') (m₁ b), N x ∈ Icc (a' - b') (b - a) ∧ Z (N x) = x := fun x hx =>
    ⟨Function.invFunOn_mem (him hx), Function.invFunOn_eq (him hx)⟩
  have cN : ContinuousOn N (Icc (m₂ a') (m₁ b)) := by
    refine ContinuousOn.mono ?_ him
    refine continuousOn_iff_isClosed.2 fun B hB => ⟨Z '' (Icc (a' - b') (b - a) ∩ B), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_right hB).image_of_continuousOn (cZ.mono inter_subset_left)).isClosed
    · have hl : ∀ v ∈ Icc (a' - b') (b - a), N (Z v) = v := fun v hv => mZ.injOn.leftInvOn_invFunOn hv
      ext x
      constructor
      · rintro ⟨h1, v, hv, rfl⟩
        exact ⟨⟨v, ⟨hv, by rw [mem_preimage, hl v hv] at h1; exact h1⟩, rfl⟩, ⟨v, hv, rfl⟩⟩
      · rintro ⟨⟨v, hv, rfl⟩, h2⟩
        exact ⟨by rw [mem_preimage, hl v hv.1]; exact hv.2, h2⟩
  refine ⟨y1, y2, fun x => S (N x), cS.comp cN fun x hx => (hNm x hx).1, fun x hx z hz h => ?_, fun x hx => ?_⟩
  · refine mS (hNm x hx).1 (hNm z hz).1 (lt_of_not_ge fun h2 => ?_)
    have h3 := mZ.monotoneOn (hNm z hz).1 (hNm x hx).1 h2
    rw [(hNm x hx).2, (hNm z hz).2] at h3
    linarith
  · obtain ⟨h1, h2⟩ := hNm x hx
    have h3 : S (N x) ∈ I ∧ f (Z (N x)) = c.run (S (N x)) := by
      rw [← hun] at h1
      rcases h1 with h | h
      · rw [(Z2 _ h).1, (Z2 _ h).2]; exact j5 _ (R2 h)
      · rw [(Z1 _ h).1, (Z1 _ h).2]; exact k5 _ (R1 h)
    rwa [h2] at h3

end IGBlueprint.Lib.N78_Mvq
