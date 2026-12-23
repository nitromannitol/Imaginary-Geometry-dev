import IGBlueprint.Lib.N49_1FinRaw
import IGBlueprint.Lib.N36_2FinLnk

/-!
# Node 49.1: a block is determined by the order (`BlockStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N36_2Fin (HA Shape Once Prior first_eq times_of_once)

local notation "I" => unitInterval

theorem run_proj (A : Curve) (t : ℝ) : A.run t ∈ A.trace := by
  refine ⟨projIcc 0 1 zero_le_one t, (projIcc 0 1 zero_le_one t).2, ?_⟩
  rw [N17_2Window.run_eq, N17_2Window.run_eq, projIcc_val]

/-- **The boundary does not go into the domain.** -/
theorem only_pt {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half) {x : Sph} (hx : x ∈ closure half) {v : ℂ} (hv : v ∈ H)
    (e : f x = f (pt v)) : x = pt v := by
  by_contra hne
  have hp : pole ∉ U := fun h => by
    obtain ⟨z, -, hz⟩ := hU h; exact OnePoint.coe_ne_infty z hz
  obtain ⟨N, M, oN, oM, hN, hM, hd⟩ := t2_separation hne
  have oB : IsOpen (H ∩ pt ⁻¹' M) := openH.inter (oM.preimage OnePoint.continuous_coe)
  have h1 := (N36_2Fin.open_img hf.1 hp oB inter_subset_left).mem_nhds ⟨pt v, ⟨v, ⟨hv, hM⟩, rfl⟩, e.symm⟩
  have h2 : ∀ᶠ p in 𝓝[closure half] x, f p ∈ f '' (pt '' (H ∩ pt ⁻¹' M)) := hf.2 x hx h1
  have h3 : ∃ᶠ p in 𝓝 x, p ∈ half := mem_closure_iff_frequently.1 hx
  obtain ⟨p, hp, hp1, hp2⟩ := (h3.and_eventually ((eventually_nhdsWithin_iff.1 h2).and (oN.mem_nhds hN))).exists
  obtain ⟨_, ⟨w, hw, rfl⟩, e'⟩ := hp1 (subset_closure hp)
  have e2 := hf.1.2.2.1.injOn ⟨w, hw.1, rfl⟩ hp e'
  exact Set.disjoint_left.1 hd hp2 (e2 ▸ hw.2)

theorem blockStep : BlockStep := by
  intro A B f U hA sA hB sB hf hU hs hord
  obtain ⟨φ, hφm, hφ⟩ := exists_meas (crd_of hf hU)
  have c0 := crd_of hf hU
  have hφc : Crd φ := ⟨c0.diff.congr hφ, fun a ha b hb e => c0.inj ha hb (by rwa [hφ a ha, hφ b hb] at e), fun z hz => by
    rw [hφ z hz]; exact c0.maps hz⟩
  have hfφ : ∀ v ∈ H, f (pt v) = pt (φ v) := fun v hv => by rw [hφ v hv]; exact (crd_eq hf hU hv).1
  have hmU : ∀ v ∈ H, pt (φ v) ∈ U := fun v hv => by rw [← hfφ v hv]; exact hf.1.2.2.1.mapsTo ⟨v, hv, rfl⟩
  have hUo : IsOpen U := hf.1.2.1.1
  have hAc := N17_2Window.continuous_run A
  set a := A.firstIn U with ha
  set b := A.lastIn U with hb
  have hcl : closure (A.inRegion U) = Icc a b := hs.2.1
  have hin : ∀ t ∈ I, A.run t ∈ U → t ∈ Icc a b := fun t ht h => hcl ▸ subset_closure ⟨ht, h⟩
  have hvis : ∀ v ∈ H, ∃ t ∈ I, A.run t = pt (φ v) := fun v hv => by
    have : pt (φ v) ∈ A.trace := by rw [hA.2.2.2.1]; exact subset_closure (hU (hmU v hv))
    exact this
  have hab : a < b := by
    have i1 : Complex.I ∈ H := show (0:ℝ) < Complex.I.im by simp
    have i2 : (2 * Complex.I) ∈ H := show (0:ℝ) < (2 * Complex.I).im by simp
    obtain ⟨t, ht, et⟩ := hvis _ i1
    obtain ⟨s, hs, es⟩ := hvis _ i2
    have h1 := hin t ht (et ▸ hmU _ i1)
    have h2 := hin s hs (es ▸ hmU _ i2)
    by_contra h
    have h3 : t = s := by linarith [h1.1, h1.2, h2.1, h2.2, not_lt.1 h]
    rw [h3] at et
    have h4 := hφc.inj i1 i2 (pt_inj (et.symm.trans es))
    have := congrArg Complex.im h4
    simp at this
  have hd : 0 < b - a := sub_pos.2 hab
  have hI : Icc a b ⊆ I := by rw [← hcl]; exact closure_minimal (fun t ht => ht.1) isClosed_Icc
  set α : ℝ → Sph := fun s => A.run (a + (b - a) * s)
  set β : ℝ → Sph := f ∘ B.run
  have t1 : ∀ t ∈ Icc a b, (t - a) / (b - a) ∈ I := fun t ht => ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  have t2 : ∀ t, a + (b - a) * ((t - a) / (b - a)) = t := fun t => by rw [mul_div_cancel₀ _ hd.ne']; ring
  have t3 : ∀ x ∈ I, a + (b - a) * x ∈ Icc a b := fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  -- single visits
  have aA : ∀ v ∈ H, ∀ t, A.times (pt (φ v)) = {t} → At1 α φ v ((t - a) / (b - a)) := by
    intro v hv t ht
    have h1 : t ∈ A.times (pt (φ v)) := by rw [ht]; rfl
    have h2 := hin t h1.1 (h1.2 ▸ hmU v hv)
    refine ⟨t1 t h2, by show A.run _ = _; rw [t2]; exact h1.2, fun s hs e => ?_⟩
    have h3 : a + (b - a) * s ∈ A.times (pt (φ v)) := ⟨hI (t3 s hs), e⟩
    rw [ht] at h3
    rw [← mem_singleton_iff.1 h3]; field_simp; ring
  have aB : ∀ v ∈ H, ∀ t, B.times (pt v) = {t} → At1 β φ v t := by
    intro v hv t ht
    have h1 : t ∈ B.times (pt v) := by rw [ht]; rfl
    refine ⟨h1.1, by show f (B.run t) = _; rw [h1.2, hfφ v hv], fun s hs e => ?_⟩
    have h2 : B.run s = pt v := only_pt hf hU (hB.2.2.2.1 ▸ run_proj B s) hv (by rw [hfφ v hv]; exact e)
    have h3 : s ∈ B.times (pt v) := ⟨hs, h2⟩
    rw [ht] at h3; exact h3
  have oA := ae_chart hφc sA.1
  have hH := ae_restrict_mem (μ := volume) openH.measurableSet
  have vA : Vis α φ := by
    refine ⟨hAc.comp (by fun_prop), hφm, hφc, fun v hv => ?_, ?_, ?_⟩
    · obtain ⟨t, ht, e⟩ := hvis v hv
      exact ⟨_, t1 t (hin t ht (e ▸ hmU v hv)), by show A.run _ = _; rw [t2]; exact e⟩
    · filter_upwards [oA, hH] with v h1 h2
      exact ⟨_, aA v h2 _ (times_of_once h1)⟩
    · intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      have h1 : a + (b - a) * x ∈ closure (A.inRegion U) := by rw [hcl]; exact t3 x hx
      obtain ⟨s, hs, hsd⟩ := Metric.mem_closure_iff.1 h1 ((b - a) * ε / 2) (by positivity)
      obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 (hUo.preimage hAc) s hs.2
      obtain ⟨t, ⟨w, hw, ht⟩, htd⟩ := Metric.mem_closure_iff.1 (sA.2 hs.1) (min δ ((b - a) * ε / 2)) (lt_min hδ (by positivity))
      have h3 : t ∈ A.times (pt w) := by rw [ht]; rfl
      have h4 : pt w ∈ U := by rw [← h3.2]; exact h2 (by rw [Metric.mem_ball, dist_comm]; exact htd.trans_le (min_le_left _ _))
      obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hf.1.2.2.1.surjOn h4
      rw [hfφ v hv] at e
      refine ⟨_, ⟨v, hv, aA v hv t (by rw [e]; exact ht)⟩, ?_⟩
      have h5 : dist (a + (b - a) * x) t < (b - a) * ε :=
        (dist_triangle _ s _).trans_lt (by linarith [htd.trans_le (min_le_right _ _)])
      rw [Real.dist_eq] at h5 ⊢
      have h6 : a + (b - a) * x - t = (b - a) * (x - (t - a) / (b - a)) := by field_simp; ring
      rw [h6, abs_mul, abs_of_pos hd] at h5
      exact lt_of_mul_lt_mul_left h5 hd.le
  have vB : Vis β φ := by
    refine ⟨?_, hφm, hφc, fun v hv => ?_, ?_, ?_⟩
    · exact hf.2.comp_continuous (N17_2Window.continuous_run B) fun t => hB.2.2.2.1 ▸ run_proj B t
    · obtain ⟨t, ht, e⟩ : pt v ∈ B.trace := by rw [hB.2.2.2.1]; exact subset_closure ⟨v, hv, rfl⟩
      exact ⟨t, ht, by show f (B.run t) = _; rw [e, hfφ v hv]⟩
    · filter_upwards [sB.1, hH] with v h1 h2
      exact ⟨_, aB v h2 _ (times_of_once h1)⟩
    · refine sB.2.trans (closure_mono ?_)
      rintro t ⟨v, hv, ht⟩
      exact ⟨v, hv, aB v hv t ht⟩
  have q1 := Measure.quasiMeasurePreserving_fst (μ := HA) (ν := HA)
  have q2 := Measure.quasiMeasurePreserving_snd (μ := HA) (ν := HA)
  have both := (oA.and sB.1).and hH
  refine order_raw vA vB ?_
  filter_upwards [hord, q1.ae both, q2.ae both] with p h1 ⟨⟨a1, b1⟩, H1⟩ ⟨⟨a2, b2⟩, H2⟩
  rw [ta_eq (aA _ H1 _ (times_of_once a1)), ta_eq (aA _ H2 _ (times_of_once a2)), ta_eq (aB _ H1 _ (times_of_once b1)),
    ta_eq (aB _ H2 _ (times_of_once b2)), div_lt_div_iff_of_pos_right hd, sub_lt_sub_iff_right, hφ _ H1, hφ _ H2]
  exact h1

end IGBlueprint.Lib.N49_1Fin
